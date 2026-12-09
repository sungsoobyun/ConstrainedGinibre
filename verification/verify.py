"""Verify the frozen distribution. Run from any directory with Python 3.9+."""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
V = ROOT / "verification"
MANIFEST = "verification/distribution.json"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXCLUDED = {".git", ".lake", "__pycache__"}

def require(test, message):
    if not test:
        raise ValueError(message)

def read(path):
    return json.loads(path.read_bytes())

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def run(args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, encoding="utf8", **kwargs)

def output(args):
    return run(args, stdout=subprocess.PIPE).stdout.strip()

def files():
    for parent, directories, entries in os.walk(ROOT):
        directories[:] = [x for x in directories if x not in EXCLUDED]
        for filename in entries:
            yield (Path(parent) / filename).relative_to(ROOT).as_posix()

def project_imports(names):
    modules = {n[:-5].replace("/", "."): n for n in names}
    edges = {}
    external = set()
    for module, filename in modules.items():
        source = (ROOT / filename).read_text("utf-8-sig")
        require(not re.search(r"\b(?:sorry|admit|sorryAx|axiom)\b", source),
                "Admission or axiom in " + filename)
        deps = set()
        for line in source.splitlines():
            match = re.fullmatch(r"\s*(?:public\s+)?(?:meta\s+)?import\s+(.+)", line)
            if not match:
                continue
            for dep in match[1].split("--")[0].split():
                if dep == "all":
                    continue
                require(bool(re.fullmatch(r"[\w.]+", dep)), "Unknown import syntax " + line)
                if dep.split(".")[0] == "ConstrainedGinibre":
                    require(dep in modules, "Missing project import " + dep)
                    deps.add(dep)
                else:
                    external.add(dep)
        edges[module] = deps
    reached = set()
    pending = ["ConstrainedGinibre"]
    while pending:
        name = pending.pop()
        if name not in reached:
            reached.add(name)
            pending.extend(edges[name])
    require(reached == set(modules), "Unreachable project modules: " + str(set(modules) - reached))
    return reached, external

def static():
    inventory = read(ROOT / MANIFEST)
    actual = set(files())
    require(actual == set(inventory) | {MANIFEST}, "Distribution path mismatch: " +
            repr(actual.symmetric_difference(set(inventory) | {MANIFEST})))
    for n, expected in inventory.items():
        require(sha(ROOT / n) == expected, "SHA-256 mismatch: " + n)
    math = {n for n in actual if n == "ConstrainedGinibre.lean" or
            (n.startswith("ConstrainedGinibre/") and n.endswith(".lean"))}
    reached, external = project_imports(math)
    require(len(reached) == 722, "Project module count")
    require(sorted(external) == read(V / "external-imports.json"), "External import boundary")
    approved = read(V / "approved.json")
    require(len(approved) == 347, "Approved declaration count")
    by_name = {r["export"]: r for r in approved}
    require(len(by_name) == len(approved), "Duplicate declaration")
    theorems = {n for n, r in by_name.items() if r["kind"] == "theorem"}
    require(len(theorems) == 210, "Public theorem count")
    require(sum(r["kind"] == "definition" for r in approved) == 137, "Definition count")
    for row in approved:
        require(row["approval"] == "author-approved" and row["source"] in math and
                row["source_sha256"] == inventory[row["source"]], row["export"])
        require(row["module"] in reached, row["module"])
    with (ROOT / "docs/PUBLIC_THEOREM_INDEX.csv").open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f))
    require(len(rows) == 210 and {r["export"] for r in rows} == theorems, "Theorem index")
    for record in rows:
        ref = by_name[record["export"]]
        require(all(record[k] == str(ref[k]) for k in
                    ("approval", "source", "source_sha256", "type_hash", "value_hash")) and
                record["external_mathematical_inputs"] == "0", record["export"])
    expected = read(V / "pins.json")
    require((ROOT / "lean-toolchain").read_text().strip() == expected["toolchain"], "Toolchain")
    pins = {r["name"]: r["rev"] for r in read(ROOT / "lake-manifest.json")["packages"]}
    require(pins == expected["packages"], "Dependency revisions")
    print(f"{len(actual)} payload files; {len(reached)} reachable project modules; "
          f"{len(external)} external imports; 210 theorems and 137 definitions")

def pins():
    expected = read(V / "pins.json")
    version = output(["lake", "env", "lean", "--version"])
    require(expected["compiler_commit"] in version and expected["toolchain"].split(":v")[-1] in version,
            "Unexpected compiler " + version)
    for name, rev in expected["packages"].items():
        package = ROOT / ".lake" / "packages" / name
        require(output(["git", "-C", str(package), "rev-parse", "HEAD"]) == rev, name)
        require(not output(["git", "-C", str(package), "status", "--porcelain", "--untracked-files=no"]), name)
    for module in read(V / "external-imports.json"):
        source = Path(*module.split(".")).with_suffix(".lean")
        owners = [p for p in expected["packages"] if (ROOT / ".lake/packages" / p / source).is_file()]
        require(len(owners) == 1, "Unresolved or ambiguous external module " + module)
    print(version, "and nine clean pinned dependency checkouts")

def validate_scan(result):
    require(not result["projectAxioms"], "Project axiom")
    approved = read(V / "approved.json")
    primitives = {name for name, _ in read(V / "scan.json")["fields"]}
    providers = read(V / "closed-providers.json")
    require(len(providers) == 10 and set(providers.values()) == primitives, "Historical principle inventory")
    for name, statement in providers.items():
        root = result["roots"][name]
        require(root["type"] == statement and not root["binders"] and set(root["axioms"]) <= STANDARD
                and result["nodes"][name]["bodyPresent"], "Unproved principle: " + name)
    with (ROOT / "docs/PUBLIC_THEOREM_INDEX.csv").open(encoding="utf8", newline="") as f:
        expected_providers = {r["export"]: set(filter(None, r["closed_providers"].split(" | ")))
                              for r in csv.DictReader(f)}
    edges = {name: set(info["typeRefs"]) | set(info["valueRefs"])
             for name, info in result["nodes"].items()}
    union = set()
    for row in approved:
        name = row["export"]
        actual = result["roots"][name]
        node = result["nodes"][name]
        require(actual["type"] == row["type"] and actual["binders"] == row["binders"],
                "Elaborated statement or binder mismatch: " + name)
        require(node["typeHash"] == row["type_hash"] and node["valueHash"] == row["value_hash"]
                and node["module"] == row["module"], "Kernel fingerprint mismatch: " + name)
        axioms = set(actual["axioms"])
        require(axioms == set(row["axioms"]) and axioms <= STANDARD, "Transitive axiom: " + name)
        if row["kind"] == "theorem":
            union.update(axioms)
            require(node["kind"] == "theorem" and node["bodyPresent"], name)
            for binder in actual["binders"]:
                require(binder["type"] not in primitives, "Open external principle: " + name)
            seen = set()
            pending = [name]
            while pending:
                dependency = pending.pop()
                if dependency not in seen:
                    seen.add(dependency)
                    pending.extend(edges[dependency])
            require(seen.intersection(providers) == expected_providers[name],
                    "Transitive provider use differs: " + name)
    require(union == STANDARD, "Unexpected axiom union")
    require(result["applications"] == read(V / "closed-applications.json"), "Provider application mismatch")
    print("347 audited kernel types and values, 210 public proofs,",
          len(result["applications"]), "closed application checks; axiom union:", ", ".join(sorted(union)))

def kernel():
    spec = read(V / "scan.json")
    path = output(["lake", "env", sys.executable, "-c", "import os; print(os.environ['LEAN_PATH'])"])
    paths = [str((ROOT / entry).resolve()) for entry in path.split(os.pathsep) if entry]
    spec.update(paths=paths, sysroot=output(["lake", "env", "lean", "--print-prefix"]))
    with tempfile.TemporaryDirectory() as temp:
        config = Path(temp) / "selection.json"
        config.write_text(json.dumps(spec), encoding="utf8")
        result = output(["lake", "env", "lean", "-j1", "--run", "verification/Scan.lean", str(config)])
        validate_scan(json.loads(result.splitlines()[-1]))

def consumers():
    for name in ("Main", "Mixed", "ApprovedSeven", "Endpoints"):
        run(["lake", "env", "lean", "-j1", "verification/" + name + ".lean"])
    print("All four consumers elaborated")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    jobs = dict(static=static, pins=pins, kernel=kernel, consumers=consumers)
    parser.add_argument("check", choices=jobs)
    jobs[parser.parse_args().check]()
