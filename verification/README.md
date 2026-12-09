# Reproduce the checks

From the repository root run `python verification/verify.py static` before fetching dependencies. It checks the distribution SHA-256 inventory, project import closure, 347 approved declarations, theorem index, source-level admissions and pins. The manifest lists every payload file except itself. Use a trusted Git tree or the separately recorded manifest digest to authenticate it.

After the ordinary `lake build`, run `python verification/verify.py pins`, `python verification/verify.py kernel` and `python verification/verify.py consumers`. The first inspects the compiler and dependency checkouts. The second opens the local project and dependency artefacts with Lean, traverses proof dependencies and compares every approved root against its recorded type, binders, term fingerprint and transitive axioms. It checks the known conditional-to-closed applications and rejects project axioms or extra primitive assumptions. The last command elaborates the main declarations, mixed consumers, seven approved statements and endpoint applications with one Lean thread each. A non-zero exit indicates a failed check. Run with a standard Python interpreter, without optimisation. These commands run after a successful build and do not initiate a clean build.

The inspectable example is [Main.lean](Main.lean). After changing dependency revisions or any source, the frozen digests and expected expressions need a new audit. [Audit scope](../docs/VERIFICATION_SUMMARY.md)

The independent Windows build of tree `9747bf15f3c029596207edb7250ba491674db985` passed all four verification commands. The current documentation update preserves the tested verifier, theorem inventory, project sources and build inputs. [Build and regression evidence](../docs/VERIFICATION_SUMMARY.md)
