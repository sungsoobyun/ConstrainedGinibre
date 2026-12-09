# Verification evidence

| Snapshot | Evidence | Scope |
|---|---|---|
| Stage 11D | Two independent clean project builds, 719 source modules, 4,121 paper-library declarations | Direct Lean and ordinary Lake entry points with fixed external dependency artefacts on Windows. |
| Stage 11F | Five targeted compilations, 4,148 kernel-replayed library declarations | Three new proof files and two import modules. The earlier 4,121 types and 4,088 available values matched, as did the integrated 4,148 types and 4,115 available values against the independent environment. Consumer tests covered both transition walls. |
| Stage 12A | Source and declaration freeze, approval of seven previously audited statements, import and packaging checks | 210 approved public theorems, 137 approved definitions and structures, 722 project modules including the top-level example. |
| Stage 12B | Independent clean source build on Windows, exact statement regression, kernel replay and consumer checks | All 722 project sources compiled from an initially empty project build directory. The build reused pinned external dependency artefacts. All 347 approved declarations passed regression checks. |

The clean build tested Git tree `9747bf15f3c029596207edb7250ba491674db985` (777 files). Its 4,148 library declaration types and 4,115 available bodies matched the independent mathematical audit by structural comparison. The kernel replayed all 4,148 library declarations. Tests consumed the original mixed-regime results and the separate all-wall results, including the endpoints −1 and √2. The reproducibility tests ran on Windows.

The documentation and licence update retains the tested mathematical sources, Lake configuration, dependency pins and verification code byte for byte. File-hash comparisons and the static distribution check cover the updated tree. The clean-build result belongs to the tree identified above.

All ten historically explicit literature principles have closed Lean providers. The transitive axiom union over the public theorems is `propext`, `Classical.choice` and `Quot.sound`. No project axiom, `sorry` or `sorryAx` occurred in the audited proofs. The theorem types retain their ordinary mathematical assumptions. The portable verifier checks source digests, types, proof-expression fingerprints, binder information, closed-provider applications and axiom lists. Kernel fingerprints are specific to the pinned toolchain. The module count includes the umbrella import. The 4,148 count covers the paper library below that umbrella, including generated and private declarations. [Verification commands](../verification/README.md) · [Full approved manifest](../verification/approved.json)

Theorem 2.2 uses seven proved analytic and variational principles. Theorem 2.1 also uses the proved Gaussian matrix spectral law and constrained Gaussian free-energy principle. Neither theorem asks its caller to supply any of these results. The verifier reconstructs each theorem’s transitive project references and compares the closed providers it reaches against the public index. [Closed providers](../verification/closed-providers.json) · [Per-theorem dependencies](PUBLIC_THEOREM_INDEX.csv)
