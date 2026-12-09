# ConstrainedGinibre

Lean 4 formalisation of *What is the probability that all eigenvalues of a Ginibre matrix lie in a half-plane, and how are they distributed?* by Sung-Soo Byun.

For a complex Ginibre matrix of order N, how costly is it to force every eigenvalue into the closed half-plane Re z ≥ a? The entries are independent centred circular Gaussians with planar density (N/π) exp(−N|z|²). The project computes the leading logarithmic probability and identifies the equilibrium measure of the constrained logarithmic energy. In the mixed regime the measure has a two-dimensional bulk and a component carried by the wall.

## Main results

All six declarations below are in the namespace `ConstrainedGinibre`.

| Paper result | Lean declaration | Conclusion |
|---|---|---|
| Theorem 2.1 | `ginibre_lowerTail` | For −1 < a < √2, a mixed parameter q gives the common limit −mixedRate(q) of N⁻² log P for the matrix spectrum and the symmetric eigenvalue configuration. |
| Theorem 2.2 | `constrainedEquilibrium_mixed` | On the same open interval, the explicit sum of bulk area and wall density is the unique equilibrium probability. |
| All real a | `hardWallEquilibrium_iff_explicitWallFamily` | Characterises each equilibrium measure by the explicit family, including both exterior regimes and transitions. |
| All real a | `gaussianMinimum_hardHalfPlane` | The infimum of the quadratic weighted energy over supported probabilities is 3/4 + Φ(a). |
| All real a | `ginibreMatrixLaw_lowerTail_all` | For the actual matrix with Gaussian entries, N⁻² log P(spectrum ⊆ Hₐ) → −Φ(a). |
| All real a | `ginibreEigenvalueLaw_lowerTail_all` | The same limit holds under the normalised finite-N eigenvalue law with squared Vandermonde density against (dx dy/π)ᴺ. |

The twelve numbered mathematical results include the two main theorems. The three all-wall numerical results and the all-wall equilibrium characterisation are separate declarations. The equilibrium theorem identifies a variational minimiser. A general empirical-measure large deviation principle, convergence in probability of the conditioned empirical measure, unscaled critical-wall probabilities, simulations and broader literature statements lie outside the verified scope. [Paper correspondence](docs/PAPER_TO_LEAN.md) · [Mathematical scope](docs/FORMALISATION_SCOPE.md) · [Domain qualifications](docs/MATHEMATICAL_DOMAINS.md)

## Build and inspect

Install the Lean toolchain manager **elan** using the [Lean installation guide](https://lean-lang.org/install/). In a checkout with Git available, run the following commands from the repository root. Elan selects the version in `lean-toolchain`. Lake materialises the revisions in the committed manifest on its first invocation. The cache command obtains compiled dependencies. Keep the manifest when reproducing the result.

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc2
lake exe cache get
lake build
lake env lean -j1 verification/Main.lean
python verification/verify.py static
python verification/verify.py pins
python verification/verify.py kernel
python verification/verify.py consumers
```

The checks use Python 3.9 or later with the standard library. On Unix, use `python3` if needed. On Windows, `py -3` is also suitable. Only dependency acquisition needs network access. The verification commands after the build run locally. [Verification procedure](verification/README.md)

```lean
import ConstrainedGinibre

#check ConstrainedGinibre.ginibre_lowerTail
#check ConstrainedGinibre.constrainedEquilibrium_mixed
#check ConstrainedGinibre.hardWallEquilibrium_iff_explicitWallFamily
#check ConstrainedGinibre.gaussianMinimum_hardHalfPlane
#check ConstrainedGinibre.ginibreMatrixLaw_lowerTail_all
#check ConstrainedGinibre.ginibreEigenvalueLaw_lowerTail_all
```

## Evidence

The author approved 210 public theorems and 137 definitions or structures. Separate AI-assisted audits examined the statements and their correspondence with the paper.

All 722 project modules passed an independent clean source build on Windows. Regression checks covered every approved statement, the Lean kernel replayed 4,148 declarations, and consumer tests applied the main results, including at both transition walls. The mathematical sources, build inputs and verification programs in this repository are byte-for-byte identical to those in the tested Git tree. Subsequent changes cover documentation, licensing, citation metadata and the corresponding file hashes.

The public theorems require no additional unproved mathematical assumptions. Their transitive kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit found no project-specific axioms or admitted proofs. [Verification summary](docs/VERIFICATION_SUMMARY.md) · [Theorem index](docs/THEOREM_INDEX.md) · [Qualifications and deviations](docs/ERRATA-AND-DEVIATIONS.md)

The author approved the mathematical statements. OpenAI’s Codex and Scott Armstrong’s Lean AutoFormalization skills assisted proof development and separate AI-assisted audits. The Lean kernel checked proof terms. Human peer review is a separate process. The proofs use work from Google DeepMind Formal Papers, Djalil Chafaï’s GinibrePoincare, Tau Ceti, PaperLib and Mathlib. The Lake package template supplies the initial scaffolding. [Methodology](docs/FORMALISATION_METHODOLOGY.md) · [Third-party notices](THIRD_PARTY_NOTICES.md)

## Citation and reuse

Cite Sung-Soo Byun and the paper title above. For computations, also cite *ConstrainedGinibre* and the exact Git revision used. The repository is being prepared for public release alongside the paper. [Repository](https://github.com/sungsoobyun/ConstrainedGinibre) · [Citation metadata](CITATION.cff)

The author-owned contribution is licensed under the Apache License, Version 2.0. The third-party components retain the licences and notices identified for each source. [Project licence](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)

The index identifies reusable results in spectral probability, complex analysis and logarithmic energy, with their domains and imports. Extraction into a shared library is deferred until a second paper supplies a concrete consumer. [Reusable infrastructure](docs/REUSABLE_INFRASTRUCTURE.md) · [Future repositories](docs/FUTURE_LIBRARY_ARCHITECTURE.md)
