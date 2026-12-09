# Formalisation scope

For Hₐ = {z ∈ ℂ | Re z ≥ a}, the event concerns every eigenvalue of a single finite matrix. A positive matrix size N has complex entry variance 1/N and real coordinate variances 1/(2N). The configuration measure is symmetric in N labels and is normalised over all of ℂᴺ. The symmetric observable theorem connects the matrix spectrum, counted with algebraic multiplicity, to this law. An arbitrary deterministic labelling need not have the symmetric density.

Theorems 2.1 and 2.2 use −1 < a < √2. The first gives the speed-N² logarithmic probability of confinement. The second gives existence, uniqueness, support and an area-plus-wall formula for the variational equilibrium. The other ten numbered results cover geometric consequences, the regularised problem, exterior conformal maps, the hard limit, the Robin constant and mixed energy. [Paper correspondence](PAPER_TO_LEAN.md)

For each fixed real a there are also a global equilibrium characterisation, the energy infimum 3/4 + Φ(a) and two probability limits −Φ(a). At a = −1 the minimum is 3/4 and both scaled logarithms tend to zero. At a = √2 the rate is 2 + (log 2)/2. A zero speed-N² rate leaves the unscaled probability undetermined.

| Wall position | Equilibrium | Rate Φ(a) |
|---|---|---|
| a ≤ −1 | Uniform circular law on the unit disk | 0 |
| −1 < a < √2 | Area on the explicit bulk and a singular measure on the wall | mixedRate(q), where qWall(q) = a |
| a ≥ √2 | Semicircle on Re z = a, with density √(2 − y²)/π for ∣y∣ ≤ √2 | a² + (log 2)/2 |

The branch definitions fix the endpoint conventions directly. [Explicit wall family](../ConstrainedGinibre/Stage9/Frozen/ExplicitWallFamily.lean) · [Rate](../ConstrainedGinibre/Stage9/Frozen/FullRate.lean) · [Wall density](../ConstrainedGinibre/Stage9/Frozen/WallSemicircleDensity.lean)

The formalised weak limits include deterministic families used in the equilibrium proof. The scope excludes a general empirical-measure large deviation principle, probabilistic convergence of conditioned empirical measures, unscaled critical limits, simulations and mathematical background beyond the agreed statements. The distribution contains the Lean development. It does not supply the paper's typesetting or figure sources. [Domain qualifications](MATHEMATICAL_DOMAINS.md)
