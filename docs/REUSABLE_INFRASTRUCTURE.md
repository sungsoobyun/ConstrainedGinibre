# Reusable mathematical infrastructure

The entries identify actual declarations and their owner files. The dependency table records direct imports for each owner and upstream code in its transitive project imports. Import reachability is broader than proof-term use. All groups use pinned Mathlib. Names without another namespace prefix belong to ConstrainedGinibre.

## General complex analysis

Distributional ∂̄-holomorphy and the Schwarz kernel expansion on its exterior domain.

Use the weak analytic criterion in planar problems. Separate the general kernel estimates from the exterior-map parameters.

- `Stage10C.dbarWeyl` · [WeylC](../ConstrainedGinibre/ProofInputs/WeylC.lean)
- `ConstrainedGinibre.schwarzKernel_series` · [SchwarzKernelSeries](../ConstrainedGinibre/Stage2/Frozen/SchwarzKernelSeries.lean)

These modules import code from TauCetiProject/TauCeti.

## Cauchy transforms

Area densities in the plane under the integrability, compact-support or positive-axis assumptions of the selected principle. Distributional derivatives and explicit ellipse transforms.

Reusable for planar equilibrium problems. Keep the factor in the Wirtinger derivative and the normalisation of area explicit.

- `Stage10C.cauchyDensity` · [WeakC](../ConstrainedGinibre/ProofInputs/WeakC.lean)
- `Stage10C.newtonianDensity` · [NewtonC](../ConstrainedGinibre/ProofInputs/NewtonC.lean)
- `Stage10D.ellipseCauchy` · [EllipseProofD](../ConstrainedGinibre/ProofInputs/EllipseProofD.lean)

These modules import code from TauCetiProject/TauCeti, leanprover-community/mathlib4.

## Argument principle and removability

Count zeros with multiplicity between oriented circles under the boundary assumptions, and remove interfaces from continuous holomorphic functions under the stated covering hypotheses.

Separate the annular and removal APIs. A future extension to other surfaces would need new statements.

- `Stage10D.Annulus.annularArgument` · [AnnularProofD](../ConstrainedGinibre/ProofInputs/AnnularProofD.lean)
- `Stage10D.Removal.continuousRemoval` · [RemovalProofD](../ConstrainedGinibre/ProofInputs/RemovalProofD.lean)

The implementations use project modules and pinned Mathlib.

## Logarithmic potential theory

Split the planar logarithmic pair interaction on its integrability domain. Control the logarithmic singularity with a uniform small-ball mass bound.

Useful for planar Coulomb kernels. Expose the ball estimate and keep signed extended energies explicit.

- `ConstrainedGinibre.compactLogEnergy_split` · [CompactLogEnergySplit](../ConstrainedGinibre/Stage4/Frozen/CompactLogEnergySplit.lean)
- `ConstrainedGinibre.logarithmic_truncation_error` · [LogarithmicTruncationError](../ConstrainedGinibre/Stage5/Frozen/LogarithmicTruncationError.lean)
- `Stage10C.newtonianDensity` · [NewtonC](../ConstrainedGinibre/ProofInputs/NewtonC.lean)

These modules import code from TauCetiProject/TauCeti, leanprover-community/mathlib4.

## Equilibrium and weighted energies

Euler–Lagrange sufficiency, uniqueness and splitting on probability measures under the certified field and finite-energy hypotheses.

Useful for constrained equilibrium. Compare external-field and mass conventions before supporting a second field.

- `Stage10B.frostman` · [Providers](../ConstrainedGinibre/ProofInputs/Providers.lean)
- `Stage10B.gaussianUnique` · [Providers](../ConstrainedGinibre/ProofInputs/Providers.lean)
- `ConstrainedGinibre.quadraticWeightedEnergy_split` · [QuadraticWeightedEnergySplit](../ConstrainedGinibre/Stage3/Frozen/QuadraticWeightedEnergySplit.lean)

These modules import code from TauCetiProject/TauCeti, google-deepmind/formal-papers-2026, leanprover-community/mathlib4.

## Gaussian probability

Complex coordinates use independent real Gaussians of variance 1/(2N) for positive N. Identifies unit mass of the product law and normalisation for the eigenvalue ensemble.

Retain the finite product as a reusable object. Add variance rescaling only when the next consumer needs it.

- `GinibrePoincare.complexGaussianMeasure_univ` · [GaussianProbability](../ConstrainedGinibre/ProofInputs/GinibrePoincare/Concrete/GaussianProbability.lean)
- `ConstrainedGinibre.ginibreNormalization` · [GinibreNormalization](../ConstrainedGinibre/Stage6/Frozen/GinibreNormalization.lean)

These modules import code from djalilchafai/ginibre-poincare, leanprover-community/mathlib4.

## Matrix decomposition and spectral laws

Complex square Gaussian matrices, measurable symmetric observables and measurable symmetric events. Includes Schur coordinates, Jacobian integration and multiplicities.

Suitable for other spectral events. Preserve the permutation convention and normalisation when selecting an ordered spectrum.

- `GinibrePoincare.matrixGaussian_symmetric_spectral_lintegral` · [MatrixGinibreSpectralLaw](../ConstrainedGinibre/ProofInputs/GinibrePoincare/Analysis/MatrixGinibreSpectralLaw.lean)
- `Stage10E.ginibreLaw` · [Provider](../ConstrainedGinibre/ProofInputs/Stage10E/Provider.lean)
- `ConstrainedGinibre.matrixHalfPlane_law` · [MatrixHalfPlaneLaw](../ConstrainedGinibre/Results/Stage6/MatrixHalfPlaneLaw.lean)

These modules import code from djalilchafai/ginibre-poincare, leanprover-community/mathlib4.

## Coulomb gas partitions

Finite-N integrals with squared Vandermonde and a quadratic field. The half-plane ratio uses positive size and the stated normalisation.

Use the unrestricted partition and area conversion for other planar constraints. The half-plane event adapter remains here.

- `ConstrainedGinibre.gaussianPartition_exact` · [GaussianPartitionExact](../ConstrainedGinibre/Results/Stage6/GaussianPartitionExact.lean)
- `ConstrainedGinibre.partition_area_scaling` · [PartitionAreaScaling](../ConstrainedGinibre/Stage6/Frozen/PartitionAreaScaling.lean)
- `ConstrainedGinibre.halfPlane_partition_ratio` · [HalfPlanePartitionRatio](../ConstrainedGinibre/Stage6/Frozen/HalfPlanePartitionRatio.lean)

These modules import code from djalilchafai/ginibre-poincare, leanprover-community/mathlib4.

## Free-energy asymptotics

Leading free energy for the quadratic Gaussian field under its closed convex constraint, interior, optimiser and energy premises. The paper specialises this to the half-plane.

Extract the Gaussian result with its exact hypothesis record. Other potentials need a separate comparison and tail bound.

- `Stage10F.gaussianFreeEnergy` · [Provider](../ConstrainedGinibre/ProofInputs/Stage10F/Provider.lean)
- `ConstrainedGinibre.constrained_partition_freeEnergy` · [ConstrainedPartitionFreeEnergy](../ConstrainedGinibre/Results/Stage6/ConstrainedPartitionFreeEnergy.lean)

These modules import code from TauCetiProject/TauCeti, google-deepmind/formal-papers, google-deepmind/formal-papers-2026, leanprover-community/mathlib4.

## Weak convergence and approximation

Eventually common compact support and weak convergence of probabilities yield product convergence, moment continuity and lower semicontinuity of the log and weighted energies.

Reusable for deterministic approximants. General filter or moment-tail hypotheses would require further work.

- `ConstrainedGinibre.boundedLogKernel_approximation` · [BoundedLogKernelApproximation](../ConstrainedGinibre/Stage4/Frozen/BoundedLogKernelApproximation.lean)
- `ConstrainedGinibre.compactEnergy_limits_of_eventually_supported` · [CompactEnergyLimits](../ConstrainedGinibre/Results/Stage11E/CompactEnergyLimits.lean)

These modules import code from leanprover-community/mathlib4.

## Energy translation

Signed log energy is translation invariant under real shifts of probabilities. The quadratic increment uses compact support and the subtraction formula also requires finite energy.

Ready on these carriers. A complex shift or non-unit mass changes the moment formula.

- `ConstrainedGinibre.compactLogEnergy_map_add_real` · [EnergyTranslation](../ConstrainedGinibre/Results/Stage11E/EnergyTranslation.lean)
- `ConstrainedGinibre.quadraticWeightedEnergy_map_add_real` · [EnergyTranslation](../ConstrainedGinibre/Results/Stage11E/EnergyTranslation.lean)
- `ConstrainedGinibre.quadraticWeightedEnergy_map_add_real_sub` · [EnergyTranslation](../ConstrainedGinibre/Results/Stage11E/EnergyTranslation.lean)

These modules import code from leanprover-community/mathlib4.

## Explicit conformal maps and wall formulae

Mixed-parameter conformal exterior map, two wall-density branches and minimum energy on −1 < a < √2.

Keep the half-plane parameters and explicit geometry with the paper. General mapping or boundary lemmas can move once independently consumed.

- `ConstrainedGinibre.exteriorMap_conformal` · [ExteriorMapConformal](../ConstrainedGinibre/Results/Stage2/ExteriorMapConformal.lean)
- `ConstrainedGinibre.wallDensity_sections` · [WallDensitySections](../ConstrainedGinibre/Stage4/Frozen/WallDensitySections.lean)
- `ConstrainedGinibre.equilibriumEnergy_mixed` · [EquilibriumEnergyMixed](../ConstrainedGinibre/Results/Stage5/EquilibriumEnergyMixed.lean)

These modules import code from TauCetiProject/TauCeti, google-deepmind/formal-papers-2026, leanprover-community/mathlib4.

[Dependencies by declaration](REUSE_DEPENDENCIES.csv) · [Per-file origins](../licenses/SOURCE_ORIGINS.csv) · [Extraction strategy](FUTURE_LIBRARY_ARCHITECTURE.md)
