# Auxiliary API domains and assumptions

The independent reassessment identified twelve supporting declarations whose full interfaces have ordinary mathematical premises. The numbered paper statements consume their specialized results. All historical types and definition bodies remain pinned.

| Supporting declaration | Role | Ordinary inputs called out in 11D | Meaning and paper use |
|---|---|---|---|
| `quadraticWeightedEnergy_atom` | reusable potential-theory lemma | hV | Measurability of V is redundant in the atom calculation. |
| `quadraticWeightedEnergy_split` | reusable energy-splitting lemma | hV hdiag hk hq | Nonatomic diagonal, finite log integral and finite moment justify splitting; measurability binder redundant. |
| `fixedWall_slice_integral_tendsto` | paper-specific proof helper | hm | Eventual tracking must be obtained from equilibrium and fixedWall_equilibria_iff. |
| `fixedWall_common_compact` | paper-specific proof helper | hm | The eventual tracking of the explicit family is an intermediate assertion. |
| `compactEnergy_limits` | reusable weak-convergence lemma | hw hK hν hm | Assumes weak convergence, common compactness, support of the limit and eventual support of approximants. |
| `hardWall_minimiser_iff_gaussian` | variational lemma for this field | hf | Requires an independently constructed finite-energy competitor. |
| `hardWall_minimiser_unique` | variational uniqueness lemma for this field | hf | Finite-energy witness must be supplied to this helper; obtained at use sites. |
| `logarithmic_truncation_error` | reusable local mass estimate | hb | Uniform ball estimate for arbitrary centres is supplied by hardSlice_ball_bounds. |
| `hard_energy_robin` | specialized variational proof helper | hℓ | Pointwise Euler equality and inequality are obligations on the Robin constant. |
| `partition_area_scaling` | reusable normalization lemma | hK | The measurable-set argument is redundant for the measure-scaling identity. |
| `regularisedEllipse_cauchy_bound` | positive-penalty ellipse proof helper | ht | Specialization assumes t>0. General positive-axis formulas and separate circle case cover t=0. |
| `regularisedEllipse_eulerLagrange` | positive-penalty ellipse proof helper | ht | Specialization assumes t>0; the finite-penalty optimizer includes t=0 separately. |

The original compactEnergy_limits still takes hν. The new compactEnergy_limits_of_eventually_supported derives it by applying the open-set Portmanteau inequality to the complement of K. Positive N in halfPlane_partition_ratio justifies the normalization and eventual logarithms. The historical positive-t interface regularisedMixed_both_sides is used on its stated range. These two examples are additional to the twelve independently flagged declarations.

## Definition domains

| Declaration | Full-carrier finding | Interpretation at the paper application |
|---|---|---|
| `wallLaplacian` | matched only on identified domain | Quarter-Laplacian branches away from x=a. Interface values at a null line do not assert a classical second derivative there. |
| `mixedExteriorInverse` | matched only on identified domain | Uses a proposition argument ap in this definition. The public spec supplies a closed proof; uniqueness and proof irrelevance identify choices. Choice consumed in mixedExteriorInverse_spec. |
| `piecewiseCauchy` | matched only on identified domain | Older function explicitly accepts ap via its exterior inverse; the public transform theorem supplies the closed proof. |
| `quadraticWeightedEnergy` | FAIL on full source interpretation | On mass m the field term is m∫Q dμ. The paper functional agrees on probabilities. |
| `hardHeight` | matched only on identified domain | IccExtend clamps the argument outside [−1,1]. It represents manuscript Y on its closed source interval. |
| `hardWallEnergy` | FAIL on full source interpretation | The mass factor also occurs on measures supported inside the wall; twice the circular law behind an inactive wall is a counterexample. |
| `compactLogEnergy` | matched only on identified domain | Separate signs of the pair integral. A general measure can give ∞ minus ∞. A compact probability has bounded negative part; compactLogEnergy_split gives the legitimate formula. |
| `scaledLog` | matched only on identified domain | toReal and Real.log are total: v=0 and v=∞ both give zero. Paper partitions and probabilities are positive finite at positive N. |
| `freeBoundaryArc` | matched only on identified domain | A real sign s and arbitrary displacement h define a total function. Only s=±1 and 0≤h≤R(1−q) describe the two source arcs. |
| `closedAxisEllipse` | FAIL on full source interpretation | When A=B=0 the set is all ℂ. Positive semiaxes proved for every finite-t paper ellipse. |

**Energy.** For a finite positive measure of mass m, integrating (Q(z)+Q(w))/2 against μ⊗μ gives m∫Q dμ when the terms can be split. The pair interaction retains its double integral. Thus for twice the disk law the field contribution is four times that of the disk, whereas the single field integral is twice that of the disk. For twice the unit-disk circular law, ∫|z|² dμ=1 and the pair-field contribution is 2. The discrepancy also occurs inside an inactive hard wall. Probability mass one removes the extra factor. The energy split requires the stated finiteness conditions.

**Ellipses.** Both semiaxes are positive in the manuscript applications. The body is ((Re z−c)/A)²+(Im z/B)²≤1. Lean real division by zero gives zero. At A=B=0 the inequality becomes 0≤1 at every point, so closedAxisEllipse gives ℂ. At A=0 and B>0 it gives the infinite horizontal strip |Im z|≤B. At B=0 and A>0 it gives the vertical strip |Re z−c|≤A. No degenerate geometry is assumed by the finite-penalty theorem.

**Paper statements.** The numbered mixed probability and equilibrium theorems retain their wall hypotheses. The separate paper-level all-wall minima and probabilities require only a real wall. Their proof obligations are supplied internally.

**Historical interfaces.** mixedExteriorInverse and piecewiseCauchy explicitly accept an old proof argument. Public consumers supply its closed project proof. Thirteen of the 137 definitions are technical assumption records or intermediate construction specifications. The assurance given for a closed consumer is separate from the obligations of any caller directly using a conditional interface.


[Twelve helper interfaces and individual hypotheses](HELPER_HYPOTHESES.csv) · [Approved types](../verification/approved.json)
