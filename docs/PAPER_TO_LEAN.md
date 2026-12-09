# Paper to Lean

The following references use the numbering of the paper. Some results have separate declarations for their component claims. Technical proof steps are indexed by declaration in the theorem catalogue. The twelve distinct numbered results include the two main theorems.

| Paper reference | Selected declarations |
|---|---|
| Gaussian matrix and joint law · Eq. 1.1 | `ginibreMatrixLaw` · `ginibreWeight` · `configArea` · `ginibreEigenvalueLaw` · `spectralEvent` · `matrixHalfPlane_law` |
| Mixed parameter and angular coordinates · Eq. 2.1, Eq. 2.2, Eq. 2.3 | `qRadius` · `qWall` · `qParam_eq_angular` · `qParam_identities` · `qAngle` · `qWall_strictMono_bijOn` · `existsUnique_mixedWallParameter` · `mixedWallParameter_spec` |
| Rate in mixed coordinates · Eq. 2.4 | `mixedRate` · `fullRate` · `fullRate_strictMono` |
| Theorem 2.1 · 2.1, Eq. 2.5 | `ginibre_lowerTail` · `halfPlane_partition_ratio` · `matrixHalfPlane_law` · `ginibreNormalization` |
| Remark 1 · Remark 1, Eq. 2.7 | `leftRateGap` · `rightRateGap` · `fullRate_endpoint_values` · `fullRate_endpoint_derivatives` · `fullRate_transition_regularity` |
| External field, probability energy, support · Eq. 2.8, Eq. 2.9 | `hardHalfPlane` · `hardWallPotential` · `hardWallEnergy` · `IsHardWallEquilibrium` · `quadraticWeightedEnergy` · `quadraticWeightedEnergy_split` · `hardWallEnergy_eq` |
| Height, contact, peak and branches · Eq. 2.10, Eq. 2.11, Eq. 2.12, Eq. 2.13 | `height` · `contactHeight` · `peakHeight` · `peakPoint` · `peakPoint_spec` · `height_at_peak` · `uMinus` · `uPlus` · `uMinus_spec` · `uPlus_spec` · `height_endpoints_contact` |
| Theorem 2.2 · 2.2, Eq. 2.14, Eq. 2.15, Eq. 2.16 | `constrainedEquilibrium_mixed` · `hardWall_minimiser_iff_gaussian` · `hardBulk` · `explicitHardMeasure` · `wallDensity` · `wallDensity_endpoints` · `hardWallEquilibrium_iff_explicitWallFamily` |
| Corollary 2.3 · 2.3 | `singularSupport_extension` |
| Corollary 2.4 · 2.4, Eq. 2.20 | `component_masses` |
| Corollary 2.5 · 2.5 | `freeBoundary_tangential_contact` |
| Remark 3 · Remark 3, Eq. 2.21 | `hardMeasure_reflection` · `wallDensity_regular` · `wallDensity_endpoints` · `wallDensity_upper_tip` · `height_hasDerivAt_deriv_neg` |
| Remark 4 left transition · Remark 4, Eq. 2.22 | `leftTransition_circular` · `leftTransition_mass` · `leftTransition_overhang` |
| Remark 4 right transition · Remark 4, Eq. 2.23 | `rightTransition_mass` · `rightTransition_profiles` · `rightTransition_inverse_branches` · `rightTransition_density` |
| Proposition 3.1(i) · 3.1, Eq. 3.4 | `regularisedEquilibrium_disc` |
| Proposition 3.1(ii) · 3.1, Eq. 3.5, Eq. 3.6 | `regEllipseCentre` · `regEllipseXRadius` · `regEllipseYRadius` · `regEllipseMeasure` · `regularisedEllipse_geometry` · `regularisedEquilibrium_ellipse` |
| Proposition 3.1(iii) · 3.1, Eq. 3.7 | `regularisedEquilibrium_mixed` · `boundary_geometry` · `regularisedMeasure_density_support` |
| Remark 7 circular and elliptic laws · Remark 7, Eq. 3.8, Eq. 3.9, Eq. 3.10, Eq. 3.11 | `regularisedQ_completed_square` · `regularisedEllipse_geometry` · `regularisedEquilibrium_ellipse` |
| Remark 8 thresholds · Remark 8, Eq. 3.12 | `regularisedDisc_threshold` · `regularisedEllipse_threshold_contact` · `regularisedEllipse_strict_threshold` · `regularisedMixed_both_sides` · `regularisedZero_all_walls` |
| Log potential, exterior map normalization and EL · Eq. 3.13, Eq. 3.14 | `regularisedEffectivePotential` · `IsQuadraticEquilibrium` · `QuadraticFrostmanPrinciple` · `regularisedEulerLagrange` · `exteriorMap_conformal` |
| Lemma 3.2(i) · 3.2, Eq. 3.22, Eq. 3.23 | `exteriorMap_log_formula` · `exteriorLogRatio` · `MixedWall.constantTerm` |
| Lemma 3.2(ii) · 3.2, Eq. 3.24 | `exteriorMap_trace` · `boundary_geometry` · `exteriorMap_conformal` · `closedExteriorMap_homeomorph` |
| Lemma 3.3 · 3.3, Eq. 3.34, Eq. 3.35 | `exteriorMap_laurent` · `exteriorMap_real_deriv_ge` |
| Lemma 4.1 · 4.1 | `height_hasDerivAt_deriv_neg` · `existsUnique_criticalPoint` · `peakPoint_spec` · `height_at_peak` · `existsUnique_lowerPreimage` · `existsUnique_upperPreimage` · `uMinus_spec` · `uPlus_spec` |
| Lemma 4.2 · 4.2, Eq. 4.3 | `regularisedEquilibrium_tendsto_hard` · `sliceLimit_decomposition` · `fixedWall_equilibria_iff` · `regularised_slice_jacobians` · `hardSlice_integral` |
| Lemma 4.3 · 4.3, Eq. 4.15 | `modifiedRobin_mixed` · `hardEulerLagrange_robin_limit` |
| Proposition 4.4 · 4.4, Eq. 4.23 | `equilibriumEnergy_mixed` · `mixedRate` |
| Remark 10 all-wall derivative and monotonicity · Remark 10, Eq. 4.27 | `fullRate_translation_bounds` · `fullFirstMoment_branches` · `fullRate_hasDerivAt` · `mixedMoment_angular` · `sine_tail_identity` · `fullRate_strictMono` · `hardWallEquilibrium_iff_explicitWallFamily` |
| Cusp inversion and slope · Eq. 4.32, Eq. 4.33 | `contact_position_expansion` · `contact_slope_expansion` · `contact_cusp_width` · `contact_angle_asymptotic` · `freeBoundary_tangential_contact` |

All abbreviated names above have namespace ConstrainedGinibre. Equations (1.1), (2.5)–(2.6) also have separate all-real matrix and configuration limits. Proposition 4.4 and Remark 10 have the all-wall numerical energy extension. The variational characterisation of the global measure is a fourth distinct declaration.

| Additional statement | Export |
|---|---|
| Global equilibrium | `ConstrainedGinibre.hardWallEquilibrium_iff_explicitWallFamily` |
| Global energy | `ConstrainedGinibre.gaussianMinimum_hardHalfPlane` |
| Global matrix probability | `ConstrainedGinibre.ginibreMatrixLaw_lowerTail_all` |
| Global configuration probability | `ConstrainedGinibre.ginibreEigenvalueLaw_lowerTail_all` |

The transition, density and shape formulae above concern deterministic mathematical objects. Numerical figures, the stochastic empirical-measure interpretation and broader literature are outside this correspondence. [Scope](FORMALISATION_SCOPE.md) · [All 210 theorems](THEOREM_INDEX.md)
