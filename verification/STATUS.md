# Lean verification report

**457 public theorems audited** across 31 modules · [Audit data](STATUS.json) · [CI runs on main](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml?query=branch%3Amain)

**84 of 103 work items verified** · 2 partly proved · 4 ready · 13 waiting · [Checklist](../ROADMAP.md)

**6 of 17 paper results verified** · 9 partial · 2 open · [Remaining steps](../ROADMAP.md#paper-results)

The audit checks each public theorem with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Private helpers have no separate row. All hypotheses in the linked statements still apply.

A paper result requires every work item listed for it. Several theorems can support one item.

| Module | Audited theorems |
| --- | ---: |
| [Bounds.lean](../Farey/Bounds.lean) | 1 |
| [Contour.lean](../Farey/Contour.lean) | 29 |
| [Criterion.lean](../Farey/Criterion.lean) | 9 |
| [Discrepancy.lean](../Farey/Discrepancy.lean) | 4 |
| [Divisor.lean](../Farey/Divisor.lean) | 9 |
| [Exponent.lean](../Farey/Exponent.lean) | 5 |
| [Gaussian.lean](../Farey/Gaussian.lean) | 66 |
| [Karatsuba.lean](../Farey/Karatsuba.lean) | 13 |
| [Landau.lean](../Farey/Landau.lean) | 6 |
| [MeanSquare.lean](../Farey/MeanSquare.lean) | 15 |
| [Mellin.lean](../Farey/Mellin.lean) | 27 |
| [Mertens.lean](../Farey/Mertens.lean) | 23 |
| [Nodes.lean](../Farey/Nodes.lean) | 13 |
| [Parseval.lean](../Farey/Parseval.lean) | 18 |
| [Poles.lean](../Farey/Poles.lean) | 9 |
| [Positivity.lean](../Farey/Positivity.lean) | 2 |
| [Quadratic.lean](../Farey/Quadratic.lean) | 11 |
| [Quadrature.lean](../Farey/Quadrature.lean) | 78 |
| [Reciprocal.lean](../Farey/Reciprocal.lean) | 13 |
| [Sampling.lean](../Farey/Sampling.lean) | 2 |
| [Sobolev.lean](../Farey/Sobolev.lean) | 15 |
| [Strip.lean](../Farey/Strip.lean) | 11 |
| [Subpower.lean](../Farey/Subpower.lean) | 6 |
| [Transport.lean](../Farey/Transport.lean) | 9 |
| [Vinogradov.lean](../Farey/Vinogradov.lean) | 10 |
| [VinogradovFourier.lean](../Farey/VinogradovFourier.lean) | 5 |
| [ZeroFree.lean](../Farey/ZeroFree.lean) | 16 |
| [Zeros.lean](../Farey/Zeros.lean) | 6 |
| [ZetaGrowth.lean](../Farey/ZetaGrowth.lean) | 8 |
| [ZetaLogDeriv.lean](../Farey/ZetaLogDeriv.lean) | 5 |
| [ZetaRegion.lean](../Farey/ZetaRegion.lean) | 13 |

## Axiom dependencies

| Declaration | Kernel dependencies |
|---|---|
| [Farey.gaussian_power_bound](../Farey/Bounds.lean#L19) | Classical.choice, Quot.sound, propext |
| [Farey.norm_mobiusPoly_le](../Farey/Contour.lean#L120) | Classical.choice, Quot.sound, propext |
| [Farey.norm_quadWeight_half_le](../Farey/Contour.lean#L143) | Classical.choice, Quot.sound, propext |
| [Farey.norm_criticalIntegrand_le](../Farey/Contour.lean#L163) | Classical.choice, Quot.sound, propext |
| [Farey.quadIntegrand_halfPoint](../Farey/Contour.lean#L172) | Classical.choice, Quot.sound, propext |
| [Farey.criticalIntegrand_neg](../Farey/Contour.lean#L212) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_criticalIntegrand](../Farey/Contour.lean#L259) | Classical.choice, Quot.sound, propext |
| [Farey.critical_line_pairing](../Farey/Contour.lean#L278) | Classical.choice, Quot.sound, propext |
| [Farey.abs_criticalTail_le](../Farey/Contour.lean#L291) | Classical.choice, Quot.sound, propext |
| [Farey.differentiableAt_quadIntegrand](../Farey/Contour.lean#L423) | Classical.choice, Quot.sound, propext |
| [Farey.residueConst_eq](../Farey/Contour.lean#L434) | Classical.choice, Quot.sound, propext |
| [Farey.residueConst_pos](../Farey/Contour.lean#L441) | Classical.choice, Quot.sound, propext |
| [Farey.quadNumerator_one](../Farey/Contour.lean#L465) | Classical.choice, Quot.sound, propext |
| [Farey.differentiableOn_quadRegular](../Farey/Contour.lean#L473) | Classical.choice, Quot.sound, propext |
| [Farey.quadIntegrand_eq_poleTerm_add](../Farey/Contour.lean#L485) | Classical.choice, Quot.sound, propext |
| [Farey.quadIntegrand_residue](../Farey/Contour.lean#L500) | Classical.choice, Quot.sound, propext |
| [Farey.norm_quadIntegrand_le](../Farey/Contour.lean#L513) | Classical.choice, Quot.sound, propext |
| [Farey.norm_poleTerm_le](../Farey/Contour.lean#L556) | Classical.choice, Quot.sound, propext |
| [Farey.integral_vertical_eq_of_strip](../Farey/Contour.lean#L642) | Classical.choice, Quot.sound, propext |
| [Farey.integral_vertical_eq_of_differentiableOn](../Farey/Contour.lean#L679) | Classical.choice, Quot.sound, propext |
| [Farey.strip_decay_of_le](../Farey/Contour.lean#L690) | Classical.choice, Quot.sound, propext |
| [Farey.strip_decay_of_gaussian](../Farey/Contour.lean#L700) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_gaussPole](../Farey/Contour.lean#L786) | Classical.choice, Quot.sound, propext |
| [Farey.integral_gaussPole_of_pos](../Farey/Contour.lean#L851) | Classical.choice, Quot.sound, propext |
| [Farey.integral_gaussPole_of_neg](../Farey/Contour.lean#L882) | Classical.choice, Quot.sound, propext |
| [Farey.integral_gaussPole](../Farey/Contour.lean#L889) | Classical.choice, Quot.sound, propext |
| [Farey.integral_gaussPole_sub](../Farey/Contour.lean#L898) | Classical.choice, Quot.sound, propext |
| [Farey.integral_gaussPole_shift](../Farey/Contour.lean#L910) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_poleTerm](../Farey/Contour.lean#L924) | Classical.choice, Quot.sound, propext |
| [Farey.integral_poleTerm_sub](../Farey/Contour.lean#L931) | Classical.choice, Quot.sound, propext |
| [Farey.reflect_zero_left](../Farey/Criterion.lean#L23) | Classical.choice, Quot.sound, propext |
| [Farey.rh_iff_zero_upper_bound](../Farey/Criterion.lean#L48) | Classical.choice, Quot.sound, propext |
| [Farey.sampleScale_eq](../Farey/Criterion.lean#L65) | Classical.choice, Quot.sound, propext |
| [Farey.one_lt_sampleScale](../Farey/Criterion.lean#L69) | Classical.choice, Quot.sound, propext |
| [Farey.tendsto_sampleScale](../Farey/Criterion.lean#L74) | Classical.choice, Quot.sound, propext |
| [Farey.rh_iff_subpower_of_exact_exponent](../Farey/Criterion.lean#L85) | Classical.choice, Quot.sound, propext |
| [Farey.zeroRealParts_lub](../Farey/Criterion.lean#L103) | Classical.choice, Quot.sound, propext |
| [Farey.rh_iff_sparse_of_exact_exponent](../Farey/Criterion.lean#L113) | Classical.choice, Quot.sound, propext |
| [Farey.frequent_violations_of_not_rh](../Farey/Criterion.lean#L133) | Classical.choice, Quot.sound, propext |
| [Farey.energy_nonneg](../Farey/Discrepancy.lean#L10) | Classical.choice, Quot.sound, propext |
| [Farey.rank_error](../Farey/Discrepancy.lean#L14) | Classical.choice, Quot.sound, propext |
| [Farey.cell_error](../Farey/Discrepancy.lean#L26) | Classical.choice, Quot.sound, propext |
| [Farey.reflection_sum](../Farey/Discrepancy.lean#L33) | Classical.choice, Quot.sound, propext |
| [Farey.sum_moebius_mul_eq_prod](../Farey/Divisor.lean#L44) | Classical.choice, Quot.sound, propext |
| [Farey.sum_divisors_jordanTwo](../Farey/Divisor.lean#L81) | Classical.choice, Quot.sound, propext |
| [Farey.jordanTwo_apply](../Farey/Divisor.lean#L103) | Classical.choice, Quot.sound, propext |
| [Farey.sum_divisors_sq_weight](../Farey/Divisor.lean#L119) | Classical.choice, Quot.sound, propext |
| [Farey.gcdForm_eq_weighted](../Farey/Divisor.lean#L150) | Classical.choice, Quot.sound, propext |
| [Farey.fareyF_eq_sum](../Farey/Divisor.lean#L204) | Classical.choice, Quot.sound, propext |
| [Farey.abs_fareyf_le](../Farey/Divisor.lean#L228) | Classical.choice, Quot.sound, propext |
| [Farey.weight_le_one](../Farey/Divisor.lean#L245) | Classical.choice, Quot.sound, propext |
| [Farey.inv_zeta_two_le_weight](../Farey/Divisor.lean#L263) | Classical.choice, Quot.sound, propext |
| [Farey.norm_upperIntegrand_le](../Farey/Exponent.lean#L126) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_le_rpow_of_upperBound](../Farey/Exponent.lean#L209) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_le_rpow_of_theta](../Farey/Exponent.lean#L315) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_le_rpow_of_one_le](../Farey/Exponent.lean#L327) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_upper_exponent](../Farey/Exponent.lean#L334) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_majorant](../Farey/Gaussian.lean#L24) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_hasSum](../Farey/Gaussian.lean#L73) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_smoothIntegrand](../Farey/Gaussian.lean#L206) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_eq_contour](../Farey/Gaussian.lean#L212) | Classical.choice, Quot.sound, propext |
| [Farey.smoothB_majorant](../Farey/Gaussian.lean#L226) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_reciprocal_split](../Farey/Gaussian.lean#L248) | Classical.choice, Quot.sound, propext |
| [Farey.omitted_square_exponent](../Farey/Gaussian.lean#L257) | Classical.choice, Quot.sound, propext |
| [Farey.norm_perronWeight_le](../Farey/Gaussian.lean#L298) | Classical.choice, Quot.sound, propext |
| [Farey.smoothB_eq_contour](../Farey/Gaussian.lean#L430) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_perronIntegrand](../Farey/Gaussian.lean#L448) | Classical.choice, Quot.sound, propext |
| [Farey.smoothB_series_eq_contour](../Farey/Gaussian.lean#L476) | Classical.choice, Quot.sound, propext |
| [Farey.cutoffB_anti](../Farey/Gaussian.lean#L560) | Classical.choice, Quot.sound, propext |
| [Farey.smoothB_nonneg](../Farey/Gaussian.lean#L572) | Classical.choice, Quot.sound, propext |
| [Farey.smoothB_anti](../Farey/Gaussian.lean#L586) | Classical.choice, Quot.sound, propext |
| [Farey.summable_linearB](../Farey/Gaussian.lean#L594) | Classical.choice, Quot.sound, propext |
| [Farey.linearB_nonneg](../Farey/Gaussian.lean#L618) | Classical.choice, Quot.sound, propext |
| [Farey.linearB_anti](../Farey/Gaussian.lean#L622) | Classical.choice, Quot.sound, propext |
| [Farey.linearB_le](../Farey/Gaussian.lean#L735) | Classical.choice, Quot.sound, propext |
| [Farey.abs_linear_term_le](../Farey/Gaussian.lean#L790) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_perronSeries](../Farey/Gaussian.lean#L882) | Classical.choice, Quot.sound, propext |
| [Farey.linearB_eq_contour](../Farey/Gaussian.lean#L973) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_linearIntegrand](../Farey/Gaussian.lean#L1015) | Classical.choice, Quot.sound, propext |
| [Farey.linear_term_eq_contour](../Farey/Gaussian.lean#L1022) | Classical.choice, Quot.sound, propext |
| [Farey.lseriesSummable_mobiusTail](../Farey/Gaussian.lean#L1057) | Classical.choice, Quot.sound, propext |
| [Farey.lseries_mobiusTail](../Farey/Gaussian.lean#L1085) | Classical.choice, Quot.sound, propext |
| [Farey.lseriesSummable_omittedCoeff](../Farey/Gaussian.lean#L1099) | Classical.choice, Quot.sound, propext |
| [Farey.lseries_omittedCoeff](../Farey/Gaussian.lean#L1105) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_omittedIntegrand](../Farey/Gaussian.lean#L1118) | Classical.choice, Quot.sound, propext |
| [Farey.hasSum_omittedR](../Farey/Gaussian.lean#L1130) | Classical.choice, Quot.sound, propext |
| [Farey.omittedR_eq_contour](../Farey/Gaussian.lean#L1153) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_quadIntegrand](../Farey/Gaussian.lean#L1168) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_three_term](../Farey/Gaussian.lean#L1181) | Classical.choice, Quot.sound, propext |
| [Farey.tsum_norm_term_convolution_le](../Farey/Gaussian.lean#L1269) | Classical.choice, Quot.sound, propext |
| [Farey.tsum_norm_term_mobiusTail_le](../Farey/Gaussian.lean#L1341) | Classical.choice, Quot.sound, propext |
| [Farey.tsum_norm_term_one](../Farey/Gaussian.lean#L1364) | Classical.choice, Quot.sound, propext |
| [Farey.riemannZeta_ofReal_eq_norm](../Farey/Gaussian.lean#L1372) | Classical.choice, Quot.sound, propext |
| [Farey.tsum_norm_term_omittedCoeff_le](../Farey/Gaussian.lean#L1379) | Classical.choice, Quot.sound, propext |
| [Farey.norm_omittedR_le](../Farey/Gaussian.lean#L1417) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_add_quad_eq](../Farey/Gaussian.lean#L1485) | Classical.choice, Quot.sound, propext |
| [Farey.norm_smoothV_add_quad_le](../Farey/Gaussian.lean#L1499) | Classical.choice, Quot.sound, propext |
| [Farey.norm_smoothV_add_quad_le_max](../Farey/Gaussian.lean#L1512) | Classical.choice, Quot.sound, propext |
| [Farey.norm_quadIntegrand_le_of_pos](../Farey/Gaussian.lean#L1566) | Classical.choice, Quot.sound, propext |
| [Farey.norm_quadRegular_le](../Farey/Gaussian.lean#L1589) | Classical.choice, Quot.sound, propext |
| [Farey.mobiusPoly_one](../Farey/Gaussian.lean#L1625) | Classical.choice, Quot.sound, propext |
| [Farey.integral_quadIntegrand_shift](../Farey/Gaussian.lean#L1637) | Classical.choice, Quot.sound, propext |
| [Farey.quad_contour_shift](../Farey/Gaussian.lean#L1703) | Classical.choice, Quot.sound, propext |
| [Farey.norm_quad_contour_sub_le](../Farey/Gaussian.lean#L1721) | Classical.choice, Quot.sound, propext |
| [Farey.abs_quad_contour_sub_le](../Farey/Gaussian.lean#L1733) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_add_quadJ_eq](../Farey/Gaussian.lean#L1775) | Classical.choice, Quot.sound, propext |
| [Farey.norm_smoothV_add_quadJ_le](../Farey/Gaussian.lean#L1788) | Classical.choice, Quot.sound, propext |
| [Farey.abs_quadJ_add_smoothV_div_le](../Farey/Gaussian.lean#L1816) | Classical.choice, Quot.sound, propext |
| [Farey.two_le_cutoffA](../Farey/Gaussian.lean#L1888) | Classical.choice, Quot.sound, propext |
| [Farey.one_le_cutoffH](../Farey/Gaussian.lean#L1895) | Classical.choice, Quot.sound, propext |
| [Farey.sqrt_log_le_cutoffT](../Farey/Gaussian.lean#L1899) | Classical.choice, Quot.sound, propext |
| [Farey.omitted_at_cutoff](../Farey/Gaussian.lean#L1910) | Classical.choice, Quot.sound, propext |
| [Farey.tail_at_cutoff](../Farey/Gaussian.lean#L2012) | Classical.choice, Quot.sound, propext |
| [Farey.abs_reconstruction_le](../Farey/Gaussian.lean#L2087) | Classical.choice, Quot.sound, propext |
| [Farey.abs_mertens_le](../Farey/Gaussian.lean#L2108) | Classical.choice, Quot.sound, propext |
| [Farey.abs_reconstruction_le_trivial](../Farey/Gaussian.lean#L2118) | Classical.choice, Quot.sound, propext |
| [Farey.linear_at_cutoff_of_mertensDecay](../Farey/Gaussian.lean#L2235) | Classical.choice, Quot.sound, propext |
| [Farey.reconstruction_of_mertensDecay](../Farey/Gaussian.lean#L2376) | Classical.choice, Quot.sound, propext |
| [Farey.mertensDecay_of_vinogradovKorobov](../Farey/Gaussian.lean#L2507) | Classical.choice, Quot.sound, propext |
| [Farey.reconstruction_of_vinogradovKorobov](../Farey/Gaussian.lean#L2563) | Classical.choice, Quot.sound, propext |
| [Farey.criticalI_le_quadJ](../Farey/Gaussian.lean#L2573) | Classical.choice, Quot.sound, propext |
| [Farey.abs_quadJ_add_smoothV_div_le_max](../Farey/Gaussian.lean#L2580) | Classical.choice, Quot.sound, propext |
| [Farey.abs_reconstruction_le_max](../Farey/Gaussian.lean#L2592) | Classical.choice, Quot.sound, propext |
| [Farey.card_shift_le_fibreEnergy](../Farey/Karatsuba.lean#L95) | Classical.choice, Quot.sound, propext |
| [Farey.fibreEnergy_le_of_cover](../Farey/Karatsuba.lean#L127) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradovJ_eq_fibreEnergy](../Farey/Karatsuba.lean#L181) | Classical.choice, Quot.sound, propext |
| [Farey.vinoVec_shift_iff](../Farey/Karatsuba.lean#L240) | Classical.choice, Quot.sound, propext |
| [Farey.vinoCount_distinct_le](../Farey/Karatsuba.lean#L411) | Classical.choice, Quot.sound, propext |
| [Farey.card_fewPatterns_le](../Farey/Karatsuba.lean#L541) | Classical.choice, Quot.sound, propext |
| [Farey.fibreEnergy_fewPatterns_le](../Farey/Karatsuba.lean#L629) | Classical.choice, Quot.sound, propext |
| [Farey.fibreEnergy_manyPatterns_le](../Farey/Karatsuba.lean#L699) | Classical.choice, Quot.sound, propext |
| [Farey.karatsuba_step](../Farey/Karatsuba.lean#L814) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradovJ_add_le](../Farey/Karatsuba.lean#L906) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradovJ_mono](../Farey/Karatsuba.lean#L975) | Classical.choice, Quot.sound, propext |
| [Farey.card_fewPatterns_le_pow](../Farey/Karatsuba.lean#L991) | Classical.choice, Quot.sound, propext |
| [Farey.karatsuba_step_pow](../Farey/Karatsuba.lean#L1000) | Classical.choice, Quot.sound, propext |
| [Farey.laplace_singular_at_abscissa](../Farey/Landau.lean#L52) | Classical.choice, Quot.sound, propext |
| [Farey.laplace_abscissa_le_of_regular](../Farey/Landau.lean#L121) | Classical.choice, Quot.sound, propext |
| [Farey.sampled_singular_at_abscissa](../Farey/Landau.lean#L161) | Classical.choice, Quot.sound, propext |
| [Farey.sampled_abscissa_le_of_regular](../Farey/Landau.lean#L171) | Classical.choice, Quot.sound, propext |
| [Farey.mellin_singular_at_abscissa](../Farey/Landau.lean#L241) | Classical.choice, Quot.sound, propext |
| [Farey.mellin_abscissa_le_of_regular](../Farey/Landau.lean#L253) | Classical.choice, Quot.sound, propext |
| [Farey.mertens_inverse](../Farey/MeanSquare.lean#L27) | Classical.choice, Quot.sound, propext |
| [Farey.dilation_moment](../Farey/MeanSquare.lean#L74) | Classical.choice, Quot.sound, propext |
| [Farey.logMoment_transfer](../Farey/MeanSquare.lean#L123) | Classical.choice, Quot.sound, propext |
| [Farey.logMoment_mertens_iff](../Farey/MeanSquare.lean#L165) | Classical.choice, Quot.sound, propext |
| [Farey.divisor_average_upper](../Farey/MeanSquare.lean#L183) | Classical.choice, Quot.sound, propext |
| [Farey.divisor_pointwise_lower](../Farey/MeanSquare.lean#L256) | Classical.choice, Quot.sound, propext |
| [Farey.node_card_bounds](../Farey/MeanSquare.lean#L310) | Classical.choice, Quot.sound, propext |
| [Farey.dyadic_of_logMoment](../Farey/MeanSquare.lean#L382) | Classical.choice, Quot.sound, propext |
| [Farey.logMoment_of_dyadic](../Farey/MeanSquare.lean#L405) | Classical.choice, Quot.sound, propext |
| [Farey.logMoment_farey_iff_dyadic](../Farey/MeanSquare.lean#L449) | Classical.choice, Quot.sound, propext |
| [Farey.squareIntegral_bounds](../Farey/MeanSquare.lean#L506) | Classical.choice, Quot.sound, propext |
| [Farey.weakMeanSquare_iff_logMoment](../Farey/MeanSquare.lean#L519) | Classical.choice, Quot.sound, propext |
| [Farey.weak_mertens_iff_farey_integral](../Farey/MeanSquare.lean#L546) | Classical.choice, Quot.sound, propext |
| [Farey.weak_farey_integral_iff_dyadic](../Farey/MeanSquare.lean#L552) | Classical.choice, Quot.sound, propext |
| [Farey.weak_mertens_iff_dyadic](../Farey/MeanSquare.lean#L556) | Classical.choice, Quot.sound, propext |
| [Farey.cutoffB_nonneg](../Farey/Mellin.lean#L56) | Classical.choice, Quot.sound, propext |
| [Farey.cutoffB_eq_one](../Farey/Mellin.lean#L63) | Classical.choice, Quot.sound, propext |
| [Farey.cutoffB_eq_zero](../Farey/Mellin.lean#L75) | Classical.choice, Quot.sound, propext |
| [Farey.cutoffB_eq_of_mem](../Farey/Mellin.lean#L88) | Classical.choice, Quot.sound, propext |
| [Farey.cutoffB_le_one](../Farey/Mellin.lean#L107) | Classical.choice, Quot.sound, propext |
| [Farey.mellin_cutoffB](../Farey/Mellin.lean#L196) | Classical.choice, Quot.sound, propext |
| [Farey.multiplierW_eq](../Farey/Mellin.lean#L214) | Classical.choice, Quot.sound, propext |
| [Farey.multiplierW_one](../Farey/Mellin.lean#L222) | Classical.choice, Quot.sound, propext |
| [Farey.re_eq_one_of_multiplierW_eq_zero](../Farey/Mellin.lean#L228) | Classical.choice, Quot.sound, propext |
| [Farey.norm_multiplierW_le](../Farey/Mellin.lean#L245) | Classical.choice, Quot.sound, propext |
| [Farey.fareyf_eq_convolution](../Farey/Mellin.lean#L304) | Classical.choice, Quot.sound, propext |
| [Farey.abscissaOfAbsConv_fareyf_le](../Farey/Mellin.lean#L317) | Classical.choice, Quot.sound, propext |
| [Farey.lseriesSummable_fareyf](../Farey/Mellin.lean#L322) | Classical.choice, Quot.sound, propext |
| [Farey.lseries_fareyf](../Farey/Mellin.lean#L363) | Classical.choice, Quot.sound, propext |
| [Farey.lseriesHasSum_fareyf](../Farey/Mellin.lean#L375) | Classical.choice, Quot.sound, propext |
| [Farey.hasSum_fareyf_div_cpow](../Farey/Mellin.lean#L386) | Classical.choice, Quot.sound, propext |
| [Farey.summable_norm_fareyf_div_cpow](../Farey/Mellin.lean#L397) | Classical.choice, Quot.sound, propext |
| [Farey.hasSum_signedV](../Farey/Mellin.lean#L442) | Classical.choice, Quot.sound, propext |
| [Farey.signedV_eq_zero](../Farey/Mellin.lean#L454) | Classical.choice, Quot.sound, propext |
| [Farey.abs_signedV_le](../Farey/Mellin.lean#L459) | Classical.choice, Quot.sound, propext |
| [Farey.signedV_eq_integral](../Farey/Mellin.lean#L509) | Classical.choice, Quot.sound, propext |
| [Farey.measurable_cutoffB](../Farey/Mellin.lean#L547) | Classical.choice, Quot.sound, propext |
| [Farey.mellinConvergent_cutoffB](../Farey/Mellin.lean#L556) | Classical.choice, Quot.sound, propext |
| [Farey.measurable_signedV](../Farey/Mellin.lean#L583) | Classical.choice, Quot.sound, propext |
| [Farey.mellinConvergent_signedV](../Farey/Mellin.lean#L601) | Classical.choice, Quot.sound, propext |
| [Farey.mellin_signedV](../Farey/Mellin.lean#L742) | Classical.choice, Quot.sound, propext |
| [Farey.integral_signedV_mul_cpow](../Farey/Mellin.lean#L762) | Classical.choice, Quot.sound, propext |
| [Farey.mertensLog_sub_eq](../Farey/Mertens.lean#L92) | Classical.choice, Quot.sound, propext |
| [Farey.abs_mertensLog_window_le](../Farey/Mertens.lean#L114) | Classical.choice, Quot.sound, propext |
| [Farey.abs_mertens_le_mertensLog](../Farey/Mertens.lean#L151) | Classical.choice, Quot.sound, propext |
| [Farey.logCut_div](../Farey/Mertens.lean#L197) | Classical.choice, Quot.sound, propext |
| [Farey.mellin_logCut](../Farey/Mertens.lean#L225) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_cpow_div_sq](../Farey/Mertens.lean#L285) | Classical.choice, Quot.sound, propext |
| [Farey.logCut_eq_contour](../Farey/Mertens.lean#L319) | Classical.choice, Quot.sound, propext |
| [Farey.max_log_eq_contour](../Farey/Mertens.lean#L352) | Classical.choice, Quot.sound, propext |
| [Farey.mertensLog_eq_contour](../Farey/Mertens.lean#L386) | Classical.choice, Quot.sound, propext |
| [Farey.norm_inv_zeta_le_of_one_lt_re](../Farey/Mertens.lean#L471) | Classical.choice, Quot.sound, propext |
| [Farey.perronKernel_eq](../Farey/Mertens.lean#L494) | Classical.choice, Quot.sound, propext |
| [Farey.differentiableAt_perronKernel](../Farey/Mertens.lean#L502) | Classical.choice, Quot.sound, propext |
| [Farey.norm_perron_truncation_le](../Farey/Mertens.lean#L545) | Classical.choice, Quot.sound, propext |
| [Farey.norm_perron_shift_le](../Farey/Mertens.lean#L590) | Classical.choice, Quot.sound, propext |
| [Farey.norm_perron_left_le](../Farey/Mertens.lean#L638) | Classical.choice, Quot.sound, propext |
| [Farey.abs_mertensLog_le_rectangle](../Farey/Mertens.lean#L657) | Classical.choice, Quot.sound, propext |
| [Farey.abs_mertensLog_le_of_perron_height](../Farey/Mertens.lean#L687) | Classical.choice, Quot.sound, propext |
| [Farey.abs_mertens_le_of_perron_height](../Farey/Mertens.lean#L749) | Classical.choice, Quot.sound, propext |
| [Farey.perronRectangle_of_region](../Farey/Mertens.lean#L883) | Classical.choice, Quot.sound, propext |
| [Farey.abs_mertens_le_of_region](../Farey/Mertens.lean#L1043) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradovKorobovMertens_of_region](../Farey/Mertens.lean#L1088) | Classical.choice, Quot.sound, propext |
| [Farey.mertensDecay_of_region](../Farey/Mertens.lean#L1122) | Classical.choice, Quot.sound, propext |
| [Farey.reconstruction_of_region](../Farey/Mertens.lean#L1127) | Classical.choice, Quot.sound, propext |
| [Farey.mem_closedNodes](../Farey/Nodes.lean#L18) | Classical.choice, Quot.sound, propext |
| [Farey.mem_positiveNodes](../Farey/Nodes.lean#L43) | Classical.choice, Quot.sound, propext |
| [Farey.closedNodes_reflection](../Farey/Nodes.lean#L52) | Classical.choice, Quot.sound, propext |
| [Farey.closedNodes_sum](../Farey/Nodes.lean#L57) | Classical.choice, Quot.sound, propext |
| [Farey.positiveNodes_sum](../Farey/Nodes.lean#L76) | Classical.choice, Quot.sound, propext |
| [Farey.orderedNodes_mem](../Farey/Nodes.lean#L93) | Classical.choice, Quot.sound, propext |
| [Farey.orderedNodes_sum](../Farey/Nodes.lean#L97) | Classical.choice, Quot.sound, propext |
| [Farey.node_sum](../Farey/Nodes.lean#L114) | Classical.choice, Quot.sound, propext |
| [Farey.grid_sum](../Farey/Nodes.lean#L137) | Classical.choice, Quot.sound, propext |
| [Farey.positiveNodes_card_pos](../Farey/Nodes.lean#L152) | Classical.choice, Quot.sound, propext |
| [Farey.farey_reflection_sum](../Farey/Nodes.lean#L160) | Classical.choice, Quot.sound, propext |
| [Farey.mem_closedNodes_iff_reduced](../Farey/Nodes.lean#L167) | Classical.choice, Quot.sound, propext |
| [Farey.closedNodes_card_eq](../Farey/Nodes.lean#L193) | Classical.choice, Quot.sound, propext |
| [Farey.saw_add_natCast](../Farey/Parseval.lean#L31) | Classical.choice, Quot.sound, propext |
| [Farey.abs_saw_le](../Farey/Parseval.lean#L34) | Classical.choice, Quot.sound, propext |
| [Farey.measurable_saw](../Farey/Parseval.lean#L40) | Classical.choice, Quot.sound, propext |
| [Farey.sum_saw_add_div](../Farey/Parseval.lean#L48) | Classical.choice, Quot.sound, propext |
| [Farey.intervalIntegrable_saw_mul](../Farey/Parseval.lean#L64) | Classical.choice, Quot.sound, propext |
| [Farey.integral_comp_natCast_mul](../Farey/Parseval.lean#L78) | Classical.choice, Quot.sound, propext |
| [Farey.sum_saw_coprime](../Farey/Parseval.lean#L95) | Classical.choice, Quot.sound, propext |
| [Farey.franel_step](../Farey/Parseval.lean#L128) | Classical.choice, Quot.sound, propext |
| [Farey.franel_coprime](../Farey/Parseval.lean#L179) | Classical.choice, Quot.sound, propext |
| [Farey.franel_integral](../Farey/Parseval.lean#L197) | Classical.choice, Quot.sound, propext |
| [Farey.farey_grid_decomposition_real](../Farey/Parseval.lean#L246) | Classical.choice, Quot.sound, propext |
| [Farey.countBelow_grid](../Farey/Parseval.lean#L282) | Classical.choice, Quot.sound, propext |
| [Farey.discrepancy_eq](../Farey/Parseval.lean#L315) | Classical.choice, Quot.sound, propext |
| [Farey.integral_discrepancy_sq_eq_gcdForm](../Farey/Parseval.lean#L335) | Classical.choice, Quot.sound, propext |
| [Farey.node_card](../Farey/Parseval.lean#L379) | Classical.choice, Quot.sound, propext |
| [Farey.integral_discrepancy_sq](../Farey/Parseval.lean#L473) | Classical.choice, Quot.sound, propext |
| [Farey.parseval_step](../Farey/Parseval.lean#L533) | Classical.choice, Quot.sound, propext |
| [Farey.lemma_2_1](../Farey/Parseval.lean#L541) | Classical.choice, Quot.sound, propext |
| [Farey.analyticAt_regularZeta](../Farey/Poles.lean#L33) | Classical.choice, Quot.sound, propext |
| [Farey.signedTransform_eq](../Farey/Poles.lean#L65) | Classical.choice, Quot.sound, propext |
| [Farey.signedTransform_one](../Farey/Poles.lean#L76) | Classical.choice, Quot.sound, propext |
| [Farey.meromorphicAt_signedTransform](../Farey/Poles.lean#L79) | Classical.choice, Quot.sound, propext |
| [Farey.analyticAt_signedTransform](../Farey/Poles.lean#L83) | Classical.choice, Quot.sound, propext |
| [Farey.signedTransform_order](../Farey/Poles.lean#L92) | Classical.choice, Quot.sound, propext |
| [Farey.signedTransform_pole_iff](../Farey/Poles.lean#L110) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_ne_zero_of_signedTransform_extension](../Farey/Poles.lean#L134) | Classical.choice, Quot.sound, propext |
| [Farey.signedTransform_eq_mellin](../Farey/Poles.lean#L142) | Classical.choice, Quot.sound, propext |
| [Farey.lseries_singular_at_abscissa](../Farey/Positivity.lean#L77) | Classical.choice, Quot.sound, propext |
| [Farey.lseries_abscissa_le_of_regular](../Farey/Positivity.lean#L196) | Classical.choice, Quot.sound, propext |
| [Farey.sum_multiples](../Farey/Quadratic.lean#L12) | Classical.choice, Quot.sound, propext |
| [Farey.mobius_mass](../Farey/Quadratic.lean#L32) | Classical.choice, Quot.sound, propext |
| [Farey.denominator_weight](../Farey/Quadratic.lean#L59) | Classical.choice, Quot.sound, propext |
| [Farey.grid_reindex](../Farey/Quadratic.lean#L67) | Classical.choice, Quot.sound, propext |
| [Farey.farey_grid_decomposition](../Farey/Quadratic.lean#L102) | Classical.choice, Quot.sound, propext |
| [Farey.grid_root_one](../Farey/Quadratic.lean#L128) | Classical.choice, Quot.sound, propext |
| [Farey.grid_root_pow](../Farey/Quadratic.lean#L144) | Classical.choice, Quot.sound, propext |
| [Farey.phase_grid](../Farey/Quadratic.lean#L151) | Classical.choice, Quot.sound, propext |
| [Farey.full_grid_sum](../Farey/Quadratic.lean#L157) | Classical.choice, Quot.sound, propext |
| [Farey.ramanujan_sum](../Farey/Quadratic.lean#L182) | Classical.choice, Quot.sound, propext |
| [Farey.node_ramanujan_sum](../Farey/Quadratic.lean#L204) | Classical.choice, Quot.sound, propext |
| [Farey.norm_gaussConv_le](../Farey/Quadrature.lean#L110) | Classical.choice, Quot.sound, propext |
| [Farey.integrable_gaussIntegrand](../Farey/Quadrature.lean#L125) | Classical.choice, Quot.sound, propext |
| [Farey.differentiable_gaussConv](../Farey/Quadrature.lean#L210) | Classical.choice, Quot.sound, propext |
| [Farey.gaussConv_ofReal](../Farey/Quadrature.lean#L232) | Classical.choice, Quot.sound, propext |
| [Farey.norm_signedV_exp_le](../Farey/Quadrature.lean#L245) | Classical.choice, Quot.sound, propext |
| [Farey.measurable_signedV_exp](../Farey/Quadrature.lean#L251) | Classical.choice, Quot.sound, propext |
| [Farey.gaussConv_signedV](../Farey/Quadrature.lean#L256) | Classical.choice, Quot.sound, propext |
| [Farey.cotKernel_add_one](../Farey/Quadrature.lean#L344) | Classical.choice, Quot.sound, propext |
| [Farey.cotKernel_of_im_pos](../Farey/Quadrature.lean#L351) | Classical.choice, Quot.sound, propext |
| [Farey.cotKernel_of_im_neg](../Farey/Quadrature.lean#L362) | Classical.choice, Quot.sound, propext |
| [Farey.norm_cotKernel_le](../Farey/Quadrature.lean#L404) | Classical.choice, Quot.sound, propext |
| [Farey.norm_cotKernel_half_le](../Farey/Quadrature.lean#L463) | Classical.choice, Quot.sound, propext |
| [Farey.integral_cotKernel_upper](../Farey/Quadrature.lean#L523) | Classical.choice, Quot.sound, propext |
| [Farey.integral_cotKernel_lower](../Farey/Quadrature.lean#L546) | Classical.choice, Quot.sound, propext |
| [Farey.rectBoundary_cotKernel](../Farey/Quadrature.lean#L570) | Classical.choice, Quot.sound, propext |
| [Farey.rectBoundary_congr](../Farey/Quadrature.lean#L618) | Classical.choice, Quot.sound, propext |
| [Farey.intervalIntegrable_sign_mul](../Farey/Quadrature.lean#L638) | Classical.choice, Quot.sound, propext |
| [Farey.integral_sign_mul](../Farey/Quadrature.lean#L651) | Classical.choice, Quot.sound, propext |
| [Farey.rectBoundary_sign_mul](../Farey/Quadrature.lean#L674) | Classical.choice, Quot.sound, propext |
| [Farey.rectBoundary_cot_sub](../Farey/Quadrature.lean#L769) | Classical.choice, Quot.sound, propext |
| [Farey.rectBoundary_cotKernel_mul](../Farey/Quadrature.lean#L997) | Classical.choice, Quot.sound, propext |
| [Farey.cotKernel_cell_quadrature](../Farey/Quadrature.lean#L1088) | Classical.choice, Quot.sound, propext |
| [Farey.hasDerivAt_samplePhase](../Farey/Quadrature.lean#L1149) | Classical.choice, Quot.sound, propext |
| [Farey.samplePhase_ofReal](../Farey/Quadrature.lean#L1172) | Classical.choice, Quot.sound, propext |
| [Farey.samplePhaseDeriv_ofReal](../Farey/Quadrature.lean#L1178) | Classical.choice, Quot.sound, propext |
| [Farey.norm_samplePhaseDeriv_le](../Farey/Quadrature.lean#L1194) | Classical.choice, Quot.sound, propext |
| [Farey.abs_im_samplePhase_le](../Farey/Quadrature.lean#L1238) | Classical.choice, Quot.sound, propext |
| [Farey.abs_re_samplePhase_sub_le](../Farey/Quadrature.lean#L1260) | Classical.choice, Quot.sound, propext |
| [Farey.abs_re_samplePhase_sub_le_of_stair](../Farey/Quadrature.lean#L1310) | Classical.choice, Quot.sound, propext |
| [Farey.sq_im_samplePhase_le_of_stair](../Farey/Quadrature.lean#L1327) | Classical.choice, Quot.sound, propext |
| [Farey.stairConst_pos](../Farey/Quadrature.lean#L1404) | Classical.choice, Quot.sound, propext |
| [Farey.stairConst_eq_pi](../Farey/Quadrature.lean#L1409) | Classical.choice, Quot.sound, propext |
| [Farey.differentiableAt_stairIntegrand](../Farey/Quadrature.lean#L1416) | Classical.choice, Quot.sound, propext |
| [Farey.differentiableOn_stairIntegrand](../Farey/Quadrature.lean#L1434) | Classical.choice, Quot.sound, propext |
| [Farey.norm_stairIntegrand_le](../Farey/Quadrature.lean#L1515) | Classical.choice, Quot.sound, propext |
| [Farey.norm_cotKernel_mul_stairIntegrand_le](../Farey/Quadrature.lean#L1570) | Classical.choice, Quot.sound, propext |
| [Farey.norm_cotKernel_mul_stairIntegrand_half_le](../Farey/Quadrature.lean#L1598) | Classical.choice, Quot.sound, propext |
| [Farey.stairHeight_pos](../Farey/Quadrature.lean#L1672) | Classical.choice, Quot.sound, propext |
| [Farey.stairHeight_mono](../Farey/Quadrature.lean#L1678) | Classical.choice, Quot.sound, propext |
| [Farey.stairHeight_succ](../Farey/Quadrature.lean#L1687) | Classical.choice, Quot.sound, propext |
| [Farey.stairHeight_le_rpow](../Farey/Quadrature.lean#L1693) | Classical.choice, Quot.sound, propext |
| [Farey.stairHeight_succ_sub_le](../Farey/Quadrature.lean#L1701) | Classical.choice, Quot.sound, propext |
| [Farey.stairMajorant_nonneg](../Farey/Quadrature.lean#L1720) | Classical.choice, Quot.sound, propext |
| [Farey.stairMajorant_box_le](../Farey/Quadrature.lean#L1800) | Classical.choice, Quot.sound, propext |
| [Farey.norm_stair_horizontal_le](../Farey/Quadrature.lean#L1853) | Classical.choice, Quot.sound, propext |
| [Farey.norm_stair_vertical_le](../Farey/Quadrature.lean#L1873) | Classical.choice, Quot.sound, propext |
| [Farey.stair_edge_majorant](../Farey/Quadrature.lean#L1929) | Classical.choice, Quot.sound, propext |
| [Farey.stairMajorant_le_exp_of_one_lt](../Farey/Quadrature.lean#L2045) | Classical.choice, Quot.sound, propext |
| [Farey.norm_stair_right_edge_le](../Farey/Quadrature.lean#L2074) | Classical.choice, Quot.sound, propext |
| [Farey.tendsto_stair_right_edge](../Farey/Quadrature.lean#L2102) | Classical.choice, Quot.sound, propext |
| [Farey.stair_integrand_majorant](../Farey/Quadrature.lean#L2175) | Classical.choice, Quot.sound, propext |
| [Farey.stair_integrand_compact_majorant](../Farey/Quadrature.lean#L2225) | Classical.choice, Quot.sound, propext |
| [Farey.stair_edge_compact_majorant](../Farey/Quadrature.lean#L2244) | Classical.choice, Quot.sound, propext |
| [Farey.stair_cell_identity](../Farey/Quadrature.lean#L2336) | Classical.choice, Quot.sound, propext |
| [Farey.stairEdge_succ](../Farey/Quadrature.lean#L2393) | Classical.choice, Quot.sound, propext |
| [Farey.stair_telescope](../Farey/Quadrature.lean#L2414) | Classical.choice, Quot.sound, propext |
| [Farey.stair_telescope_residual](../Farey/Quadrature.lean#L2454) | Classical.choice, Quot.sound, propext |
| [Farey.stairIntegrand_telescope](../Farey/Quadrature.lean#L2470) | Classical.choice, Quot.sound, propext |
| [Farey.hasDerivAt_integral_mul_exp](../Farey/Quadrature.lean#L2535) | Classical.choice, Quot.sound, propext |
| [Farey.differentiable_integral_mul_exp](../Farey/Quadrature.lean#L2581) | Classical.choice, Quot.sound, propext |
| [Farey.stairIntegrand_eq_mul_exp](../Farey/Quadrature.lean#L2587) | Classical.choice, Quot.sound, propext |
| [Farey.differentiable_stairEdge](../Farey/Quadrature.lean#L2662) | Classical.choice, Quot.sound, propext |
| [Farey.differentiable_stairEdge_left](../Farey/Quadrature.lean#L2669) | Classical.choice, Quot.sound, propext |
| [Farey.differentiable_stairHorizontal](../Farey/Quadrature.lean#L2678) | Classical.choice, Quot.sound, propext |
| [Farey.differentiable_stairResidual](../Farey/Quadrature.lean#L2702) | Classical.choice, Quot.sound, propext |
| [Farey.differentiable_integral_gaussConv_mul_exp](../Farey/Quadrature.lean#L2713) | Classical.choice, Quot.sound, propext |
| [Farey.stairResidual_compact_majorant](../Farey/Quadrature.lean#L2735) | Classical.choice, Quot.sound, propext |
| [Farey.summable_stairResidual](../Farey/Quadrature.lean#L2752) | Classical.choice, Quot.sound, propext |
| [Farey.tendstoUniformlyOn_stairResidual](../Farey/Quadrature.lean#L2764) | Classical.choice, Quot.sound, propext |
| [Farey.differentiableOn_tsum_stairResidual](../Farey/Quadrature.lean#L2779) | Classical.choice, Quot.sound, propext |
| [Farey.stairIntegrand_ofReal](../Farey/Quadrature.lean#L2871) | Classical.choice, Quot.sound, propext |
| [Farey.stairIntegrand_natCast](../Farey/Quadrature.lean#L2879) | Classical.choice, Quot.sound, propext |
| [Farey.integral_stairIntegrand_eq](../Farey/Quadrature.lean#L2888) | Classical.choice, Quot.sound, propext |
| [Farey.integrableOn_gaussConv_mul_exp](../Farey/Quadrature.lean#L2919) | Classical.choice, Quot.sound, propext |
| [Farey.summable_norm_stairIntegrand_nat](../Farey/Quadrature.lean#L2941) | Classical.choice, Quot.sound, propext |
| [Farey.tendsto_sum_stairIntegrand](../Farey/Quadrature.lean#L2972) | Classical.choice, Quot.sound, propext |
| [Farey.hasSum_quadrature_stair](../Farey/Quadrature.lean#L3049) | Classical.choice, Quot.sound, propext |
| [Farey.quadrature_error_eq_stair](../Farey/Quadrature.lean#L3075) | Classical.choice, Quot.sound, propext |
| [Farey.disc_reciprocal_bound](../Farey/Reciprocal.lean#L154) | Classical.choice, Quot.sound, propext |
| [Farey.zetaReciprocal_one](../Farey/Reciprocal.lean#L187) | Classical.choice, Quot.sound, propext |
| [Farey.zetaReciprocal_eq](../Farey/Reciprocal.lean#L190) | Classical.choice, Quot.sound, propext |
| [Farey.analyticAt_zetaReciprocal_one](../Farey/Reciprocal.lean#L196) | Classical.choice, Quot.sound, propext |
| [Farey.regularZeta_center_lower](../Farey/Reciprocal.lean#L209) | Classical.choice, Quot.sound, propext |
| [Farey.regularZeta_disc_upper](../Farey/Reciprocal.lean#L233) | Classical.choice, Quot.sound, propext |
| [Farey.local_reciprocal_disc](../Farey/Reciprocal.lean#L266) | Classical.choice, Quot.sound, propext |
| [Farey.local_reciprocal](../Farey/Reciprocal.lean#L327) | Classical.choice, Quot.sound, propext |
| [Farey.local_reciprocal_of_upperBound](../Farey/Reciprocal.lean#L335) | Classical.choice, Quot.sound, propext |
| [Farey.local_reciprocal_of_rh](../Farey/Reciprocal.lean#L350) | Classical.choice, Quot.sound, propext |
| [Farey.local_reciprocal_boundary](../Farey/Reciprocal.lean#L358) | Classical.choice, Quot.sound, propext |
| [Farey.local_reciprocal_theta](../Farey/Reciprocal.lean#L368) | Classical.choice, Quot.sound, propext |
| [Farey.local_reciprocal_polynomial](../Farey/Reciprocal.lean#L381) | Classical.choice, Quot.sound, propext |
| [Farey.one_sided_iff](../Farey/Sampling.lean#L7) | Classical.choice, Quot.sound, propext |
| [Farey.absorb_prefix](../Farey/Sampling.lean#L18) | Classical.choice, Quot.sound, propext |
| [Farey.intervalIntegrable_of_bdd](../Farey/Sobolev.lean#L30) | Classical.choice, Quot.sound, propext |
| [Farey.measurable_countBelow](../Farey/Sobolev.lean#L40) | Classical.choice, Quot.sound, propext |
| [Farey.countBelow_le](../Farey/Sobolev.lean#L49) | Classical.choice, Quot.sound, propext |
| [Farey.intervalIntegrable_saw_comp](../Farey/Sobolev.lean#L57) | Classical.choice, Quot.sound, propext |
| [Farey.integral_saw_natCast_mul](../Farey/Sobolev.lean#L82) | Classical.choice, Quot.sound, propext |
| [Farey.integral_discrepancy](../Farey/Sobolev.lean#L93) | Classical.choice, Quot.sound, propext |
| [Farey.measurable_kernel](../Farey/Sobolev.lean#L112) | Classical.choice, Quot.sound, propext |
| [Farey.abs_kernel_le](../Farey/Sobolev.lean#L115) | Classical.choice, Quot.sound, propext |
| [Farey.intervalIntegrable_kernel](../Farey/Sobolev.lean#L125) | Classical.choice, Quot.sound, propext |
| [Farey.intervalIntegrable_kernel_sq](../Farey/Sobolev.lean#L129) | Classical.choice, Quot.sound, propext |
| [Farey.integral_kernel_sq](../Farey/Sobolev.lean#L163) | Classical.choice, Quot.sound, propext |
| [Farey.quadError_eq](../Farey/Sobolev.lean#L221) | Classical.choice, Quot.sound, propext |
| [Farey.abs_integral_deriv_mul_kernel_le](../Farey/Sobolev.lean#L319) | Classical.choice, Quot.sound, propext |
| [Farey.sobolev_worst_case](../Farey/Sobolev.lean#L395) | Classical.choice, Quot.sound, propext |
| [Farey.sobolev_eq_transport](../Farey/Sobolev.lean#L446) | Classical.choice, Quot.sound, propext |
| [Farey.integrableOn_fractIntegrand](../Farey/Strip.lean#L59) | Classical.choice, Quot.sound, propext |
| [Farey.differentiableAt_fractIntegral](../Farey/Strip.lean#L155) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_eq_fractIntegral](../Farey/Strip.lean#L164) | Classical.choice, Quot.sound, propext |
| [Farey.norm_fractIntegral_le](../Farey/Strip.lean#L208) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_div_le](../Farey/Strip.lean#L220) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_div_le_of_re_eq_half](../Farey/Strip.lean#L232) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_div_le_four](../Farey/Strip.lean#L241) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_le_of_one_lt_re](../Farey/Strip.lean#L256) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_add_one_le_three](../Farey/Strip.lean#L306) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_le_mul](../Farey/Strip.lean#L317) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_le_three_mul](../Farey/Strip.lean#L328) | Classical.choice, Quot.sound, propext |
| [Farey.negativePartExponent_nonneg](../Farey/Subpower.lean#L24) | Classical.choice, Quot.sound, propext |
| [Farey.subpower_lower_bounds_of_tendsto](../Farey/Subpower.lean#L32) | Classical.choice, Quot.sound, propext |
| [Farey.tendsto_negativePartExponent_of_subpower](../Farey/Subpower.lean#L53) | Classical.choice, Quot.sound, propext |
| [Farey.tendsto_negativePartExponent_iff_subpower](../Farey/Subpower.lean#L93) | Classical.choice, Quot.sound, propext |
| [Farey.limsup_negativePartExponent_iff_subpower](../Farey/Subpower.lean#L104) | Classical.choice, Quot.sound, propext |
| [Farey.bounded_limsup_negativePartExponent_iff_subpower](../Farey/Subpower.lean#L123) | Classical.choice, Quot.sound, propext |
| [Farey.integrate_cell](../Farey/Transport.lean#L11) | Classical.choice, Quot.sound, propext |
| [Farey.farey_cell_cost](../Farey/Transport.lean#L23) | Classical.choice, Quot.sound, propext |
| [Farey.price_step](../Farey/Transport.lean#L46) | Classical.choice, Quot.sound, propext |
| [Farey.cell_minimum](../Farey/Transport.lean#L53) | Classical.choice, Quot.sound, propext |
| [Farey.node_strict](../Farey/Transport.lean#L90) | Classical.choice, Quot.sound, propext |
| [Farey.diagonal_eval](../Farey/Transport.lean#L120) | Classical.choice, Quot.sound, propext |
| [Farey.diagonal_admissible](../Farey/Transport.lean#L131) | Classical.choice, Quot.sound, propext |
| [Farey.monotone_optimal](../Farey/Transport.lean#L141) | Classical.choice, Quot.sound, propext |
| [Farey.transport_formula](../Farey/Transport.lean#L163) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradovJ_le](../Farey/Vinogradov.lean#L98) | Classical.choice, Quot.sound, propext |
| [Farey.pow_le_vinogradovJ](../Farey/Vinogradov.lean#L107) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradov_system_shift](../Farey/Vinogradov.lean#L127) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradov_system_shift_iff](../Farey/Vinogradov.lean#L140) | Classical.choice, Quot.sound, propext |
| [Farey.prod_X_sub_C_eq_of_powerSum_eq](../Farey/Vinogradov.lean#L184) | Classical.choice, Quot.sound, propext |
| [Farey.map_univ_eq_of_powerSum_eq](../Farey/Vinogradov.lean#L199) | Classical.choice, Quot.sound, propext |
| [Farey.exists_perm_of_map_univ_eq](../Farey/Vinogradov.lean#L208) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradovJ_self_le](../Farey/Vinogradov.lean#L241) | Classical.choice, Quot.sound, propext |
| [Farey.exists_perm_of_powerSum_modEq](../Farey/Vinogradov.lean#L272) | Classical.choice, Quot.sound, propext |
| [Farey.linnik_lemma](../Farey/Vinogradov.lean#L394) | Classical.choice, Quot.sound, propext |
| [Farey.card_eq_sum_vinoExpSum](../Farey/VinogradovFourier.lean#L81) | Classical.choice, Quot.sound, propext |
| [Farey.vinoExpSum_neg](../Farey/VinogradovFourier.lean#L128) | Classical.choice, Quot.sound, propext |
| [Farey.card_mul_pow_eq_sum_norm_sq](../Farey/VinogradovFourier.lean#L142) | Classical.choice, Quot.sound, propext |
| [Farey.mul_vinoCount_le_sum](../Farey/VinogradovFourier.lean#L285) | Classical.choice, Quot.sound, propext |
| [Farey.vinoCount_biUnion_le](../Farey/VinogradovFourier.lean#L319) | Classical.choice, Quot.sound, propext |
| [Farey.norm_le_of_re_le](../Farey/ZeroFree.lean#L119) | Classical.choice, Quot.sound, propext |
| [Farey.norm_deriv_le_of_re_le](../Farey/ZeroFree.lean#L172) | Classical.choice, Quot.sound, propext |
| [Farey.norm_deriv_le_of_re_le_of_mem_ball](../Farey/ZeroFree.lean#L193) | Classical.choice, Quot.sound, propext |
| [Farey.exists_log_of_zeroFree](../Farey/ZeroFree.lean#L212) | Classical.choice, Quot.sound, propext |
| [Farey.norm_logDeriv_le_of_zeroFree](../Farey/ZeroFree.lean#L257) | Classical.choice, Quot.sound, propext |
| [Farey.norm_logDeriv_le_of_zeroFree_of_mem_ball](../Farey/ZeroFree.lean#L269) | Classical.choice, Quot.sound, propext |
| [Farey.norm_ge_of_zeroFree](../Farey/ZeroFree.lean#L281) | Classical.choice, Quot.sound, propext |
| [Farey.card_mul_log_two_le](../Farey/ZeroFree.lean#L357) | Classical.choice, Quot.sound, propext |
| [Farey.exists_zeros_factor](../Farey/ZeroFree.lean#L461) | Classical.choice, Quot.sound, propext |
| [Farey.analyticOrderNatAt_eq_card_of_factor](../Farey/ZeroFree.lean#L494) | Classical.choice, Quot.sound, propext |
| [Farey.norm_logDeriv_sub_sum_le](../Farey/ZeroFree.lean#L562) | Classical.choice, Quot.sound, propext |
| [Farey.norm_logDeriv_sub_sum_le_center](../Farey/ZeroFree.lean#L593) | Classical.choice, Quot.sound, propext |
| [Farey.landau_zeros](../Farey/ZeroFree.lean#L614) | Classical.choice, Quot.sound, propext |
| [Farey.landau_zeros_re](../Farey/ZeroFree.lean#L647) | Classical.choice, Quot.sound, propext |
| [Farey.neg_re_logDeriv_zeta_le_of_zero](../Farey/ZeroFree.lean#L668) | Classical.choice, Quot.sound, propext |
| [Farey.zero_exclusion_at_height](../Farey/ZeroFree.lean#L715) | Classical.choice, Quot.sound, propext |
| [Farey.exists_zeta_zero_critical](../Farey/Zeros.lean#L36) | Classical.choice, Quot.sound, propext |
| [Farey.half_mem_zeroRealParts](../Farey/Zeros.lean#L41) | Classical.choice, Quot.sound, propext |
| [Farey.zeroRealParts_nonempty](../Farey/Zeros.lean#L53) | Classical.choice, Quot.sound, propext |
| [Farey.half_le_sSup_zeroRealParts](../Farey/Zeros.lean#L57) | Classical.choice, Quot.sound, propext |
| [Farey.local_reciprocal_theta_unconditional](../Farey/Zeros.lean#L62) | Classical.choice, Quot.sound, propext |
| [Farey.smoothV_upper_exponent_unconditional](../Farey/Zeros.lean#L70) | Classical.choice, Quot.sound, propext |
| [Farey.norm_integral_fract_Ioi_le](../Farey/ZetaGrowth.lean#L103) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_eq_partialSum_add](../Farey/ZetaGrowth.lean#L166) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_sub_partialSum_le](../Farey/ZetaGrowth.lean#L211) | Classical.choice, Quot.sound, propext |
| [Farey.exists_norm_zeta_sub_partialSum_le](../Farey/ZetaGrowth.lean#L272) | Classical.choice, Quot.sound, propext |
| [Farey.kusmin_landau](../Farey/ZetaGrowth.lean#L464) | Classical.choice, Quot.sound, propext |
| [Farey.kusmin_landau_antitone](../Farey/ZetaGrowth.lean#L488) | Classical.choice, Quot.sound, propext |
| [Farey.norm_sum_long_range_le](../Farey/ZetaGrowth.lean#L717) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_sub_short_sum_le](../Farey/ZetaGrowth.lean#L813) | Classical.choice, Quot.sound, propext |
| [Farey.three_four_one_logDeriv_zeta](../Farey/ZetaLogDeriv.lean#L120) | Classical.choice, Quot.sound, propext |
| [Farey.neg_logDeriv_zeta_ofReal](../Farey/ZetaLogDeriv.lean#L133) | Classical.choice, Quot.sound, propext |
| [Farey.norm_logDeriv_zeta_le](../Farey/ZetaLogDeriv.lean#L154) | Classical.choice, Quot.sound, propext |
| [Farey.logDeriv_zeta_eq_regularZeta](../Farey/ZetaLogDeriv.lean#L174) | Classical.choice, Quot.sound, propext |
| [Farey.neg_logDeriv_zeta_le_inv_sub_one](../Farey/ZetaLogDeriv.lean#L193) | Classical.choice, Quot.sound, propext |
| [Farey.norm_sub_pole_le_three_re](../Farey/ZetaRegion.lean#L43) | Classical.choice, Quot.sound, propext |
| [Farey.norm_logDeriv_zeta_near](../Farey/ZetaRegion.lean#L85) | Classical.choice, Quot.sound, propext |
| [Farey.norm_inv_le_of_logDeriv_disc](../Farey/ZetaRegion.lean#L126) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_reciprocal_near](../Farey/ZetaRegion.lean#L149) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_gap_of_nearby_discs](../Farey/ZetaRegion.lean#L186) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_local_region_of_growth](../Farey/ZetaRegion.lean#L236) | Classical.choice, Quot.sound, propext |
| [Farey.zetaDiscBound_mono](../Farey/ZetaRegion.lean#L305) | Classical.choice, Quot.sound, propext |
| [Farey.norm_zeta_ge_of_one_lt_re](../Farey/ZetaRegion.lean#L312) | Classical.choice, Quot.sound, propext |
| [Farey.zetaDiscBound_of_growth](../Farey/ZetaRegion.lean#L327) | Classical.choice, Quot.sound, propext |
| [Farey.regularZeta_ne_zero_of_one_le_re](../Farey/ZetaRegion.lean#L406) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_bounded_heights](../Farey/ZetaRegion.lean#L414) | Classical.choice, Quot.sound, propext |
| [Farey.zeta_large_heights](../Farey/ZetaRegion.lean#L626) | Classical.choice, Quot.sound, propext |
| [Farey.vinogradovKorobovRegion_of_growth](../Farey/ZetaRegion.lean#L731) | Classical.choice, Quot.sound, propext |
