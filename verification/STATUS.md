# Lean verification report

**70 public theorems audited** across 8 modules · [Audit data](STATUS.json) · [CI runs on main](https://github.com/JosiahPark/farey-lean-formalization/actions/workflows/verify.yml?query=branch%3Amain)

**10 of 30 work items verified** · 6 ready · 14 waiting · [Checklist](../ROADMAP.md)

**1 of 17 paper results verified** · 3 partial · 13 open · [Remaining steps](../ROADMAP.md#paper-results)

The audit checks each public theorem with `#print axioms`. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. Private helpers have no separate row. All hypotheses in the linked statements still apply.

A paper result requires every work item listed for it. Several theorems can support one item.

| Module | Audited theorems |
| --- | ---: |
| [Discrepancy.lean](../Farey/Discrepancy.lean) | 4 |
| [Divisor.lean](../Farey/Divisor.lean) | 9 |
| [Nodes.lean](../Farey/Nodes.lean) | 11 |
| [Parseval.lean](../Farey/Parseval.lean) | 18 |
| [Quadratic.lean](../Farey/Quadratic.lean) | 11 |
| [Sampling.lean](../Farey/Sampling.lean) | 2 |
| [Subpower.lean](../Farey/Subpower.lean) | 6 |
| [Transport.lean](../Farey/Transport.lean) | 9 |

## Axiom dependencies

| Declaration | Kernel dependencies |
|---|---|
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
| [Farey.saw_add_natCast](../Farey/Parseval.lean#L31) | Classical.choice, Quot.sound, propext |
| [Farey.abs_saw_le](../Farey/Parseval.lean#L34) | Classical.choice, Quot.sound, propext |
| [Farey.measurable_saw](../Farey/Parseval.lean#L40) | Classical.choice, Quot.sound, propext |
| [Farey.sum_saw_add_div](../Farey/Parseval.lean#L48) | Classical.choice, Quot.sound, propext |
| [Farey.intervalIntegrable_saw_mul](../Farey/Parseval.lean#L63) | Classical.choice, Quot.sound, propext |
| [Farey.integral_comp_natCast_mul](../Farey/Parseval.lean#L77) | Classical.choice, Quot.sound, propext |
| [Farey.sum_saw_coprime](../Farey/Parseval.lean#L94) | Classical.choice, Quot.sound, propext |
| [Farey.franel_step](../Farey/Parseval.lean#L126) | Classical.choice, Quot.sound, propext |
| [Farey.franel_coprime](../Farey/Parseval.lean#L177) | Classical.choice, Quot.sound, propext |
| [Farey.franel_integral](../Farey/Parseval.lean#L195) | Classical.choice, Quot.sound, propext |
| [Farey.farey_grid_decomposition_real](../Farey/Parseval.lean#L244) | Classical.choice, Quot.sound, propext |
| [Farey.countBelow_grid](../Farey/Parseval.lean#L282) | Classical.choice, Quot.sound, propext |
| [Farey.discrepancy_eq](../Farey/Parseval.lean#L315) | Classical.choice, Quot.sound, propext |
| [Farey.integral_discrepancy_sq_eq_gcdForm](../Farey/Parseval.lean#L335) | Classical.choice, Quot.sound, propext |
| [Farey.node_card](../Farey/Parseval.lean#L379) | Classical.choice, Quot.sound, propext |
| [Farey.integral_discrepancy_sq](../Farey/Parseval.lean#L472) | Classical.choice, Quot.sound, propext |
| [Farey.parseval_step](../Farey/Parseval.lean#L531) | Classical.choice, Quot.sound, propext |
| [Farey.lemma_2_1](../Farey/Parseval.lean#L539) | Classical.choice, Quot.sound, propext |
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
| [Farey.one_sided_iff](../Farey/Sampling.lean#L7) | Classical.choice, Quot.sound, propext |
| [Farey.absorb_prefix](../Farey/Sampling.lean#L18) | Classical.choice, Quot.sound, propext |
| [Farey.negativePartExponent_nonneg](../Farey/Subpower.lean#L23) | Classical.choice, Quot.sound, propext |
| [Farey.subpower_lower_bounds_of_tendsto](../Farey/Subpower.lean#L53) | Classical.choice, Quot.sound, propext |
| [Farey.tendsto_negativePartExponent_of_subpower](../Farey/Subpower.lean#L74) | Classical.choice, Quot.sound, propext |
| [Farey.tendsto_negativePartExponent_iff_subpower](../Farey/Subpower.lean#L114) | Classical.choice, Quot.sound, propext |
| [Farey.limsup_negativePartExponent_iff_subpower](../Farey/Subpower.lean#L125) | Classical.choice, Quot.sound, propext |
| [Farey.bounded_limsup_negativePartExponent_iff_subpower](../Farey/Subpower.lean#L144) | Classical.choice, Quot.sound, propext |
| [Farey.integrate_cell](../Farey/Transport.lean#L11) | Classical.choice, Quot.sound, propext |
| [Farey.farey_cell_cost](../Farey/Transport.lean#L23) | Classical.choice, Quot.sound, propext |
| [Farey.price_step](../Farey/Transport.lean#L46) | Classical.choice, Quot.sound, propext |
| [Farey.cell_minimum](../Farey/Transport.lean#L53) | Classical.choice, Quot.sound, propext |
| [Farey.node_strict](../Farey/Transport.lean#L90) | Classical.choice, Quot.sound, propext |
| [Farey.diagonal_eval](../Farey/Transport.lean#L120) | Classical.choice, Quot.sound, propext |
| [Farey.diagonal_admissible](../Farey/Transport.lean#L131) | Classical.choice, Quot.sound, propext |
| [Farey.monotone_optimal](../Farey/Transport.lean#L141) | Classical.choice, Quot.sound, propext |
| [Farey.transport_formula](../Farey/Transport.lean#L163) | Classical.choice, Quot.sound, propext |
