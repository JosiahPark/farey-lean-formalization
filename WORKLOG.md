# Work log

Runs of the scheduled task "Farey Lean: formalize", newest first. Each entry records the item, the
theorems added, the CI run on the `claude/farey-work` branch and anything left for the next run.

## 2026-12-20 · B10 · Dirichlet series positivity (split from B5)

- Item: B5 · Positivity (Lemma 2.2) was next in checklist order. The paper states it for Mellin
  and generalized Dirichlet transforms of nonnegative measures; covering ordinary Dirichlet
  series, generalized series ∑ wₙ e^(−s uₙ) and Mellin transforms of nonnegative functions is
  well over 250 Lean lines, so it was split: B10 (ordinary Dirichlet series), B11 (generalized
  Dirichlet series, the form used for the sampled transform in Theorem 4.3) and B12 (Mellin
  transforms of nonnegative g, the form applied to C X^θ − V(X) after (2.3)) were appended to
  group B, added to B5's deps and to the Lemma 2.2 and Theorem 4.3 rows of tools/results.json.
- Done: B10 in the new `Farey/Positivity.lean`: `lseries_singular_at_abscissa` (for a ≥ 0 with
  `LSeries.abscissaOfAbsConv a = c`, no function holomorphic on a disk around c agrees with
  `LSeries a` on the part of the disk right of c) and `lseries_abscissa_le_of_regular` (abscissa
  < ⊤ and a holomorphic continuation on an open set containing every real y > θ give abscissa
  ≤ θ). Proof as in the paper: Mathlib's `LSeries_iteratedDeriv` gives the Taylor coefficients
  at c + ε/4, `Complex.hasSum_taylorSeries_on_ball` evaluates at c − ε/4, and
  `summable_prod_of_nonneg` (Tonelli) resums. Nothing in the paper needed weakening; the Lean
  statement uses absolute convergence, which for nonnegative terms is convergence.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50694090118
  (first build, passed) and https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50694438325
  (with the theorem names in the config, passed).
- Next: B8 · Dirichlet series is first in checklist order. For B11, Mathlib has no generalized
  Dirichlet series; one route is to prove that ∑ wₙ e^(−s uₙ) has the power series
  ∑ₘ (s − x₀)^m/m! ∑ₙ wₙ (−uₙ)^m e^(−x₀ uₙ) on a disk (Fubini for absolutely convergent double
  series), match it with the Taylor series of the continuation by uniqueness
  (`HasFPowerSeriesAt.eq_formalMultilinearSeries`), and reuse the Tonelli step of B10. B12 can
  follow the same plan with `MeasureTheory.integral_tsum`/`lintegral_tsum` in place of sums.

## 2026-12-20 · B7 · Cutoff transform (split from B4)

- Item: B4 · Signed transform was next in checklist order. It needs the cutoff b, the multiplier
  W, the Dirichlet series of f, the signed sum V, a sum–integral interchange and the pole
  statement, well over 250 Lean lines, so it was split: B7 (cutoff transform), B8 (Dirichlet
  series ∑ f(j) j^(−s) = ζ(s+1)/ζ(s)) and B9 (Mellin identity (2.3)) were appended to group B,
  added to B4's deps and to the Theorem 4.3 row of tools/results.json. B4 keeps the statement
  about poles at zeta zeros.
- Done: B7 in `Farey/Mellin.lean`: `cutoffB_nonneg`, `cutoffB_eq_one`, `cutoffB_eq_zero`,
  `cutoffB_eq_of_mem`, `cutoffB_le_one`, `mellin_cutoffB`, `multiplierW_eq`, `multiplierW_one`,
  `re_eq_one_of_multiplierW_eq_zero`, `norm_multiplierW_le`. Nothing in the paper needed
  weakening; the Mellin transform is Mathlib's `mellin` of `b` coerced to ℂ.
- Branch CI: https://github.com/JosiahPark/farey-lean-formalization/actions/runs/50689099103
  (on top of 2da524f; the first build of the file, run 50688269813, already passed).
- Incident: main moved during the run (e0950ba..5fe0c25, D6 support in Criterion.lean). The
  first landing, f117d5c, was squashed from a tree based on the older main and undid those
  commits. It was reverted at once in 2da524f, which restores the tree of 5fe0c25 exactly, and
  B7 was reapplied on top. Future runs: before `git reset --soft origin/main`, check that
  origin/main is still the branch's base; if it moved, rebase first.
- Next: B5 · Positivity is now first in checklist order; B8 is ready. For B8, Mathlib's
  `LSeries` API (convolution `LSeries_convolution'`, `LSeries_moebius`, `riemannZeta` as an
  L-series for Re s > 1) should give ζ(s+1)/ζ(s); B9 can follow
  `hasSum_integral_of_summable_integral_norm` as in Mathlib's
  `NumberTheory/LSeries/MellinEqDirichlet.lean`.
