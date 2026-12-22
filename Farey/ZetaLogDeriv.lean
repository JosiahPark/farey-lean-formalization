import Farey.Poles
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# C30 · The 3–4–1 inequality for −ζ′/ζ, and C31 · the pole of ζ′/ζ at one

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. The proof of Theorem 3.1 cites the
Vinogradov–Korobov bound for the Mertens function (C18 in this repository). It rests on the
zero-free region C22, which Landau's method (C28; Titchmarsh, *The theory of the Riemann
zeta-function*, §§3.10–3.11) derives from a growth bound for ζ near Re s = 1. C28 is split into

* C30 (this file): the 3–4–1 inequality for −ζ′/ζ;
* C31 (this file): −ζ′/ζ(σ) ≤ 1/(σ − 1) + A for 1 < σ ≤ 2;
* C32: exclusion of a zero β + iγ at one height, from Landau's lemma C27 and C30;
* C33: bounds for ζ′/ζ and 1/ζ on a horizontal segment near Re s = 1 at one height.

## Proved here (C30)

Let σ > 1 and t real. Mathlib's `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div`
gives −ζ′/ζ(s) = ∑ Λ(n) n^(−s) for Re s > 1, with absolute convergence.

* `three_four_one_logDeriv_zeta`:
  3 Re(−ζ′/ζ(σ)) + 4 Re(−ζ′/ζ(σ + it)) + Re(−ζ′/ζ(σ + 2it)) ≥ 0. Termwise, with
  w = n^(−it) and |w| = 1, the n-th term is Λ(n) n^(−σ) Re(3 + 4w + w²) =
  2 Λ(n) n^(−σ) (1 + Re w)² ≥ 0 (this is 3 + 4 cos θ + cos 2θ = 2(1 + cos θ)²).
* `neg_logDeriv_zeta_ofReal`: −ζ′/ζ(σ) is real and nonnegative.
* `norm_logDeriv_zeta_le`: |ζ′/ζ(σ + it)| ≤ Re(−ζ′/ζ(σ)), by the triangle inequality for the
  absolutely convergent series.

These are unconditional facts about ζ for Re s > 1.

## Proved here (C31)

Let R = `regularZeta` be the entire function (s − 1)ζ(s) of B4 (`analyticAt_regularZeta`,
with R(1) = 1).

* `logDeriv_zeta_eq_regularZeta`: ζ′/ζ(s) = R′(s)/R(s) − 1/(s − 1) for s ≠ 1 with ζ(s) ≠ 0,
  from R = (s − 1)ζ near s and the product rule.
* `neg_logDeriv_zeta_le_inv_sub_one`: there is a real A with
  Re(−ζ′/ζ(σ)) ≤ 1/(σ − 1) + A for 1 < σ ≤ 2. R is nonzero on [1, 2] (R(1) = 1, and ζ(σ) ≠ 0
  for σ > 1), so R′/R is continuous on the compact segment [1, 2] and bounded there by some A;
  then Re(−ζ′/ζ(σ)) = 1/(σ − 1) − Re(R′/R(σ)) ≤ 1/(σ − 1) + A. The constant A is not explicit.

Nothing here concerns zeros: C32, C33, the region of C28 and the Vinogradov–Korobov growth bound
C29 are not proved here, so C22 and C18 remain open.
-/

namespace Farey
noncomputable section
open Complex
open scoped LSeries.notation

/-- The von Mangoldt series converges to −ζ′/ζ on Re s > 1. -/
private lemma hasSum_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term ↗ArithmeticFunction.vonMangoldt s)
      (-deriv riemannZeta s / riemannZeta s) := by
  rw [← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).LSeriesHasSum

/-- Shifting the variable of an L-series term multiplies it by n^(−w). -/
private lemma term_add_eq {f : ℕ → ℂ} {n : ℕ} (hn : n ≠ 0) (s w : ℂ) :
    LSeries.term f (s + w) n = LSeries.term f s n * (n : ℂ) ^ (-w) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, cpow_add _ _ hn0, cpow_neg]
  ring

/-- At a real point the von Mangoldt term is the real number Λ(n) n^(−σ). -/
private lemma term_vonMangoldt_ofReal {n : ℕ} (hn : n ≠ 0) (σ : ℝ) :
    LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n =
      ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by
  rw [LSeries.term_of_ne_zero hn, ofReal_div, ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]

private lemma vonMangoldt_div_rpow_nonneg (n : ℕ) (σ : ℝ) :
    0 ≤ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) σ)

/-- |n^(−it)| = 1. -/
private lemma norm_natCast_cpow_neg_mul_I {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    ‖(n : ℂ) ^ (-((t : ℂ) * I))‖ = 1 := by
  rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
  simp

/-- The n-th term of 3 L(σ) + 4 L(σ + it) + L(σ + 2it) has nonnegative real part. -/
private lemma term_comb_nonneg (n : ℕ) (σ t : ℝ) :
    0 ≤ (3 * LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n +
      4 * LSeries.term ↗ArithmeticFunction.vonMangoldt ((σ : ℂ) + t * I) n +
      LSeries.term ↗ArithmeticFunction.vonMangoldt ((σ : ℂ) + 2 * t * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have h1 : LSeries.term ↗ArithmeticFunction.vonMangoldt ((σ : ℂ) + t * I) n =
      LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n * (n : ℂ) ^ (-((t : ℂ) * I)) :=
    term_add_eq hn _ _
  have h2 : LSeries.term ↗ArithmeticFunction.vonMangoldt ((σ : ℂ) + 2 * t * I) n =
      LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n *
        ((n : ℂ) ^ (-((t : ℂ) * I))) ^ 2 := by
    have e : (σ : ℂ) + 2 * t * I = (σ : ℂ) + ((2 : ℕ) : ℂ) * (t * I) := by
      rw [show ((2 : ℕ) : ℂ) = 2 by norm_num]
      ring
    rw [e, term_add_eq hn, show -(((2 : ℕ) : ℂ) * ((t : ℂ) * I)) = ((2 : ℕ) : ℂ) * -((t : ℂ) * I)
      by ring, cpow_nat_mul]
  have hz := norm_natCast_cpow_neg_mul_I hn t
  rw [h1, h2, term_vonMangoldt_ofReal hn σ]
  generalize (n : ℂ) ^ (-((t : ℂ) * I)) = w at hz ⊢
  have ha := vonMangoldt_div_rpow_nonneg n σ
  generalize ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ = a at ha ⊢
  have e : 3 * (a : ℂ) + 4 * ((a : ℂ) * w) + (a : ℂ) * w ^ 2 =
      (a : ℂ) * (3 + 4 * w + w ^ 2) := by ring
  rw [e, re_ofReal_mul]
  refine mul_nonneg ha ?_
  have hw : w.re * w.re + w.im * w.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hre : (3 + 4 * w + w ^ 2).re = 3 + 4 * w.re + (w.re * w.re - w.im * w.im) := by
    simp [pow_two]
  rw [hre]
  nlinarith [sq_nonneg (w.re + 1)]

/-- C30. The 3–4–1 inequality for the logarithmic derivative of ζ: for σ > 1 and real t,
`3 Re(−ζ′/ζ(σ)) + 4 Re(−ζ′/ζ(σ + it)) + Re(−ζ′/ζ(σ + 2it)) ≥ 0`. -/
theorem three_four_one_logDeriv_zeta {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re +
      4 * (-deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)).re +
      (-deriv riemannZeta ((σ : ℂ) + 2 * t * I) / riemannZeta ((σ : ℂ) + 2 * t * I)).re := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  have h2 : 1 < ((σ : ℂ) + 2 * t * I).re := by simpa using hσ
  have H := Complex.hasSum_re ((((hasSum_vonMangoldt h0).mul_left 3).add
    ((hasSum_vonMangoldt h1).mul_left 4)).add (hasSum_vonMangoldt h2))
  have key := hasSum_le (fun n => term_comb_nonneg n σ t) hasSum_zero H
  simpa only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] using key

/-- C30. −ζ′/ζ(σ) is real and nonnegative for σ > 1. -/
theorem neg_logDeriv_zeta_ofReal {σ : ℝ} (hσ : 1 < σ) :
    (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).im = 0 ∧
      0 ≤ (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  refine ⟨?_, ?_⟩
  · have H := Complex.hasSum_im (hasSum_vonMangoldt h0)
    have e : ∀ n, (LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n).im = 0 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [term_vonMangoldt_ofReal hn, ofReal_im]
    simp only [e] at H
    exact H.unique hasSum_zero
  · refine hasSum_le (fun n => ?_) hasSum_zero (Complex.hasSum_re (hasSum_vonMangoldt h0))
    show (0 : ℝ) ≤ (LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n).re
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [term_vonMangoldt_ofReal hn, ofReal_re]
      exact vonMangoldt_div_rpow_nonneg n σ

/-- C30. |ζ′/ζ(σ + it)| ≤ −ζ′/ζ(σ) for σ > 1 and real t. -/
theorem norm_logDeriv_zeta_le {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)‖ ≤
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re := by
  have h0 : 1 < (σ : ℂ).re := by simpa using hσ
  have h1 : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ
  rw [← norm_neg, ← neg_div]
  refine (hasSum_vonMangoldt h1).norm_le_of_bounded
    (Complex.hasSum_re (hasSum_vonMangoldt h0)) fun n => ?_
  show ‖LSeries.term ↗ArithmeticFunction.vonMangoldt ((σ : ℂ) + t * I) n‖ ≤
    (LSeries.term ↗ArithmeticFunction.vonMangoldt (σ : ℂ) n).re
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [term_add_eq hn, term_vonMangoldt_ofReal hn, norm_mul, norm_natCast_cpow_neg_mul_I hn,
      mul_one, ofReal_re, Complex.norm_of_nonneg (vonMangoldt_div_rpow_nonneg n σ)]

open Filter
open scoped Topology

/-- C31. Away from s = 1 and the zeros of ζ, ζ′/ζ(s) = R′(s)/R(s) − 1/(s − 1) for the entire
function R = `regularZeta` = (s − 1)ζ(s) of B4. -/
theorem logDeriv_zeta_eq_regularZeta {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    deriv riemannZeta s / riemannZeta s =
      deriv regularZeta s / regularZeta s - 1 / (s - 1) := by
  have hev : regularZeta =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz'
    exact Function.update_of_ne hz' _ _
  have hR : regularZeta s = (s - 1) * riemannZeta s := hev.eq_of_nhds
  have hd : HasDerivAt (fun z => (z - 1) * riemannZeta z)
      (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
    ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt
  have hR' : deriv regularZeta s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact hd.deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [hR', hR, eq_sub_iff_add_eq, div_add_div _ _ hz hs1,
    div_eq_div_iff (mul_ne_zero hz hs1) (mul_ne_zero hs1 hz)]
  ring

/-- C31. There is A with −ζ′/ζ(σ) ≤ 1/(σ − 1) + A for 1 < σ ≤ 2. -/
theorem neg_logDeriv_zeta_le_inv_sub_one :
    ∃ A : ℝ, ∀ σ : ℝ, 1 < σ → σ ≤ 2 →
      (-deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + A := by
  have hR0 : ∀ σ ∈ Set.Icc (1 : ℝ) 2, regularZeta (σ : ℂ) ≠ 0 := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with h | h
    · subst h
      simp [regularZeta]
    · have hs : (σ : ℂ) ≠ 1 := fun h' => h.ne' (by exact_mod_cast h')
      have hz : riemannZeta (σ : ℂ) ≠ 0 :=
        riemannZeta_ne_zero_of_one_lt_re (by simpa using h)
      rw [show regularZeta (σ : ℂ) = ((σ : ℂ) - 1) * riemannZeta σ from
        Function.update_of_ne hs _ _]
      exact mul_ne_zero (sub_ne_zero.mpr hs) hz
  have hdiff : Differentiable ℂ regularZeta := fun s =>
    (analyticAt_regularZeta s).differentiableAt
  have hcont : ContinuousOn (fun σ : ℝ => deriv regularZeta (σ : ℂ) / regularZeta (σ : ℂ))
      (Set.Icc 1 2) := by
    refine ContinuousOn.div ?_ ?_ hR0
    · exact (((hdiff.contDiff (n := 1)).continuous_deriv le_rfl).comp
        continuous_ofReal).continuousOn
    · exact (hdiff.continuous.comp continuous_ofReal).continuousOn
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨A, fun σ h1 h2 => ?_⟩
  have hs : (σ : ℂ) ≠ 1 := fun h' => h1.ne' (by exact_mod_cast h')
  have hz : riemannZeta (σ : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simpa using h1)
  have hb : ‖deriv regularZeta (σ : ℂ) / regularZeta (σ : ℂ)‖ ≤ A := hA σ ⟨h1.le, h2⟩
  have hre : (1 / ((σ : ℂ) - 1)).re = 1 / (σ - 1) := by
    rw [show (σ : ℂ) - 1 = ((σ - 1 : ℝ) : ℂ) by rw [ofReal_sub, ofReal_one],
      ← ofReal_one, ← ofReal_div, ofReal_re]
  rw [neg_div, logDeriv_zeta_eq_regularZeta hs hz, neg_sub, sub_re, hre]
  linarith [neg_le_abs (deriv regularZeta (σ : ℂ) / regularZeta (σ : ℂ)).re,
    abs_re_le_norm (deriv regularZeta (σ : ℂ) / regularZeta (σ : ℂ))]

end
end Farey
