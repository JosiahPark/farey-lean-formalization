import Farey.ZeroFree
import Farey.DirichletGRH
import Farey.DirichletGrowth

/-!
# E16 · Dirichlet L-functions right of the critical line under GRH

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. The contour shift
there uses the local formula for L′/L(s, χ) as the sum of 1/(s − ρ) over the zeros near height t
plus O(log(2 + |t|)), and the count O(log(2 + |t|)) of zeros in a window of unit height. Item E14
obtains both on 9/20 ≤ Re s ≤ 2 from Dirichlet GRH, the growth bounds of E13 and the disc lemmas
C26 and C27, without the functional equation. E14 is split into E16 (this file), E17 (Landau's
lemma at 11/20 + it), E18 (zeros in windows of unit height) and the assembly E14.

## Proved here (E16)

Let χ be a Dirichlet character modulo N ≥ 1, t real with |t| ≥ 2, s₀ = 2 + it and
ℓ = log(|t| + 2).

* `norm_LFunction_le_of_mem_ball` (unconditional): on the disc |s − s₀| < 3/2 one has
  Re s > 1/2 and |Im s| > |t| − 3/2 ≥ 1/2, so s ≠ 1, and E13 (`norm_LFunction_le`) gives
  |L(s, χ)| ≤ B = 2^ω(N) N (4|t| + 20) (`dirichletBound`), with ω(N) = `N.primeFactors.card`.
* `LFunction_ne_zero_of_mem_ball_of_grh`: under `DirichletGRH` (E12), L(s, χ) ≠ 0 on that disc.
* Let M = log(B/(2 − π²/6)) (`dirichletExponent`; M ≥ 0 by `dirichletExponent_nonneg`). Since
  |L(s₀, χ)| ≥ 2 − π²/6 (E13), |L(s, χ)| ≤ e^M |L(s₀, χ)| on the disc, and C26 gives, under
  `DirichletGRH`:
  - `norm_LFunction_ge_of_grh`: |L(σ + it, χ)| ≥ e^(−59M) for 11/20 ≤ σ ≤ 2 (C26 gives
    |L(s₀, χ)| e^(−58M), and |L(s₀, χ)| ≥ 2 − π²/6 ≥ e^(−M));
  - `norm_logDeriv_LFunction_le_of_grh`: |L′/L(σ + it, χ)| ≤ 507M for 13/20 ≤ σ ≤ 2.
* `dirichletExponent_le`: M ≤ log(10 · 2^ω(N) N/(2 − π²/6)) + ℓ, and
  `exists_bounds_right_of_grh`: under `DirichletGRH` there is A > 0, depending only on N, such
  that for every χ modulo N and every |t| ≥ 2, |L(σ + it, χ)| ≥ e^(−Aℓ) for 11/20 ≤ σ ≤ 2 and
  |L′/L(σ + it, χ)| ≤ Aℓ for 13/20 ≤ σ ≤ 2. This is the first half of item E14, with t₀ = 2.

## Not proved here

Landau's lemma at 11/20 + it (E17), the zero count in windows of unit height (E18) and the
local formula for L′/L on 9/20 ≤ Re s ≤ 2 (E14) remain open, and so do E9 and Theorem 6.1. Only
the statements with `DirichletGRH` as a hypothesis are conditional.
-/

namespace Farey
noncomputable section
open Complex Metric Set

/-- E16. B = 2^ω(N) N (4|t| + 20), a bound for |L(s, χ)| on the disc |s − (2 + it)| < 3/2. -/
def dirichletBound (N : ℕ) (t : ℝ) : ℝ := 2 ^ N.primeFactors.card * N * (4 * |t| + 20)

/-- E16. M = log(B/(2 − π²/6)) with B = `dirichletBound N t`. -/
def dirichletExponent (N : ℕ) (t : ℝ) : ℝ :=
  Real.log (dirichletBound N t / (2 - Real.pi ^ 2 / 6))

private lemma two_sub_pi_sq_le_two : 2 - Real.pi ^ 2 / 6 ≤ 2 := by
  have := sq_nonneg Real.pi
  linarith

private lemma twenty_le_dirichletBound (N : ℕ) [NeZero N] (t : ℝ) :
    20 ≤ dirichletBound N t := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hω : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
  have ht : (20 : ℝ) ≤ 4 * |t| + 20 := by linarith [abs_nonneg t]
  unfold dirichletBound
  calc (20 : ℝ) = 1 * 1 * 20 := by ring
    _ ≤ 2 ^ N.primeFactors.card * N * (4 * |t| + 20) :=
      mul_le_mul (mul_le_mul hω hN zero_le_one (by positivity)) ht (by norm_num) (by positivity)

/-- E16. The exponent M = log(B/(2 − π²/6)) is nonnegative. -/
theorem dirichletExponent_nonneg (N : ℕ) [NeZero N] (t : ℝ) : 0 ≤ dirichletExponent N t := by
  have hc := zero_lt_two_sub_pi_sq_div_six
  have hc2 := two_sub_pi_sq_le_two
  have hB := twenty_le_dirichletBound N t
  unfold dirichletExponent
  apply Real.log_nonneg
  rw [le_div_iff₀ hc]
  linarith

/-- e^(−M) = (2 − π²/6)/B ≤ 2 − π²/6. -/
private lemma exp_neg_dirichletExponent_le (N : ℕ) [NeZero N] (t : ℝ) :
    Real.exp (-dirichletExponent N t) ≤ 2 - Real.pi ^ 2 / 6 := by
  have hc := zero_lt_two_sub_pi_sq_div_six
  have hB := twenty_le_dirichletBound N t
  have hBpos : 0 < dirichletBound N t := by linarith
  unfold dirichletExponent
  rw [Real.exp_neg, Real.exp_log (div_pos hBpos hc), inv_div, div_le_iff₀ hBpos]
  nlinarith

/-- Points of the disc |s − (2 + it)| < 3/2 for |t| ≥ 2. -/
private lemma mem_ball_facts {t : ℝ} (ht : 2 ≤ |t|) {s : ℂ}
    (hs : s ∈ ball ((2 : ℂ) + t * I) (3 / 2)) :
    1 / 2 < s.re ∧ s ≠ 1 ∧ ‖s‖ ≤ |t| + 5 ∧ 1 / 2 ≤ ‖s - 1‖ := by
  rw [mem_ball, dist_eq_norm] at hs
  have hre : (s - (2 + t * I)).re = s.re - 2 := by simp
  have him : (s - (2 + t * I)).im = s.im - t := by simp
  have h1 := Complex.abs_re_le_norm (s - (2 + t * I))
  have h2 := Complex.abs_im_le_norm (s - (2 + t * I))
  rw [hre] at h1
  rw [him] at h2
  have hre1 : |s.re - 2| < 3 / 2 := lt_of_le_of_lt h1 hs
  have him1 : |s.im - t| < 3 / 2 := lt_of_le_of_lt h2 hs
  obtain ⟨hre2, hre3⟩ := abs_lt.mp hre1
  have hims : |t| - |s.im| < 3 / 2 := by
    have h := abs_sub_abs_le_abs_sub t s.im
    rw [abs_sub_comm t s.im] at h
    linarith
  have hims2 : |s.im| - |t| < 3 / 2 := lt_of_le_of_lt (abs_sub_abs_le_abs_sub s.im t) him1
  have hres : |s.re| ≤ 7 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hn := Complex.norm_le_abs_re_add_abs_im s
  have hsub : |s.im| ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rwa [Complex.sub_im, Complex.one_im, sub_zero] at h
  refine ⟨by linarith, fun h1 => ?_, by linarith, by linarith⟩
  rw [h1, Complex.one_im, abs_zero] at hims
  linarith

/-- E16. For |t| ≥ 2 and |s − (2 + it)| < 3/2, |L(s, χ)| ≤ 2^ω(N) N (4|t| + 20). -/
theorem norm_LFunction_le_of_mem_ball {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {t : ℝ} (ht : 2 ≤ |t|) {s : ℂ} (hs : s ∈ ball ((2 : ℂ) + t * I) (3 / 2)) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ dirichletBound N t := by
  obtain ⟨hre, hs1, hn, hsub⟩ := mem_ball_facts ht hs
  have hre0 : 0 < s.re := by linarith
  have hsub0 : 0 < ‖s - 1‖ := by linarith
  have ht5 : (0 : ℝ) ≤ |t| + 5 := by positivity
  have h1 : ‖s‖ / ‖s - 1‖ ≤ 2 * (|t| + 5) := by
    rw [div_le_iff₀ hsub0]
    nlinarith [mul_nonneg ht5 (by linarith : (0 : ℝ) ≤ ‖s - 1‖ - 1 / 2)]
  have h2 : ‖s‖ / s.re ≤ 2 * (|t| + 5) := by
    rw [div_le_iff₀ hre0]
    nlinarith [mul_nonneg ht5 (by linarith : (0 : ℝ) ≤ s.re - 1 / 2)]
  calc ‖DirichletCharacter.LFunction χ s‖
      ≤ 2 ^ N.primeFactors.card * N * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) :=
        norm_LFunction_le χ hre0 hs1
    _ ≤ 2 ^ N.primeFactors.card * N * (4 * |t| + 20) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = dirichletBound N t := rfl

/-- E16. Under Dirichlet GRH, L(s, χ) ≠ 0 for |s − (2 + it)| < 3/2 and |t| ≥ 2. -/
theorem LFunction_ne_zero_of_mem_ball_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 2 ≤ |t|) {s : ℂ}
    (hs : s ∈ ball ((2 : ℂ) + t * I) (3 / 2)) : DirichletCharacter.LFunction χ s ≠ 0 := by
  obtain ⟨hre, hs1, -, -⟩ := mem_ball_facts ht hs
  exact LFunction_ne_zero_of_grh hGRH χ hre (Or.inr hs1)

/-- The hypotheses of C26 for L(s, χ) on the disc |s − (2 + it)| < 3/2. -/
private lemma disc_hyps {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {t : ℝ}
    (ht : 2 ≤ |t|) :
    DifferentiableOn ℂ (DirichletCharacter.LFunction χ) (ball ((2 : ℂ) + t * I) (3 / 2)) ∧
      ∀ s ∈ ball ((2 : ℂ) + t * I) (3 / 2), ‖DirichletCharacter.LFunction χ s‖ ≤
        Real.exp (dirichletExponent N t) *
          ‖DirichletCharacter.LFunction χ ((2 : ℂ) + t * I)‖ := by
  have hc := zero_lt_two_sub_pi_sq_div_six
  have hB := twenty_le_dirichletBound N t
  have hBpos : 0 < dirichletBound N t := by linarith
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨-, hs1, -, -⟩ := mem_ball_facts ht hs
    exact (analyticAt_LFunction χ (Or.inr hs1)).differentiableAt.differentiableWithinAt
  · have h0 : 2 - Real.pi ^ 2 / 6 ≤ ‖DirichletCharacter.LFunction χ ((2 : ℂ) + t * I)‖ :=
      two_sub_le_norm_LFunction_of_two_le_re χ (by simp)
    rw [dirichletExponent, Real.exp_log (div_pos hBpos hc)]
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ dirichletBound N t :=
          norm_LFunction_le_of_mem_ball χ ht hs
      _ = dirichletBound N t / (2 - Real.pi ^ 2 / 6) * (2 - Real.pi ^ 2 / 6) :=
          (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ dirichletBound N t / (2 - Real.pi ^ 2 / 6) *
            ‖DirichletCharacter.LFunction χ ((2 : ℂ) + t * I)‖ :=
          mul_le_mul_of_nonneg_left h0 (div_pos hBpos hc).le

private lemma norm_sub_center {σ : ℝ} (t : ℝ) (hσ : σ ≤ 2) :
    ‖(σ : ℂ) + t * I - ((2 : ℂ) + t * I)‖ = 2 - σ := by
  have h : (σ : ℂ) + t * I - ((2 : ℂ) + t * I) = ((σ - 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
  ring

/-- E16. Under Dirichlet GRH, for |t| ≥ 2 and 11/20 ≤ σ ≤ 2,
|L(σ + it, χ)| ≥ e^(−59M) with M = `dirichletExponent N t`. -/
theorem norm_LFunction_ge_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 2 ≤ |t|) {σ : ℝ} (hσ1 : 11 / 20 ≤ σ)
    (hσ2 : σ ≤ 2) :
    Real.exp (-(59 * dirichletExponent N t)) ≤
      ‖DirichletCharacter.LFunction χ ((σ : ℂ) + t * I)‖ := by
  obtain ⟨hd, hM⟩ := disc_hyps χ ht
  have hρ := norm_sub_center t hσ2
  have hs : (σ : ℂ) + t * I ∈ ball ((2 : ℂ) + t * I) (3 / 2) := by
    rw [mem_ball, dist_eq_norm, hρ]
    linarith
  have h := norm_ge_of_zeroFree hd
    (fun s hs => LFunction_ne_zero_of_mem_ball_of_grh hGRH χ ht hs) hM hs
  rw [hρ] at h
  have hM0 := dirichletExponent_nonneg N t
  have he := exp_neg_dirichletExponent_le N t
  have h0 : 2 - Real.pi ^ 2 / 6 ≤ ‖DirichletCharacter.LFunction χ ((2 : ℂ) + t * I)‖ :=
    two_sub_le_norm_LFunction_of_two_le_re χ (by simp)
  have hk : 2 * dirichletExponent N t * (2 - σ) / (3 / 2 - (2 - σ)) ≤
      58 * dirichletExponent N t := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hM0 (sub_nonneg.mpr hσ1)]
  calc Real.exp (-(59 * dirichletExponent N t))
      = Real.exp (-dirichletExponent N t) * Real.exp (-(58 * dirichletExponent N t)) := by
        rw [← Real.exp_add]
        congr 1
        ring
    _ ≤ ‖DirichletCharacter.LFunction χ ((2 : ℂ) + t * I)‖ *
          Real.exp (-(2 * dirichletExponent N t * (2 - σ) / (3 / 2 - (2 - σ)))) :=
        mul_le_mul (he.trans h0) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
          (norm_nonneg _)
    _ ≤ _ := h

/-- E16. Under Dirichlet GRH, for |t| ≥ 2 and 13/20 ≤ σ ≤ 2,
|L′/L(σ + it, χ)| ≤ 507M with M = `dirichletExponent N t`. -/
theorem norm_logDeriv_LFunction_le_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 2 ≤ |t|) {σ : ℝ} (hσ1 : 13 / 20 ≤ σ)
    (hσ2 : σ ≤ 2) :
    ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((σ : ℂ) + t * I)‖ ≤ 507 * dirichletExponent N t := by
  obtain ⟨hd, hM⟩ := disc_hyps χ ht
  have hρ := norm_sub_center t hσ2
  have hs : (σ : ℂ) + t * I ∈ ball ((2 : ℂ) + t * I) (3 / 2) := by
    rw [mem_ball, dist_eq_norm, hρ]
    linarith
  have h := norm_logDeriv_le_of_zeroFree_of_mem_ball hd
    (fun s hs => LFunction_ne_zero_of_mem_ball_of_grh hGRH χ ht hs) hM hs
  rw [hρ] at h
  refine h.trans ?_
  have hM0 := dirichletExponent_nonneg N t
  have hpos : (0 : ℝ) < (3 / 2 - (2 - σ)) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg hM0 (sq_nonneg (σ - 13 / 20)), mul_nonneg hM0 (sub_nonneg.mpr hσ1)]

private lemma one_le_log_abs_add_two {t : ℝ} (ht : 2 ≤ |t|) : 1 ≤ Real.log (|t| + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h := Real.exp_one_lt_d9
  norm_num at h
  linarith

/-- E16. M ≤ log(10 · 2^ω(N) N/(2 − π²/6)) + log(|t| + 2). -/
theorem dirichletExponent_le (N : ℕ) [NeZero N] (t : ℝ) :
    dirichletExponent N t ≤
      Real.log (10 * 2 ^ N.primeFactors.card * N / (2 - Real.pi ^ 2 / 6)) +
        Real.log (|t| + 2) := by
  have hc := zero_lt_two_sub_pi_sq_div_six
  have hB := twenty_le_dirichletBound N t
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hP : (0 : ℝ) ≤ 2 ^ N.primeFactors.card * N := by positivity
  have hK : 0 < 10 * 2 ^ N.primeFactors.card * N / (2 - Real.pi ^ 2 / 6) :=
    div_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (by linarith)) hc
  have ht : 0 < |t| + 2 := by positivity
  rw [← Real.log_mul hK.ne' ht.ne', dirichletExponent]
  apply Real.log_le_log (div_pos (by linarith) hc)
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc]
  unfold dirichletBound
  nlinarith [mul_nonneg hP (abs_nonneg t)]

private lemma exists_exponent_le (N : ℕ) [NeZero N] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 2 ≤ |t| →
      dirichletExponent N t ≤ (K + 1) * Real.log (|t| + 2) := by
  have hc := zero_lt_two_sub_pi_sq_div_six
  have hc2 := two_sub_pi_sq_le_two
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hω : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
  have hK0 : 0 ≤ Real.log (10 * 2 ^ N.primeFactors.card * N / (2 - Real.pi ^ 2 / 6)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hc]
    nlinarith [mul_le_mul hω hN zero_le_one (by positivity)]
  refine ⟨_, hK0, fun t ht => ?_⟩
  have h1 := dirichletExponent_le N t
  have h2 := one_le_log_abs_add_two ht
  nlinarith [mul_nonneg hK0 (sub_nonneg.mpr h2)]

/-- E16. Under Dirichlet GRH there is A > 0, depending only on N, such that for every character
χ modulo N, every |t| ≥ 2 and ℓ = log(|t| + 2): |L(σ + it, χ)| ≥ e^(−Aℓ) for 11/20 ≤ σ ≤ 2 and
|L′/L(σ + it, χ)| ≤ Aℓ for 13/20 ≤ σ ≤ 2. -/
theorem exists_bounds_right_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ A : ℝ, 0 < A ∧ ∀ (χ : DirichletCharacter ℂ N) (t : ℝ), 2 ≤ |t| →
      (∀ σ : ℝ, 11 / 20 ≤ σ → σ ≤ 2 →
        Real.exp (-(A * Real.log (|t| + 2))) ≤
          ‖DirichletCharacter.LFunction χ ((σ : ℂ) + t * I)‖) ∧
      (∀ σ : ℝ, 13 / 20 ≤ σ → σ ≤ 2 →
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) /
            DirichletCharacter.LFunction χ ((σ : ℂ) + t * I)‖ ≤
          A * Real.log (|t| + 2)) := by
  obtain ⟨K, hK0, hMK⟩ := exists_exponent_le N
  refine ⟨507 * (K + 1), by linarith, fun χ t ht => ⟨fun σ h1 h2 => ?_, fun σ h1 h2 => ?_⟩⟩
  · have hMl := hMK t ht
    have hM0 := dirichletExponent_nonneg N t
    refine (Real.exp_le_exp.mpr ?_).trans (norm_LFunction_ge_of_grh hGRH χ ht h1 h2)
    nlinarith
  · have hMl := hMK t ht
    refine (norm_logDeriv_LFunction_le_of_grh hGRH χ ht h1 h2).trans ?_
    nlinarith

end

end Farey
