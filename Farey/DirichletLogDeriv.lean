import Farey.ZeroFree
import Farey.DirichletGRH
import Farey.DirichletGrowth

/-!
# E14, E16, E17, E18 · Dirichlet L-functions right of the critical line under GRH

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. The contour shift
there uses the local formula for L′/L(s, χ) as the sum of 1/(s − ρ) over the zeros near height t
plus O(log(2 + |t|)), and the count O(log(2 + |t|)) of zeros in a window of unit height. Item E14
obtains both on 9/20 ≤ Re s ≤ 2 from Dirichlet GRH, the growth bounds of E13 and the disc lemmas
C26 and C27, without the functional equation. E14 is split into E16, E17 (Landau's lemma at
11/20 + it), E18 (zeros in windows of unit height) and the assembly E14, all in this file.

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

## Proved here (E17)

Let s₁ = 11/20 + it with |t| ≥ 2 and M = `dirichletExponent N t` as above.

* `norm_LFunction_le_of_mem_closedBall_landau` (unconditional): on the closed disc
  |s − s₁| ≤ 2/5 one has Re s ≥ 3/20, |s| ≤ |t| + 2 and |s − 1| ≥ |Im s| ≥ 8/5, so s ≠ 1 and E13
  gives |L(s, χ)| ≤ 2B with B = `dirichletBound N t`.
* Since 2 − π²/6 ≤ 1/2 (π > 3), 2B ≤ e^M; with |L(s₁, χ)| ≥ e^(−59M) (E16 at σ = 11/20, under
  `DirichletGRH`) this gives |L(s, χ)| ≤ e^(60M) |L(s₁, χ)| on that disc.
* `landau_LFunction_of_grh`: C27 (`landau_zeros`) with r = 2/5 and exponent 60M lists the zeros
  of L(s, χ) in |s − s₁| ≤ 1/5 with multiplicity as z : Fin n → ℂ, with n log 2 ≤ 60M, hence
  n ≤ 120M (log 2 > 1/2), and |L′/L(s, χ) − ∑ 1/(s − zᵢ)| ≤ 48 · 60M/(2/5) = 7200M for
  |s − s₁| ≤ 1/10 with L(s, χ) ≠ 0.
* `landau_LFunction_finset_of_grh`: the same with the zeros as a finite set Z, exactly the zeros
  of L(s, χ) in |s − s₁| ≤ 1/5 (their orders are finite by E12), the sum written as
  ∑_{ρ ∈ Z} m_ρ/(s − ρ) with m_ρ = `analyticOrderNatAt`, and the count in the form needed for E18:
  every finite subset S of that disc has ∑_{ρ ∈ S} m_ρ ≤ 120M.
* `exists_landau_of_grh`: there is A > 0, depending only on N, with ∑_{ρ ∈ S} m_ρ ≤ Aℓ and
  |L′/L(s, χ) − ∑_{ρ ∈ Z} m_ρ/(s − ρ)| ≤ Aℓ (ℓ = log(|t| + 2)) for every χ modulo N and
  every |t| ≥ 2. This is item E17 as stated, with the explicit constants 120 and 7200 above.

## Proved here (E18)

Let χ be a Dirichlet character modulo N ≥ 1 and ℓ = log(|t| + 2).

* `finite_zeros_window` (unconditional, every real t): the zeros ρ of L(s, χ) with
  0 < Re ρ < 1 and |Im ρ − t| ≤ 1 form a finite set, since apart from ρ = 1 they are zeros
  s ≠ 1 in the compact disc |s − (11/20 + it)| ≤ 2 (E12, `finite_zeros_LFunction`).
* `exists_zero_count_window_of_grh`: under `DirichletGRH` there is A > 0, depending only on N,
  such that for every χ modulo N and every |t| ≥ 3, every finite set S of such zeros has
  ∑_{ρ ∈ S} m_ρ ≤ Aℓ (m_ρ = `analyticOrderNatAt`). Proof: each such ρ has Re ρ = 1/2, and with
  k = round(10(Im ρ − t)) one has |k| ≤ 10 and |Im ρ − (t + k/10)| ≤ 1/20, so ρ lies in the disc
  |s − (11/20 + i(t + k/10))| ≤ 1/5 of E17 (|t + k/10| ≥ 2); splitting S by k, each of the 21
  pieces carries at most A₁ log(|t + k/10| + 2) ≤ 2A₁ℓ zeros with multiplicity
  (`exists_landau_of_grh`), so A = 42A₁.
* `exists_zeros_window_of_grh`: under `DirichletGRH`, with the same A, for every χ modulo N and
  every |t| ≥ 3 the set Z of these zeros is a Finset, all its points have Re ρ = 1/2, and both
  ∑_{ρ ∈ Z} m_ρ and the number #Z of distinct zeros are at most Aℓ (m_ρ ≥ 1 by E12). This is
  item E18 as stated.

## Proved here (E14, the assembly)

Let χ be a Dirichlet character modulo N ≥ 1, |t| ≥ 3, ℓ = log(|t| + 2), Z the finite set of
zeros ρ of L(s, χ) with 0 < Re ρ < 1 and |Im ρ − t| ≤ 1 (E18) and m_ρ = `analyticOrderNatAt`.

* `exists_local_formula_of_grh`: under `DirichletGRH` there is A > 0, depending only on N, such
  that for every χ modulo N and every |t| ≥ 3: all ρ ∈ Z have Re ρ = 1/2,
  ∑_{ρ ∈ Z} m_ρ ≤ Aℓ, and for 9/20 ≤ σ ≤ 2 with L(σ + it, χ) ≠ 0,
  |L′/L(σ + it, χ) − ∑_{ρ ∈ Z} m_ρ/(σ + it − ρ)| ≤ Aℓ. Proof: for σ ≤ 13/20 the point
  s = σ + it lies in the disc |s − (11/20 + it)| ≤ 1/10, so E17 gives the formula with the zeros
  Z₁ of the 1/5-disc; Z₁ ⊆ Z, and a zero of Z outside the 1/5-disc has |s − ρ| ≥ 1/10, so the
  remaining terms add at most 10 ∑ m_ρ ≤ 10A₃ℓ (E18). For σ ≥ 13/20, |L′/L(s, χ)| ≤ A₂ℓ (E16) and
  |s − ρ| ≥ σ − 1/2 ≥ 3/20 for every ρ ∈ Z, so the zero sum is at most (20/3)A₃ℓ. The constant
  is A = A₁ + A₂ + 10A₃ with A₁, A₂, A₃ from E17, E16, E18. This is item E14: the paper's local
  formula with the range 1/4 ≤ σ ≤ 2 replaced by 9/20 ≤ σ ≤ 2 and t₀ = 3.
* `exists_logDeriv_bound_of_grh`: under `DirichletGRH` there is A > 0, depending only on N, such
  that if 0 < δ ≤ 1 and every zero ρ ∈ Z has |Im ρ − t| ≥ δ, then L(σ + it, χ) ≠ 0 and
  |L′/L(σ + it, χ)| ≤ Aℓ/δ for 9/20 ≤ σ ≤ 2. This is the form used on the horizontal segments
  of the contour shift in E9 (heights T with distance ≫ 1/log T from every zero ordinate).

## Not proved here

E9 (the contour shift and the zero sum (6.8)) and Theorem 6.1 remain open. The paper's local
formula on 1/4 ≤ σ < 9/20, which needs the functional equation, is not proved here. Only the
statements with `DirichletGRH` as a hypothesis are conditional.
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

/-! ## E17 · Landau's lemma at 11/20 + it -/

/-- Points of the closed disc |s − (11/20 + it)| ≤ 2/5 for |t| ≥ 2. -/
private lemma mem_closedBall_landau {t : ℝ} (ht : 2 ≤ |t|) {s : ℂ}
    (hs : s ∈ closedBall ((11 / 20 : ℂ) + t * I) (2 / 5)) :
    3 / 20 ≤ s.re ∧ s ≠ 1 ∧ ‖s‖ ≤ |t| + 2 ∧ 1 ≤ ‖s - 1‖ := by
  rw [mem_closedBall, dist_eq_norm] at hs
  have hre : (s - ((11 / 20 : ℂ) + t * I)).re = s.re - 11 / 20 := by simp
  have him : (s - ((11 / 20 : ℂ) + t * I)).im = s.im - t := by simp
  have h1 := Complex.abs_re_le_norm (s - ((11 / 20 : ℂ) + t * I))
  have h2 := Complex.abs_im_le_norm (s - ((11 / 20 : ℂ) + t * I))
  rw [hre] at h1
  rw [him] at h2
  have hre1 : |s.re - 11 / 20| ≤ 2 / 5 := h1.trans hs
  have him1 : |s.im - t| ≤ 2 / 5 := h2.trans hs
  obtain ⟨hre2, hre3⟩ := abs_le.mp hre1
  have hims : |t| - |s.im| ≤ 2 / 5 := by
    have h := abs_sub_abs_le_abs_sub t s.im
    rw [abs_sub_comm t s.im] at h
    linarith
  have hims2 : |s.im| - |t| ≤ 2 / 5 := (abs_sub_abs_le_abs_sub s.im t).trans him1
  have hres : |s.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hn := Complex.norm_le_abs_re_add_abs_im s
  have hsub : |s.im| ≤ ‖s - 1‖ := by
    have h := Complex.abs_im_le_norm (s - 1)
    rwa [Complex.sub_im, Complex.one_im, sub_zero] at h
  refine ⟨by linarith, fun heq => ?_, by linarith, by linarith⟩
  rw [heq, Complex.one_im, abs_zero] at hims
  linarith

/-- E17. For |t| ≥ 2 and |s − (11/20 + it)| ≤ 2/5, |L(s, χ)| ≤ 2B with
B = `dirichletBound N t` (unconditional). -/
theorem norm_LFunction_le_of_mem_closedBall_landau {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 2 ≤ |t|) {s : ℂ}
    (hs : s ∈ closedBall ((11 / 20 : ℂ) + t * I) (2 / 5)) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 2 * dirichletBound N t := by
  obtain ⟨hre, hs1, hn, hsub⟩ := mem_closedBall_landau ht hs
  have hre0 : 0 < s.re := by linarith
  have hsub0 : 0 < ‖s - 1‖ := by linarith
  have ht2 : (0 : ℝ) ≤ |t| + 2 := by positivity
  have hn0 := norm_nonneg s
  have h1 : ‖s‖ / ‖s - 1‖ ≤ |t| + 2 := by
    rw [div_le_iff₀ hsub0]
    nlinarith [mul_nonneg ht2 (sub_nonneg.mpr hsub)]
  have h2 : ‖s‖ / s.re ≤ 7 * (|t| + 2) := by
    rw [div_le_iff₀ hre0]
    nlinarith [mul_nonneg ht2 (sub_nonneg.mpr hre)]
  calc ‖DirichletCharacter.LFunction χ s‖
      ≤ 2 ^ N.primeFactors.card * N * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) :=
        norm_LFunction_le χ hre0 hs1
    _ ≤ 2 ^ N.primeFactors.card * N * (2 * (4 * |t| + 20)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * dirichletBound N t := by
        unfold dirichletBound
        ring

/-- 2B ≤ e^M: e^M = B/(2 − π²/6), and 2 − π²/6 ≤ 1/2 since π > 3. -/
private lemma two_mul_dirichletBound_le (N : ℕ) [NeZero N] (t : ℝ) :
    2 * dirichletBound N t ≤ Real.exp (dirichletExponent N t) := by
  have hc := zero_lt_two_sub_pi_sq_div_six
  have hB := twenty_le_dirichletBound N t
  have hBpos : 0 < dirichletBound N t := by linarith
  have hpi := Real.pi_gt_three
  have hc2 : 2 - Real.pi ^ 2 / 6 ≤ 1 / 2 := by nlinarith
  rw [dirichletExponent, Real.exp_log (div_pos hBpos hc), le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_left hc2 hBpos.le]

/-- The hypotheses of C27 for L(s, χ) on the closed disc |s − (11/20 + it)| ≤ 2/5 under GRH:
holomorphy, L(11/20 + it, χ) ≠ 0 and |L(s, χ)| ≤ e^(60M) |L(11/20 + it, χ)|. -/
private lemma landau_hyps (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 2 ≤ |t|) :
    DifferentiableOn ℂ (DirichletCharacter.LFunction χ)
        (closedBall ((11 / 20 : ℂ) + t * I) (2 / 5)) ∧
      DirichletCharacter.LFunction χ ((11 / 20 : ℂ) + t * I) ≠ 0 ∧
      ∀ s ∈ closedBall ((11 / 20 : ℂ) + t * I) (2 / 5), ‖DirichletCharacter.LFunction χ s‖ ≤
        Real.exp (60 * dirichletExponent N t) *
          ‖DirichletCharacter.LFunction χ ((11 / 20 : ℂ) + t * I)‖ := by
  have hlow : Real.exp (-(59 * dirichletExponent N t)) ≤
      ‖DirichletCharacter.LFunction χ ((11 / 20 : ℂ) + t * I)‖ := by
    have h := norm_LFunction_ge_of_grh hGRH χ ht (σ := 11 / 20) le_rfl (by norm_num)
    have e : (((11 / 20 : ℝ)) : ℂ) + t * I = (11 / 20 : ℂ) + t * I := by norm_num
    rw [e] at h
    exact h
  refine ⟨fun s hs => ?_, fun h0 => ?_, fun s hs => ?_⟩
  · obtain ⟨-, hs1, -, -⟩ := mem_closedBall_landau ht hs
    exact (analyticAt_LFunction χ (Or.inr hs1)).differentiableAt.differentiableWithinAt
  · rw [h0, norm_zero] at hlow
    linarith [Real.exp_pos (-(59 * dirichletExponent N t))]
  · calc ‖DirichletCharacter.LFunction χ s‖ ≤ 2 * dirichletBound N t :=
          norm_LFunction_le_of_mem_closedBall_landau χ ht hs
      _ ≤ Real.exp (dirichletExponent N t) := two_mul_dirichletBound_le N t
      _ = Real.exp (60 * dirichletExponent N t) * Real.exp (-(59 * dirichletExponent N t)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (60 * dirichletExponent N t) *
            ‖DirichletCharacter.LFunction χ ((11 / 20 : ℂ) + t * I)‖ :=
          mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le

/-- E17. Landau's lemma at 11/20 + it under Dirichlet GRH. For |t| ≥ 2 and
M = `dirichletExponent N t`, the list z : Fin n → ℂ of zeros of L(s, χ) in
|s − (11/20 + it)| ≤ 1/5, with multiplicity (`analyticOrderNatAt`), has n ≤ 120M, and
|L′/L(s, χ) − ∑ 1/(s − zᵢ)| ≤ 7200M for |s − (11/20 + it)| ≤ 1/10 with L(s, χ) ≠ 0. -/
theorem landau_LFunction_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 2 ≤ |t|) :
    ∃ (n : ℕ) (z : Fin n → ℂ), (∀ i, z i ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 5)) ∧
      (∀ ρ ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 5),
        analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
          (Finset.univ.filter fun i => z i = ρ).card) ∧
      (n : ℝ) ≤ 120 * dirichletExponent N t ∧
      ∀ s ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 10),
        DirichletCharacter.LFunction χ s ≠ 0 →
        ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
            ∑ i, 1 / (s - z i)‖ ≤ 7200 * dirichletExponent N t := by
  obtain ⟨hd, h0, hM⟩ := landau_hyps hGRH χ ht
  obtain ⟨n, z, hz, hord, hn, -, hlog⟩ :=
    landau_zeros (by norm_num : (0 : ℝ) < 2 / 5) hd h0 hM
  have e1 : (2 / 5 : ℝ) / 2 = 1 / 5 := by norm_num
  have e2 : (2 / 5 : ℝ) / 4 = 1 / 10 := by norm_num
  rw [e1] at hz hord
  rw [e2] at hlog
  have hl : (1 / 2 : ℝ) < Real.log 2 := Real.log_two_gt_d9.trans_le' (by norm_num)
  have hM0 := dirichletExponent_nonneg N t
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine ⟨n, z, hz, hord, ?_, fun s hs hfs => ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl.le hn0]
  · refine (hlog s hs hfs).trans (le_of_eq ?_)
    ring

/-- E17. The same under Dirichlet GRH, with the zeros as a finite set. For |t| ≥ 2 and
M = `dirichletExponent N t` there is a finite set Z, exactly the zeros of L(s, χ) in
|s − (11/20 + it)| ≤ 1/5, such that every finite subset S of that disc carries at most 120M
zeros counted with multiplicity m_ρ = `analyticOrderNatAt`, and
|L′/L(s, χ) − ∑_{ρ ∈ Z} m_ρ/(s − ρ)| ≤ 7200M for |s − (11/20 + it)| ≤ 1/10 with
L(s, χ) ≠ 0. -/
theorem landau_LFunction_finset_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {t : ℝ} (ht : 2 ≤ |t|) :
    ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 5) ∧
        DirichletCharacter.LFunction χ ρ = 0) ∧
      (∀ S : Finset ℂ, (∀ ρ ∈ S, ρ ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 5)) →
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
          120 * dirichletExponent N t) ∧
      ∀ s ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 10),
        DirichletCharacter.LFunction χ s ≠ 0 →
        ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
            ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
          7200 * dirichletExponent N t := by
  obtain ⟨n, z, hz, hord, hn, hlog⟩ := landau_LFunction_of_grh hGRH χ ht
  refine ⟨Finset.univ.image z, fun ρ => ?_, fun S hS => ?_, fun s hs hfs => ?_⟩
  · constructor
    · intro hρ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hρ
      refine ⟨hz i, ?_⟩
      apply apply_eq_zero_of_analyticOrderNatAt_ne_zero
      rw [hord (z i) (hz i)]
      exact Finset.card_ne_zero.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    · rintro ⟨hρ, h0⟩
      obtain ⟨-, hρ1, -, -⟩ :=
        mem_closedBall_landau ht (closedBall_subset_closedBall (by norm_num) hρ)
      have hA := analyticAt_LFunction χ (Or.inr hρ1)
      have htop := analyticOrderAt_LFunction_ne_top χ (Or.inr hρ1)
      have hne : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
        hA.analyticOrderAt_ne_zero.mpr h0
      have hnat : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
        intro h
        rcases ENat.toNat_eq_zero.mp h with h' | h'
        · exact hne h'
        · exact htop h'
      rw [hord ρ hρ] at hnat
      obtain ⟨i, hi⟩ := Finset.card_ne_zero.mp hnat
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  · have h1 : ∑ ρ ∈ S, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≤ n := by
      rw [Finset.sum_congr rfl fun ρ hρ => hord ρ (hS ρ hρ),
        Finset.sum_card_fiberwise_eq_card_filter]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤ n := by
      exact_mod_cast h1
    linarith
  · have hsum : ∑ i, 1 / (s - z i) = ∑ ρ ∈ Finset.univ.image z,
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ) := by
      rw [Finset.sum_comp (fun ρ => 1 / (s - ρ)) z]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hρ
      rw [hord (z i) (hz i)]
      simp only [nsmul_eq_mul, mul_one_div]
    rw [← hsum]
    exact hlog s hs hfs

/-- E17. Under Dirichlet GRH there is A > 0, depending only on N, such that for every character
χ modulo N, every |t| ≥ 2 and ℓ = log(|t| + 2), with Z the finite set of zeros of L(s, χ) in
|s − (11/20 + it)| ≤ 1/5 and m_ρ = `analyticOrderNatAt`: every finite subset of that disc
carries at most Aℓ zeros counted with multiplicity, and
|L′/L(s, χ) − ∑_{ρ ∈ Z} m_ρ/(s − ρ)| ≤ Aℓ for |s − (11/20 + it)| ≤ 1/10 with L(s, χ) ≠ 0. -/
theorem exists_landau_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ A : ℝ, 0 < A ∧ ∀ (χ : DirichletCharacter ℂ N) (t : ℝ), 2 ≤ |t| →
      ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ ρ ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 5) ∧
          DirichletCharacter.LFunction χ ρ = 0) ∧
        (∀ S : Finset ℂ, (∀ ρ ∈ S, ρ ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 5)) →
          (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
            A * Real.log (|t| + 2)) ∧
        ∀ s ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 10),
          DirichletCharacter.LFunction χ s ≠ 0 →
          ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s -
              ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
            A * Real.log (|t| + 2) := by
  obtain ⟨K, hK0, hMK⟩ := exists_exponent_le N
  refine ⟨7200 * (K + 1), by linarith, fun χ t ht => ?_⟩
  obtain ⟨Z, hZ, hS, hlog⟩ := landau_LFunction_finset_of_grh hGRH χ ht
  have hMl := hMK t ht
  have hM0 := dirichletExponent_nonneg N t
  exact ⟨Z, hZ, fun S hS' => (hS S hS').trans (by nlinarith),
    fun s hs hfs => (hlog s hs hfs).trans (by nlinarith)⟩

/-! ## E18 · Zeros in windows of unit height -/

/-- E18. The zeros ρ of L(s, χ) with 0 < Re ρ < 1 and |Im ρ − t| ≤ 1 form a finite set, for
every real t (unconditional): apart from ρ = 1 they are zeros s ≠ 1 in the compact disc
|s − (11/20 + it)| ≤ 2, and there are finitely many of those (E12, `finite_zeros_LFunction`). -/
theorem finite_zeros_window {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    {ρ : ℂ | 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧
      DirichletCharacter.LFunction χ ρ = 0}.Finite := by
  refine ((finite_zeros_LFunction χ (isCompact_closedBall ((11 / 20 : ℂ) + t * I) 2)).union
    (Set.finite_singleton 1)).subset ?_
  intro ρ hρ
  obtain ⟨h0, h1, him, hz⟩ := hρ
  by_cases hρ1 : ρ = 1
  · exact Set.mem_union_right _ (Set.mem_singleton_iff.mpr hρ1)
  · refine Set.mem_union_left _ ⟨?_, hρ1, hz⟩
    rw [mem_closedBall, dist_eq_norm]
    have hre : (ρ - ((11 / 20 : ℂ) + t * I)).re = ρ.re - 11 / 20 := by simp
    have him' : (ρ - ((11 / 20 : ℂ) + t * I)).im = ρ.im - t := by simp
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [hre, him']
    have h2 : |ρ.re - 11 / 20| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- For |γ − t| ≤ 1 the integer k = round(10(γ − t)) has −10 ≤ k ≤ 10 and
|γ − (t + k/10)| ≤ 1/20. -/
private lemma round_window {γ t : ℝ} (h : |γ - t| ≤ 1) :
    round (10 * (γ - t)) ∈ Finset.Icc (-10 : ℤ) 10 ∧
      |γ - (t + (round (10 * (γ - t)) : ℝ) / 10)| ≤ 1 / 20 := by
  have hr := abs_sub_round (10 * (γ - t))
  obtain ⟨h1, h2⟩ := abs_le.mp h
  obtain ⟨h3, h4⟩ := abs_le.mp hr
  set k := round (10 * (γ - t))
  have hk1 : (k : ℝ) < 11 := by linarith
  have hk2 : (-11 : ℝ) < k := by linarith
  have hk1' : k < 11 := by exact_mod_cast hk1
  have hk2' : -11 < k := by exact_mod_cast hk2
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- A point ρ with Re ρ = 1/2 and |Im ρ − u| ≤ 1/20 lies in the disc |s − (11/20 + iu)| ≤ 1/5. -/
private lemma mem_closedBall_of_re_eq_half {ρ : ℂ} {u : ℝ} (hre : ρ.re = 1 / 2)
    (him : |ρ.im - u| ≤ 1 / 20) : ρ ∈ closedBall ((11 / 20 : ℂ) + u * I) (1 / 5) := by
  rw [mem_closedBall, dist_eq_norm]
  have h1 : (ρ - ((11 / 20 : ℂ) + u * I)).re = ρ.re - 11 / 20 := by simp
  have h2 : (ρ - ((11 / 20 : ℂ) + u * I)).im = ρ.im - u := by simp
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [h1, h2, hre]
  have h3 : |(1 / 2 : ℝ) - 11 / 20| ≤ 1 / 20 := abs_le.mpr ⟨by norm_num, by norm_num⟩
  linarith

/-- A zero ρ ≠ 1 of L(s, χ) has multiplicity at least 1 (its order is finite by E12). -/
private lemma one_le_analyticOrderNatAt_LFunction {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hz : DirichletCharacter.LFunction χ ρ = 0) :
    1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  have hA := analyticAt_LFunction χ (Or.inr hρ1)
  have htop := analyticOrderAt_LFunction_ne_top χ (Or.inr hρ1)
  have hne : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 :=
    hA.analyticOrderAt_ne_zero.mpr hz
  have hnat : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
    intro h
    rcases ENat.toNat_eq_zero.mp h with h' | h'
    · exact hne h'
    · exact htop h'
  omega

/-- log(|t + j/10| + 2) ≤ 2 log(|t| + 2) for |j| ≤ 10. -/
private lemma log_shift_le {t : ℝ} {j : ℤ} (hj1 : -10 ≤ j) (hj2 : j ≤ 10) :
    Real.log (|t + (j : ℝ) / 10| + 2) ≤ 2 * Real.log (|t| + 2) := by
  have hj1' : (-10 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2' : (j : ℝ) ≤ 10 := by exact_mod_cast hj2
  have ht0 := abs_nonneg t
  have hu : |t + (j : ℝ) / 10| ≤ |t| + 1 :=
    abs_le.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hpos : 0 < |t + (j : ℝ) / 10| + 2 := by positivity
  have hle : |t + (j : ℝ) / 10| + 2 ≤ (|t| + 2) ^ 2 := by nlinarith
  calc Real.log (|t + (j : ℝ) / 10| + 2) ≤ Real.log ((|t| + 2) ^ 2) := Real.log_le_log hpos hle
    _ = 2 * Real.log (|t| + 2) := by rw [Real.log_pow, Nat.cast_ofNat]

/-- 2 ≤ |t + j/10| for 3 ≤ |t| and |j| ≤ 10. -/
private lemma two_le_abs_shift {t : ℝ} (ht : 3 ≤ |t|) {j : ℤ} (hj1 : -10 ≤ j) (hj2 : j ≤ 10) :
    2 ≤ |t + (j : ℝ) / 10| := by
  have hj1' : (-10 : ℝ) ≤ j := by exact_mod_cast hj1
  have hj2' : (j : ℝ) ≤ 10 := by exact_mod_cast hj2
  rcases abs_cases t with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h] at ht
    linarith [le_abs_self (t + (j : ℝ) / 10)]
  · rw [h] at ht
    linarith [neg_le_abs (t + (j : ℝ) / 10)]

/-- E18. Under Dirichlet GRH there is A > 0, depending only on N, such that for every character
χ modulo N, every |t| ≥ 3 and ℓ = log(|t| + 2): every finite set S of zeros ρ of L(s, χ) with
0 < Re ρ < 1 and |Im ρ − t| ≤ 1 has ∑_{ρ ∈ S} m_ρ ≤ Aℓ, m_ρ = `analyticOrderNatAt`. Each such
ρ has Re ρ = 1/2 and lies in the disc |s − (11/20 + i(t + k/10))| ≤ 1/5 of E17 with
k = round(10(Im ρ − t)), |k| ≤ 10; A is 42 times the constant of `exists_landau_of_grh`. -/
theorem exists_zero_count_window_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ A : ℝ, 0 < A ∧ ∀ (χ : DirichletCharacter ℂ N) (t : ℝ), 3 ≤ |t| →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧
          DirichletCharacter.LFunction χ ρ = 0) →
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
          A * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hL⟩ := exists_landau_of_grh hGRH N
  refine ⟨42 * A, by linarith, fun χ t ht S hS => ?_⟩
  have hmaps : ∀ ρ ∈ S, round (10 * (ρ.im - t)) ∈ Finset.Icc (-10 : ℤ) 10 :=
    fun ρ hρ => (round_window (hS ρ hρ).2.2.1).1
  have hcard : (Finset.Icc (-10 : ℤ) 10).card = 21 := by
    rw [Int.card_Icc]
    rfl
  calc (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
      = ∑ j ∈ Finset.Icc (-10 : ℤ) 10, ∑ ρ ∈ S.filter (fun ρ => round (10 * (ρ.im - t)) = j),
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ Finset.Icc (-10 : ℤ) 10, 2 * A * Real.log (|t| + 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
        obtain ⟨_, -, hcount, -⟩ := hL χ (t + (j : ℝ) / 10) (two_le_abs_shift ht hj1 hj2)
        have hsum := hcount (S.filter fun ρ => round (10 * (ρ.im - t)) = j) (fun ρ hρ => by
          obtain ⟨hρS, hkj⟩ := Finset.mem_filter.mp hρ
          obtain ⟨h0, h1, him, hz⟩ := hS ρ hρS
          have hre : ρ.re = 1 / 2 := hGRH N χ ρ h0 h1 hz
          have hw := (round_window him).2
          rw [hkj] at hw
          exact mem_closedBall_of_re_eq_half hre hw)
        refine hsum.trans ?_
        have hlog := log_shift_le (t := t) hj1 hj2
        nlinarith [mul_le_mul_of_nonneg_left hlog hA.le]
    _ = 42 * A * Real.log (|t| + 2) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

/-- E18. Under Dirichlet GRH there is A > 0, depending only on N, such that for every character
χ modulo N, every |t| ≥ 3 and ℓ = log(|t| + 2), the zeros ρ of L(s, χ) with 0 < Re ρ < 1 and
|Im ρ − t| ≤ 1 form a finite set Z (`finite_zeros_window`), every ρ ∈ Z has Re ρ = 1/2, and
both their number counted with multiplicity, ∑_{ρ ∈ Z} m_ρ with m_ρ = `analyticOrderNatAt`,
and the number #Z of distinct zeros are at most Aℓ. -/
theorem exists_zeros_window_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ A : ℝ, 0 < A ∧ ∀ (χ : DirichletCharacter ℂ N) (t : ℝ), 3 ≤ |t| →
      ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧
          DirichletCharacter.LFunction χ ρ = 0) ∧
        (∀ ρ ∈ Z, ρ.re = 1 / 2) ∧
        (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
          A * Real.log (|t| + 2) ∧
        (Z.card : ℝ) ≤ A * Real.log (|t| + 2) := by
  obtain ⟨A, hA, hcount⟩ := exists_zero_count_window_of_grh hGRH N
  refine ⟨A, hA, fun χ t ht => ?_⟩
  have hfin := finite_zeros_window χ t
  have hmem : ∀ ρ, ρ ∈ hfin.toFinset ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧
      DirichletCharacter.LFunction χ ρ = 0 := fun ρ => by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hsum := hcount χ t ht hfin.toFinset fun ρ hρ => (hmem ρ).mp hρ
  refine ⟨hfin.toFinset, hmem, fun ρ hρ => ?_, hsum, ?_⟩
  · obtain ⟨h0, h1, -, hz⟩ := (hmem ρ).mp hρ
    exact hGRH N χ ρ h0 h1 hz
  · have hone : ∀ ρ ∈ hfin.toFinset,
        (1 : ℝ) ≤ (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
      intro ρ hρ
      obtain ⟨-, -, him, hz⟩ := (hmem ρ).mp hρ
      have hρ1 : ρ ≠ 1 := by
        intro h
        rw [h, Complex.one_im, zero_sub, abs_neg] at him
        linarith
      exact_mod_cast one_le_analyticOrderNatAt_LFunction χ hρ1 hz
    have h := Finset.card_nsmul_le_sum hfin.toFinset _ (1 : ℝ) hone
    rw [nsmul_eq_mul, mul_one] at h
    linarith

/-! ## E14 · The local formula on 9/20 ≤ Re s ≤ 2 -/

/-- A point of the disc |s − (11/20 + it)| ≤ 1/5 has 0 < Re s < 1 and |Im s − t| ≤ 1. -/
private lemma mem_window_of_mem_closedBall {ρ : ℂ} {t : ℝ}
    (hρ : ρ ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 5)) :
    0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 := by
  rw [mem_closedBall, dist_eq_norm] at hρ
  have hre : (ρ - ((11 / 20 : ℂ) + t * I)).re = ρ.re - 11 / 20 := by simp
  have him : (ρ - ((11 / 20 : ℂ) + t * I)).im = ρ.im - t := by simp
  have h1 := Complex.abs_re_le_norm (ρ - ((11 / 20 : ℂ) + t * I))
  have h2 := Complex.abs_im_le_norm (ρ - ((11 / 20 : ℂ) + t * I))
  rw [hre] at h1
  rw [him] at h2
  obtain ⟨h3, h4⟩ := abs_le.mp (h1.trans hρ)
  exact ⟨by linarith, by linarith, by linarith [h2.trans hρ]⟩

/-- If |s − ρ| ≥ δ > 0 for every ρ in a finite set S, then
|∑_{ρ ∈ S} m_ρ/(s − ρ)| ≤ (∑_{ρ ∈ S} m_ρ)/δ with m_ρ = `analyticOrderNatAt f ρ`. -/
private lemma norm_sum_order_div_le (f : ℂ → ℂ) (S : Finset ℂ) {s : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ ρ ∈ S, δ ≤ ‖s - ρ‖) :
    ‖∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
      (∑ ρ ∈ S, (analyticOrderNatAt f ρ : ℝ)) / δ := by
  rw [Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hδ (h ρ hρ)

private lemma re_ofReal_add_mul_I (σ t : ℝ) : ((σ : ℂ) + t * I).re = σ := by simp

private lemma im_ofReal_add_mul_I (σ t : ℝ) : ((σ : ℂ) + t * I).im = t := by simp

/-- E14. The local formula under Dirichlet GRH. There is A > 0, depending only on N, such that
for every character χ modulo N, every |t| ≥ 3 and ℓ = log(|t| + 2), the finite set Z of zeros ρ
of L(s, χ) with 0 < Re ρ < 1 and |Im ρ − t| ≤ 1 lies on Re ρ = 1/2, carries
∑_{ρ ∈ Z} m_ρ ≤ Aℓ zeros counted with multiplicity m_ρ = `analyticOrderNatAt`, and for
9/20 ≤ σ ≤ 2 with L(σ + it, χ) ≠ 0,
|L′/L(σ + it, χ) − ∑_{ρ ∈ Z} m_ρ/(σ + it − ρ)| ≤ Aℓ. -/
theorem exists_local_formula_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ A : ℝ, 0 < A ∧ ∀ (χ : DirichletCharacter ℂ N) (t : ℝ), 3 ≤ |t| →
      ∃ Z : Finset ℂ, (∀ ρ, ρ ∈ Z ↔ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im - t| ≤ 1 ∧
          DirichletCharacter.LFunction χ ρ = 0) ∧
        (∀ ρ ∈ Z, ρ.re = 1 / 2) ∧
        (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
          A * Real.log (|t| + 2) ∧
        ∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 →
          DirichletCharacter.LFunction χ ((σ : ℂ) + t * I) ≠ 0 →
          ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) /
                DirichletCharacter.LFunction χ ((σ : ℂ) + t * I) -
              ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
                ((σ : ℂ) + t * I - ρ)‖ ≤
            A * Real.log (|t| + 2) := by
  obtain ⟨A₁, hA₁, hL⟩ := exists_landau_of_grh hGRH N
  obtain ⟨A₂, hA₂, hB⟩ := exists_bounds_right_of_grh hGRH N
  obtain ⟨A₃, hA₃, hW⟩ := exists_zeros_window_of_grh hGRH N
  refine ⟨A₁ + A₂ + 10 * A₃, by linarith, fun χ t ht => ?_⟩
  have ht2 : 2 ≤ |t| := by linarith
  have hℓ : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hℓ1 := mul_nonneg hA₁.le hℓ
  have hℓ2 := mul_nonneg hA₂.le hℓ
  have hℓ3 := mul_nonneg hA₃.le hℓ
  obtain ⟨Z, hZ, hhalf, hsum, -⟩ := hW χ t ht
  refine ⟨Z, hZ, hhalf, hsum.trans (by linarith), fun σ hσ1 hσ2 hne => ?_⟩
  rcases le_or_gt σ (13 / 20) with hσ | hσ
  · -- 9/20 ≤ σ ≤ 13/20: E17 at height t, and the zeros of Z outside the 1/5-disc.
    obtain ⟨Z₁, hZ₁, -, hlog⟩ := hL χ t ht2
    have hs1 : (σ : ℂ) + t * I ∈ closedBall ((11 / 20 : ℂ) + t * I) (1 / 10) := by
      rw [mem_closedBall, dist_eq_norm]
      have e : (σ : ℂ) + t * I - ((11 / 20 : ℂ) + t * I) = ((σ - 11 / 20 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsub : Z₁ ⊆ Z := fun ρ hρ => by
      obtain ⟨hρb, hρ0⟩ := (hZ₁ ρ).mp hρ
      obtain ⟨h0, h1, him⟩ := mem_window_of_mem_closedBall hρb
      exact (hZ ρ).mpr ⟨h0, h1, him, hρ0⟩
    have hfar : ∀ ρ ∈ Z \ Z₁, (1 / 10 : ℝ) ≤ ‖(σ : ℂ) + t * I - ρ‖ := by
      intro ρ hρ
      obtain ⟨hρZ, hρZ₁⟩ := Finset.mem_sdiff.mp hρ
      have hz := ((hZ ρ).mp hρZ).2.2.2
      have hnot : ρ ∉ closedBall ((11 / 20 : ℂ) + t * I) (1 / 5) :=
        fun hb => hρZ₁ ((hZ₁ ρ).mpr ⟨hb, hz⟩)
      rw [mem_closedBall, dist_eq_norm, not_le] at hnot
      have hs1' := hs1
      rw [mem_closedBall, dist_eq_norm] at hs1'
      have h := norm_sub_le_norm_sub_add_norm_sub ρ ((σ : ℂ) + t * I) ((11 / 20 : ℂ) + t * I)
      rw [norm_sub_rev ρ ((σ : ℂ) + t * I)] at h
      linarith
    have hfarsum := norm_sum_order_div_le (DirichletCharacter.LFunction χ) (Z \ Z₁)
      (by norm_num : (0 : ℝ) < 1 / 10) hfar
    have hcount : (∑ ρ ∈ Z \ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
        ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => Nat.cast_nonneg _
    have hfar10 : (∑ ρ ∈ Z \ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) /
        (1 / 10) ≤ 10 * (A₃ * Real.log (|t| + 2)) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have hsplit : ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
          ((σ : ℂ) + t * I - ρ) =
        ∑ ρ ∈ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
            ((σ : ℂ) + t * I - ρ) +
          ∑ ρ ∈ Z \ Z₁, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
            ((σ : ℂ) + t * I - ρ) := by
      rw [← Finset.sum_sdiff hsub]
      exact add_comm _ _
    rw [hsplit, ← sub_sub]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hlog _ hs1 hne
    linarith
  · -- 13/20 < σ ≤ 2: E16 bounds L′/L, and every zero of Z is at distance ≥ 3/20.
    have hld := (hB χ t ht2).2 σ hσ.le hσ2
    have hfar : ∀ ρ ∈ Z, (3 / 20 : ℝ) ≤ ‖(σ : ℂ) + t * I - ρ‖ := by
      intro ρ hρ
      have hre := hhalf ρ hρ
      have h := Complex.abs_re_le_norm ((σ : ℂ) + t * I - ρ)
      rw [Complex.sub_re, re_ofReal_add_mul_I, hre,
        abs_of_nonneg (show (0 : ℝ) ≤ σ - 1 / 2 by linarith)] at h
      linarith
    have hfarsum := norm_sum_order_div_le (DirichletCharacter.LFunction χ) Z
      (by norm_num : (0 : ℝ) < 3 / 20) hfar
    have hfar7 : (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) /
        (3 / 20) ≤ 10 * (A₃ * Real.log (|t| + 2)) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    refine (norm_sub_le _ _).trans ?_
    linarith

/-- E14. The bound used on the horizontal segments of E9, under Dirichlet GRH. There is A > 0,
depending only on N, such that for every character χ modulo N, every |t| ≥ 3,
ℓ = log(|t| + 2) and 0 < δ ≤ 1: if every zero ρ of L(s, χ) with 0 < Re ρ < 1 and
|Im ρ − t| ≤ 1 has |Im ρ − t| ≥ δ, then for 9/20 ≤ σ ≤ 2, L(σ + it, χ) ≠ 0 and
|L′/L(σ + it, χ)| ≤ Aℓ/δ. -/
theorem exists_logDeriv_bound_of_grh (hGRH : DirichletGRH) (N : ℕ) [NeZero N] :
    ∃ A : ℝ, 0 < A ∧ ∀ (χ : DirichletCharacter ℂ N) (t : ℝ), 3 ≤ |t| →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        (∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → |ρ.im - t| ≤ 1 →
          DirichletCharacter.LFunction χ ρ = 0 → δ ≤ |ρ.im - t|) →
        ∀ σ : ℝ, 9 / 20 ≤ σ → σ ≤ 2 →
          DirichletCharacter.LFunction χ ((σ : ℂ) + t * I) ≠ 0 ∧
          ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) /
              DirichletCharacter.LFunction χ ((σ : ℂ) + t * I)‖ ≤
            A * Real.log (|t| + 2) / δ := by
  obtain ⟨A, hA, hF⟩ := exists_local_formula_of_grh hGRH N
  refine ⟨2 * A, by linarith, fun χ t ht δ hδ hδ1 hgap σ hσ1 hσ2 => ?_⟩
  have hℓ : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hAℓ := mul_nonneg hA.le hℓ
  have hne : DirichletCharacter.LFunction χ ((σ : ℂ) + t * I) ≠ 0 := by
    intro h0
    rcases le_or_gt 1 σ with h1 | h1
    · have hs1 : (σ : ℂ) + t * I ≠ 1 := by
        intro e
        have him := congrArg Complex.im e
        rw [im_ofReal_add_mul_I, Complex.one_im] at him
        rw [him, abs_zero] at ht
        linarith
      refine DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hs1) ?_ h0
      rw [re_ofReal_add_mul_I]
      exact h1
    · have h := hgap ((σ : ℂ) + t * I) (by rw [re_ofReal_add_mul_I]; linarith)
        (by rw [re_ofReal_add_mul_I]; exact h1)
        (by rw [im_ofReal_add_mul_I, sub_self, abs_zero]; norm_num) h0
      rw [im_ofReal_add_mul_I, sub_self, abs_zero] at h
      linarith
  refine ⟨hne, ?_⟩
  obtain ⟨Z, hZ, -, hsum, hloc⟩ := hF χ t ht
  have hfar : ∀ ρ ∈ Z, δ ≤ ‖(σ : ℂ) + t * I - ρ‖ := by
    intro ρ hρ
    obtain ⟨h0, h1, him, hz⟩ := (hZ ρ).mp hρ
    have h := Complex.abs_im_le_norm ((σ : ℂ) + t * I - ρ)
    rw [Complex.sub_im, im_ofReal_add_mul_I, abs_sub_comm] at h
    exact (hgap ρ h0 h1 him hz).trans h
  have hfarsum := norm_sum_order_div_le (DirichletCharacter.LFunction χ) Z hδ hfar
  have hdiv : (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) / δ ≤
      A * Real.log (|t| + 2) / δ := div_le_div_of_nonneg_right hsum hδ.le
  have hself : A * Real.log (|t| + 2) ≤ A * Real.log (|t| + 2) / δ := by
    rw [le_div_iff₀ hδ]
    nlinarith
  have e : 2 * A * Real.log (|t| + 2) / δ =
      A * Real.log (|t| + 2) / δ + A * Real.log (|t| + 2) / δ := by ring
  have htri := norm_le_norm_add_norm_sub' (deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + t * I) /
      DirichletCharacter.LFunction χ ((σ : ℂ) + t * I))
    (∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) /
      ((σ : ℂ) + t * I - ρ))
  have h1 := hloc σ hσ1 hσ2 hne
  linarith

end

end Farey
