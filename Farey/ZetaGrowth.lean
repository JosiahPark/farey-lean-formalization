import Farey.Strip

/-!
# C34 · A Dirichlet polynomial for ζ

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. The proof of Theorem 3.1 cites the
Vinogradov–Korobov bound for the Mertens function (C18 in this repository). It rests on the
zero-free region C22, which Landau's method (C28) derives from the Vinogradov–Korobov growth
bound for ζ near Re s = 1 (C29; Titchmarsh, *The theory of the Riemann zeta-function*, Ch. VI;
Ford 2002, Theorem 1). C29 is split into

* C34 (this file): ζ(s) as a Dirichlet polynomial plus an explicit error;
* C35: the Kusmin–Landau inequality and the long range |t| < n ≤ N, giving
  ζ(s) = ∑_{n≤|t|} n^(−s) + O(1) (Titchmarsh, Theorem 4.11 with x = |t|);
* C36: Vinogradov's mean value theorem with constants explicit in the degree;
* C37: Korobov's bound for ∑_{N<n≤R} n^(−it), R ≤ 2N ≤ 2|t|, from C36;

and C29 itself then sums the dyadic blocks by partial summation.

## Proved here (C34)

Let s = σ + it with σ > 0 and s ≠ 1, and let N ≥ 1 be an integer.

* `zeta_eq_partialSum_add`:
  ζ(s) = ∑_{n=1}^N n^(−s) + N^(1−s)/(s − 1) − s ∫_N^∞ {x} x^(−s−1) dx.
  By induction on N. The case N = 1 is C6's `zeta_eq_fractIntegral`. For the step, split
  ∫_N^∞ = ∫_N^{N+1} + ∫_{N+1}^∞; on (N, N + 1) one has {x} = x − N, and the integrals of
  x^(−s) and x^(−s−1) over [N, N + 1] are evaluated with Mathlib's `integral_cpow`.
* `norm_integral_fract_Ioi_le`: |∫_N^∞ {x} x^(−s−1) dx| ≤ N^(−σ)/σ for every real N > 0.
* `norm_zeta_sub_partialSum_le`: if σ ≥ 1/2, |t| ≥ 1 and t² ≤ N ≤ 2t², then
  |ζ(s) − ∑_{n=1}^N n^(−s)| ≤ 5. Here |N^(1−s)/(s − 1)| ≤ N^(1−σ)/|t| ≤ 2 and
  |s| N^(−σ)/σ ≤ (σ + |t|) N^(−σ)/σ ≤ 3, both from N^(−σ) ≤ |t|^(−2σ) ≤ 1/|t|.
* `exists_norm_zeta_sub_partialSum_le`: such an N exists, namely N = ⌈t²⌉.

These are unconditional. Not proved here: the shorter sum over n ≤ |t| (C35), any cancellation
in ∑ n^(−it) (C36, C37) and the growth bound C29 itself, so C22 and C18 remain open.
-/

namespace Farey
open MeasureTheory Set
open scoped Interval

noncomputable section

private lemma norm_fract_mul_cpow_le {s : ℂ} {x : ℝ} (hx : 0 < x) :
    ‖((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ x ^ (-s.re - 1) := by
  have hre : (-(s + 1)).re = -s.re - 1 := by
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    ring
  have hf : ‖((Int.fract x : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, hre]
  exact mul_le_of_le_one_left (Real.rpow_nonneg hx.le _) hf

/-- |∫_N^∞ {x} x^(−s−1) dx| ≤ N^(−σ)/σ for Re s = σ > 0 and N > 0. -/
theorem norm_integral_fract_Ioi_le {s : ℂ} (hs : 0 < s.re) {N : ℝ} (hN : 0 < N) :
    ‖∫ x in Ioi N, ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ N ^ (-s.re) / s.re := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (-s.re - 1)) (Ioi N) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hN
  have hle := norm_integral_le_of_norm_le hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      norm_fract_mul_cpow_le (s := s) (lt_trans hN hx))
  rw [integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) hN,
    show -s.re - 1 + 1 = -s.re by ring, div_neg, neg_div, neg_neg] at hle
  exact hle

/-- The integral of {x} x^(−s−1) over (N, N + 1) in closed form. -/
private lemma integral_Ioo_fract {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in Ioo (N : ℝ) (N + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      -(((N : ℂ) + 1) ^ (1 - s) - (N : ℂ) ^ (1 - s)) * (s - 1)⁻¹
        + (N : ℂ) * ((((N : ℂ) + 1) ^ (-s) - (N : ℂ) ^ (-s)) * s⁻¹) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpt : ∀ x ∈ Ioo (N : ℝ) (N + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) =
      (x : ℂ) ^ (-s) - (N : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
    have hfl : ⌊x⌋ = (N : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      exact ⟨hx.1.le, hx.2⟩
    have hfr : Int.fract x = x - N := by
      rw [← Int.self_sub_floor, hfl, Int.cast_natCast]
    have hpow : (x : ℂ) ^ (-s) = (x : ℂ) ^ (-(s + 1)) * (x : ℂ) := by
      rw [show -s = -(s + 1) + 1 by ring, Complex.cpow_add _ _ hx0, Complex.cpow_one]
    rw [hfr, hpow]
    push_cast
    ring
  have hle : (N : ℝ) ≤ N + 1 := by linarith
  have h0 : (0 : ℝ) ∉ [[(N : ℝ), (N : ℝ) + 1]] := by
    rw [Set.uIcc_of_le hle]
    intro h
    linarith [h.1]
  have hi1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) volume (N : ℝ) (N + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
  have hi2 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) volume (N : ℝ) (N + 1) :=
    intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
  have hinv : ((1 : ℂ) - s)⁻¹ = -(s - 1)⁻¹ := by
    rw [← inv_neg, neg_sub]
  have hJ1 : ∫ x in (N : ℝ)..(N + 1), (x : ℂ) ^ (-s) =
      -(((N : ℂ) + 1) ^ (1 - s) - (N : ℂ) ^ (1 - s)) * (s - 1)⁻¹ := by
    rw [integral_cpow (r := -s) (Or.inr ⟨fun h => hs1 (neg_inj.mp h), h0⟩),
      show -s + 1 = 1 - s by ring, div_eq_mul_inv, hinv]
    push_cast
    ring
  have hJ2 : ∫ x in (N : ℝ)..(N + 1), (x : ℂ) ^ (-(s + 1)) =
      -(((N : ℂ) + 1) ^ (-s) - (N : ℂ) ^ (-s)) * s⁻¹ := by
    have hr : -(s + 1) ≠ -1 := fun h => hs0 (by linear_combination -h)
    rw [integral_cpow (r := -(s + 1)) (Or.inr ⟨hr, h0⟩),
      show -(s + 1) + 1 = -s by ring, div_neg, div_eq_mul_inv]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_sub hi1 (hi2.const_mul _),
    intervalIntegral.integral_const_mul, hJ1, hJ2]
  ring

/-- ζ(s) = ∑_{n=1}^N n^(−s) + N^(1−s)/(s − 1) − s ∫_N^∞ {x} x^(−s−1) dx for Re s > 0, s ≠ 1
and every integer N ≥ 1. -/
theorem zeta_eq_partialSum_add {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) + (N : ℂ) ^ (1 - s) / (s - 1)
      - s * ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  induction N, hN using Nat.le_induction with
  | base =>
    rw [zeta_eq_fractIntegral hs hs1, fractIntegral]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow]
    linear_combination mul_inv_cancel₀ hs1'
  | succ N hN ih =>
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hF := integrableOn_fractIntegrand hs
    have hInt1 : IntegrableOn
        (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioc (N : ℝ) (N + 1)) :=
      hF.mono_set fun x hx => lt_of_le_of_lt hN1 hx.1
    have hInt2 : IntegrableOn
        (fun x : ℝ => ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) (Ioi ((N : ℝ) + 1)) :=
      hF.mono_set (Set.Ioi_subset_Ioi (by linarith))
    have hsplit : ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) =
        (∫ x in Ioo (N : ℝ) (N + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))) +
          ∫ x in Ioi ((N : ℝ) + 1), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (show (N : ℝ) ≤ N + 1 by linarith),
        setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hInt1 hInt2,
        integral_Ioc_eq_integral_Ioo]
    have hA0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hB0 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have hX : (N : ℂ) * (N : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) := by
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hA0, Complex.cpow_one]
      ring
    have hY : ((N : ℂ) + 1) * ((N : ℂ) + 1) ^ (-s) = ((N : ℂ) + 1) ^ (1 - s) := by
      rw [show (1 : ℂ) - s = -s + 1 by ring, Complex.cpow_add _ _ hB0, Complex.cpow_one]
      ring
    have hP : (s - 1) * (s - 1)⁻¹ = 1 := mul_inv_cancel₀ hs1'
    have hS : s * s⁻¹ = 1 := mul_inv_cancel₀ hs0
    rw [ih, hsplit, integral_Ioo_fract hs0 hs1 hN,
      Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega)]
    push_cast
    linear_combination (((N : ℂ) + 1) ^ (1 - s) - (N : ℂ) ^ (1 - s)) * hP + hX - hY
      - ((N : ℂ) * ((N : ℂ) + 1) ^ (-s) - (N : ℂ) * (N : ℂ) ^ (-s)) * hS

/-- For Re s ≥ 1/2, |Im s| ≥ 1 and t² ≤ N ≤ 2t² (t = Im s), the partial sum of length N
approximates ζ(s) within 5. -/
theorem norm_zeta_sub_partialSum_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (ht : 1 ≤ |s.im|) {N : ℕ}
    (hN1 : |s.im| ^ 2 ≤ N) (hN2 : (N : ℝ) ≤ 2 * |s.im| ^ 2) :
    ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 5 := by
  have hσ0 : 0 < s.re := by linarith
  have ha0 : 0 < |s.im| := by linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at ht
  have hNr : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ ht) hN1
  have hN : 1 ≤ N := by exact_mod_cast hNr
  have hN0 : (0 : ℝ) < N := by linarith
  have hdiff : riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
    rw [zeta_eq_partialSum_add hσ0 hs1 hN]
    ring
  rw [hdiff]
  have hv0 : 0 ≤ (N : ℝ) ^ (-s.re) := Real.rpow_nonneg hN0.le _
  have hva : (N : ℝ) ^ (-s.re) ≤ |s.im|⁻¹ := by
    calc (N : ℝ) ^ (-s.re) ≤ (|s.im| ^ 2) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos ha0 2) hN1 (by linarith)
      _ = |s.im| ^ (-s.re) * |s.im| ^ (-s.re) := by rw [sq, Real.mul_rpow ha0.le ha0.le]
      _ = |s.im| ^ (-s.re + -s.re) := (Real.rpow_add ha0 _ _).symm
      _ ≤ |s.im| ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
      _ = |s.im|⁻¹ := Real.rpow_neg_one _
  have hav : |s.im| * (N : ℝ) ^ (-s.re) ≤ 1 := by
    calc |s.im| * (N : ℝ) ^ (-s.re) ≤ |s.im| * |s.im|⁻¹ := mul_le_mul_of_nonneg_left hva ha0.le
      _ = 1 := mul_inv_cancel₀ ha0.ne'
  have hv1 : (N : ℝ) ^ (-s.re) ≤ 1 := hva.trans (inv_le_one_of_one_le₀ ht)
  have hnorm1 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ 2 := by
    have hpow : ‖(N : ℂ) ^ (1 - s)‖ = (N : ℝ) * (N : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos (show 0 < N by omega) _, Complex.sub_re, Complex.one_re,
        sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
    have hden : |s.im| ≤ ‖s - 1‖ := by
      have h := Complex.abs_im_le_norm (s - 1)
      rwa [Complex.sub_im, Complex.one_im, sub_zero] at h
    rw [norm_div, hpow]
    calc (N : ℝ) * (N : ℝ) ^ (-s.re) / ‖s - 1‖ ≤ (N : ℝ) * (N : ℝ) ^ (-s.re) / |s.im| :=
          div_le_div_of_nonneg_left (by positivity) ha0 hden
      _ ≤ 2 := by
          rw [div_le_iff₀ ha0]
          nlinarith [mul_le_mul_of_nonneg_right hN2 hv0, mul_le_mul_of_nonneg_left hav ha0.le]
  have hnorm2 : ‖s * ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ ≤ 3 := by
    have hT := norm_integral_fract_Ioi_le hσ0 hN0
    have hs_le : ‖s‖ ≤ s.re + |s.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im s
      rwa [abs_of_pos hσ0] at h
    rw [norm_mul]
    calc _ ≤ (s.re + |s.im|) * ((N : ℝ) ^ (-s.re) / s.re) :=
          mul_le_mul hs_le hT (norm_nonneg _) (by linarith [abs_nonneg s.im])
      _ ≤ 3 := by
          rw [mul_div_assoc', div_le_iff₀ hσ0]
          nlinarith [mul_le_mul_of_nonneg_left hv1 hσ0.le]
  calc _ ≤ ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ +
        ‖s * ∫ x in Ioi (N : ℝ), ((Int.fract x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))‖ :=
        norm_sub_le _ _
    _ ≤ 2 + 3 := add_le_add hnorm1 hnorm2
    _ = 5 := by norm_num

/-- For Re s ≥ 1/2 and |Im s| ≥ 1 there is an integer N with t² ≤ N ≤ 2t² and
|ζ(s) − ∑_{n=1}^N n^(−s)| ≤ 5. -/
theorem exists_norm_zeta_sub_partialSum_le {s : ℂ} (hs : 1 / 2 ≤ s.re) (ht : 1 ≤ |s.im|) :
    ∃ N : ℕ, |s.im| ^ 2 ≤ N ∧ (N : ℝ) ≤ 2 * |s.im| ^ 2 ∧
      ‖riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 5 := by
  have h1 : (1 : ℝ) ≤ |s.im| ^ 2 := one_le_pow₀ ht
  have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ |s.im| ^ 2 by positivity)
  have hup : (⌈|s.im| ^ 2⌉₊ : ℝ) ≤ 2 * |s.im| ^ 2 := by linarith
  exact ⟨⌈|s.im| ^ 2⌉₊, Nat.le_ceil _, hup, norm_zeta_sub_partialSum_le hs ht (Nat.le_ceil _) hup⟩

end

end Farey
