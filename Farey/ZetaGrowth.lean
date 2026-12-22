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
* C35: ζ(s) = ∑_{n≤|t|} n^(−s) + O(1) (Titchmarsh, Theorem 4.11 with x = |t|), split into
  C38 (this file: the Kusmin–Landau inequality) and C39 (the long range |t| < n ≤ 2t² by
  partial summation);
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

## Proved here (C38)

The Kusmin–Landau inequality, with e(x) = exp(2πix). Let f : ℕ → ℝ, N ≥ 0, k an integer and
0 < θ ≤ 1/2, and suppose the differences dₙ = f(n + 1) − f(n), n < N, lie in [k + θ, k + 1 − θ].

* `kusmin_landau`: if (dₙ) is nondecreasing, then |∑_{n=0}^N e(f(n))| ≤ 2/θ.
* `kusmin_landau_antitone`: the same if (dₙ) is nonincreasing (apply the first to −f; the sum
  is conjugated).

Replacing f(n) by f(n) − kn reduces to k = 0. Then e(f(n)) = cₙ (e(f(n + 1)) − e(f(n))) with
cₙ = −1/2 + i yₙ and yₙ = −cot(πdₙ)/2, because (−1/2 − (i/2)cot(πd))(e(d) − 1) = 1 for
0 < d < 1. Summation by parts gives ∑_{n≤j} e(f(n)) = (e(f(0)) − e(f(j + 1)))/2 +
i (yⱼ e(f(j + 1)) − y₀ e(f(0)) − ∑_{n<j} (yₙ₊₁ − yₙ) e(f(n + 1))). The yₙ are nondecreasing
(cot is decreasing on (0, π)) and |yₙ| ≤ 1/(4θ) because sin(πd) ≥ 2θ (Jordan's inequality), so
the sum is at most 2 + 1/θ ≤ 2/θ.

These are unconditional. Not proved here: the application to ∑ n^(−it) over |t| < n ≤ 2t² (C39),
the approximation of ζ by ∑_{n≤|t|} n^(−s) (C35), any cancellation in ∑ n^(−it) for n ≤ |t|
(C36, C37) and the growth bound C29 itself, so C22 and C18 remain open.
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


/-! ## C38 · The Kusmin–Landau inequality -/

open scoped Real

/-- e(x) = exp(2πix). -/
private def ex (x : ℝ) : ℂ := Complex.exp (↑(2 * π * x) * Complex.I)

private lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- −cot(πd)/2, the imaginary part of 1/(e(d) − 1). -/
private def halfCot (d : ℝ) : ℝ := -(Real.cos (π * d) / Real.sin (π * d)) / 2

/-- The imaginary parts yₙ = −cot(πdₙ)/2 for the differences dₙ = f(n + 1) − f(n). -/
private def kcot (f : ℕ → ℝ) (n : ℕ) : ℝ := halfCot (f (n + 1) - f n)

private lemma sin_pi_mul_pos {d : ℝ} (h0 : 0 < d) (h1 : d < 1) : 0 < Real.sin (π * d) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (mul_lt_of_lt_one_right Real.pi_pos h1)

/-- (−1/2 + i·halfCot d)(e(d) − 1) = 1 for 0 < d < 1. -/
private lemma halfCot_mul_ex_sub_one {d : ℝ} (h0 : 0 < d) (h1 : d < 1) :
    (-1 / 2 + (halfCot d : ℂ) * Complex.I) * (ex d - 1) = 1 := by
  have hS := sin_pi_mul_pos h0 h1
  have hE : ex d = 2 * (Real.cos (π * d) : ℂ) ^ 2 - 1 +
      2 * (Real.sin (π * d) : ℂ) * (Real.cos (π * d) : ℂ) * Complex.I := by
    unfold ex
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 2 * π * d = 2 * (π * d) by ring, Real.cos_two_mul, Real.sin_two_mul]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    all_goals ring
  have hyr : 2 * halfCot d * Real.sin (π * d) = -Real.cos (π * d) := by
    unfold halfCot
    rw [show 2 * (-(Real.cos (π * d) / Real.sin (π * d)) / 2) * Real.sin (π * d) =
        -(Real.cos (π * d) / Real.sin (π * d) * Real.sin (π * d)) by ring,
      div_mul_cancel₀ _ hS.ne']
  have hy : 2 * (halfCot d : ℂ) * (Real.sin (π * d) : ℂ) = -(Real.cos (π * d) : ℂ) := by
    exact_mod_cast hyr
  have hp : (Real.cos (π * d) : ℂ) ^ 2 + (Real.sin (π * d) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (π * d)
  rw [hE]
  linear_combination (-(Real.cos (π * d) : ℂ) - (Real.sin (π * d) : ℂ) * Complex.I) * hy +
    2 * (halfCot d : ℂ) * Complex.I * hp +
    2 * (halfCot d : ℂ) * (Real.sin (π * d) : ℂ) * (Real.cos (π * d) : ℂ) * Complex.I_sq

/-- −cot(πd)/2 is nondecreasing on (0, 1). -/
private lemma halfCot_le {d d' : ℝ} (h0 : 0 < d) (hdd : d ≤ d') (h1 : d' < 1) :
    halfCot d ≤ halfCot d' := by
  have hS := sin_pi_mul_pos h0 (lt_of_le_of_lt hdd h1)
  have hS' := sin_pi_mul_pos (lt_of_lt_of_le h0 hdd) h1
  have hpd : π * d ≤ π * d' := mul_le_mul_of_nonneg_left hdd Real.pi_pos.le
  have hpd' : π * d' ≤ π := mul_le_of_le_one_right Real.pi_pos.le h1.le
  have hpd0 : 0 ≤ π * d := mul_nonneg Real.pi_pos.le h0.le
  have hsub : 0 ≤ Real.sin (π * d') * Real.cos (π * d) - Real.cos (π * d') * Real.sin (π * d) := by
    rw [← Real.sin_sub]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have key : Real.cos (π * d') / Real.sin (π * d') ≤ Real.cos (π * d) / Real.sin (π * d) := by
    rw [div_le_div_iff₀ hS' hS]
    linarith
  unfold halfCot
  linarith

/-- |cot(πd)/2| ≤ 1/(4θ) for θ ≤ d ≤ 1 − θ, from sin(πd) ≥ 2θ. -/
private lemma abs_halfCot_le {d θ : ℝ} (hθ : 0 < θ) (h0 : θ ≤ d) (h1 : d ≤ 1 - θ) :
    |halfCot d| ≤ 1 / (4 * θ) := by
  have hd0 : 0 < d := lt_of_lt_of_le hθ h0
  have hS := sin_pi_mul_pos hd0 (by linarith)
  have hS2 : 2 * θ ≤ Real.sin (π * d) := by
    rcases le_total d (1 / 2) with h | h
    · have hj := Real.mul_le_sin (x := π * d) (mul_nonneg Real.pi_pos.le hd0.le)
        (by nlinarith [Real.pi_pos])
      rw [← mul_assoc, div_mul_cancel₀ (2 : ℝ) Real.pi_ne_zero] at hj
      linarith
    · have hj := Real.mul_le_sin (x := π * (1 - d)) (mul_nonneg Real.pi_pos.le (by linarith))
        (by nlinarith [Real.pi_pos])
      rw [← mul_assoc, div_mul_cancel₀ (2 : ℝ) Real.pi_ne_zero,
        show π * (1 - d) = π - π * d by ring, Real.sin_pi_sub] at hj
      linarith
  have hc := Real.abs_cos_le_one (π * d)
  unfold halfCot
  rw [abs_div, abs_neg, abs_div, abs_of_pos hS, abs_two, div_div,
    div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [abs_nonneg (Real.cos (π * d))]

/-- The size of the summation-by-parts expression. -/
private lemma norm_abel_le {E0 E1 T : ℂ} {A B : ℝ} (e0 : ‖E0‖ = 1) (e1 : ‖E1‖ = 1)
    (hT : ‖T‖ ≤ A - B) :
    ‖(E0 - E1) / 2 + Complex.I * ((A : ℂ) * E1 - (B : ℂ) * E0 - T) + E1‖ ≤
      2 + |A| + |B| + (A - B) := by
  have n1 : ‖(E0 - E1) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_two]
    have := norm_sub_le E0 E1
    linarith
  have hA : ‖(A : ℂ) * E1‖ = |A| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e1, mul_one]
  have hB : ‖(B : ℂ) * E0‖ = |B| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, e0, mul_one]
  have n2 : ‖Complex.I * ((A : ℂ) * E1 - (B : ℂ) * E0 - T)‖ ≤ |A| + |B| + (A - B) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ ‖(A : ℂ) * E1 - (B : ℂ) * E0‖ + ‖T‖ := norm_sub_le _ _
      _ ≤ ‖(A : ℂ) * E1‖ + ‖(B : ℂ) * E0‖ + ‖T‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ |A| + |B| + (A - B) := by rw [hA, hB]; linarith
  calc _ ≤ ‖(E0 - E1) / 2‖ + ‖Complex.I * ((A : ℂ) * E1 - (B : ℂ) * E0 - T)‖ + ‖E1‖ :=
        norm_add₃_le
    _ ≤ 2 + |A| + |B| + (A - B) := by linarith

/-- The Kusmin–Landau estimate after the normalization k = 0 and with e written as `ex`. -/
private lemma kusmin_landau_core {f : ℕ → ℝ} {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hd : ∀ n < N, θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ)
    (hmono : ∀ m n, m ≤ n → n < N → f (m + 1) - f m ≤ f (n + 1) - f n) :
    ‖∑ n ∈ Finset.range (N + 1), ex (f n)‖ ≤ 2 / θ := by
  have h2θ : 2 ≤ 1 / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have hstep : ∀ n < N,
      ex (f n) = (-1 / 2 + (kcot f n : ℂ) * Complex.I) * (ex (f (n + 1)) - ex (f n)) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hd n hn
    have key : (-1 / 2 + (kcot f n : ℂ) * Complex.I) * (ex (f (n + 1) - f n) - 1) = 1 :=
      halfCot_mul_ex_sub_one (by linarith) (by linarith)
    have hsplit : ex (f (n + 1)) = ex (f n) * ex (f (n + 1) - f n) := by
      rw [← ex_add]
      congr 1
      ring
    rw [hsplit]
    linear_combination -(ex (f n)) * key
  have habel : ∀ j, j < N → ∑ n ∈ Finset.range (j + 1), ex (f n) =
      (ex (f 0) - ex (f (j + 1))) / 2 + Complex.I * ((kcot f j : ℂ) * ex (f (j + 1)) -
        (kcot f 0 : ℂ) * ex (f 0) -
        ∑ n ∈ Finset.range j, ((kcot f (n + 1) : ℂ) - kcot f n) * ex (f (n + 1))) := by
    intro j
    induction j with
    | zero =>
      intro h0
      rw [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_range_zero]
      linear_combination hstep 0 h0
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ _ (j + 1), ih (by omega), Finset.sum_range_succ _ j]
      linear_combination hstep (j + 1) hj
  have hymono : ∀ n, n + 1 < N → kcot f n ≤ kcot f (n + 1) := by
    intro n hn
    obtain ⟨h1, -⟩ := hd n (by omega)
    obtain ⟨-, h2⟩ := hd (n + 1) hn
    exact halfCot_le (by linarith) (hmono n (n + 1) (Nat.le_succ n) hn) (by linarith)
  have hybd : ∀ n < N, |kcot f n| ≤ 1 / (4 * θ) := fun n hn =>
    abs_halfCot_le hθ (hd n hn).1 (hd n hn).2
  cases N with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, norm_ex, div_eq_mul_one_div]
    linarith
  | succ j =>
    have hT : ‖∑ n ∈ Finset.range j, ((kcot f (n + 1) : ℂ) - kcot f n) * ex (f (n + 1))‖ ≤
        kcot f j - kcot f 0 := by
      calc _ ≤ ∑ n ∈ Finset.range j, ‖((kcot f (n + 1) : ℂ) - kcot f n) * ex (f (n + 1))‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.range j, (kcot f (n + 1) - kcot f n) := by
            refine Finset.sum_congr rfl fun n hn => ?_
            have hn' := Finset.mem_range.mp hn
            rw [norm_mul, norm_ex, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hymono n (by omega)))]
        _ = kcot f j - kcot f 0 := Finset.sum_range_sub (kcot f) j
    have hA := hybd j (by omega)
    have hB := hybd 0 (by omega)
    rw [Finset.sum_range_succ _ (j + 1), habel j (by omega)]
    refine (norm_abel_le (norm_ex _) (norm_ex _) hT).trans ?_
    have hAA := le_abs_self (kcot f j)
    have hBB := neg_abs_le (kcot f 0)
    have h4 : 1 / (4 * θ) = 1 / 4 * (1 / θ) := by ring
    have h5 : 2 / θ = 2 * (1 / θ) := by ring
    rw [h4] at hA hB
    rw [h5]
    linarith

/-- C38. The Kusmin–Landau inequality: if the differences dₙ = f(n + 1) − f(n), n < N, are
nondecreasing and lie in [k + θ, k + 1 − θ] for an integer k and 0 < θ ≤ 1/2, then
|∑_{n=0}^N exp(2πi f(n))| ≤ 2/θ. -/
theorem kusmin_landau {f : ℕ → ℝ} {N : ℕ} {θ : ℝ} (k : ℤ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hd : ∀ n < N, (k : ℝ) + θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ k + 1 - θ)
    (hmono : ∀ m n, m ≤ n → n < N → f (m + 1) - f m ≤ f (n + 1) - f n) :
    ‖∑ n ∈ Finset.range (N + 1), Complex.exp (↑(2 * π * f n) * Complex.I)‖ ≤ 2 / θ := by
  have hg := kusmin_landau_core (f := fun n : ℕ => f n - (k : ℝ) * n) (N := N) hθ hθ2
    (fun n hn => by
      obtain ⟨h1, h2⟩ := hd n hn
      constructor <;> push_cast <;> linarith)
    (fun m n hmn hn => by
      have := hmono m n hmn hn
      push_cast
      linarith)
  have hterm : ∀ n : ℕ, ex (f n - (k : ℝ) * n) = ex (f n) := by
    intro n
    unfold ex
    rw [show (↑(2 * π * (f n - (k : ℝ) * n)) * Complex.I : ℂ) =
        ↑(2 * π * f n) * Complex.I + ((-(k * n) : ℤ) : ℂ) * (2 * π * Complex.I) by
          push_cast
          ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [hterm] at hg
  exact hg

/-- C38. The Kusmin–Landau inequality for nonincreasing differences. -/
theorem kusmin_landau_antitone {f : ℕ → ℝ} {N : ℕ} {θ : ℝ} (k : ℤ) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2)
    (hd : ∀ n < N, (k : ℝ) + θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ k + 1 - θ)
    (hanti : ∀ m n, m ≤ n → n < N → f (n + 1) - f n ≤ f (m + 1) - f m) :
    ‖∑ n ∈ Finset.range (N + 1), Complex.exp (↑(2 * π * f n) * Complex.I)‖ ≤ 2 / θ := by
  have h := kusmin_landau (f := fun n => -f n) (N := N) (-k - 1) hθ hθ2
    (fun n hn => by
      obtain ⟨h1, h2⟩ := hd n hn
      constructor <;> push_cast <;> linarith)
    (fun m n hmn hn => by
      have := hanti m n hmn hn
      show -f (m + 1) - -f m ≤ -f (n + 1) - -f n
      linarith)
  have hconj : ∀ n, Complex.exp (↑(2 * π * -f n) * Complex.I) =
      (starRingEnd ℂ) (Complex.exp (↑(2 * π * f n) * Complex.I)) := by
    intro n
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  simp only [hconj, ← map_sum, Complex.norm_conj] at h
  exact h

end

end Farey
