import Farey.Strip
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor

/-!
# E13 · Growth of Dirichlet L-functions

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. The contour shift of
the character integrals (6.7) to a line left of Re s = 1/2 uses the local formula for L′/L and the
count of zeros near the critical line, which rest on polynomial growth of L(s, χ) in the strip
and on two-sided bounds on the line Re s = 2. This file proves those growth bounds,
unconditionally, for Mathlib's `DirichletCharacter.LFunction χ` with χ a Dirichlet character
modulo N ≥ 1.

* Nonprincipal χ. `norm_sum_Icc_le_of_ne_one`: the partial sums A(n) = ∑_{1 ≤ k ≤ n} χ(k)
  satisfy |A(n)| ≤ N, because χ sums to zero over every block of N consecutive integers
  (Mathlib's `MulChar.sum_eq_zero_of_ne_one`). With `charPartialSum χ x = A(⌊x⌋)` and
  `charIntegral χ s = ∫₁^∞ A(x) x^(−s−1) dx`:
  `LFunction_eq_mul_charIntegral` gives L(s, χ) = s ∫₁^∞ A(x) x^(−s−1) dx for Re s > 0 (Abel
  summation, Mathlib's `LSeries_eq_mul_integral`, for Re s > 1, then the identity theorem on the
  half-plane, since the integral is a Mellin transform of a bounded function supported on
  [1, ∞) and so holomorphic there: `differentiableAt_charIntegral`), and
  `norm_charIntegral_le` and `norm_LFunction_le_of_ne_one` give |L(s, χ)| ≤ N|s|/Re s.
* Principal χ. `norm_LFunction_one_le`: from L(s, χ) = ζ(s) ∏_{p∣N} (1 − p^(−s)) (Mathlib's
  `DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta`), |1 − p^(−s)| ≤ 2 and C6
  (`norm_zeta_le_mul`), |L(s, χ)| ≤ 2^ω(N) (|s|/|s − 1| + |s|/Re s) for Re s > 0, s ≠ 1, where
  ω(N) = `N.primeFactors.card` is the number of distinct prime factors of N.
* Every χ. `norm_LFunction_le`: |L(s, χ)| ≤ 2^ω(N) N (|s|/|s − 1| + |s|/Re s) for Re s > 0,
  s ≠ 1, one bound for principal and nonprincipal characters together.
* Re s ≥ 2. `norm_LFunction_le_of_two_le_re` and `two_sub_le_norm_LFunction_of_two_le_re`:
  2 − ζ(2) ≤ |L(s, χ)| ≤ ζ(2), written with ζ(2) = π²/6 (Mathlib's `hasSum_zeta_two`), by
  comparison of the Dirichlet series term by term with ∑ n^(−2) and separation of the term
  χ(1) = 1. `zero_lt_two_sub_pi_sq_div_six`: the lower bound is positive (π < 3.15).

Everything here is unconditional. Not proved here: the lower bounds and the local formula for
L′/L near the critical line under GRH and the zero count (item E14), the residue theorem for
rectangles (item E15) and the contour shift (item E9). Nothing in the paper was contradicted or
weakened; the paper does not state these bounds separately, and the constants are explicit.
-/

namespace Farey
open MeasureTheory Set Filter Asymptotics
open scoped Topology

noncomputable section

/-! ### Partial sums of a nonprincipal character -/

/-- A nonprincipal character sums to zero over any N consecutive integers. -/
private lemma sum_range_char_period {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (m : ℕ) : ∑ i ∈ Finset.range N, χ ((m + i : ℕ) : ZMod N) = 0 := by
  have h : ∑ i ∈ Finset.range N, χ ((m + i : ℕ) : ZMod N) = ∑ a : ZMod N, χ a := by
    refine Finset.sum_nbij' (fun i => ((m + i : ℕ) : ZMod N))
      (fun a => (a - (m : ZMod N)).val) ?_ ?_ ?_ ?_ ?_
    · intro i _
      exact Finset.mem_univ _
    · intro a _
      exact Finset.mem_range.mpr (ZMod.val_lt _)
    · intro i hi
      have hi' : i < N := Finset.mem_range.mp hi
      have e : ((m + i : ℕ) : ZMod N) - (m : ZMod N) = (i : ZMod N) := by
        push_cast
        ring
      show ((((m + i : ℕ) : ZMod N) - (m : ZMod N)).val) = i
      rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hi']
    · intro a _
      show (((m + (a - (m : ZMod N)).val : ℕ) : ZMod N)) = a
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
      ring
    · intro i _
      rfl
  rw [h]
  exact MulChar.sum_eq_zero_of_ne_one hχ

private lemma norm_sum_range_char_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (m n : ℕ) : ‖∑ i ∈ Finset.range n, χ ((m + i : ℕ) : ZMod N)‖ ≤ N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with hn | hn
    · calc ‖∑ i ∈ Finset.range n, χ ((m + i : ℕ) : ZMod N)‖
          ≤ ∑ i ∈ Finset.range n, ‖χ ((m + i : ℕ) : ZMod N)‖ := norm_sum_le _ _
        _ ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => DirichletCharacter.norm_le_one χ _
        _ = n := by simp
        _ ≤ N := by exact_mod_cast hn.le
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + N := ⟨n - N, (Nat.sub_add_cancel hn).symm⟩
      have h0 : ∑ i ∈ Finset.range N, χ ((m + (k + i) : ℕ) : ZMod N) = 0 := by
        simpa only [add_assoc] using sum_range_char_period hχ (m + k)
      have hk : k < k + N := by
        have := NeZero.pos N
        omega
      calc ‖∑ i ∈ Finset.range (k + N), χ ((m + i : ℕ) : ZMod N)‖
          = ‖∑ i ∈ Finset.range k, χ ((m + i : ℕ) : ZMod N)‖ := by
            rw [Finset.sum_range_add, h0, add_zero]
        _ ≤ N := ih k hk

/-- E13. For a nonprincipal character χ modulo N, |∑_{1 ≤ k ≤ n} χ(k)| ≤ N for every n. -/
theorem norm_sum_Icc_le_of_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (n : ℕ) : ‖∑ k ∈ Finset.Icc 1 n, χ k‖ ≤ N := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact norm_sum_range_char_le hχ 1 n

/-- The partial sums A(x) = ∑_{1 ≤ k ≤ x} χ(k) of a Dirichlet character. -/
def charPartialSum {N : ℕ} (χ : DirichletCharacter ℂ N) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, χ k

/-- The integral ∫₁^∞ A(x) x^(−s−1) dx of the partial sums of χ. -/
def charIntegral {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), charPartialSum χ x * (x : ℂ) ^ (-(s + 1))

/-- E13. |A(x)| ≤ N for a nonprincipal character χ modulo N. -/
theorem norm_charPartialSum_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (x : ℝ) : ‖charPartialSum χ x‖ ≤ N :=
  norm_sum_Icc_le_of_ne_one hχ _

theorem measurable_charPartialSum {N : ℕ} (χ : DirichletCharacter ℂ N) :
    Measurable (charPartialSum χ) :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, χ k)).comp
    (Nat.measurable_floor (R := ℝ))

/-! ### Integrals of bounded functions against x^(−s−1) -/

private lemma integrableOn_bdd_mul_cpow {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => g x * (x : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt
      (by simp only [Complex.neg_re, Complex.add_re, Complex.one_re]; linarith) zero_lt_one
  exact Integrable.bdd_mul hint hg.aestronglyMeasurable (ae_of_all _ hB)

private lemma norm_integral_bdd_mul_cpow_le {g : ℝ → ℂ} {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B)
    {s : ℂ} (hs : 0 < s.re) :
    ‖∫ x in Ioi (1 : ℝ), g x * (x : ℂ) ^ (-(s + 1))‖ ≤ B / s.re := by
  have hint : IntegrableOn (fun x : ℝ => B * x ^ (-s.re - 1)) (Ioi 1) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) B
  have hpt : ∀ x ∈ Ioi (1 : ℝ), ‖g x * (x : ℂ) ^ (-(s + 1))‖ ≤ B * x ^ (-s.re - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hre : (-(s + 1)).re = -s.re - 1 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      ring
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, hre]
    exact mul_le_mul_of_nonneg_right (hB x) (Real.rpow_nonneg hx0.le _)
  have hle : ‖∫ x in Ioi (1 : ℝ), g x * (x : ℂ) ^ (-(s + 1))‖ ≤
      ∫ x in Ioi (1 : ℝ), B * x ^ (-s.re - 1) :=
    norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -s.re - 1) (by linarith) zero_lt_one,
    Real.one_rpow, show -s.re - 1 + 1 = -s.re by ring, div_neg, neg_div, neg_neg] at hle
  calc ‖∫ x in Ioi (1 : ℝ), g x * (x : ℂ) ^ (-(s + 1))‖ ≤ B * (1 / s.re) := hle
    _ = B / s.re := by ring

/-- A function on (0, ∞) that vanishes on (0, 1], for the Mellin transform. -/
private def tailExt (g : ℝ → ℂ) : ℝ → ℂ := (Ioi (1 : ℝ)).indicator g

private lemma norm_tailExt_le {g : ℝ → ℂ} {B : ℝ} (hB : ∀ x, ‖g x‖ ≤ B) (x : ℝ) :
    ‖tailExt g x‖ ≤ B := by
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [tailExt, Set.indicator_of_mem hx]
    exact hB x
  · rw [tailExt, Set.indicator_of_notMem hx, norm_zero]
    exact (norm_nonneg _).trans (hB x)

private lemma integral_eq_mellin_tailExt (g : ℝ → ℂ) (s : ℂ) :
    ∫ x in Ioi (1 : ℝ), g x * (x : ℂ) ^ (-(s + 1)) = mellin (tailExt g) (-s) := by
  have h : ∀ x : ℝ, (x : ℂ) ^ (-s - 1) • tailExt g x =
      (Ioi (1 : ℝ)).indicator (fun x : ℝ => g x * (x : ℂ) ^ (-(s + 1))) x := by
    intro x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · simp only [tailExt, Set.indicator_of_mem hx, smul_eq_mul]
      rw [show -s - 1 = -(s + 1) by ring, mul_comm]
    · simp only [tailExt, Set.indicator_of_notMem hx, smul_zero]
  rw [mellin]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

private lemma differentiableAt_integral_bdd_mul_cpow {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x, ‖g x‖ ≤ B) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => ∫ x in Ioi (1 : ℝ), g x * (x : ℂ) ^ (-(z + 1))) s := by
  have hmel : (fun z : ℂ => ∫ x in Ioi (1 : ℝ), g x * (x : ℂ) ^ (-(z + 1))) =
      fun z => mellin (tailExt g) (-z) := funext (integral_eq_mellin_tailExt g)
  have hmeas : Measurable (tailExt g) := hg.indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn (tailExt g) (Ioi 0) := by
    have hli : LocallyIntegrable (tailExt g) := fun x =>
      ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
        Measure.integrableOn_of_bounded measure_Ioo_lt_top.ne hmeas.aestronglyMeasurable
          (ae_of_all _ (norm_tailExt_le hB))⟩
    exact hli.locallyIntegrableOn _
  have hmd : DifferentiableAt ℂ (mellin (tailExt g)) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) hloc ?_ ?_ ?_ ?_
    · refine IsBigO.of_bound B (Eventually.of_forall fun x => ?_)
      simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
      exact norm_tailExt_le hB x
    · rw [Complex.neg_re]
      linarith
    · refine IsBigO.of_bound 0 ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with x hx
      have hx' : x ∉ Ioi (1 : ℝ) := fun h => lt_asymm (show x < 1 from hx) (show 1 < x from h)
      simp only [tailExt, Set.indicator_of_notMem hx', norm_zero, zero_mul, le_refl]
    · rw [Complex.neg_re]
      linarith
  rw [hmel]
  have hneg : DifferentiableAt ℂ (fun z : ℂ => -z) s := by fun_prop
  exact DifferentiableAt.fun_comp' (f := fun z : ℂ => -z) s hmd hneg

/-! ### The integral representation for nonprincipal characters -/

theorem integrableOn_charIntegrand {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ => charPartialSum χ x * (x : ℂ) ^ (-(s + 1))) (Ioi 1) :=
  integrableOn_bdd_mul_cpow (measurable_charPartialSum χ) (norm_charPartialSum_le hχ) hs

/-- E13. |∫₁^∞ A(x) x^(−s−1) dx| ≤ N/Re s for nonprincipal χ and Re s > 0. -/
theorem norm_charIntegral_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) : ‖charIntegral χ s‖ ≤ N / s.re := by
  rw [charIntegral]
  exact norm_integral_bdd_mul_cpow_le (norm_charPartialSum_le hχ) hs

/-- E13. s ↦ ∫₁^∞ A(x) x^(−s−1) dx is holomorphic on Re s > 0 for nonprincipal χ. -/
theorem differentiableAt_charIntegral {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (charIntegral χ) s := by
  have h : charIntegral χ =
      fun z : ℂ => ∫ x in Ioi (1 : ℝ), charPartialSum χ x * (x : ℂ) ^ (-(z + 1)) := rfl
  rw [h]
  exact differentiableAt_integral_bdd_mul_cpow (measurable_charPartialSum χ)
    (norm_charPartialSum_le hχ) hs

/-- Abel summation for Re s > 1. -/
private lemma LFunction_eq_mul_charIntegral_of_one_lt {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = s * charIntegral χ s := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (fun m : ℕ => χ m) k) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) := by
    refine IsBigO.of_bound N (Eventually.of_forall fun n => ?_)
    simp only [Real.rpow_zero, norm_one, mul_one]
    exact norm_sum_Icc_le_of_ne_one hχ n
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs,
    LSeries_eq_mul_integral _ le_rfl (by linarith)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs) hO]
  rfl

/-- E13. L(s, χ) = s ∫₁^∞ A(x) x^(−s−1) dx for nonprincipal χ and Re s > 0. -/
theorem LFunction_eq_mul_charIntegral {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = s * charIntegral χ s := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hf : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) {z : ℂ | 0 < z.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ (fun z => z * charIntegral χ z) {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hU
    have hF : DifferentiableAt ℂ (charIntegral χ) z := differentiableAt_charIntegral hχ hz
    have hd : DifferentiableAt ℂ (fun z => z * charIntegral χ z) z := by
      fun_prop
    exact hd.differentiableWithinAt
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)] fun z => z * charIntegral χ z := by
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with z hz
    exact LFunction_eq_mul_charIntegral_of_one_lt hχ hz
  have hEq := hf.eqOn_of_preconnected_of_eventuallyEq hg
    (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num) hev
  exact hEq (show s ∈ {z : ℂ | 0 < z.re} from hs)

/-- E13. |L(s, χ)| ≤ N|s|/Re s for nonprincipal χ modulo N and Re s > 0. -/
theorem norm_LFunction_le_of_ne_one {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ N * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_charIntegral hχ hs, norm_mul]
  calc ‖s‖ * ‖charIntegral χ s‖ ≤ ‖s‖ * (N / s.re) :=
        mul_le_mul_of_nonneg_left (norm_charIntegral_le hχ hs) (norm_nonneg _)
    _ = N * ‖s‖ / s.re := by ring

/-! ### The principal character -/

/-- E13. For the principal character modulo N, Re s > 0 and s ≠ 1,
|L(s, χ)| ≤ 2^ω(N) (|s|/|s − 1| + |s|/Re s), with ω(N) the number of prime factors of N. -/
theorem norm_LFunction_one_le {N : ℕ} [NeZero N] {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s‖ ≤
      2 ^ N.primeFactors.card * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) := by
  have h : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s =
      (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1
  have hp : ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
    refine (Finset.norm_prod_le _ _).trans ?_
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) (fun p hp => ?_)
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpp.one_le
    have hnorm : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hpp.pos, Complex.neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp1 (by linarith)
    calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one]
        linarith
  have hz := norm_zeta_le_mul hs hs1
  rw [h, norm_mul]
  calc ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖
      ≤ 2 ^ N.primeFactors.card * (‖s‖ * (‖s - 1‖⁻¹ + 1 / s.re)) :=
        mul_le_mul hp hz (norm_nonneg _) (by positivity)
    _ = 2 ^ N.primeFactors.card * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) := by ring

/-- E13. For every character χ modulo N, Re s > 0 and s ≠ 1,
|L(s, χ)| ≤ 2^ω(N) N (|s|/|s − 1| + |s|/Re s). -/
theorem norm_LFunction_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      2 ^ N.primeFactors.card * N * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) := by
  have h1 : 0 ≤ ‖s‖ / ‖s - 1‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have h2 : 0 ≤ ‖s‖ / s.re := div_nonneg (norm_nonneg _) hs.le
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hω : (1 : ℝ) ≤ 2 ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
  by_cases hχ : χ = 1
  · subst hχ
    calc ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s‖
        ≤ 2 ^ N.primeFactors.card * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) := norm_LFunction_one_le hs hs1
      _ = 2 ^ N.primeFactors.card * 1 * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) := by ring
      _ ≤ 2 ^ N.primeFactors.card * N * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity))
          (add_nonneg h1 h2)
  · calc ‖DirichletCharacter.LFunction χ s‖ ≤ N * ‖s‖ / s.re := norm_LFunction_le_of_ne_one hχ hs
      _ = 1 * N * (‖s‖ / s.re) := by ring
      _ ≤ 2 ^ N.primeFactors.card * N * (‖s‖ / ‖s - 1‖ + ‖s‖ / s.re) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hω (Nat.cast_nonneg N))
          (le_add_of_nonneg_left h1) h2 (by positivity)

/-! ### The half-plane Re s ≥ 2 -/

private lemma norm_term_char_le {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 2 ≤ s.re)
    (n : ℕ) : ‖LSeries.term (fun m : ℕ => χ m) s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have h2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ s.re := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hs
    have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (by linarith) 2
    calc ‖χ n‖ / (n : ℝ) ^ s.re ≤ 1 / (n : ℝ) ^ s.re := by
          gcongr
          exact DirichletCharacter.norm_le_one χ _
      _ ≤ 1 / (n : ℝ) ^ 2 := one_div_le_one_div_of_le hpos h2

/-- E13. |L(s, χ)| ≤ ζ(2) = π²/6 for Re s ≥ 2. -/
theorem norm_LFunction_le_of_two_le_re {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs : 2 ≤ s.re) : ‖DirichletCharacter.LFunction χ s‖ ≤ Real.pi ^ 2 / 6 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by linarith), LSeries]
  exact tsum_of_norm_bounded hasSum_zeta_two (norm_term_char_le χ hs)

/-- E13. |L(s, χ)| ≥ 2 − ζ(2) = 2 − π²/6 for Re s ≥ 2. -/
theorem two_sub_le_norm_LFunction_of_two_le_re {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 2 ≤ s.re) :
    2 - Real.pi ^ 2 / 6 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hsum : HasSum (LSeries.term (fun m : ℕ => χ m) s) (LSeries (fun m : ℕ => χ m) s) :=
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by linarith)).hasSum
  have h1 : LSeries.term (fun m : ℕ => χ m) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp
  have hupd := hsum.update 1 0
  have hreal := hasSum_zeta_two.update 1 0
  have hb : ∀ n, ‖Function.update (LSeries.term (fun m : ℕ => χ m) s) 1 0 n‖ ≤
      Function.update (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1 0 n := by
    intro n
    rcases eq_or_ne n 1 with rfl | hn
    · simp
    · rw [Function.update_of_ne hn, Function.update_of_ne hn]
      exact norm_term_char_le χ hs n
  have hle := hupd.norm_le_of_bounded hreal hb
  have hle' : ‖LSeries (fun m : ℕ => χ m) s - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := by
    have e1 : (0 : ℂ) - LSeries.term (fun m : ℕ => χ m) s 1 + LSeries (fun m : ℕ => χ m) s =
        LSeries (fun m : ℕ => χ m) s - 1 := by
      rw [h1]
      ring
    have e2 : (0 : ℝ) - (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1 + Real.pi ^ 2 / 6 =
        Real.pi ^ 2 / 6 - 1 := by
      norm_num
      ring
    rw [← e1, ← e2]
    exact hle
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by linarith)]
  have htri := norm_sub_norm_le (1 : ℂ) (1 - LSeries (fun m : ℕ => χ m) s)
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at htri
  linarith

/-- E13. The lower bound 2 − ζ(2) = 2 − π²/6 is positive. -/
theorem zero_lt_two_sub_pi_sq_div_six : 0 < 2 - Real.pi ^ 2 / 6 := by
  have h1 : Real.pi < 3.15 := Real.pi_lt_d2
  have h0 : 0 < Real.pi := Real.pi_pos
  norm_num at h1
  nlinarith

end

end Farey
