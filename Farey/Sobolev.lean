import Farey.Parseval
import Farey.Transport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# B6 · Equation (1.2): the worst-case Sobolev quadrature error

Statements follow arXiv:2612.25953v1, Section 1.3. The continuous representatives of
`H¹(0,1)` are the absolutely continuous functions on `[0, 1]` whose derivative is square
integrable. For such `f` with `‖f'‖₂ ≤ 1` the equal-weight Farey rule satisfies

  `sup |I_n(f) - ∫₀¹ f| = W₂(νₙ, λ)`,

and the supremum is attained. Here `W₂(νₙ, λ)² = E(n)/m + 1/(3m²)` is the least transport cost
of A6 (`transport_formula`).

The proof follows the paper: integration by parts writes the error as `-∫₀¹ f'(t) K(t) dt`
with `K(t) = N(t)/m - t`, Cauchy–Schwarz bounds it by `‖K‖₂`, the derivative proportional to
`K` attains the bound, and `∫₀¹ K² = E/m + 1/(3m²)` follows from `∫₀¹ D² = mE + 1/12`
(B2) and the zero mean of the centered discrepancy.
-/

namespace Farey
noncomputable section
open Finset MeasureTheory

/-! ### Integrability on `[0, 1]` -/

theorem intervalIntegrable_of_bdd {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff, Set.uIoc_of_le zero_le_one]
  refine Measure.integrableOn_of_bounded (M := C) ?_ hf.aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [Real.norm_eq_abs]
    exact hC x ⟨hx.1.le, hx.2⟩

theorem measurable_countBelow (n : ℕ) : Measurable fun x => (countBelow n x : ℝ) := by
  have h : (fun x => (countBelow n x : ℝ)) = fun x =>
      ∑ k ∈ Icc 1 (positiveNodes n).card, if node n k ≤ x then (1 : ℝ) else 0 := by
    funext x
    rw [countBelow, natCast_card_filter]
  rw [h]
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem countBelow_le (n : ℕ) (x : ℝ) : (countBelow n x : ℝ) ≤ (positiveNodes n).card := by
  have h : countBelow n x ≤ (positiveNodes n).card := by
    calc countBelow n x ≤ (Icc 1 (positiveNodes n).card).card := card_filter_le _ _
      _ = (positiveNodes n).card := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast h

/-! ### The zero mean of the centered discrepancy -/

theorem intervalIntegrable_saw_comp {φ : ℝ → ℝ} (hφ : Measurable φ) (u v : ℝ) :
    IntervalIntegrable (fun y => saw (φ y)) volume u v := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1 / 2) ?_
    (measurable_saw.comp hφ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_saw_le _)
  rw [Real.volume_uIoc]
  exact ENNReal.ofReal_ne_top

private lemma integral_saw : ∫ y in (0 : ℝ)..1, saw y = 0 := by
  have hcongr : ∫ y in (0 : ℝ)..1, saw y = ∫ y in (0 : ℝ)..1, (y - 1 / 2) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy hyI
    rw [Set.uIoc_of_le zero_le_one] at hyI
    rw [saw, Int.fract_eq_self.mpr ⟨hyI.1.le, lt_of_le_of_ne hyI.2 hy⟩]
  rw [hcongr]
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => (y - 1 / 2) ^ 2 / 2) (y - 1 / 2) y := by
    intro y _
    convert (((hasDerivAt_id' y).sub_const (1 / 2 : ℝ)).pow 2).div_const 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y : ℝ => y - 1 / 2).intervalIntegrable 0 1)]
  norm_num

theorem integral_saw_natCast_mul {d : ℕ} (hd : 0 < d) : ∫ x in (0 : ℝ)..1, saw (d * x) = 0 := by
  have hH : ∀ u v : ℝ, IntervalIntegrable saw volume u v :=
    fun u v => intervalIntegrable_saw_comp (φ := fun y => y) measurable_id u v
  rw [integral_comp_natCast_mul hd hH]
  have hk : ∀ k ∈ range d, ∫ y in (0 : ℝ)..1, saw (y + k) = 0 := by
    intro k _
    simp only [saw_add_natCast]
    exact integral_saw
  rw [sum_eq_zero hk, mul_zero]

/-- The centered discrepancy has zero mean: `∫₀¹ D = 0`. -/
theorem integral_discrepancy (n : ℕ) (hn : 0 < n) : ∫ x in (0 : ℝ)..1, discrepancy n x = 0 := by
  have hcongr : ∫ x in (0 : ℝ)..1, discrepancy n x =
      ∫ x in (0 : ℝ)..1, -∑ d ∈ Icc 1 n, (mertens (n / d) : ℝ) * saw (d * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact discrepancy_eq n hn hx.1 hx.2
  have hint : ∀ d ∈ Icc 1 n, IntervalIntegrable
      (fun x => (mertens (n / d) : ℝ) * saw (d * x)) volume 0 1 :=
    fun d _ => (intervalIntegrable_saw_comp (φ := fun x => (d : ℝ) * x) (by fun_prop) 0 1).const_mul _
  rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum hint]
  rw [sum_eq_zero fun d hd => by
    rw [intervalIntegral.integral_const_mul, integral_saw_natCast_mul (mem_Icc.mp hd).1, mul_zero],
    neg_zero]

/-! ### The kernel `K(t) = N(t)/m - t` -/

/-- `K(t) = N(t)/m - t`, the integration-by-parts kernel of the quadrature error. -/
def kernel (n : ℕ) (t : ℝ) : ℝ := (countBelow n t : ℝ) / (positiveNodes n).card - t

theorem measurable_kernel (n : ℕ) : Measurable (kernel n) :=
  ((measurable_countBelow n).div_const _).sub measurable_id

theorem abs_kernel_le (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |kernel n x| ≤ 1 := by
  have hm : (0 : ℝ) < (positiveNodes n).card := by exact_mod_cast positiveNodes_card_pos n hn
  have h0 : 0 ≤ (countBelow n x : ℝ) / (positiveNodes n).card := by positivity
  have h1 : (countBelow n x : ℝ) / (positiveNodes n).card ≤ 1 := by
    rw [div_le_one hm]
    exact countBelow_le n x
  rw [kernel, abs_le]
  constructor <;> linarith [hx.1, hx.2]

theorem intervalIntegrable_kernel (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (kernel n) volume 0 1 :=
  intervalIntegrable_of_bdd (measurable_kernel n) fun x hx => abs_kernel_le n hn hx

theorem intervalIntegrable_kernel_sq (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (fun x => kernel n x ^ 2) volume 0 1 := by
  refine intervalIntegrable_of_bdd ((measurable_kernel n).pow_const 2) (C := 1) fun x hx => ?_
  rw [abs_pow]
  have h := abs_kernel_le n hn hx
  nlinarith [abs_nonneg (kernel n x)]

private lemma intervalIntegrable_discrepancy (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (discrepancy n) volume 0 1 := by
  have hm : ((positiveNodes n).card : ℝ) ≠ 0 := by
    exact_mod_cast (positiveNodes_card_pos n hn).ne'
  have h : discrepancy n = fun x => (positiveNodes n).card * kernel n x + 1 / 2 := by
    funext x
    rw [discrepancy, kernel]
    field_simp <;> ring
  rw [h]
  exact ((intervalIntegrable_kernel n hn).const_mul _).add intervalIntegrable_const

private lemma intervalIntegrable_discrepancy_sq (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (fun x => discrepancy n x ^ 2) volume 0 1 := by
  have hm : ((positiveNodes n).card : ℝ) ≠ 0 := by
    exact_mod_cast (positiveNodes_card_pos n hn).ne'
  have h : (fun x => discrepancy n x ^ 2) = fun x =>
      ((positiveNodes n).card : ℝ) ^ 2 * kernel n x ^ 2 +
        (positiveNodes n).card * kernel n x + 1 / 4 := by
    funext x
    rw [discrepancy, kernel]
    field_simp <;> ring
  rw [h]
  exact (((intervalIntegrable_kernel_sq n hn).const_mul _).add
    ((intervalIntegrable_kernel n hn).const_mul _)).add intervalIntegrable_const

/-- `∫₀¹ K² = E(n)/m + 1/(3m²)`, the squared transport distance of (1.1). -/
theorem integral_kernel_sq (n : ℕ) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..1, kernel n x ^ 2 =
      energy (positiveNodes n).card (node n) / (positiveNodes n).card +
        1 / (3 * ((positiveNodes n).card : ℝ) ^ 2) := by
  have hm : ((positiveNodes n).card : ℝ) ≠ 0 := by
    exact_mod_cast (positiveNodes_card_pos n hn).ne'
  have hK : ∀ x, kernel n x ^ 2 =
      (discrepancy n x ^ 2 - discrepancy n x + 1 / 4) / ((positiveNodes n).card : ℝ) ^ 2 := by
    intro x
    rw [kernel, discrepancy]
    field_simp <;> ring
  have hD2 : IntervalIntegrable (fun x => discrepancy n x ^ 2) volume 0 1 :=
    intervalIntegrable_discrepancy_sq n hn
  have hD : IntervalIntegrable (fun x => discrepancy n x) volume 0 1 :=
    intervalIntegrable_discrepancy n hn
  have hDD : IntervalIntegrable (fun x => discrepancy n x ^ 2 - discrepancy n x) volume 0 1 :=
    hD2.sub hD
  simp_rw [hK]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hDD intervalIntegrable_const,
    intervalIntegral.integral_sub hD2 hD, integral_discrepancy_sq n hn, integral_discrepancy n hn,
    intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul, one_mul]
  field_simp <;> ring

/-! ### The quadrature error as an integral against `K` -/

/-- Equal-weight Farey quadrature error `I_n(f) - ∫₀¹ f`. -/
def quadError (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ k ∈ Icc 1 (positiveNodes n).card, f (node n k)) / (positiveNodes n).card -
    ∫ x in (0 : ℝ)..1, f x

lemma breakpoint_mem (n : ℕ) {k : ℕ} (hk : k ≤ (positiveNodes n).card) :
    breakpoint n k ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · simp [breakpoint]
  · have h : k - 1 < (positiveNodes n).card := by omega
    have hq := (mem_positiveNodes n _).mp (orderedNodes_mem n ⟨k - 1, h⟩)
    simp only [breakpoint, hpos.ne', ↓reduceIte, node, h, dite_true]
    exact ⟨by exact_mod_cast hq.1.le, by exact_mod_cast hq.2.1⟩

private lemma count_ae_piece (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : k < (positiveNodes n).card) :
    ∀ᵐ x ∂volume, x ∈ Set.uIoc (breakpoint n k) (breakpoint n (k + 1)) →
      (countBelow n x : ℝ) = k := by
  filter_upwards [Measure.ae_ne volume (breakpoint n (k + 1))] with x hx hxI
  rw [Set.uIoc_of_le (breakpoint_lt n hn hk).le] at hxI
  rw [count_on_piece n hk hxI.1.le (lt_of_le_of_ne hxI.2 hx)]

private lemma abel_range (g : ℕ → ℝ) :
    ∀ m : ℕ, ∑ k ∈ range m, (k : ℝ) * (g (k + 1) - g k) = m * g m - ∑ k ∈ range m, g (k + 1)
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, abel_range g m, sum_range_succ]
    push_cast
    ring

/-- Integration by parts: `I_n(f) - ∫₀¹ f = -∫₀¹ f'(t) K(t) dt` for absolutely continuous `f`. -/
theorem quadError_eq (n : ℕ) (hn : 0 < n) {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    quadError n f = -∫ x in (0 : ℝ)..1, deriv f x * kernel n x := by
  have hm0 := positiveNodes_card_pos n hn
  have hm : ((positiveNodes n).card : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hf' := hf.intervalIntegrable_deriv
  -- `∫₀¹ f = f 1 - ∫₀¹ f'(x) x dx`
  have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 1 := by
    have h := (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := (1 : ℝ))).
      absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    refine h.congr fun x _ => ?_
    simp
  have hibp := hf.integral_mul_deriv_eq_deriv_mul hid
  simp only [deriv_id'', mul_one, mul_zero, sub_zero] at hibp
  -- pieces of `∫₀¹ f'(t) N(t) dt`
  have hb0 : breakpoint n 0 = 0 := by simp [breakpoint]
  have hbm : breakpoint n (positiveNodes n).card = 1 := by
    simp only [breakpoint, hm0.ne', ↓reduceIte]
    exact node_card n hn
  have hsub : ∀ k < (positiveNodes n).card,
      Set.uIcc (breakpoint n k) (breakpoint n (k + 1)) ⊆ Set.uIcc 0 1 := by
    intro k hk
    rw [Set.uIcc_of_le zero_le_one]
    exact Set.uIcc_subset_Icc (breakpoint_mem n hk.le) (breakpoint_mem n (by omega))
  have hae : ∀ k < (positiveNodes n).card, ∀ᵐ x ∂volume,
      x ∈ Set.uIoc (breakpoint n k) (breakpoint n (k + 1)) →
        deriv f x * countBelow n x = (k : ℝ) * deriv f x := by
    intro k hk
    filter_upwards [count_ae_piece n hn hk] with x hx hxI
    rw [hx hxI, mul_comm]
  have hpiece_int : ∀ k < (positiveNodes n).card, IntervalIntegrable
      (fun x => deriv f x * countBelow n x) volume (breakpoint n k) (breakpoint n (k + 1)) := by
    intro k hk
    refine (((hf'.mono_set (hsub k hk)).const_mul (k : ℝ))).congr_ae ?_
    have h := (ae_restrict_iff' measurableSet_uIoc).mpr (hae k hk)
    filter_upwards [h] with x hx
    exact hx.symm
  have hpiece : ∀ k ∈ range (positiveNodes n).card,
      ∫ x in breakpoint n k..breakpoint n (k + 1), deriv f x * countBelow n x =
        (k : ℝ) * (f (breakpoint n (k + 1)) - f (breakpoint n k)) := by
    intro k hk
    have hk' := mem_range.mp hk
    rw [intervalIntegral.integral_congr_ae (hae k hk'), intervalIntegral.integral_const_mul,
      ((hf.mono (hsub k hk'))).integral_deriv_eq_sub]
  have hsplit : ∑ k ∈ range (positiveNodes n).card,
      ∫ x in breakpoint n k..breakpoint n (k + 1), deriv f x * countBelow n x =
        ∫ x in (0 : ℝ)..1, deriv f x * countBelow n x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x => deriv f x * countBelow n x) (a := breakpoint n)
      (n := (positiveNodes n).card) hpiece_int
    rw [hb0, hbm] at h
    exact h
  have hN : ∫ x in (0 : ℝ)..1, deriv f x * countBelow n x =
      (positiveNodes n).card * f 1 -
        ∑ k ∈ Icc 1 (positiveNodes n).card, f (node n k) := by
    rw [← hsplit, sum_congr rfl hpiece,
      abel_range (fun k => f (breakpoint n k)) (positiveNodes n).card, hbm,
      sum_Icc_one_eq_sum_range]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    simp only [breakpoint, Nat.add_one_ne_zero, ↓reduceIte]
  have hintN : IntervalIntegrable (fun x => deriv f x * countBelow n x) volume 0 1 := by
    have h := IntervalIntegrable.trans_iterate hpiece_int
    rw [hb0, hbm] at h
    exact h
  have hintX : IntervalIntegrable (fun x => deriv f x * x) volume 0 1 :=
    hf'.mul_continuousOn continuousOn_id
  have hK : ∫ x in (0 : ℝ)..1, deriv f x * kernel n x =
      (∫ x in (0 : ℝ)..1, deriv f x * countBelow n x) / (positiveNodes n).card -
        ∫ x in (0 : ℝ)..1, deriv f x * x := by
    have h : ∀ x, deriv f x * kernel n x =
        deriv f x * countBelow n x / (positiveNodes n).card - deriv f x * x := by
      intro x
      rw [kernel]
      ring
    have hintN' : IntervalIntegrable
        (fun x => deriv f x * countBelow n x / (positiveNodes n).card) volume 0 1 :=
      hintN.div_const _
    simp_rw [h]
    rw [intervalIntegral.integral_sub hintN' hintX, intervalIntegral.integral_div]
  rw [quadError, hibp, hK, hN]
  field_simp <;> ring

/-! ### Cauchy–Schwarz and the extremal function -/

/-- Admissible test functions for (1.2): continuous representatives of `H¹(0,1)` with
`‖f'‖₂ ≤ 1`, that is, absolutely continuous `f` with `∫₀¹ f'² ≤ 1`. -/
def SobolevBall (f : ℝ → ℝ) : Prop :=
  AbsolutelyContinuousOnInterval f 0 1 ∧
    IntervalIntegrable (fun x => deriv f x ^ 2) volume 0 1 ∧
      ∫ x in (0 : ℝ)..1, deriv f x ^ 2 ≤ 1

private lemma integral_kernel_sq_pos (n : ℕ) (hn : 0 < n) :
    0 < ∫ x in (0 : ℝ)..1, kernel n x ^ 2 := by
  rw [integral_kernel_sq n hn]
  have hm : (0 : ℝ) < (positiveNodes n).card := by exact_mod_cast positiveNodes_card_pos n hn
  have hE := energy_nonneg (positiveNodes n).card (node n)
  positivity

/-- Cauchy–Schwarz: `|∫₀¹ f' K| ≤ ‖K‖₂` on the Sobolev unit ball. -/
theorem abs_integral_deriv_mul_kernel_le (n : ℕ) (hn : 0 < n) {f : ℝ → ℝ} (hf : SobolevBall f) :
    |∫ x in (0 : ℝ)..1, deriv f x * kernel n x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, kernel n x ^ 2) := by
  obtain ⟨hac, hsq, hle⟩ := hf
  have hm : ((positiveNodes n).card : ℝ) ≠ 0 := by
    exact_mod_cast (positiveNodes_card_pos n hn).ne'
  have hf' := hac.intervalIntegrable_deriv
  -- integrability of `f' K` from the representation `K = N/m - x`
  have hfK : IntervalIntegrable (fun x => deriv f x * kernel n x) volume 0 1 := by
    have hpos := positiveNodes_card_pos n hn
    have hb0 : breakpoint n 0 = 0 := by simp [breakpoint]
    have hbm : breakpoint n (positiveNodes n).card = 1 := by
      simp only [breakpoint, hpos.ne', ↓reduceIte]
      exact node_card n hn
    have hsub : ∀ k < (positiveNodes n).card,
        Set.uIcc (breakpoint n k) (breakpoint n (k + 1)) ⊆ Set.uIcc 0 1 := by
      intro k hk
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.uIcc_subset_Icc (breakpoint_mem n hk.le) (breakpoint_mem n (by omega))
    have hpiece : ∀ k < (positiveNodes n).card, IntervalIntegrable
        (fun x => deriv f x * countBelow n x) volume (breakpoint n k) (breakpoint n (k + 1)) := by
      intro k hk
      refine (((hf'.mono_set (hsub k hk)).const_mul (k : ℝ))).congr_ae ?_
      have h := (ae_restrict_iff' measurableSet_uIoc).mpr (count_ae_piece n hn hk)
      filter_upwards [h] with x hx
      rw [hx, mul_comm]
    have hN := IntervalIntegrable.trans_iterate hpiece
    rw [hb0, hbm] at hN
    have h := (hN.div_const ((positiveNodes n).card : ℝ)).sub
      (hf'.mul_continuousOn continuousOn_id)
    refine h.congr fun x _ => ?_
    simp only [Pi.sub_apply, kernel, id]
    ring
  have hK2 := intervalIntegrable_kernel_sq n hn
  set A := ∫ x in (0 : ℝ)..1, deriv f x ^ 2 with hA
  set B := ∫ x in (0 : ℝ)..1, deriv f x * kernel n x with hB
  set C := ∫ x in (0 : ℝ)..1, kernel n x ^ 2 with hC
  have hCpos : 0 < C := integral_kernel_sq_pos n hn
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hexp : ∫ x in (0 : ℝ)..1, (deriv f x - t * kernel n x) ^ 2 =
        A - 2 * t * B + t ^ 2 * C := by
      have h : ∀ x, (deriv f x - t * kernel n x) ^ 2 =
          deriv f x ^ 2 - 2 * t * (deriv f x * kernel n x) + t ^ 2 * kernel n x ^ 2 := by
        intro x
        ring
      have i3 : IntervalIntegrable (fun x => 2 * t * (deriv f x * kernel n x)) volume 0 1 :=
        hfK.const_mul _
      have i1 : IntervalIntegrable
          (fun x => deriv f x ^ 2 - 2 * t * (deriv f x * kernel n x)) volume 0 1 := hsq.sub i3
      have i2 : IntervalIntegrable (fun x => t ^ 2 * kernel n x ^ 2) volume 0 1 :=
        hK2.const_mul _
      simp_rw [h]
      rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_sub hsq i3,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← hexp]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _
  have hC0 : C ≠ 0 := hCpos.ne'
  have hB2 : B ^ 2 ≤ C := by
    have h := hquad (B / C)
    have hA1 : A ≤ 1 := hle
    have hBAC : B ^ 2 ≤ A * C := by
      have h' : 0 ≤ A - B ^ 2 / C := by
        have e1 : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
          field_simp <;> ring
        linarith
      have h'' := mul_nonneg h' hCpos.le
      have e : (A - B ^ 2 / C) * C = A * C - B ^ 2 := by
        field_simp <;> ring
      linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hA1) hCpos.le]
  exact Real.abs_le_sqrt hB2

/-- B6. Equation (1.2): the worst-case equal-weight Farey quadrature error over the Sobolev unit
ball is `√(E/m + 1/(3m²))`, and some admissible function attains it. -/
theorem sobolev_worst_case (n : ℕ) (hn : 0 < n) :
    IsGreatest {e : ℝ | ∃ f, SobolevBall f ∧ e = |quadError n f|}
      (Real.sqrt (energy (positiveNodes n).card (node n) / (positiveNodes n).card +
        1 / (3 * ((positiveNodes n).card : ℝ) ^ 2))) := by
  rw [← integral_kernel_sq n hn]
  set C := ∫ x in (0 : ℝ)..1, kernel n x ^ 2 with hC
  have hCpos : 0 < C := integral_kernel_sq_pos n hn
  set s := Real.sqrt C with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr hCpos
  have hs2 : s ^ 2 = C := Real.sq_sqrt hCpos.le
  constructor
  · -- the extremal function `f(x) = -∫₀ˣ K/s`
    have hKint := intervalIntegrable_kernel n hn
    have hgint : IntervalIntegrable (fun t => -(kernel n t / s)) volume 0 1 :=
      (hKint.div_const s).neg
    set g : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, -(kernel n t / s) with hg
    have hac : AbsolutelyContinuousOnInterval g 0 1 :=
      hgint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
    have hderiv : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → deriv g x = -(kernel n x / s) := by
      filter_upwards [hgint.ae_hasDerivAt_integral] with x hx hxI
      exact (hx (Set.uIoc_subset_uIcc hxI) 0 (by simp)).deriv
    have hderiv' : (fun x => deriv g x ^ 2) =ᵐ[volume.restrict (Set.uIoc 0 1)]
        fun x => kernel n x ^ 2 / s ^ 2 := by
      have h := (ae_restrict_iff' measurableSet_uIoc).mpr hderiv
      filter_upwards [h] with x hx
      rw [hx]
      ring
    have hs0 : s ≠ 0 := hspos.ne'
    have hsq : IntervalIntegrable (fun x => deriv g x ^ 2) volume 0 1 :=
      ((intervalIntegrable_kernel_sq n hn).div_const (s ^ 2)).congr_ae hderiv'.symm
    have h2 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 → deriv g x ^ 2 = kernel n x ^ 2 / C :=
      hderiv.mono fun x hx hxI => by rw [hx hxI, ← hs2]; ring
    have hnorm : ∫ x in (0 : ℝ)..1, deriv g x ^ 2 = 1 := by
      rw [intervalIntegral.integral_congr_ae h2, intervalIntegral.integral_div, ← hC]
      exact div_self hCpos.ne'
    refine ⟨g, ⟨hac, hsq, hnorm.le⟩, ?_⟩
    rw [quadError_eq n hn hac]
    have h3 : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) 1 →
        deriv g x * kernel n x = -(kernel n x ^ 2 / s) :=
      hderiv.mono fun x hx hxI => by rw [hx hxI]; ring
    have hval : ∫ x in (0 : ℝ)..1, deriv g x * kernel n x = -(C / s) := by
      rw [intervalIntegral.integral_congr_ae h3, intervalIntegral.integral_neg,
        intervalIntegral.integral_div, ← hC]
    rw [hval, neg_neg, abs_of_pos (div_pos hCpos hspos), ← hs2]
    field_simp <;> ring
  · rintro e ⟨f, hf, rfl⟩
    rw [quadError_eq n hn hf.1, abs_neg]
    exact abs_integral_deriv_mul_kernel_le n hn hf

/-- Equation (1.2) in the form of the paper: the worst-case error equals `W₂(νₙ, λ)`, the square
root of the least transport cost in (1.1). -/
theorem sobolev_eq_transport (n : ℕ) (hn : 0 < n) :
    IsGreatest {e : ℝ | ∃ f, SobolevBall f ∧ e = |quadError n f|}
      (Real.sqrt (sInf {c : ℝ | ∃ π : Plan, Admissible (positiveNodes n).card π ∧
        evaluatePlan (positiveNodes n).card π (quadraticCost (node n)) = c})) := by
  rw [(transport_formula n hn).csInf_eq]
  exact sobolev_worst_case n hn

end
end Farey
