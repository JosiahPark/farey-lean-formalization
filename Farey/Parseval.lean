import Farey.Divisor
import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# B2 · The Parseval step of Lemma 2.1

Statements follow arXiv:2612.25953v1, Lemma 2.1 and its proof. With
`D(x) = N(x) - m x + 1/2` we compute `∫₀¹ D²` twice:

* by intervals between consecutive nodes, `∫₀¹ D² = m E(n) + 1/12`;
* through the grid decomposition `D(x) = -∑_{d ≤ n} M(n/d) ψ(dx)`, with
  `ψ(t) = {t} - 1/2`, and Franel's integral
  `∫₀¹ ψ(ax) ψ(bx) dx = gcd(a,b)² / (12ab)`, so that `∫₀¹ D² = vᵀGv / 12`.

The paper evaluates the second integral by Parseval. Franel's integral packages the same
Fourier computation (`∑_{k ≥ 1} k⁻² = π²/6` against the coefficients of `ψ`) in elementary
form: here it follows from Hermite's identity and periodicity.
-/

namespace Farey
noncomputable section
open Finset MeasureTheory

/-! ### The sawtooth `ψ` -/

/-- `ψ(t) = {t} - 1/2`. -/
def saw (t : ℝ) : ℝ := Int.fract t - 1 / 2

theorem saw_add_natCast (t : ℝ) (k : ℕ) : saw (t + k) = saw t := by
  rw [saw, saw, Int.fract_add_natCast]

theorem abs_saw_le (t : ℝ) : |saw t| ≤ 1 / 2 := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  rw [saw, abs_le]
  constructor <;> linarith

theorem measurable_saw : Measurable saw := measurable_fract.sub_const _

private lemma sum_range_cast (a : ℕ) : ∑ r ∈ range a, (r : ℝ) = (a : ℝ) * ((a : ℝ) - 1) / 2 := by
  induction a with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Hermite's identity for the sawtooth: `∑_{r < a} ψ(t + r/a) = ψ(at)`. -/
theorem sum_saw_add_div (t : ℝ) {a : ℕ} (ha : 0 < a) :
    ∑ r ∈ range a, saw (t + r / a) = saw (a * t) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hfl : (∑ r ∈ range a, (⌊t + r / a⌋ : ℝ)) = (⌊(a : ℝ) * t⌋ : ℝ) := by
    exact_mod_cast Int.sum_floor_add_div t a
  have hsplit : ∑ r ∈ range a, saw (t + r / a) =
      a * t + (∑ r ∈ range a, (r : ℝ)) / a - ∑ r ∈ range a, (⌊t + r / a⌋ : ℝ) - a / 2 := by
    simp only [saw, ← Int.self_sub_floor, sum_sub_distrib, sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, sum_div]
    ring
  rw [hsplit, hfl, sum_range_cast, saw, ← Int.self_sub_floor]
  field_simp <;> ring

/-! ### Integrability -/

theorem intervalIntegrable_saw_mul {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (u v : ℝ) : IntervalIntegrable (fun y => saw (φ y) * saw (ψ y)) volume u v := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := 1 / 4) ?_
    ((measurable_saw.comp hφ).mul (measurable_saw.comp hψ)).aestronglyMeasurable ?_
  · rw [Real.volume_uIoc]
    exact ENNReal.ofReal_ne_top
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |saw (φ y)| * |saw (ψ y)| ≤ 1 / 2 * (1 / 2) :=
          mul_le_mul (abs_saw_le _) (abs_saw_le _) (abs_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num

/-- Splitting `[0, a]` into unit cells: `∫₀¹ H(ax) dx = a⁻¹ ∑_{k < a} ∫₀¹ H(y + k) dy`. -/
theorem integral_comp_natCast_mul {H : ℝ → ℝ} {a : ℕ} (ha : 0 < a)
    (hH : ∀ u v : ℝ, IntervalIntegrable H volume u v) :
    ∫ x in (0 : ℝ)..1, H (a * x) = (1 / a) * ∑ k ∈ range a, ∫ y in (0 : ℝ)..1, H (y + k) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [intervalIntegral.integral_comp_mul_left H ha', mul_zero, mul_one, smul_eq_mul, one_div]
  congr 1
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := H)
    (a := fun k : ℕ => (k : ℝ)) (n := a) (fun k _ => hH _ _)
  simp only [Nat.cast_zero] at hsplit
  rw [← hsplit]
  refine sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_comp_add_right H (k : ℝ), zero_add, Nat.cast_succ,
    add_comm (1 : ℝ)]

/-! ### Franel's integral -/

/-- For coprime `a, b`, the shifts `b k / a` run over all residues modulo `a`. -/
theorem sum_saw_coprime (s : ℝ) {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) :
    ∑ k ∈ range a, saw (s + ((b * k : ℕ) : ℝ) / a) = saw (a * s) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hinj : Set.InjOn (fun k => b * k % a) (range a : Set ℕ) := by
    intro x hx y hy h
    have hmod : b * x ≡ b * y [MOD a] := h
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hab hmod)
      (mem_range.mp hx) (mem_range.mp hy)
  have himg : (range a).image (fun k => b * k % a) = range a := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨k, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ ha)
    · rw [card_image_of_injOn hinj]
  rw [← sum_saw_add_div s ha]
  symm
  calc ∑ r ∈ range a, saw (s + r / a)
      = ∑ r ∈ (range a).image (fun k => b * k % a), saw (s + r / a) := by rw [himg]
    _ = ∑ k ∈ range a, saw (s + ((b * k % a : ℕ) : ℝ) / a) := sum_image hinj
    _ = ∑ k ∈ range a, saw (s + ((b * k : ℕ) : ℝ) / a) := by
        refine sum_congr rfl fun k _ => ?_
        have hdiv : ((b * k : ℕ) : ℝ) = a * ((b * k / a : ℕ) : ℝ) + ((b * k % a : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod (b * k) a).symm
        have : ((b * k : ℕ) : ℝ) / a = ((b * k % a : ℕ) : ℝ) / a + ((b * k / a : ℕ) : ℝ) := by
          rw [hdiv]
          field_simp <;> ring
        rw [this, ← add_assoc, saw_add_natCast]

/-- The integrand `ψ(y) ψ(b y / a)` used in one Franel reduction step. -/
def franelH (a b : ℕ) (y : ℝ) : ℝ := saw y * saw (b * y / a)

/-- One reduction step of Franel's integral for coprime `a, b`. -/
theorem franel_step {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b) :
    ∫ x in (0 : ℝ)..1, saw (a * x) * saw (b * x) =
      (1 / a) * ∫ y in (0 : ℝ)..1, saw y * saw (b * y) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hH : ∀ u v : ℝ, IntervalIntegrable (franelH a b) volume u v :=
    fun u v => intervalIntegrable_saw_mul (φ := fun y => y) (ψ := fun y => b * y / a)
      measurable_id (by fun_prop) u v
  have h1 : ∫ x in (0 : ℝ)..1, saw (a * x) * saw (b * x) =
      ∫ x in (0 : ℝ)..1, franelH a b (a * x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [franelH]
    congr 2
    field_simp <;> ring
  have hint : ∀ k ∈ range a,
      IntervalIntegrable (fun y => franelH a b (y + k)) volume 0 1 := fun k _ =>
    intervalIntegrable_saw_mul (φ := fun y => y + k) (ψ := fun y => b * (y + k) / a)
      (by fun_prop) (by fun_prop) 0 1
  rw [h1, integral_comp_natCast_mul ha hH, ← intervalIntegral.integral_finsetSum hint]
  congr 1
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hterm : ∀ k ∈ range a, franelH a b (y + k) =
      saw y * saw (b * y / a + ((b * k : ℕ) : ℝ) / a) := by
    intro k _
    rw [franelH, saw_add_natCast]
    congr 2
    push_cast
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_saw_coprime _ ha hab]
  congr 2
  field_simp <;> ring

private lemma integral_saw_sq : ∫ y in (0 : ℝ)..1, saw y * saw ((1 : ℕ) * y) = 1 / 12 := by
  have hcongr : ∫ y in (0 : ℝ)..1, saw y * saw ((1 : ℕ) * y) =
      ∫ y in (0 : ℝ)..1, (y - 1 / 2) ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (1 : ℝ)] with y hy hyI
    rw [Set.uIoc_of_le zero_le_one] at hyI
    have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hyI.1.le, lt_of_le_of_ne hyI.2 hy⟩
    simp only [saw, Nat.cast_one, one_mul, hfr]
    ring
  rw [hcongr]
  have hd : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ => (y - 1 / 2) ^ 3 / 3) ((y - 1 / 2) ^ 2) y := by
    intro y _
    convert (((hasDerivAt_id' y).sub_const (1 / 2 : ℝ)).pow 3).div_const 3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun y : ℝ => (y - 1 / 2) ^ 2).intervalIntegrable 0 1)]
  norm_num

/-- Franel's integral for coprime `a, b ≥ 1`. -/
theorem franel_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ∫ x in (0 : ℝ)..1, saw (a * x) * saw (b * x) = 1 / (12 * a * b) := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 := franel_step ha hab
  have h2 := franel_step hb (Nat.coprime_one_right b)
  have hswap : ∫ y in (0 : ℝ)..1, saw y * saw (b * y) =
      ∫ x in (0 : ℝ)..1, saw (b * x) * saw ((1 : ℕ) * x) := by
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [Nat.cast_one, one_mul]
    ring
  rw [h1, hswap, h2, integral_saw_sq]
  field_simp <;> ring

/-- The integrand `ψ(a' y) ψ(b' y)` after removing the common factor `gcd(a,b)`. -/
def franelG (a b : ℕ) (y : ℝ) : ℝ := saw (a * y) * saw (b * y)

/-- Franel's integral: `∫₀¹ ψ(ax) ψ(bx) dx = gcd(a,b)² / (12ab)` for `a, b ≥ 1`. -/
theorem franel_integral {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, saw (a * x) * saw (b * x) = (Nat.gcd a b : ℝ) ^ 2 / (12 * a * b) := by
  obtain ⟨a', b', hcop, hae, hbe⟩ := Nat.exists_coprime a b
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  have ha1 : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · rw [h, zero_mul] at hae
      omega
    · exact h
  have hb1 : 0 < b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · rw [h, zero_mul] at hbe
      omega
    · exact h
  have hae' : (a : ℝ) = a' * (Nat.gcd a b : ℝ) := by exact_mod_cast hae
  have hbe' : (b : ℝ) = b' * (Nat.gcd a b : ℝ) := by exact_mod_cast hbe
  have hg' : (Nat.gcd a b : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have ha1' : (a' : ℝ) ≠ 0 := by exact_mod_cast ha1.ne'
  have hb1' : (b' : ℝ) ≠ 0 := by exact_mod_cast hb1.ne'
  have hHint : ∀ u v : ℝ, IntervalIntegrable (franelG a' b') volume u v :=
    fun u v => intervalIntegrable_saw_mul (φ := fun y => a' * y) (ψ := fun y => b' * y)
      (by fun_prop) (by fun_prop) u v
  have h1 : ∫ x in (0 : ℝ)..1, saw (a * x) * saw (b * x) =
      ∫ x in (0 : ℝ)..1, franelG a' b' (Nat.gcd a b * x) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [franelG, hae', hbe']
    simp only [mul_assoc]
  have hper : ∀ k ∈ range (Nat.gcd a b), ∫ y in (0 : ℝ)..1, franelG a' b' (y + k) =
      ∫ y in (0 : ℝ)..1, saw (a' * y) * saw (b' * y) := by
    intro k _
    refine intervalIntegral.integral_congr fun y _ => ?_
    have e1 : (a' : ℝ) * (y + k) = a' * y + ((a' * k : ℕ) : ℝ) := by push_cast; ring
    have e2 : (b' : ℝ) * (y + k) = b' * y + ((b' * k : ℕ) : ℝ) := by push_cast; ring
    rw [franelG, e1, e2, saw_add_natCast, saw_add_natCast]
  rw [h1, integral_comp_natCast_mul hg hHint, sum_congr rfl hper, sum_const, card_range,
    nsmul_eq_mul, franel_coprime ha1 hb1 hcop, hae', hbe']
  field_simp <;> ring

/-! ### The discrepancy function -/

/-- `N(x) = #{1 ≤ k ≤ m : a_k ≤ x}`. -/
def countBelow (n : ℕ) (x : ℝ) : ℕ :=
  ((Icc 1 (positiveNodes n).card).filter (fun k => node n k ≤ x)).card

/-- The centered discrepancy `D(x) = N(x) - m x + 1/2`. -/
def discrepancy (n : ℕ) (x : ℝ) : ℝ :=
  (countBelow n x : ℝ) - (positiveNodes n).card * x + 1 / 2

/-- The grid decomposition of B1 for real test functions. -/
theorem farey_grid_decomposition_real (n : ℕ) (f : ℚ → ℝ) :
    ∑ q ∈ positiveNodes n, f q =
      ∑ d ∈ Icc 1 n, (mertens (n / d) : ℝ) * ∑ j ∈ Icc 1 d, f ((j : ℚ) / d) := by
  have h := farey_grid_decomposition n (fun q => (f q : ℂ))
  first
  | exact_mod_cast h
  | (apply Complex.ofReal_injective; push_cast; exact h)

private lemma countBelow_eq_sum (n : ℕ) (x : ℝ) :
    (countBelow n x : ℝ) = ∑ q ∈ positiveNodes n, if (q : ℝ) ≤ x then (1 : ℝ) else 0 := by
  rw [countBelow, natCast_card_filter]
  have hs := sum_image (f := fun q : ℚ => if (q : ℝ) ≤ x then (1 : ℝ) else 0)
    (s := (univ : Finset (Fin (positiveNodes n).card)))
    (g := orderedNodes n) (orderedNodes n).injective.injOn
  have hi : image (orderedNodes n) univ = positiveNodes n :=
    image_orderEmbOfFin_univ (positiveNodes n) rfl
  rw [hi] at hs
  rw [hs]
  apply sum_bij (fun k hk =>
    (⟨k - 1, by have := mem_Icc.mp hk; omega⟩ : Fin (positiveNodes n).card))
  · intro k _
    exact mem_univ _
  · intro a ha b hb he
    have := mem_Icc.mp ha
    have := mem_Icc.mp hb
    have hv : a - 1 = b - 1 := congrArg Fin.val he
    omega
  · intro i _
    refine ⟨i.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    apply Fin.ext
    simp
  · intro k hk
    have h : k - 1 < (positiveNodes n).card := by
      have := mem_Icc.mp hk
      omega
    simp only [node, h, dite_true]

/-- `N(x) = ∑_{d ≤ n} M(n/d) ⌊dx⌋` on `[0, 1]`. -/
theorem countBelow_grid (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (countBelow n x : ℝ) = ∑ d ∈ Icc 1 n, (mertens (n / d) : ℝ) * (⌊(d : ℝ) * x⌋₊ : ℝ) := by
  rw [countBelow_eq_sum, farey_grid_decomposition_real n (fun q => if (q : ℝ) ≤ x then 1 else 0)]
  refine sum_congr rfl fun d hd => ?_
  congr 1
  have hd1 := (mem_Icc.mp hd).1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
  rw [sum_boole]
  congr 1
  have hfilter : (Icc 1 d).filter (fun j : ℕ => (((j : ℚ) / d : ℚ) : ℝ) ≤ x) =
      Icc 1 ⌊(d : ℝ) * x⌋₊ := by
    ext j
    simp only [mem_filter, mem_Icc]
    have key : (((j : ℚ) / d : ℚ) : ℝ) ≤ x ↔ j ≤ ⌊(d : ℝ) * x⌋₊ := by
      push_cast
      rw [div_le_iff₀ hdpos, Nat.le_floor_iff (mul_nonneg hdpos.le hx0)]
      constructor <;> intro h <;> linarith
    rw [key]
    have hfloor : ⌊(d : ℝ) * x⌋₊ ≤ d := Nat.floor_le_of_le (mul_le_of_le_one_right hdpos.le hx1)
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans hfloor⟩, h2⟩
  rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel]

private lemma card_grid (n : ℕ) :
    ((positiveNodes n).card : ℝ) = ∑ d ∈ Icc 1 n, (mertens (n / d) : ℝ) * d := by
  have h := farey_grid_decomposition_real n (fun _ => 1)
  simp only [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel] at h
  exact h

/-- `D(x) = -∑_{d ≤ n} M(n/d) ψ(dx)` on `[0, 1]`. -/
theorem discrepancy_eq (n : ℕ) (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    discrepancy n x = -∑ d ∈ Icc 1 n, (mertens (n / d) : ℝ) * saw (d * x) := by
  have hmass : ∑ d ∈ Icc 1 n, (mertens (n / d) : ℝ) = 1 := by exact_mod_cast mobius_mass n hn
  have hfl : ∀ d ∈ Icc 1 n,
      (mertens (n / d) : ℝ) * (⌊(d : ℝ) * x⌋₊ : ℝ) =
        (mertens (n / d) : ℝ) * ((d : ℝ) * x - Int.fract ((d : ℝ) * x)) := by
    intro d _
    rw [← Int.self_sub_floor, sub_sub_cancel]
    congr 1
    exact_mod_cast Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg d) hx0)
  have hhalf : (1 : ℝ) / 2 = (∑ d ∈ Icc 1 n, (mertens (n / d) : ℝ)) / 2 := by rw [hmass]
  rw [discrepancy, countBelow_grid n hx0 hx1, card_grid n, sum_congr rfl hfl, hhalf, sum_mul,
    sum_div, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [saw]
  ring

/-! ### `∫₀¹ D² = vᵀGv / 12` -/

/-- `∫₀¹ D² = vᵀGv / 12`. -/
theorem integral_discrepancy_sq_eq_gcdForm (n : ℕ) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..1, discrepancy n x ^ 2 = gcdForm n / 12 := by
  have hcongr : ∫ x in (0 : ℝ)..1, discrepancy n x ^ 2 =
      ∫ x in (0 : ℝ)..1, ∑ p ∈ Icc 1 n ×ˢ Icc 1 n,
        mobiusVector n p.1 * mobiusVector n p.2 * (saw (p.1 * x) * saw (p.2 * x)) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [discrepancy_eq n hn hx.1 hx.2, neg_sq, sq, sum_mul_sum, sum_product]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [mobiusVector]
    ring
  have hint : ∀ p ∈ Icc 1 n ×ˢ Icc 1 n, IntervalIntegrable
      (fun x => mobiusVector n p.1 * mobiusVector n p.2 * (saw (p.1 * x) * saw (p.2 * x)))
      volume 0 1 :=
    fun p _ => (intervalIntegrable_saw_mul (by fun_prop) (by fun_prop) 0 1).const_mul _
  rw [hcongr, intervalIntegral.integral_finsetSum hint, gcdForm, ← sum_product', sum_div]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨ha, hb⟩ := mem_product.mp hp
  rw [intervalIntegral.integral_const_mul, franel_integral (mem_Icc.mp ha).1 (mem_Icc.mp hb).1]
  ring

/-! ### `∫₀¹ D² = m E(n) + 1/12` by intervals -/

/-- Breakpoints `0 = p₀ < p₁ < ⋯ < p_m = 1`. -/
def breakpoint (n k : ℕ) : ℝ := if k = 0 then 0 else node n k

private lemma node_strictMono (n : ℕ) : StrictMonoOn (node n) (Icc 1 (positiveNodes n).card) := by
  intro i hi j hj hij
  change i ∈ Icc 1 (positiveNodes n).card at hi
  change j ∈ Icc 1 (positiveNodes n).card at hj
  have hi' := mem_Icc.mp hi
  have hj' := mem_Icc.mp hj
  have h₁ : i - 1 < (positiveNodes n).card := by omega
  have h₂ : j - 1 < (positiveNodes n).card := by omega
  simp only [node, h₁, h₂, dite_true]
  exact Rat.cast_lt.mpr ((orderedNodes n).strictMono (show
    (⟨i - 1, h₁⟩ : Fin (positiveNodes n).card) < ⟨j - 1, h₂⟩ from (show i - 1 < j - 1 by omega)))

private lemma node_pos (n k : ℕ) (hk : k ∈ Icc 1 (positiveNodes n).card) : 0 < node n k := by
  have h : k - 1 < (positiveNodes n).card := by have := mem_Icc.mp hk; omega
  simp only [node, h, dite_true]
  exact_mod_cast ((mem_positiveNodes n _).mp (orderedNodes_mem n ⟨k - 1, h⟩)).1

/-- The last node is `1`. -/
theorem node_card (n : ℕ) (hn : 0 < n) : node n (positiveNodes n).card = 1 := by
  have hm := positiveNodes_card_pos n hn
  have hlt : (positiveNodes n).card - 1 < (positiveNodes n).card := by omega
  have h1 : (1 : ℚ) ∈ positiveNodes n :=
    (mem_positiveNodes n 1).mpr ⟨one_pos, le_rfl, by rw [Rat.den_one]; exact hn⟩
  have hmax : (positiveNodes n).max' ⟨1, h1⟩ = 1 :=
    le_antisymm (max'_le _ _ _ fun q hq => ((mem_positiveNodes n q).mp hq).2.1) (le_max' _ _ h1)
  simp only [node, hlt, dite_true, orderedNodes]
  rw [orderEmbOfFin_last rfl hm, hmax, Rat.cast_one]

private lemma breakpoint_lt (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : k < (positiveNodes n).card) :
    breakpoint n k < breakpoint n (k + 1) := by
  have hk1 : k + 1 ∈ Icc 1 (positiveNodes n).card := mem_Icc.mpr ⟨by omega, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [show breakpoint n 0 = 0 by simp [breakpoint],
      show breakpoint n (0 + 1) = node n 1 by simp [breakpoint]]
    exact node_pos n 1 hk1
  · simp only [breakpoint, hpos.ne', Nat.add_one_ne_zero, ↓reduceIte]
    exact node_strictMono n (mem_Icc.mpr ⟨hpos, hk.le⟩) hk1 (Nat.lt_succ_self k)

private lemma count_on_piece (n : ℕ) {k : ℕ} (hk : k < (positiveNodes n).card) {x : ℝ}
    (hx1 : breakpoint n k ≤ x) (hx2 : x < breakpoint n (k + 1)) : countBelow n x = k := by
  unfold countBelow
  have hk1 : k + 1 ∈ Icc 1 (positiveNodes n).card := mem_Icc.mpr ⟨by omega, by omega⟩
  have hx2' : x < node n (k + 1) := by
    simpa only [breakpoint, Nat.add_one_ne_zero, ↓reduceIte] using hx2
  have hfilter : (Icc 1 (positiveNodes n).card).filter (fun j => node n j ≤ x) = Icc 1 k := by
    ext j
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hj1, hjm⟩, hjx⟩
      refine ⟨hj1, ?_⟩
      by_contra hjk
      push_neg at hjk
      have hmono : node n (k + 1) ≤ node n j :=
        (node_strictMono n).monotoneOn hk1 (mem_Icc.mpr ⟨hj1, hjm⟩) hjk
      linarith
    · rintro ⟨hj1, hjk⟩
      refine ⟨⟨hj1, by omega⟩, ?_⟩
      have hk0 : k ≠ 0 := by omega
      have hx1' : node n k ≤ x := by simpa only [breakpoint, hk0, ↓reduceIte] using hx1
      have hmono : node n j ≤ node n k :=
        (node_strictMono n).monotoneOn (mem_Icc.mpr ⟨hj1, by omega⟩)
          (mem_Icc.mpr ⟨by omega, hk.le⟩) hjk
      linarith
  rw [hfilter, Nat.card_Icc, Nat.add_sub_cancel]

private lemma piece_ae (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : k < (positiveNodes n).card) :
    ∀ᵐ x ∂volume, x ∈ Set.uIoc (breakpoint n k) (breakpoint n (k + 1)) →
      discrepancy n x ^ 2 =
        ((k : ℝ) + 1 / 2 - (positiveNodes n).card * x) ^ 2 := by
  filter_upwards [Measure.ae_ne volume (breakpoint n (k + 1))] with x hx hxI
  rw [Set.uIoc_of_le (breakpoint_lt n hn hk).le] at hxI
  rw [discrepancy, count_on_piece n hk hxI.1.le (lt_of_le_of_ne hxI.2 hx)]
  ring

private lemma piece_integral (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : k < (positiveNodes n).card) :
    ∫ x in breakpoint n k..breakpoint n (k + 1), discrepancy n x ^ 2 =
      (((k : ℝ) + 1 / 2 - (positiveNodes n).card * breakpoint n k) ^ 3 -
        ((k : ℝ) + 1 / 2 - (positiveNodes n).card * breakpoint n (k + 1)) ^ 3) /
          (3 * (positiveNodes n).card) := by
  have hm0 : ((positiveNodes n).card : ℝ) ≠ 0 := by
    exact_mod_cast (positiveNodes_card_pos n hn).ne'
  rw [intervalIntegral.integral_congr_ae (piece_ae n hn hk)]
  have hd : ∀ x ∈ Set.uIcc (breakpoint n k) (breakpoint n (k + 1)),
      HasDerivAt (fun x : ℝ => -((k : ℝ) + 1 / 2 - (positiveNodes n).card * x) ^ 3 /
        (3 * (positiveNodes n).card))
        (((k : ℝ) + 1 / 2 - (positiveNodes n).card * x) ^ 2) x := by
    intro x _
    convert ((((hasDerivAt_id' x).const_mul ((positiveNodes n).card : ℝ)).const_sub
      ((k : ℝ) + 1 / 2)).pow 3).neg.div_const (3 * ((positiveNodes n).card : ℝ)) using 1
    field_simp <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ =>
      ((k : ℝ) + 1 / 2 - (positiveNodes n).card * x) ^ 2).intervalIntegrable _ _)]
  ring

private lemma piece_integrable (n : ℕ) (hn : 0 < n) {k : ℕ} (hk : k < (positiveNodes n).card) :
    IntervalIntegrable (fun x => discrepancy n x ^ 2) volume
      (breakpoint n k) (breakpoint n (k + 1)) := by
  refine ((by fun_prop : Continuous fun x : ℝ =>
      ((k : ℝ) + 1 / 2 - (positiveNodes n).card * x) ^ 2).intervalIntegrable _ _).congr_ae ?_
  have h := (ae_restrict_iff' measurableSet_uIoc).mpr (piece_ae n hn hk)
  filter_upwards [h] with x hx
  exact hx.symm

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) :
    ∀ m : ℕ, ∑ k ∈ Icc 1 m, f k = ∑ k ∈ range m, f (k + 1)
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, ← sum_Icc_one_eq_sum_range f m, sum_Icc_succ_top (by omega)]

/-- `∫₀¹ D² = m E(n) + 1/12`, computed between consecutive nodes. -/
theorem integral_discrepancy_sq (n : ℕ) (hn : 0 < n) :
    ∫ x in (0 : ℝ)..1, discrepancy n x ^ 2 =
      (positiveNodes n).card * energy (positiveNodes n).card (node n) + 1 / 12 := by
  have hm := positiveNodes_card_pos n hn
  have hm0 : ((positiveNodes n).card : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb0 : breakpoint n 0 = 0 := by simp [breakpoint]
  have hbm : breakpoint n (positiveNodes n).card = 1 := by
    simp only [breakpoint, hm.ne', ↓reduceIte]
    exact node_card n hn
  have hsplit : ∑ k ∈ range (positiveNodes n).card,
      ∫ x in breakpoint n k..breakpoint n (k + 1), discrepancy n x ^ 2 =
        ∫ x in (0 : ℝ)..1, discrepancy n x ^ 2 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x => discrepancy n x ^ 2) (a := breakpoint n) (n := (positiveNodes n).card)
      (fun k hk => piece_integrable n hn hk)
    rw [hb0, hbm] at h
    exact h
  rw [← hsplit, sum_congr rfl fun k hk => piece_integral n hn (mem_range.mp hk), ← sum_div]
  -- Algebra with `u k = m pₖ - k`, which vanishes at `k = 0` and `k = m`.
  set u : ℕ → ℝ := fun k => (positiveNodes n).card * breakpoint n k - k with hu
  have hu0 : u 0 = 0 := by simp [hu, hb0]
  have hum : u (positiveNodes n).card = 0 := by simp [hu, hbm]
  have hshift : ∑ k ∈ range (positiveNodes n).card, (1 / 2 - u k) ^ 3 =
      ∑ k ∈ range (positiveNodes n).card, (1 / 2 - u (k + 1)) ^ 3 := by
    have h1 := sum_range_succ (fun k => (1 / 2 - u k) ^ 3) (positiveNodes n).card
    have h2 := sum_range_succ' (fun k => (1 / 2 - u k) ^ 3) (positiveNodes n).card
    rw [h1, hum, hu0] at h2
    linarith
  have hE : ∑ k ∈ range (positiveNodes n).card, u (k + 1) ^ 2 =
      ((positiveNodes n).card : ℝ) ^ 2 * energy (positiveNodes n).card (node n) := by
    rw [energy, sum_Icc_one_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [hu, breakpoint, Nat.add_one_ne_zero, ↓reduceIte]
    push_cast
    field_simp <;> ring
  have hsum : ∑ k ∈ range (positiveNodes n).card,
      (((k : ℝ) + 1 / 2 - (positiveNodes n).card * breakpoint n k) ^ 3 -
        ((k : ℝ) + 1 / 2 - (positiveNodes n).card * breakpoint n (k + 1)) ^ 3) =
      ((positiveNodes n).card : ℝ) / 4 +
        3 * ∑ k ∈ range (positiveNodes n).card, u (k + 1) ^ 2 := by
    calc _ = ∑ k ∈ range (positiveNodes n).card, ((1 / 2 - u k) ^ 3 + (1 / 2 + u (k + 1)) ^ 3) :=
          sum_congr rfl fun k _ => by simp only [hu]; push_cast; ring
      _ = ∑ k ∈ range (positiveNodes n).card, (1 / 2 - u k) ^ 3 +
            ∑ k ∈ range (positiveNodes n).card, (1 / 2 + u (k + 1)) ^ 3 := sum_add_distrib
      _ = ∑ k ∈ range (positiveNodes n).card, (1 / 2 - u (k + 1)) ^ 3 +
            ∑ k ∈ range (positiveNodes n).card, (1 / 2 + u (k + 1)) ^ 3 := by rw [hshift]
      _ = ∑ k ∈ range (positiveNodes n).card, (1 / 4 + 3 * u (k + 1) ^ 2) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring
      _ = ((positiveNodes n).card : ℝ) / 4 +
            3 * ∑ k ∈ range (positiveNodes n).card, u (k + 1) ^ 2 := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
          ring
  rw [hsum, hE]
  field_simp <;> ring

/-! ### Lemma 2.1 -/

/-- B2. `12 m E(n) + 1 = vᵀGv`, the first equality of Lemma 2.1. -/
theorem parseval_step (n : ℕ) (hn : 0 < n) :
    12 * (positiveNodes n).card * energy (positiveNodes n).card (node n) + 1 = gcdForm n := by
  have h1 := integral_discrepancy_sq n hn
  have h2 := integral_discrepancy_sq_eq_gcdForm n hn
  rw [h1] at h2
  linarith

/-- Lemma 2.1: `12 m E(n) + 1 = vᵀGv = ∑_{d ≤ n} w(d) F(n/d)²`. -/
theorem lemma_2_1 (n : ℕ) (hn : 0 < n) :
    12 * (positiveNodes n).card * energy (positiveNodes n).card (node n) + 1 = gcdForm n ∧
      gcdForm n = ∑ d ∈ Icc 1 n, weight d * fareyF (n / d) ^ 2 :=
  ⟨parseval_step n hn, gcdForm_eq_weighted n⟩

end
end Farey
