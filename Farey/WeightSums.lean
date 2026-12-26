import Farey.Spectrum
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Arithmetic sums for Theorem 7.3 (F3)

* `zetaReal_mul_moebiusSum`: ζ(k) ∑_{a≥1} μ(a)/a^k = 1 for k ≥ 2.
* `sum_weight_mul_real`, `sum_weight_mul`: ∑_{d≤n} w(d) f(d) = ∑_{a≤n} μ(a)/a² ∑_{b≤n/a} f(ba).
* `norm_twistH_le`: |∑_{b≤m} b^(−1−iδ)| ≤ K_δ for δ ≠ 0.
* `tendsto_weightLog_div_log`: (∑_{d≤n} w(d)/d)/log n → 1/ζ(3), the diagonal of (7.18).
* `tendsto_energyT`: (7.18) in the form Q_T(n)/(n log n) → κ_{F,T}/ζ(3).
* `tendsto_card_positiveNodes`: m_n/n² → 3/π².
-/

namespace Farey
noncomputable section

open Finset Filter Topology ArithmeticFunction

/-! ### ζ(k) and ∑ μ(a)/a^k -/

/-- ζ(k) = ∑_{n≥1} n^(−k) as a real number (the n = 0 term is 0). -/
def zetaReal (k : ℕ) : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ k

/-- ∑_{a≥1} μ(a)/a^k. -/
def moebiusSum (k : ℕ) : ℝ := ∑' a : ℕ, (moebius a : ℝ) / (a : ℝ) ^ k

theorem summable_one_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable fun n : ℕ => 1 / (n : ℝ) ^ k :=
  Real.summable_one_div_nat_pow.mpr (by omega)

theorem abs_moebius_le_one_real (a : ℕ) : |(moebius a : ℝ)| ≤ 1 := by
  have h : |moebius a| ≤ 1 := abs_moebius_le_one
  exact_mod_cast h

theorem abs_moebius_div_pow_le (k a : ℕ) :
    |(moebius a : ℝ) / (a : ℝ) ^ k| ≤ 1 / (a : ℝ) ^ k := by
  rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ k)]
  exact div_le_div_of_nonneg_right (abs_moebius_le_one_real a) (by positivity)

theorem summable_moebius_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable fun a : ℕ => (moebius a : ℝ) / (a : ℝ) ^ k :=
  Summable.of_norm_bounded (summable_one_div_pow hk) fun a => by
    rw [Real.norm_eq_abs]
    exact abs_moebius_div_pow_le k a

theorem ofReal_zetaReal {k : ℕ} (hk : 1 ≤ k) :
    ((zetaReal k : ℝ) : ℂ) = LSeries 1 (k : ℂ) := by
  rw [zetaReal, Complex.ofReal_tsum, LSeries]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [show k ≠ 0 by omega]
  · rw [if_neg hn, Complex.cpow_natCast]
    simp

theorem ofReal_moebiusSum (k : ℕ) :
    ((moebiusSum k : ℝ) : ℂ) = LSeries (fun n => ((moebius n : ℤ) : ℂ)) (k : ℂ) := by
  rw [moebiusSum, Complex.ofReal_tsum, LSeries]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [if_neg hn, Complex.cpow_natCast]
    simp

/-- ζ(k) ∑ μ(a)/a^k = 1 for k ≥ 2. -/
theorem zetaReal_mul_moebiusSum {k : ℕ} (hk : 2 ≤ k) : zetaReal k * moebiusSum k = 1 := by
  have hs : 1 < ((k : ℂ)).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < k by omega)
  have h : LSeries 1 (k : ℂ) * LSeries (fun n => ((moebius n : ℤ) : ℂ)) (k : ℂ) = 1 :=
    LSeries_one_mul_Lseries_moebius hs
  rw [← ofReal_zetaReal (by omega), ← ofReal_moebiusSum, ← Complex.ofReal_mul] at h
  exact_mod_cast h

theorem zetaReal_pos {k : ℕ} (hk : 2 ≤ k) : 0 < zetaReal k := by
  have h := (summable_one_div_pow hk).le_tsum 1 (fun n _ => by positivity)
  calc (0 : ℝ) < 1 := one_pos
    _ = 1 / ((1 : ℕ) : ℝ) ^ k := by simp
    _ ≤ zetaReal k := h

theorem moebiusSum_eq {k : ℕ} (hk : 2 ≤ k) : moebiusSum k = 1 / zetaReal k :=
  eq_one_div_of_mul_eq_one_right (zetaReal_mul_moebiusSum hk)

theorem moebiusSum_pos {k : ℕ} (hk : 2 ≤ k) : 0 < moebiusSum k := by
  rw [moebiusSum_eq hk]
  exact one_div_pos.mpr (zetaReal_pos hk)

theorem zetaReal_two : zetaReal 2 = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

theorem sumIcc_eq_sumRange_of_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) (hf : f 0 = 0)
    (n : ℕ) : ∑ i ∈ Icc 1 n, f i = ∑ i ∈ range (n + 1), f i := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < n + 1), hf, zero_add]
  congr 1
  all_goals
    ext i
    simp only [mem_Ico, mem_Icc]
    omega

theorem tendsto_sum_moebius_div_pow {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ => ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ k) atTop
      (𝓝 (moebiusSum k)) := by
  have h := ((summable_moebius_div_pow hk).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  refine h.congr fun n => ?_
  simp only [Function.comp]
  exact (sumIcc_eq_sumRange_of_zero _ (by simp) n).symm

theorem sum_Icc_inv_sq_le_two (m : ℕ) : ∑ b ∈ Icc 1 m, 1 / (b : ℝ) ^ 2 ≤ 2 := by
  have hs := summable_one_div_pow (le_refl 2)
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  calc ∑ b ∈ Icc 1 m, 1 / (b : ℝ) ^ 2 ≤ ∑' b : ℕ, 1 / (b : ℝ) ^ 2 :=
        hs.sum_le_tsum _ (fun b _ => by positivity)
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq
    _ ≤ 2 := by nlinarith

/-! ### The weight w(d) = ∑_{a ∣ d} μ(a)/a² -/

private def invSqW : ArithmeticFunction ℝ := ⟨fun e => 1 / (e : ℝ) ^ 2, by simp⟩

private lemma invSqW_apply (e : ℕ) : invSqW e = 1 / (e : ℝ) ^ 2 := rfl

private lemma invSqW_mult : IsMultiplicative invSqW := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [invSqW_apply], fun {m n} _ _ _ => ?_⟩
  simp only [invSqW_apply]
  push_cast
  rw [mul_pow, one_div_mul_one_div]

theorem weight_eq_sum {d : ℕ} (hd : d ≠ 0) :
    weight d = ∑ a ∈ d.divisors, (moebius a : ℝ) / (a : ℝ) ^ 2 := by
  have hw := sum_moebius_mul_eq_prod invSqW invSqW_mult hd
  simp only [invSqW_apply] at hw
  rw [weight, ← hw]
  refine sum_congr rfl fun a _ => ?_
  ring

private lemma divisors_eq_filter {n d : ℕ} (hd : d ∈ Icc 1 n) :
    d.divisors = (Icc 1 n).filter (fun a => a ∣ d) := by
  obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
  ext a
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), (Nat.le_of_dvd (by omega) h).trans hdn⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, by omega⟩

/-- ∑_{d≤n} w(d) f(d) = ∑_{a≤n} μ(a)/a² ∑_{b≤n/a} f(ba). -/
theorem sum_weight_mul_real (n : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ Icc 1 n, weight d * f d =
      ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 2 * ∑ b ∈ Icc 1 (n / a), f (b * a) := by
  calc ∑ d ∈ Icc 1 n, weight d * f d
      = ∑ d ∈ Icc 1 n, ∑ a ∈ Icc 1 n,
          if a ∣ d then (moebius a : ℝ) / (a : ℝ) ^ 2 * f d else 0 := by
        refine sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := by have := (mem_Icc.mp hd).1; omega
        rw [weight_eq_sum hd0, sum_mul, ← sum_filter, divisors_eq_filter hd]
    _ = ∑ a ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
          if a ∣ d then (moebius a : ℝ) / (a : ℝ) ^ 2 * f d else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun a ha => ?_
        rw [← sum_filter, ← mul_sum, sum_multiples n a (mem_Icc.mp ha).1]

/-- The complex form of `sum_weight_mul_real`. -/
theorem sum_weight_mul (n : ℕ) (f : ℕ → ℂ) :
    ∑ d ∈ Icc 1 n, (weight d : ℂ) * f d =
      ∑ a ∈ Icc 1 n, (((moebius a : ℝ) / (a : ℝ) ^ 2 : ℝ) : ℂ) *
        ∑ b ∈ Icc 1 (n / a), f (b * a) := by
  calc ∑ d ∈ Icc 1 n, (weight d : ℂ) * f d
      = ∑ d ∈ Icc 1 n, ∑ a ∈ Icc 1 n,
          if a ∣ d then (((moebius a : ℝ) / (a : ℝ) ^ 2 : ℝ) : ℂ) * f d else 0 := by
        refine sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := by have := (mem_Icc.mp hd).1; omega
        rw [weight_eq_sum hd0, Complex.ofReal_sum, sum_mul, ← sum_filter, divisors_eq_filter hd]
    _ = ∑ a ∈ Icc 1 n, ∑ d ∈ Icc 1 n,
          if a ∣ d then (((moebius a : ℝ) / (a : ℝ) ^ 2 : ℝ) : ℂ) * f d else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun a ha => ?_
        rw [← sum_filter, ← mul_sum, sum_multiples n a (mem_Icc.mp ha).1]

/-! ### Twisted harmonic sums ∑_{b≤m} b^(−1−iδ) -/

/-- e(x) = exp(ix). -/
def eI (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem norm_eI (x : ℝ) : ‖eI x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem eI_add (x y : ℝ) : eI (x + y) = eI x * eI y := by
  rw [eI, eI, eI, ← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem eI_zero : eI 0 = 1 := by simp [eI]

theorem conj_eI (x : ℝ) : (starRingEnd ℂ) (eI x) = eI (-x) := by
  rw [eI, eI, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

theorem norm_eI_sub_one_le (x : ℝ) : ‖eI x - 1‖ ≤ |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
  rw [eI, mul_comm]
  simpa [Real.norm_eq_abs] using h

/-- b^(−iδ) = e(−δ log b). -/
def twist (δ : ℝ) (b : ℕ) : ℂ := eI (-(δ * Real.log b))

theorem norm_twist (δ : ℝ) (b : ℕ) : ‖twist δ b‖ = 1 := norm_eI _

@[simp] theorem twist_zero_left (b : ℕ) : twist 0 b = 1 := by simp [twist]

theorem twist_mul (δ : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    twist δ (b * a) = twist δ b * twist δ a := by
  rw [twist, twist, twist, ← eI_add]
  congr 1
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hb) (by exact_mod_cast ha)]
  ring

/-- ∑_{b≤m} b^(−1−iδ). -/
def twistH (δ : ℝ) (m : ℕ) : ℂ := ∑ b ∈ Icc 1 m, twist δ b / (b : ℂ)

theorem log_succ_sub_bounds' {b : ℕ} (hb : 1 ≤ b) :
    1 / ((b : ℝ) + 1) ≤ Real.log ((b : ℝ) + 1) - Real.log b ∧
      Real.log ((b : ℝ) + 1) - Real.log b ≤ 1 / b := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hbne : (b : ℝ) ≠ 0 := hbpos.ne'
  have hb1ne : (b : ℝ) + 1 ≠ 0 := by positivity
  have hq : 0 < ((b : ℝ) + 1) / b := by positivity
  have hlog : Real.log ((b : ℝ) + 1) - Real.log b = Real.log (((b : ℝ) + 1) / b) :=
    (Real.log_div (by positivity) hbpos.ne').symm
  rw [hlog]
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hq
    have e : 1 - (((b : ℝ) + 1) / b)⁻¹ = 1 / ((b : ℝ) + 1) := by
      rw [inv_div]
      first
        | (field_simp; ring)
        | field_simp
    linarith
  · have h := Real.log_le_sub_one_of_pos hq
    have e : ((b : ℝ) + 1) / b - 1 = 1 / b := by
      rw [add_div, div_self hbne]
      ring
    linarith

/-- One step of the telescoping: b^(−iδ) − (b+1)^(−iδ) = iδ b^(−1−iδ) + O_δ(b^(−2)). -/
theorem norm_twist_step (δ : ℝ) {b : ℕ} (hb : 1 ≤ b) :
    ‖twist δ b - twist δ (b + 1) - Complex.I * δ * (twist δ b / (b : ℂ))‖ ≤
      (|δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2) / (b : ℝ) ^ 2 := by
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨hxge, hxle⟩ := log_succ_sub_bounds' hb
  set x := Real.log ((b : ℝ) + 1) - Real.log b with hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hxge
  have hsplit : twist δ (b + 1) = twist δ b * eI (-(δ * x)) := by
    rw [twist, twist, ← eI_add]
    congr 1
    rw [hx]
    push_cast
    ring
  have hfac : twist δ b - twist δ b * eI (-(δ * x)) - Complex.I * δ * (twist δ b / (b : ℂ)) =
      twist δ b * (1 - eI (-(δ * x)) - Complex.I * δ / (b : ℂ)) := by
    ring
  rw [hsplit, hfac, norm_mul, norm_twist, one_mul]
  have hsq : (0 : ℝ) < (b : ℝ) ^ 2 := by positivity
  have hsplitC : (|δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2) / (b : ℝ) ^ 2 =
      |δ| / (b : ℝ) ^ 2 + δ ^ 2 / (b : ℝ) ^ 2 + (2 + |δ|) * δ ^ 2 / (b : ℝ) ^ 2 := by ring
  have hn1 : 0 ≤ |δ| / (b : ℝ) ^ 2 := by positivity
  have hn2 : 0 ≤ δ ^ 2 / (b : ℝ) ^ 2 := by positivity
  have hn3 : 0 ≤ (2 + |δ|) * δ ^ 2 / (b : ℝ) ^ 2 := by positivity
  have hIδb : ‖Complex.I * δ / (b : ℂ)‖ = |δ| / b := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
  rw [hsplitC]
  rcases le_or_gt |δ| b with h | h
  · -- |δx| ≤ 1: second-order expansion of the exponential
    set z : ℂ := ((-(δ * x) : ℝ) : ℂ) * Complex.I with hz
    have hzn : ‖z‖ = |δ * x| := by
      rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have hδx : |δ * x| ≤ |δ| / b := by
      rw [abs_mul, abs_of_nonneg hx0]
      calc |δ| * x ≤ |δ| * (1 / b) := mul_le_mul_of_nonneg_left hxle (abs_nonneg _)
        _ = |δ| / b := by ring
    have hz1 : ‖z‖ ≤ 1 := by
      rw [hzn]
      exact hδx.trans ((div_le_one hbpos).mpr h)
    have hexp := Complex.norm_exp_sub_one_sub_id_le hz1
    have hw : 1 - eI (-(δ * x)) - Complex.I * δ / (b : ℂ) =
        -(Complex.exp z - 1 - z) + Complex.I * δ * (((x - 1 / b : ℝ)) : ℂ) := by
      rw [eI, hz]
      push_cast
      ring
    have hxb : |x - 1 / b| ≤ 1 / (b : ℝ) ^ 2 := by
      rw [abs_le]
      have hbne : (b : ℝ) ≠ 0 := hbpos.ne'
      have hb1ne : (b : ℝ) + 1 ≠ 0 := by positivity
      have e1 : 1 / (b : ℝ) - 1 / ((b : ℝ) + 1) = 1 / ((b : ℝ) * ((b : ℝ) + 1)) := by
        rw [div_sub_div _ _ hbne hb1ne]
        congr 1
        ring
      have e2 : 1 / ((b : ℝ) * ((b : ℝ) + 1)) ≤ 1 / (b : ℝ) ^ 2 := by
        apply one_div_le_one_div_of_le hsq
        nlinarith
      have e3 : (0 : ℝ) ≤ 1 / (b : ℝ) ^ 2 := by positivity
      constructor <;> linarith
    have hz2 : ‖z‖ ^ 2 ≤ δ ^ 2 / (b : ℝ) ^ 2 := by
      have h0 : 0 ≤ ‖z‖ := norm_nonneg _
      have h1 : ‖z‖ ≤ |δ| / b := by rw [hzn]; exact hδx
      calc ‖z‖ ^ 2 ≤ (|δ| / b) ^ 2 := pow_le_pow_left₀ h0 h1 2
        _ = δ ^ 2 / (b : ℝ) ^ 2 := by rw [div_pow, sq_abs]
    have hlin : ‖Complex.I * δ * (((x - 1 / b : ℝ)) : ℂ)‖ ≤ |δ| / (b : ℝ) ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      calc |δ| * |x - 1 / b| ≤ |δ| * (1 / (b : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hxb (abs_nonneg _)
        _ = |δ| / (b : ℝ) ^ 2 := by ring
    rw [hw]
    calc ‖-(Complex.exp z - 1 - z) + Complex.I * δ * (((x - 1 / b : ℝ)) : ℂ)‖
        ≤ ‖-(Complex.exp z - 1 - z)‖ + ‖Complex.I * δ * (((x - 1 / b : ℝ)) : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ δ ^ 2 / (b : ℝ) ^ 2 + |δ| / (b : ℝ) ^ 2 := by
          rw [norm_neg]
          exact add_le_add (hexp.trans hz2) hlin
      _ ≤ _ := by linarith
  · -- |δ| > b: crude bound
    have hcrude : ‖1 - eI (-(δ * x)) - Complex.I * δ / (b : ℂ)‖ ≤ 2 + |δ| := by
      calc ‖1 - eI (-(δ * x)) - Complex.I * δ / (b : ℂ)‖
          ≤ ‖1 - eI (-(δ * x))‖ + ‖Complex.I * δ / (b : ℂ)‖ := norm_sub_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖eI (-(δ * x))‖) + |δ| / b :=
          add_le_add (norm_sub_le _ _) (le_of_eq hIδb)
        _ ≤ 2 + |δ| := by
          rw [norm_one, norm_eI]
          have : |δ| / b ≤ |δ| := div_le_self (abs_nonneg _) hb1
          linarith
    have hratio : 1 ≤ δ ^ 2 / (b : ℝ) ^ 2 := by
      rw [le_div_iff₀ hsq, one_mul, ← sq_abs δ]
      exact pow_le_pow_left₀ hbpos.le h.le 2
    have h2 : 2 + |δ| ≤ (2 + |δ|) * δ ^ 2 / (b : ℝ) ^ 2 := by
      rw [mul_div_assoc]
      exact le_mul_of_one_le_right (by positivity) hratio
    linarith

theorem norm_twistH_sub_le (δ : ℝ) (m : ℕ) :
    ‖Complex.I * δ * twistH δ m - (twist δ 1 - twist δ (m + 1))‖ ≤
      (|δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2) * ∑ b ∈ Icc 1 m, 1 / (b : ℝ) ^ 2 := by
  induction m with
  | zero => simp [twistH, Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num)]
  | succ m ih =>
    have hstep := norm_twist_step δ (b := m + 1) (by omega)
    rw [twistH, sum_Icc_succ_top (show 1 ≤ m + 1 by omega), ← twistH,
      sum_Icc_succ_top (show 1 ≤ m + 1 by omega)]
    have hC : 0 ≤ |δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2 := by positivity
    have heq : Complex.I * δ * (twistH δ m + twist δ (m + 1) / ((m + 1 : ℕ) : ℂ)) -
        (twist δ 1 - twist δ (m + 1 + 1)) =
        (Complex.I * δ * twistH δ m - (twist δ 1 - twist δ (m + 1))) -
          (twist δ (m + 1) - twist δ (m + 1 + 1) -
            Complex.I * δ * (twist δ (m + 1) / ((m + 1 : ℕ) : ℂ))) := by ring
    rw [heq, mul_add]
    refine (norm_sub_le _ _).trans (add_le_add ih (hstep.trans_eq ?_))
    ring

/-- The bound K_δ = (2 + 2C_δ)/|δ| for the twisted harmonic sums. -/
def twistBound (δ : ℝ) : ℝ := (2 + 2 * (|δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2)) / |δ|

theorem twistBound_nonneg (δ : ℝ) : 0 ≤ twistBound δ := by
  unfold twistBound
  positivity

theorem norm_twistH_le {δ : ℝ} (hδ : δ ≠ 0) (m : ℕ) : ‖twistH δ m‖ ≤ twistBound δ := by
  have h := norm_twistH_sub_le δ m
  have hC : 0 ≤ |δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2 := by positivity
  have h2 := sum_Icc_inv_sq_le_two m
  have hd : 0 < |δ| := abs_pos.mpr hδ
  have hnorm : ‖Complex.I * δ * twistH δ m‖ = |δ| * ‖twistH δ m‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have htw : ‖twist δ 1 - twist δ (m + 1)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_twist, norm_twist]
    norm_num
  have hprod : (|δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2) * ∑ b ∈ Icc 1 m, 1 / (b : ℝ) ^ 2 ≤
      (|δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2) * 2 := mul_le_mul_of_nonneg_left h2 hC
  have key : |δ| * ‖twistH δ m‖ ≤ 2 + 2 * (|δ| + δ ^ 2 + (2 + |δ|) * δ ^ 2) := by
    rw [← hnorm]
    calc ‖Complex.I * δ * twistH δ m‖
        = ‖(Complex.I * δ * twistH δ m - (twist δ 1 - twist δ (m + 1))) +
            (twist δ 1 - twist δ (m + 1))‖ := by rw [sub_add_cancel]
      _ ≤ ‖Complex.I * δ * twistH δ m - (twist δ 1 - twist δ (m + 1))‖ +
            ‖twist δ 1 - twist δ (m + 1)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  rw [twistBound, le_div_iff₀ hd]
  calc ‖twistH δ m‖ * |δ| = |δ| * ‖twistH δ m‖ := mul_comm _ _
    _ ≤ _ := key

/-! ### Weighted twisted sums ∑_{d≤n} w(d) d^(−1−iδ) -/

/-- ∑_{d≤n} w(d) d^(−1−iδ). -/
def weightTwist (δ : ℝ) (n : ℕ) : ℂ := ∑ d ∈ Icc 1 n, (weight d : ℂ) * (twist δ d / (d : ℂ))

/-- ∑_{d≤n} w(d)/d. -/
def weightLog (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, weight d / d

theorem weightTwist_zero (n : ℕ) : weightTwist 0 n = ((weightLog n : ℝ) : ℂ) := by
  rw [weightTwist, weightLog, Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [twist_zero_left]
  push_cast
  ring

theorem norm_weightTwist_le {δ : ℝ} (hδ : δ ≠ 0) (n : ℕ) :
    ‖weightTwist δ n‖ ≤ 2 * twistBound δ := by
  have hdec := sum_weight_mul n (fun d => twist δ d / (d : ℂ))
  beta_reduce at hdec
  rw [weightTwist, hdec]
  have hK := twistBound_nonneg δ
  have hterm : ∀ a ∈ Icc 1 n, ‖(((moebius a : ℝ) / (a : ℝ) ^ 2 : ℝ) : ℂ) *
      ∑ b ∈ Icc 1 (n / a), twist δ (b * a) / ((b * a : ℕ) : ℂ)‖ ≤
        twistBound δ * (1 / (a : ℝ) ^ 2) := by
    intro a ha
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have ha0 : a ≠ 0 := by omega
    have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
    have hinner : ∑ b ∈ Icc 1 (n / a), twist δ (b * a) / ((b * a : ℕ) : ℂ) =
        twist δ a / (a : ℂ) * twistH δ (n / a) := by
      rw [twistH, mul_sum]
      refine sum_congr rfl fun b hb => ?_
      have hb0 : b ≠ 0 := by have := (mem_Icc.mp hb).1; omega
      have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb0
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
      rw [twist_mul δ ha0 hb0, Nat.cast_mul]
      ring
    rw [hinner, norm_mul, norm_mul, norm_div, norm_twist, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast]
    have h1 : |(moebius a : ℝ) / (a : ℝ) ^ 2| ≤ 1 / (a : ℝ) ^ 2 := abs_moebius_div_pow_le 2 a
    have h2 : 1 / (a : ℝ) ≤ 1 := by
      rw [div_le_one hapos]
      exact_mod_cast ha1
    have h3 := norm_twistH_le hδ (n / a)
    have h4 : 0 ≤ 1 / (a : ℝ) := by positivity
    calc |(moebius a : ℝ) / (a : ℝ) ^ 2| * (1 / (a : ℝ) * ‖twistH δ (n / a)‖)
        ≤ (1 / (a : ℝ) ^ 2) * (1 * twistBound δ) := by
          apply mul_le_mul h1 _ (by positivity) (by positivity)
          exact mul_le_mul h2 h3 (norm_nonneg _) zero_le_one
      _ = twistBound δ * (1 / (a : ℝ) ^ 2) := by ring
  calc ‖∑ a ∈ Icc 1 n, (((moebius a : ℝ) / (a : ℝ) ^ 2 : ℝ) : ℂ) *
        ∑ b ∈ Icc 1 (n / a), twist δ (b * a) / ((b * a : ℕ) : ℂ)‖
      ≤ ∑ a ∈ Icc 1 n, ‖(((moebius a : ℝ) / (a : ℝ) ^ 2 : ℝ) : ℂ) *
        ∑ b ∈ Icc 1 (n / a), twist δ (b * a) / ((b * a : ℕ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ Icc 1 n, twistBound δ * (1 / (a : ℝ) ^ 2) := sum_le_sum hterm
    _ = twistBound δ * ∑ a ∈ Icc 1 n, 1 / (a : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ twistBound δ * 2 := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two n) hK
    _ = 2 * twistBound δ := by ring

/-! ### The diagonal: ∑_{d≤n} w(d)/d ~ (log n)/ζ(3) -/

/-- H(m) = ∑_{b≤m} 1/b. -/
def harmonicR (m : ℕ) : ℝ := ∑ b ∈ Icc 1 m, 1 / (b : ℝ)

theorem harmonicR_eq (m : ℕ) : harmonicR m = (harmonic m : ℝ) := by
  rw [harmonicR, harmonic_eq_sum_Icc]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  rw [one_div]

theorem log_succ_le_harmonicR (m : ℕ) : Real.log ((m : ℝ) + 1) ≤ harmonicR m := by
  rw [harmonicR_eq]
  have h := log_add_one_le_harmonic m
  push_cast at h
  exact h

theorem harmonicR_le (m : ℕ) : harmonicR m ≤ 1 + Real.log m := by
  rw [harmonicR_eq]
  exact harmonic_le_one_add_log m

theorem nat_div_bounds {n a : ℕ} (ha : a ∈ Icc 1 n) :
    ((n / a : ℕ) : ℝ) ≤ (n : ℝ) / a ∧ (n : ℝ) / a < ((n / a : ℕ) : ℝ) + 1 ∧
      1 ≤ (n / a : ℕ) := by
  obtain ⟨ha1, han⟩ := mem_Icc.mp ha
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  refine ⟨Nat.cast_div_le, ?_, (Nat.le_div_iff_mul_le ha1).mpr (by simpa using han)⟩
  rw [div_lt_iff₀ hapos, add_mul, one_mul]
  have h := @Nat.lt_div_mul_add n a ha1
  have h' : (n : ℝ) < ((n / a : ℕ) : ℝ) * a + a := by exact_mod_cast h
  linarith

/-- H(⌊n/a⌋) = log n − log a + r with 0 ≤ r ≤ 1. -/
theorem harmonicR_div_bounds {n a : ℕ} (ha : a ∈ Icc 1 n) :
    Real.log n - Real.log a ≤ harmonicR (n / a) ∧
      harmonicR (n / a) ≤ Real.log n - Real.log a + 1 := by
  obtain ⟨hle, hlt, hm1⟩ := nat_div_bounds ha
  obtain ⟨ha1, han⟩ := mem_Icc.mp ha
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmpos : (0 : ℝ) < ((n / a : ℕ) : ℝ) := by exact_mod_cast hm1
  have hlogdiv : Real.log ((n : ℝ) / a) = Real.log n - Real.log a :=
    Real.log_div hnpos.ne' hapos.ne'
  constructor
  · rw [← hlogdiv]
    exact (Real.log_le_log (div_pos hnpos hapos) hlt.le).trans (log_succ_le_harmonicR _)
  · have h := harmonicR_le (n / a)
    have h2 : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log ((n : ℝ) / a) := Real.log_le_log hmpos hle
    rw [hlogdiv] at h2
    linarith

theorem weightLog_eq (n : ℕ) :
    weightLog n = ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 2 * (1 / a * harmonicR (n / a)) := by
  rw [weightLog]
  have h := sum_weight_mul_real n (fun d => 1 / (d : ℝ))
  simp only [mul_one_div] at h
  rw [h]
  refine sum_congr rfl fun a ha => ?_
  have ha0 : (a : ℝ) ≠ 0 := by
    have := (mem_Icc.mp ha).1
    exact_mod_cast (show a ≠ 0 by omega)
  congr 1
  rw [harmonicR, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb0 : (b : ℝ) ≠ 0 := by
    have := (mem_Icc.mp hb).1
    exact_mod_cast (show b ≠ 0 by omega)
  rw [Nat.cast_mul]
  first
    | (field_simp; ring)
    | field_simp
    | ring

/-- |∑_{d≤n} w(d)/d − log n ∑_{a≤n} μ(a)/a³| ≤ 4. -/
theorem abs_weightLog_sub_le (n : ℕ) :
    |weightLog n - Real.log n * ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 3| ≤ 4 := by
  rw [weightLog_eq, mul_sum, ← sum_sub_distrib]
  have hterm : ∀ a ∈ Icc 1 n,
      |(moebius a : ℝ) / (a : ℝ) ^ 2 * (1 / a * harmonicR (n / a)) -
        Real.log n * ((moebius a : ℝ) / (a : ℝ) ^ 3)| ≤ 2 * (1 / (a : ℝ) ^ 2) := by
    intro a ha
    obtain ⟨hlo, hhi⟩ := harmonicR_div_bounds ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp ha).1
    have hapos : (0 : ℝ) < a := by linarith
    have hloga : 0 ≤ Real.log a := Real.log_nonneg ha1
    have hloga' : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos hapos
    have ha0 : (a : ℝ) ≠ 0 := hapos.ne'
    have heq : (moebius a : ℝ) / (a : ℝ) ^ 2 * (1 / a * harmonicR (n / a)) -
        Real.log n * ((moebius a : ℝ) / (a : ℝ) ^ 3) =
        (moebius a : ℝ) / (a : ℝ) ^ 3 * (harmonicR (n / a) - Real.log n) := by
      first
        | ring
        | (field_simp; ring)
    rw [heq, abs_mul]
    have hμ : |(moebius a : ℝ) / (a : ℝ) ^ 3| ≤ 1 / (a : ℝ) ^ 3 := abs_moebius_div_pow_le 3 a
    have hr : |harmonicR (n / a) - Real.log n| ≤ Real.log a + 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc |(moebius a : ℝ) / (a : ℝ) ^ 3| * |harmonicR (n / a) - Real.log n|
        ≤ 1 / (a : ℝ) ^ 3 * (Real.log a + 1) :=
          mul_le_mul hμ hr (abs_nonneg _) (by positivity)
      _ ≤ 1 / (a : ℝ) ^ 3 * (2 * a) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 2 * (1 / (a : ℝ) ^ 2) := by
          rw [div_mul_eq_mul_div, one_mul, mul_one_div,
            div_eq_div_iff (by positivity) (by positivity)]
          ring
  calc |∑ a ∈ Icc 1 n, ((moebius a : ℝ) / (a : ℝ) ^ 2 * (1 / a * harmonicR (n / a)) -
        Real.log n * ((moebius a : ℝ) / (a : ℝ) ^ 3))|
      ≤ ∑ a ∈ Icc 1 n, |(moebius a : ℝ) / (a : ℝ) ^ 2 * (1 / a * harmonicR (n / a)) -
        Real.log n * ((moebius a : ℝ) / (a : ℝ) ^ 3)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 n, 2 * (1 / (a : ℝ) ^ 2) := sum_le_sum hterm
    _ = 2 * ∑ a ∈ Icc 1 n, 1 / (a : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ 2 * 2 := by linarith [sum_Icc_inv_sq_le_two n]
    _ = 4 := by norm_num

theorem tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem tendsto_const_div_log (c : ℝ) : Tendsto (fun n : ℕ => c / Real.log n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_log_nat

/-- (∑_{d≤n} w(d)/d)/log n → ∑ μ(a)/a³ = 1/ζ(3). -/
theorem tendsto_weightLog_div_log :
    Tendsto (fun n : ℕ => weightLog n / Real.log n) atTop (𝓝 (moebiusSum 3)) := by
  have hA := tendsto_sum_moebius_div_pow (show 2 ≤ 3 by norm_num)
  have hdiff : Tendsto (fun n : ℕ => weightLog n / Real.log n -
      ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 3) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_log 4)
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs]
    have h := abs_weightLog_sub_le n
    have heq : weightLog n / Real.log n - ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 3 =
        (weightLog n - Real.log n * ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 3) /
          Real.log n := by
      rw [sub_div, mul_div_cancel_left₀ _ hn.ne']
    rw [heq, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right h hn.le
  have := hdiff.add hA
  simpa using this

/-! ### The finite energy (7.18) -/

theorem ofReal_norm_trigPoly_sq (s : Finset ℝ) (c : ℝ → ℂ) (u : ℝ) :
    ((‖trigPoly s c u‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ s, ∑ γ' ∈ s, c γ * (starRingEnd ℂ) (c γ') * eI ((γ - γ') * u) := by
  have h1 : ((‖trigPoly s c u‖ ^ 2 : ℝ) : ℂ) =
      trigPoly s c u * (starRingEnd ℂ) (trigPoly s c u) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have ht : trigPoly s c u = ∑ γ ∈ s, c γ * eI (γ * u) := rfl
  rw [h1, ht, map_sum, sum_mul_sum]
  refine sum_congr rfl fun γ _ => sum_congr rfl fun γ' _ => ?_
  rw [map_mul, conj_eI, show (γ - γ') * u = γ * u + -(γ' * u) by ring, eI_add]
  ring

/-- Q_T(n) = ∑_{d≤n} w(d) (n/d) |P(log(n/d))|² for P = trigPoly s c. -/
def energyT (s : Finset ℝ) (c : ℝ → ℂ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, weight d * ((n : ℝ) / d * ‖trigPoly s c (Real.log n - Real.log d)‖ ^ 2)

theorem ofReal_energyT (s : Finset ℝ) (c : ℝ → ℂ) (n : ℕ) :
    ((energyT s c n : ℝ) : ℂ) = (n : ℂ) * ∑ γ ∈ s, ∑ γ' ∈ s,
      c γ * (starRingEnd ℂ) (c γ') * eI ((γ - γ') * Real.log n) * weightTwist (γ - γ') n := by
  have hL : ((energyT s c n : ℝ) : ℂ) = ∑ γ ∈ s, ∑ γ' ∈ s, ∑ d ∈ Icc 1 n,
      (weight d : ℂ) * ((n : ℂ) / (d : ℂ) * (c γ * (starRingEnd ℂ) (c γ') *
        eI ((γ - γ') * (Real.log n - Real.log d)))) := by
    rw [energyT, Complex.ofReal_sum]
    have hd : ∀ d ∈ Icc 1 n, (((weight d * ((n : ℝ) / d *
        ‖trigPoly s c (Real.log n - Real.log d)‖ ^ 2)) : ℝ) : ℂ) =
        ∑ γ ∈ s, ∑ γ' ∈ s, (weight d : ℂ) * ((n : ℂ) / (d : ℂ) * (c γ * (starRingEnd ℂ) (c γ') *
          eI ((γ - γ') * (Real.log n - Real.log d)))) := by
      intro d _
      rw [Complex.ofReal_mul, Complex.ofReal_mul, ofReal_norm_trigPoly_sq, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_natCast, mul_sum, mul_sum]
      refine sum_congr rfl fun γ _ => ?_
      rw [mul_sum, mul_sum]
    rw [sum_congr rfl hd]
    exact sum_comm.trans (sum_congr rfl fun γ _ => sum_comm)
  rw [hL, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun γ' _ => ?_
  rw [weightTwist, mul_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℂ) ≠ 0 := by
    have := (mem_Icc.mp hd).1
    exact_mod_cast (show d ≠ 0 by omega)
  have he : eI ((γ - γ') * (Real.log n - Real.log d)) =
      eI ((γ - γ') * Real.log n) * twist (γ - γ') d := by
    rw [twist, ← eI_add]
    congr 1
    ring
  rw [he]
  ring

/-- (7.18): Q_T(n)/(n log n) → (∑_{γ∈s} |c(γ)|²) ∑ μ(a)/a³. -/
theorem tendsto_energyT (s : Finset ℝ) (c : ℝ → ℂ) :
    Tendsto (fun n : ℕ => energyT s c n / (n * Real.log n)) atTop
      (𝓝 ((∑ γ ∈ s, ‖c γ‖ ^ 2) * moebiusSum 3)) := by
  have hdiag : Tendsto (fun n : ℕ => weightTwist 0 n / (Real.log n : ℂ)) atTop
      (𝓝 ((moebiusSum 3 : ℝ) : ℂ)) := by
    have h := (Complex.continuous_ofReal.tendsto _).comp tendsto_weightLog_div_log
    refine h.congr fun n => ?_
    simp only [Function.comp, weightTwist_zero, Complex.ofReal_div]
  have hC : Tendsto (fun n : ℕ => ∑ γ ∈ s, ∑ γ' ∈ s,
      c γ * (starRingEnd ℂ) (c γ') * eI ((γ - γ') * Real.log n) *
        (weightTwist (γ - γ') n / (Real.log n : ℂ)))
      atTop (𝓝 (∑ γ ∈ s, ∑ γ' ∈ s,
        if γ = γ' then ((‖c γ‖ ^ 2 * moebiusSum 3 : ℝ) : ℂ) else 0)) := by
    refine tendsto_finset_sum _ fun γ _ => tendsto_finset_sum _ fun γ' _ => ?_
    by_cases h : γ = γ'
    · rw [if_pos h]
      subst h
      simp only [sub_self, zero_mul, eI_zero, mul_one]
      have hcc : c γ * (starRingEnd ℂ) (c γ) = ((‖c γ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hcc, Complex.ofReal_mul]
      exact tendsto_const_nhds.mul hdiag
    · simp only [h, if_false]
      have hδ : γ - γ' ≠ 0 := sub_ne_zero.mpr h
      refine squeeze_zero_norm' ?_ (tendsto_const_div_log (‖c γ‖ * ‖c γ'‖ * (2 * twistBound (γ - γ'))))
      filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with n hn
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, norm_eI, mul_one, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_weightTwist_le hδ n) (by positivity)) hn.le
  have hsum : (∑ γ ∈ s, ∑ γ' ∈ s,
      if γ = γ' then ((‖c γ‖ ^ 2 * moebiusSum 3 : ℝ) : ℂ) else 0) =
      (((∑ γ ∈ s, ‖c γ‖ ^ 2) * moebiusSum 3 : ℝ) : ℂ) := by
    rw [sum_mul, Complex.ofReal_sum]
    refine sum_congr rfl fun γ hγ => ?_
    rw [sum_ite_eq s γ, if_pos hγ]
  rw [hsum] at hC
  have hR : Tendsto (fun n : ℕ => ((energyT s c n / (n * Real.log n) : ℝ) : ℂ)) atTop
      (𝓝 (((∑ γ ∈ s, ‖c γ‖ ^ 2) * moebiusSum 3 : ℝ) : ℂ)) := by
    refine hC.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    rw [Complex.ofReal_div, ofReal_energyT, Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_div_mul_left _ _ hn0, sum_div]
    refine sum_congr rfl fun γ _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun γ' _ => ?_
    ring
  have h2 := (Complex.continuous_re.tendsto _).comp hR
  rw [Complex.ofReal_re] at h2
  exact h2.congr fun n => Complex.ofReal_re _

/-! ### The number of nodes m_n ~ 3n²/π² -/

private lemma grid_count' {m n : ℕ} (hm : m ≤ n) :
    ∑ q ∈ positiveNodes n, m / q.den = ∑ d ∈ Icc 1 m, d := by
  calc
    _ = ∑ q ∈ positiveNodes n, ∑ d ∈ Icc 1 m, if q.den ∣ d then 1 else 0 := by
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter, sum_multiples m q.den q.den_pos (fun _ => (1 : ℕ))]
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      rw [← sum_filter]
      have e := grid_reindex n d h1 (h2.trans hm) (fun _ => 1)
      simp only [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one] at e
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      exact_mod_cast e.symm

private lemma gauss_sum (m : ℕ) : ((∑ d ∈ Icc 1 m, d : ℕ) : ℝ) = (m : ℝ) * (m + 1) / 2 := by
  have he : range (m + 1) = insert 0 (Icc 1 m) := by
    ext
    simp
    omega
  have h := sum_range_id_mul_two (m + 1)
  rw [he, sum_insert (by simp), zero_add, Nat.add_sub_cancel, mul_comm (m + 1)] at h
  have h' : ((∑ d ∈ Icc 1 m, d : ℕ) : ℝ) * 2 = (m : ℝ) * (m + 1) := by exact_mod_cast h
  linarith

/-- ∑_{a≤N} μ(a)⌊N/a⌋ = 1 for N ≥ 1. -/
theorem moebius_floor_sum {N : ℕ} (hN : 1 ≤ N) :
    ∑ a ∈ Icc 1 N, (moebius a : ℤ) * ((N / a : ℕ) : ℤ) = 1 := by
  have hdiv (k : ℕ) : ∑ a ∈ k.divisors, (moebius a : ℤ) = if k = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]
  calc ∑ a ∈ Icc 1 N, (moebius a : ℤ) * ((N / a : ℕ) : ℤ)
      = ∑ a ∈ Icc 1 N, ∑ k ∈ Icc 1 N, if a ∣ k then (moebius a : ℤ) else 0 := by
        refine sum_congr rfl fun a ha => ?_
        rw [← sum_filter, sum_multiples N a (mem_Icc.mp ha).1 (fun _ => (moebius a : ℤ))]
        simp [mul_comm]
    _ = ∑ k ∈ Icc 1 N, ∑ a ∈ Icc 1 N, if a ∣ k then (moebius a : ℤ) else 0 := sum_comm
    _ = ∑ k ∈ Icc 1 N, if k = 1 then (1 : ℤ) else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [← sum_filter, ← hdiv k, divisors_eq_filter hk]
    _ = 1 := by simp [show 1 ≤ N from hN]

/-- m_n = ∑_{a≤n} μ(a) ∑_{d≤n/a} d. -/
theorem card_positiveNodes_eq (n : ℕ) :
    ((positiveNodes n).card : ℤ) =
      ∑ a ∈ Icc 1 n, (moebius a : ℤ) * ((∑ d ∈ Icc 1 (n / a), d : ℕ) : ℤ) := by
  have hq : ∀ q ∈ positiveNodes n,
      ∑ a ∈ Icc 1 n, (moebius a : ℤ) * ((n / a / q.den : ℕ) : ℤ) = 1 := by
    intro q hq
    have hden : q.den ≤ n := ((mem_positiveNodes n q).mp hq).2.2
    have hN : 1 ≤ n / q.den := (Nat.le_div_iff_mul_le q.den_pos).mpr (by simpa using hden)
    have hswap : ∀ a, n / a / q.den = n / q.den / a := fun a => by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
    simp_rw [hswap]
    refine Eq.trans ?_ (moebius_floor_sum hN)
    symm
    refine sum_subset (Icc_subset_Icc_right (Nat.div_le_self _ _)) fun a ha ha' => ?_
    have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
    have hlt : n / q.den < a := by
      by_contra hc
      exact ha' (mem_Icc.mpr ⟨ha1, not_lt.mp hc⟩)
    rw [Nat.div_eq_of_lt hlt]
    simp
  calc ((positiveNodes n).card : ℤ) = ∑ q ∈ positiveNodes n, (1 : ℤ) := by simp
    _ = ∑ q ∈ positiveNodes n, ∑ a ∈ Icc 1 n, (moebius a : ℤ) * ((n / a / q.den : ℕ) : ℤ) :=
        sum_congr rfl fun q hq' => (hq q hq').symm
    _ = ∑ a ∈ Icc 1 n, ∑ q ∈ positiveNodes n, (moebius a : ℤ) * ((n / a / q.den : ℕ) : ℤ) :=
        sum_comm
    _ = _ := by
        refine sum_congr rfl fun a _ => ?_
        rw [← mul_sum, ← grid_count' (Nat.div_le_self n a)]
        push_cast
        rfl

private lemma abs_tri_sub_le {m : ℕ} {x : ℝ} (hm : (m : ℝ) ≤ x) (hx : x < (m : ℝ) + 1)
    (hx1 : 1 ≤ x) : |(m : ℝ) * (m + 1) / 2 - x ^ 2 / 2| ≤ x := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [abs_le]
  constructor
  · nlinarith [mul_self_nonneg (x - m), mul_pos (by linarith : (0 : ℝ) < m + 1 - x)
      (by linarith : (0 : ℝ) < m + 1 + x)]
  · nlinarith [mul_le_mul hm hm hm0 (by linarith : (0 : ℝ) ≤ x)]

/-- |m_n − (n²/2) ∑_{a≤n} μ(a)/a²| ≤ n(1 + log n). -/
theorem abs_card_sub_le (n : ℕ) :
    |((positiveNodes n).card : ℝ) - (n : ℝ) ^ 2 / 2 * ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 2|
      ≤ n * (1 + Real.log n) := by
  have hc : ((positiveNodes n).card : ℝ) =
      ∑ a ∈ Icc 1 n, (moebius a : ℝ) * (((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1) / 2) := by
    have h := card_positiveNodes_eq n
    have h' : ((positiveNodes n).card : ℝ) =
        ∑ a ∈ Icc 1 n, (moebius a : ℝ) * (((∑ d ∈ Icc 1 (n / a), d : ℕ) : ℝ)) := by
      exact_mod_cast h
    rw [h']
    refine sum_congr rfl fun a _ => ?_
    rw [gauss_sum]
  rw [hc, mul_sum, ← sum_sub_distrib]
  have hterm : ∀ a ∈ Icc 1 n,
      |(moebius a : ℝ) * (((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1) / 2) -
        (n : ℝ) ^ 2 / 2 * ((moebius a : ℝ) / (a : ℝ) ^ 2)| ≤ (n : ℝ) * (1 / a) := by
    intro a ha
    obtain ⟨hle, hlt, hm1⟩ := nat_div_bounds ha
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp ha).1
    have hapos : (0 : ℝ) < a := by linarith
    have hx1 : 1 ≤ (n : ℝ) / a := by
      have : (1 : ℝ) ≤ ((n / a : ℕ) : ℝ) := by exact_mod_cast hm1
      linarith
    have heq : (moebius a : ℝ) * (((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1) / 2) -
        (n : ℝ) ^ 2 / 2 * ((moebius a : ℝ) / (a : ℝ) ^ 2) =
        (moebius a : ℝ) * (((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1) / 2 - ((n : ℝ) / a) ^ 2 / 2) := by
      first
        | ring
        | (field_simp; ring)
    rw [heq, abs_mul]
    calc |(moebius a : ℝ)| * |((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1) / 2 - ((n : ℝ) / a) ^ 2 / 2|
        ≤ 1 * ((n : ℝ) / a) :=
          mul_le_mul (abs_moebius_le_one_real a) (abs_tri_sub_le hle hlt hx1) (abs_nonneg _)
            zero_le_one
      _ = (n : ℝ) * (1 / a) := by ring
  calc _ ≤ ∑ a ∈ Icc 1 n, |(moebius a : ℝ) * (((n / a : ℕ) : ℝ) * ((n / a : ℕ) + 1) / 2) -
        (n : ℝ) ^ 2 / 2 * ((moebius a : ℝ) / (a : ℝ) ^ 2)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 n, (n : ℝ) * (1 / a) := sum_le_sum hterm
    _ = n * harmonicR n := by rw [harmonicR, mul_sum]
    _ ≤ n * (1 + Real.log n) := mul_le_mul_of_nonneg_left (harmonicR_le n) (Nat.cast_nonneg n)

theorem tendsto_log_div_nat : Tendsto (fun n : ℕ => (1 + Real.log n) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    have := h1.comp tendsto_natCast_atTop_atTop
    refine this.congr fun n => ?_
    simp
  have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have := h3.add h2
  simp only [add_zero] at this
  refine this.congr fun n => ?_
  rw [add_div]

/-- m_n/n² → 3/π². -/
theorem tendsto_card_positiveNodes :
    Tendsto (fun n : ℕ => ((positiveNodes n).card : ℝ) / (n : ℝ) ^ 2) atTop
      (𝓝 (3 / Real.pi ^ 2)) := by
  have hA := (tendsto_sum_moebius_div_pow (show 2 ≤ 2 from le_refl 2)).div_const 2
  have hval : moebiusSum 2 / 2 = 3 / Real.pi ^ 2 := by
    rw [moebiusSum_eq (le_refl 2), zetaReal_two]
    have : Real.pi ^ 2 ≠ 0 := by positivity
    first
      | (field_simp; ring)
      | field_simp
  rw [hval] at hA
  have hdiff : Tendsto (fun n : ℕ => ((positiveNodes n).card : ℝ) / (n : ℝ) ^ 2 -
      (∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 2) / 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_log_div_nat
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs]
    have heq : ((positiveNodes n).card : ℝ) / (n : ℝ) ^ 2 -
        (∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 2) / 2 =
        (((positiveNodes n).card : ℝ) -
          (n : ℝ) ^ 2 / 2 * ∑ a ∈ Icc 1 n, (moebius a : ℝ) / (a : ℝ) ^ 2) / (n : ℝ) ^ 2 := by
      have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
      rw [sub_div]
      congr 1
      first
        | (field_simp; ring)
        | field_simp
    rw [heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
    have h := abs_card_sub_le n
    calc _ ≤ n * (1 + Real.log n) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = (1 + Real.log n) / n := by
          have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
          first
            | (field_simp; ring)
            | field_simp
  have := hdiff.add hA
  simpa using this

end
end Farey
