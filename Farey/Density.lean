import Farey.WeightSums
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# F3 · Theorem 7.3: the asymptotic for almost all orders

Under (7.6), simplicity and Ng's inputs (7.7), (7.8), with
C_F = π² κ_F/(36 ζ(3)):

* `theorem_7_3_dyadic`: (7.14), (1/N) ∑_{N<n≤2N} |nE(n)/log n − C_F| → 0;
* `theorem_7_3_density`: (7.15), the proportion of 2 ≤ n ≤ X with |nE(n)/log n − C_F| > ε tends
  to zero, and `theorem_7_3_exceptional`: one exceptional set of density zero;
* `theorem_7_3_sum`: (7.16), ∑_{N<n≤2N} E(n) ~ C_F (log 2) log N.

The proof follows the paper: the finite energy Q_T (7.18) from `WeightSums`, the residual mean
(7.19), the norm inequality for Q − Q_T and Cauchy–Schwarz on the dyadic mean.
-/

namespace Farey
noncomputable section

open Finset Filter Topology MeasureTheory

/-! ### The comparison function H_T(t) = √t P_T(log t) -/

/-- H_T(t) = √t P_T(log t). -/
def hT (T t : ℝ) : ℂ := (Real.sqrt t : ℂ) * spectralPoly T (Real.log t)

/-- B_T = ∑_{|γ|≤T} |c_ρ|. -/
def bSpec (T : ℝ) : ℝ := ∑ γ ∈ zerosUpTo T, ‖spectralCoeff γ‖

/-- L_T = ∑_{|γ|≤T} |γ| |c_ρ|. -/
def lSpec (T : ℝ) : ℝ := ∑ γ ∈ zerosUpTo T, |γ| * ‖spectralCoeff γ‖

theorem bSpec_nonneg (T : ℝ) : 0 ≤ bSpec T := sum_nonneg fun _ _ => norm_nonneg _

theorem lSpec_nonneg (T : ℝ) : 0 ≤ lSpec T :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _)

theorem norm_spectralPoly_le' (T u : ℝ) : ‖spectralPoly T u‖ ≤ bSpec T :=
  norm_trigPoly_le _ _ _

/-- |P(x) − P(y)| ≤ (∑ |γ| |c(γ)|) |x − y|. -/
theorem norm_trigPoly_sub_le (s : Finset ℝ) (c : ℝ → ℂ) (x y : ℝ) :
    ‖trigPoly s c x - trigPoly s c y‖ ≤ (∑ γ ∈ s, |γ| * ‖c γ‖) * |x - y| := by
  simp only [trigPoly]
  rw [← sum_sub_distrib, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun γ _ => ?_)
  have h1 : c γ * eI (γ * x) - c γ * eI (γ * y) = c γ * eI (γ * y) * (eI (γ * (x - y)) - 1) := by
    rw [show γ * x = γ * y + γ * (x - y) by ring, eI_add]
    ring
  show ‖c γ * eI (γ * x) - c γ * eI (γ * y)‖ ≤ |γ| * ‖c γ‖ * |x - y|
  rw [h1, norm_mul, norm_mul, norm_eI, mul_one]
  calc ‖c γ‖ * ‖eI (γ * (x - y)) - 1‖ ≤ ‖c γ‖ * |γ * (x - y)| :=
        mul_le_mul_of_nonneg_left (norm_eI_sub_one_le _) (norm_nonneg _)
    _ = |γ| * ‖c γ‖ * |x - y| := by rw [abs_mul]; ring

/-- |H_T(t) − H_T(a)| ≤ (B_T + L_T)/√a for 1 ≤ a ≤ t ≤ a + 1. -/
theorem norm_hT_sub_le (T : ℝ) {a t : ℝ} (ha : 1 ≤ a) (hat : a ≤ t) (hta : t ≤ a + 1) :
    ‖hT T t - hT T a‖ ≤ (bSpec T + lSpec T) / Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < t := by linarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hst : Real.sqrt a ≤ Real.sqrt t := Real.sqrt_le_sqrt hat
  have hd0 : 0 ≤ Real.sqrt t - Real.sqrt a := by linarith
  have e : (Real.sqrt t - Real.sqrt a) * (Real.sqrt t + Real.sqrt a) = t - a := by
    have h1 := Real.sq_sqrt ht0.le
    have h2 := Real.sq_sqrt ha0.le
    calc (Real.sqrt t - Real.sqrt a) * (Real.sqrt t + Real.sqrt a)
        = Real.sqrt t ^ 2 - Real.sqrt a ^ 2 := by ring
      _ = t - a := by rw [h1, h2]
  have hdiff : Real.sqrt t - Real.sqrt a ≤ 1 / Real.sqrt a := by
    rw [le_div_iff₀ hsa]
    nlinarith [mul_nonneg hd0 (Real.sqrt_nonneg t)]
  have hlog : |Real.log t - Real.log a| ≤ 1 / a := by
    have hl0 : 0 ≤ Real.log t - Real.log a := by
      have := Real.log_le_log ha0 hat
      linarith
    rw [abs_of_nonneg hl0, ← Real.log_div ht0.ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos ht0 ha0)
    have h2 : t / a - 1 ≤ 1 / a := by
      rw [div_sub_one ha0.ne', div_le_div_iff_of_pos_right ha0]
      linarith
    linarith
  have hsplit : hT T t - hT T a = ((Real.sqrt t - Real.sqrt a : ℝ) : ℂ) * spectralPoly T (Real.log t) +
      (Real.sqrt a : ℂ) * (spectralPoly T (Real.log t) - spectralPoly T (Real.log a)) := by
    rw [hT, hT]
    push_cast
    ring
  have hP := norm_spectralPoly_le' T (Real.log t)
  have hL : ‖spectralPoly T (Real.log t) - spectralPoly T (Real.log a)‖ ≤ lSpec T * (1 / a) :=
    (norm_trigPoly_sub_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_left hlog (lSpec_nonneg T))
  have hsq : Real.sqrt a * (1 / a) = 1 / Real.sqrt a := by
    rw [mul_one_div, div_eq_div_iff ha0.ne' hsa.ne', one_mul]
    exact Real.mul_self_sqrt ha0.le
  rw [hsplit]
  calc ‖((Real.sqrt t - Real.sqrt a : ℝ) : ℂ) * spectralPoly T (Real.log t) +
        (Real.sqrt a : ℂ) * (spectralPoly T (Real.log t) - spectralPoly T (Real.log a))‖
      ≤ ‖((Real.sqrt t - Real.sqrt a : ℝ) : ℂ) * spectralPoly T (Real.log t)‖ +
        ‖(Real.sqrt a : ℂ) * (spectralPoly T (Real.log t) - spectralPoly T (Real.log a))‖ :=
        norm_add_le _ _
    _ = (Real.sqrt t - Real.sqrt a) * ‖spectralPoly T (Real.log t)‖ +
        Real.sqrt a * ‖spectralPoly T (Real.log t) - spectralPoly T (Real.log a)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg hd0, abs_of_pos hsa]
    _ ≤ 1 / Real.sqrt a * bSpec T + Real.sqrt a * (lSpec T * (1 / a)) :=
        add_le_add (mul_le_mul hdiff hP (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left hL hsa.le)
    _ = (bSpec T + lSpec T) / Real.sqrt a := by
        rw [show Real.sqrt a * (lSpec T * (1 / a)) = lSpec T * (Real.sqrt a * (1 / a)) by ring,
          hsq]
        ring

/-! ### Integrability of |e^(−u/2)F(e^u) − P_T(u)|² -/

theorem abs_uFarey_le_of_le {X u : ℝ} (hu0 : 0 ≤ u) (huX : u ≤ X) :
    |uFarey u| ≤ ∑ k ∈ range (⌊Real.exp X⌋₊ + 1), |fareyF k| := by
  rw [uFarey, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hk : ⌊Real.exp u⌋₊ ∈ range (⌊Real.exp X⌋₊ + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_floor (Real.exp_le_exp.mpr huX)))
  have h1 : |fareyF ⌊Real.exp u⌋₊| ≤ ∑ k ∈ range (⌊Real.exp X⌋₊ + 1), |fareyF k| :=
    single_le_sum (f := fun k => |fareyF k|) (fun k _ => abs_nonneg _) hk
  have h2 : Real.exp (-u / 2) ≤ 1 :=
    (Real.exp_le_exp.mpr (by linarith : -u / 2 ≤ 0)).trans_eq Real.exp_zero
  calc Real.exp (-u / 2) * |fareyF ⌊Real.exp u⌋₊| ≤ 1 * |fareyF ⌊Real.exp u⌋₊| :=
        mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h1

/-- The residual integrand |e^(−u/2)F(e^u) − P_T(u)|². -/
def residual (T u : ℝ) : ℝ := ‖(uFarey u : ℂ) - spectralPoly T u‖ ^ 2

theorem residual_nonneg (T u : ℝ) : 0 ≤ residual T u := sq_nonneg _

theorem intervalIntegrable_residual (T : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (residual T) volume a b := by
  set S := ∑ k ∈ range (⌊Real.exp b⌋₊ + 1), |fareyF k|
  have hmeas : Measurable (residual T) :=
    ((Complex.measurable_ofReal.comp measurable_uFarey).sub
      (continuous_trigPoly _ _).measurable).norm.pow_const 2
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (S + bSpec T) ^ 2) ?_
    hmeas.aestronglyMeasurable ?_
  · first
      | exact measure_Ioc_lt_top.ne
      | simp [Set.uIoc, Real.volume_Ioc]
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun u hu => ?_)
    have hu' := Set.uIoc_subset_uIcc hu
    rw [Set.uIcc_of_le hab] at hu'
    have hF := abs_uFarey_le_of_le (le_trans ha hu'.1) hu'.2
    have hP := norm_spectralPoly_le' T u
    have hn : ‖(uFarey u : ℂ) - spectralPoly T u‖ ≤ S + bSpec T := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ hP)
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hF
    rw [Real.norm_eq_abs, residual, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hn 2

/-! ### The residual for one value of the floor -/

private lemma exp_half_sq (u : ℝ) : Real.exp (u / 2) ^ 2 = Real.exp u := by
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- (|F(j) − H_T(j)|/j)² ≤ 8 ∫_{log j}^{log(j+1)} |e^(−u/2)F(e^u) − P_T(u)|² du + 2(B_T + L_T)²/j³. -/
theorem sq_div_le_integral (T : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    (‖(fareyF j : ℂ) - hT T j‖ / j) ^ 2 ≤
      8 * (∫ u in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), residual T u) +
        2 * (bSpec T + lSpec T) ^ 2 / (j : ℝ) ^ 3 := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := Nat.cast_succ j
  rw [hcast]
  obtain ⟨hlen1, hlen2⟩ := log_succ_sub_bounds' hj
  have ha0 : 0 ≤ Real.log (j : ℝ) := Real.log_nonneg hj1
  have hpos1 : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  have hab : Real.log (j : ℝ) ≤ Real.log ((j : ℝ) + 1) := by linarith
  set K := bSpec T + lSpec T with hK
  have hK0 : 0 ≤ K := add_nonneg (bSpec_nonneg T) (lSpec_nonneg T)
  set r := ‖(fareyF j : ℂ) - hT T j‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  -- the pointwise bound on the open interval
  have hpt : ∀ u ∈ Set.Ioo (Real.log (j : ℝ)) (Real.log ((j : ℝ) + 1)),
      (fun _ : ℝ => (r / j) ^ 2) u ≤
        (fun u => 4 / j * residual T u + 2 * K ^ 2 / (j : ℝ) ^ 3) u := by
    intro u hu
    obtain ⟨hau, hub⟩ := hu
    have hlo : (j : ℝ) < Real.exp u := by
      have := Real.exp_lt_exp.mpr hau
      rwa [Real.exp_log hjpos] at this
    have hhi : Real.exp u < (j : ℝ) + 1 := by
      have := Real.exp_lt_exp.mpr hub
      rwa [Real.exp_log (by positivity)] at this
    have hfloor : ⌊Real.exp u⌋₊ = j :=
      (Nat.floor_eq_iff (Real.exp_pos u).le).mpr ⟨hlo.le, hhi⟩
    have hsq : Real.sqrt (Real.exp u) = Real.exp (u / 2) := by
      rw [← exp_half_sq u, Real.sqrt_sq (Real.exp_pos _).le]
    have hTe : hT T (Real.exp u) = (Real.exp (u / 2) : ℂ) * spectralPoly T u := by
      rw [hT, hsq, Real.log_exp]
    have hE : (Real.exp (u / 2) : ℂ) * (Real.exp (-u / 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero,
        Complex.ofReal_one]
    have hid : (fareyF j : ℂ) - hT T j =
        (Real.exp (u / 2) : ℂ) * ((uFarey u : ℂ) - spectralPoly T u) +
          (hT T (Real.exp u) - hT T j) := by
      rw [hTe, uFarey, hfloor, Complex.ofReal_mul]
      linear_combination -(fareyF j : ℂ) * hE
    have hH := norm_hT_sub_le T hj1 hlo.le hhi.le
    have hsqrt1 : 1 ≤ Real.sqrt (j : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hj1
    have hbound : r ≤ Real.exp (u / 2) * Real.sqrt (residual T u) + K / Real.sqrt j := by
      rw [hr, hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), residual,
          Real.sqrt_sq (norm_nonneg _)]
      · exact hH
    have hx0 : 0 ≤ Real.exp (u / 2) * Real.sqrt (residual T u) := by positivity
    have hy0 : 0 ≤ K / Real.sqrt j := by positivity
    have hr2 : r ^ 2 ≤ 2 * Real.exp u * residual T u + 2 * K ^ 2 / j := by
      have h1 : r ^ 2 ≤ (Real.exp (u / 2) * Real.sqrt (residual T u) + K / Real.sqrt j) ^ 2 :=
        pow_le_pow_left₀ hr0 hbound 2
      have h2 : (Real.exp (u / 2) * Real.sqrt (residual T u) + K / Real.sqrt j) ^ 2 ≤
          2 * (Real.exp (u / 2) * Real.sqrt (residual T u)) ^ 2 + 2 * (K / Real.sqrt j) ^ 2 := by
        nlinarith [sq_nonneg (Real.exp (u / 2) * Real.sqrt (residual T u) - K / Real.sqrt j)]
      have h3 : (Real.exp (u / 2) * Real.sqrt (residual T u)) ^ 2 = Real.exp u * residual T u := by
        rw [mul_pow, exp_half_sq, Real.sq_sqrt (residual_nonneg T u)]
      have h4 : (K / Real.sqrt j) ^ 2 = K ^ 2 / j := by
        rw [div_pow, Real.sq_sqrt hjpos.le]
      rw [h3, h4] at h2
      calc r ^ 2 ≤ _ := h1.trans h2
        _ = 2 * Real.exp u * residual T u + 2 * K ^ 2 / j := by ring
    have hexp : Real.exp u ≤ 2 * j := by linarith
    have hres0 := residual_nonneg T u
    have hr3 : r ^ 2 ≤ 4 * j * residual T u + 2 * K ^ 2 / j := by
      have : 2 * Real.exp u * residual T u ≤ 2 * (2 * j) * residual T u := by
        apply mul_le_mul_of_nonneg_right _ hres0
        linarith
      linarith
    show (r / j) ^ 2 ≤ 4 / j * residual T u + 2 * K ^ 2 / (j : ℝ) ^ 3
    rw [div_pow, div_le_iff₀ (by positivity)]
    have heq : (4 / j * residual T u + 2 * K ^ 2 / (j : ℝ) ^ 3) * (j : ℝ) ^ 2 =
        4 * j * residual T u + 2 * K ^ 2 / j := by
      have hj0 : (j : ℝ) ≠ 0 := hjpos.ne'
      first | ring1 | (field_simp; ring1) | field_simp
    rw [heq]
    exact hr3
  have hg : IntervalIntegrable (fun u => 4 / j * residual T u + 2 * K ^ 2 / (j : ℝ) ^ 3) volume
      (Real.log (j : ℝ)) (Real.log ((j : ℝ) + 1)) :=
    ((intervalIntegrable_residual T ha0 hab).const_mul (4 / j)).add intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const hg hpt
  beta_reduce at hint
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add ((intervalIntegrable_residual T ha0 hab).const_mul (4 / j))
      intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint
  set L := Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) with hLdef
  set I := ∫ u in Real.log (j : ℝ)..Real.log ((j : ℝ) + 1), residual T u with hIdef
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hab fun u _ => residual_nonneg T u
  have hL0 : 0 < L := lt_of_lt_of_le hpos1 hlen1
  have hjL : 1 / 2 ≤ (j : ℝ) * L := by
    have h := mul_le_mul_of_nonneg_left hlen1 hjpos.le
    have h2 : (1 : ℝ) / 2 ≤ (j : ℝ) * (1 / ((j : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  set q := (r / j) ^ 2 with hq
  set Cc := 2 * K ^ 2 / (j : ℝ) ^ 3 with hCc
  have h1 : (j : ℝ) * L * q ≤ 4 * I + (j : ℝ) * L * Cc := by
    have := mul_le_mul_of_nonneg_left hint hjpos.le
    calc (j : ℝ) * L * q = (j : ℝ) * (L * q) := by ring
      _ ≤ (j : ℝ) * (4 / j * I + L * Cc) := this
      _ = 4 * I + (j : ℝ) * L * Cc := by
          have hj0 : (j : ℝ) ≠ 0 := hjpos.ne'
          field_simp
  have h2 : 4 * I ≤ (j : ℝ) * L * (8 * I) := by
    nlinarith [mul_nonneg hI0 (by linarith : (0 : ℝ) ≤ 2 * ((j : ℝ) * L) - 1)]
  have h3 : (j : ℝ) * L * q ≤ (j : ℝ) * L * (8 * I + Cc) := by
    rw [mul_add]
    linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (g : ℕ → M) (Y : ℕ) :
    ∑ j ∈ Icc 1 Y, g j = ∑ k ∈ range Y, g (k + 1) := by
  induction Y with
  | zero => simp [Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num)]
  | succ Y ih => rw [sum_Icc_succ_top (show 1 ≤ Y + 1 by omega), ih, sum_range_succ]

theorem sum_Icc_inv_cube_le_two (m : ℕ) : ∑ b ∈ Icc 1 m, 1 / (b : ℝ) ^ 3 ≤ 2 := by
  refine le_trans (sum_le_sum fun b hb => ?_) (sum_Icc_inv_sq_le_two m)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (mem_Icc.mp hb).1
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- ∑_{j≤Y} (|F(j) − H_T(j)|/j)² ≤ 8 ∫₀^{log(Y+1)} |e^(−u/2)F(e^u) − P_T(u)|² du + 4(B_T + L_T)². -/
theorem discreteMoment_resid_le (T : ℝ) (Y : ℕ) :
    discreteMoment (fun j => ‖(fareyF j : ℂ) - hT T j‖) Y ≤
      8 * (∫ u in (0 : ℝ)..Real.log ((Y + 1 : ℕ) : ℝ), residual T u) +
        4 * (bSpec T + lSpec T) ^ 2 := by
  unfold discreteMoment
  set K := bSpec T + lSpec T
  have hint : ∀ k < Y, IntervalIntegrable (residual T) volume
      (Real.log ((k + 1 : ℕ) : ℝ)) (Real.log ((k + 1 + 1 : ℕ) : ℝ)) := by
    intro k _
    refine intervalIntegrable_residual T (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 1)))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < k + 1)) (by exact_mod_cast (by omega)))
  have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := residual T)
    (a := fun k => Real.log ((k + 1 : ℕ) : ℝ)) (n := Y) hint
  simp only [zero_add, Nat.cast_one, Real.log_one] at hadj
  calc ∑ j ∈ Icc 1 Y, (‖(fareyF j : ℂ) - hT T j‖ / j) ^ 2
      ≤ ∑ j ∈ Icc 1 Y, (8 * (∫ u in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), residual T u) +
          2 * K ^ 2 / (j : ℝ) ^ 3) :=
        sum_le_sum fun j hj => sq_div_le_integral T (mem_Icc.mp hj).1
    _ = 8 * ∑ j ∈ Icc 1 Y, (∫ u in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), residual T u) +
          2 * K ^ 2 * ∑ j ∈ Icc 1 Y, 1 / (j : ℝ) ^ 3 := by
        rw [sum_add_distrib, mul_sum, mul_sum]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        ring
    _ = 8 * (∫ u in (0 : ℝ)..Real.log ((Y + 1 : ℕ) : ℝ), residual T u) +
          2 * K ^ 2 * ∑ j ∈ Icc 1 Y, 1 / (j : ℝ) ^ 3 := by
        rw [sum_Icc_one_eq_sum_range_succ
          (fun j => ∫ u in Real.log (j : ℝ)..Real.log ((j + 1 : ℕ) : ℝ), residual T u) Y]
        congr 2
        all_goals rw [← hadj]
    _ ≤ 8 * (∫ u in (0 : ℝ)..Real.log ((Y + 1 : ℕ) : ℝ), residual T u) + 2 * K ^ 2 * 2 := by
        have := sum_Icc_inv_cube_le_two Y
        have hK2 : 0 ≤ 2 * K ^ 2 := by positivity
        nlinarith
    _ = _ := by ring

/-! ### The full residual R_T(n) -/

/-- R_T(n) = ∑_{d≤n} w(d) |F(n/d) − H_T(n/d)|². -/
def resT (T : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 n, weight d * ‖(fareyF (n / d) : ℂ) - hT T ((n : ℝ) / d)‖ ^ 2

/-- Q_T(n) = ∑_{d≤n} w(d) |H_T(n/d)|². -/
def energyQT (T : ℝ) (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, weight d * ‖hT T ((n : ℝ) / d)‖ ^ 2

theorem weight_nonneg (d : ℕ) : 0 ≤ weight d :=
  le_trans (by positivity) (inv_zeta_two_le_weight d)

theorem divisorMoment_nonneg' (g : ℕ → ℝ) (n : ℕ) : 0 ≤ divisorMoment g n :=
  sum_nonneg fun d _ => mul_nonneg (weight_nonneg d) (sq_nonneg _)

theorem resT_nonneg (T : ℝ) (n : ℕ) : 0 ≤ resT T n :=
  sum_nonneg fun d _ => mul_nonneg (weight_nonneg d) (sq_nonneg _)

theorem energyQT_nonneg (T : ℝ) (n : ℕ) : 0 ≤ energyQT T n :=
  sum_nonneg fun d _ => mul_nonneg (weight_nonneg d) (sq_nonneg _)

theorem energyQT_eq (T : ℝ) (n : ℕ) :
    energyQT T n = energyT (zerosUpTo T) spectralCoeff n := by
  rw [energyQT, energyT]
  refine sum_congr rfl fun d hd => ?_
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hd).1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
  have hq : 0 ≤ (n : ℝ) / d := by positivity
  congr 1
  have hn0 : (n : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hn1).ne'
  have hd0 : (d : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hd1).ne'
  rw [hT, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt hq, Real.log_div hn0 hd0]
  try rfl

/-- R_T(n) ≤ 2 ∑_{d≤n} w(d)|F(⌊n/d⌋) − H_T(⌊n/d⌋)|² + 2(B_T + L_T)² n. -/
theorem resT_le (T : ℝ) (n : ℕ) :
    resT T n ≤ 2 * divisorMoment (fun j => ‖(fareyF j : ℂ) - hT T j‖) n +
      2 * (bSpec T + lSpec T) ^ 2 * n := by
  set K := bSpec T + lSpec T
  have hK0 : 0 ≤ K := add_nonneg (bSpec_nonneg T) (lSpec_nonneg T)
  have hterm : ∀ d ∈ Icc 1 n, weight d * ‖(fareyF (n / d) : ℂ) - hT T ((n : ℝ) / d)‖ ^ 2 ≤
      2 * (weight d * (fun j => ‖(fareyF j : ℂ) - hT T j‖) (n / d) ^ 2) + 2 * K ^ 2 := by
    intro d hd
    obtain ⟨hle, hlt, hm1⟩ := nat_div_bounds hd
    have hj1 : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast hm1
    have hH := norm_hT_sub_le T hj1 hle hlt.le
    have hsq1 : 1 ≤ Real.sqrt ((n / d : ℕ) : ℝ) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hj1
    have hKs : K / Real.sqrt ((n / d : ℕ) : ℝ) ≤ K := div_le_self hK0 hsq1
    set g := ‖(fareyF (n / d) : ℂ) - hT T ((n / d : ℕ) : ℝ)‖
    have htri : ‖(fareyF (n / d) : ℂ) - hT T ((n : ℝ) / d)‖ ≤ g + K := by
      calc ‖(fareyF (n / d) : ℂ) - hT T ((n : ℝ) / d)‖
          = ‖((fareyF (n / d) : ℂ) - hT T ((n / d : ℕ) : ℝ)) +
              (hT T ((n / d : ℕ) : ℝ) - hT T ((n : ℝ) / d))‖ := by
            congr 1
            ring
        _ ≤ g + ‖hT T ((n / d : ℕ) : ℝ) - hT T ((n : ℝ) / d)‖ := norm_add_le _ _
        _ ≤ g + K := by
            rw [norm_sub_rev]
            linarith
    have hg0 : 0 ≤ g := norm_nonneg _
    have hsq : ‖(fareyF (n / d) : ℂ) - hT T ((n : ℝ) / d)‖ ^ 2 ≤ 2 * g ^ 2 + 2 * K ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (g - K)]
    have hw0 := weight_nonneg d
    have hw1 := weight_le_one d
    show weight d * ‖(fareyF (n / d) : ℂ) - hT T ((n : ℝ) / d)‖ ^ 2 ≤
      2 * (weight d * g ^ 2) + 2 * K ^ 2
    calc weight d * ‖(fareyF (n / d) : ℂ) - hT T ((n : ℝ) / d)‖ ^ 2
        ≤ weight d * (2 * g ^ 2 + 2 * K ^ 2) := mul_le_mul_of_nonneg_left hsq hw0
      _ = 2 * (weight d * g ^ 2) + weight d * (2 * K ^ 2) := by ring
      _ ≤ 2 * (weight d * g ^ 2) + 1 * (2 * K ^ 2) := by
          have : 0 ≤ 2 * K ^ 2 := by positivity
          nlinarith
      _ = 2 * (weight d * g ^ 2) + 2 * K ^ 2 := by ring
  calc resT T n ≤ ∑ d ∈ Icc 1 n,
        (2 * (weight d * (fun j => ‖(fareyF j : ℂ) - hT T j‖) (n / d) ^ 2) + 2 * K ^ 2) :=
        sum_le_sum hterm
    _ = 2 * divisorMoment (fun j => ‖(fareyF j : ℂ) - hT T j‖) n + 2 * K ^ 2 * n := by
        rw [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Icc, nsmul_eq_mul, divisorMoment,
          Nat.add_sub_cancel]
        ring

/-! ### The norm inequality |Q − Q_T| ≤ √R (√Q + √Q_T) -/

private lemma sqrt_sum_add_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (x y : ι → ℂ) :
    Real.sqrt (∑ i ∈ s, w i * ‖x i + y i‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * ‖x i‖ ^ 2) + Real.sqrt (∑ i ∈ s, w i * ‖y i‖ ^ 2) := by
  set X := Real.sqrt (∑ i ∈ s, w i * ‖x i‖ ^ 2)
  set Y := Real.sqrt (∑ i ∈ s, w i * ‖y i‖ ^ 2)
  have hX2 : X ^ 2 = ∑ i ∈ s, w i * ‖x i‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hY2 : Y ^ 2 = ∑ i ∈ s, w i * ‖y i‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  -- Cauchy–Schwarz for the cross term
  have hcs : ∑ i ∈ s, w i * (‖x i‖ * ‖y i‖) ≤ X * Y := by
    have h := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * ‖x i‖)
      (fun i => Real.sqrt (w i) * ‖y i‖)
    have e1 : ∑ i ∈ s, Real.sqrt (w i) * ‖x i‖ * (Real.sqrt (w i) * ‖y i‖) =
        ∑ i ∈ s, w i * (‖x i‖ * ‖y i‖) := by
      refine sum_congr rfl fun i hi => ?_
      have := Real.sq_sqrt (hw i hi)
      calc Real.sqrt (w i) * ‖x i‖ * (Real.sqrt (w i) * ‖y i‖)
          = Real.sqrt (w i) ^ 2 * (‖x i‖ * ‖y i‖) := by ring
        _ = w i * (‖x i‖ * ‖y i‖) := by rw [this]
    have e2 : ∀ z : ι → ℂ, ∑ i ∈ s, (Real.sqrt (w i) * ‖z i‖) ^ 2 = ∑ i ∈ s, w i * ‖z i‖ ^ 2 := by
      intro z
      refine sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    beta_reduce at h
    rw [e1, e2 x, e2 y, ← hX2, ← hY2, ← mul_pow] at h
    have := abs_le_of_sq_le_sq' h (mul_nonneg hX0 hY0)
    exact this.2
  have hsum : ∑ i ∈ s, w i * ‖x i + y i‖ ^ 2 ≤ (X + Y) ^ 2 := by
    calc ∑ i ∈ s, w i * ‖x i + y i‖ ^ 2 ≤ ∑ i ∈ s, w i * (‖x i‖ + ‖y i‖) ^ 2 := by
          refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ = ∑ i ∈ s, w i * ‖x i‖ ^ 2 + 2 * ∑ i ∈ s, w i * (‖x i‖ * ‖y i‖) +
            ∑ i ∈ s, w i * ‖y i‖ ^ 2 := by
          rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          ring
      _ ≤ X ^ 2 + 2 * (X * Y) + Y ^ 2 := by rw [hX2, hY2]; linarith
      _ = (X + Y) ^ 2 := by ring
  calc Real.sqrt (∑ i ∈ s, w i * ‖x i + y i‖ ^ 2) ≤ Real.sqrt ((X + Y) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = X + Y := Real.sqrt_sq (add_nonneg hX0 hY0)

/-- |∑ w|a|² − ∑ w|b|²| ≤ √(∑ w|a − b|²)(√(∑ w|a|²) + √(∑ w|b|²)). -/
theorem abs_wsum_sq_sub_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (a b : ι → ℂ) :
    |∑ i ∈ s, w i * ‖a i‖ ^ 2 - ∑ i ∈ s, w i * ‖b i‖ ^ 2| ≤
      Real.sqrt (∑ i ∈ s, w i * ‖a i - b i‖ ^ 2) *
        (Real.sqrt (∑ i ∈ s, w i * ‖a i‖ ^ 2) + Real.sqrt (∑ i ∈ s, w i * ‖b i‖ ^ 2)) := by
  set X := Real.sqrt (∑ i ∈ s, w i * ‖a i‖ ^ 2)
  set Y := Real.sqrt (∑ i ∈ s, w i * ‖b i‖ ^ 2)
  set Z := Real.sqrt (∑ i ∈ s, w i * ‖a i - b i‖ ^ 2)
  have hX2 : X ^ 2 = ∑ i ∈ s, w i * ‖a i‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have hY2 : Y ^ 2 = ∑ i ∈ s, w i * ‖b i‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  have h1 : X ≤ Z + Y := by
    have h := sqrt_sum_add_le s w hw (fun i => a i - b i) b
    simp only [sub_add_cancel] at h
    exact h
  have h2 : Y ≤ Z + X := by
    have h := sqrt_sum_add_le s w hw (fun i => b i - a i) a
    simp only [sub_add_cancel] at h
    have e : ∑ i ∈ s, w i * ‖b i - a i‖ ^ 2 = ∑ i ∈ s, w i * ‖a i - b i‖ ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      rw [norm_sub_rev]
    rw [e] at h
    exact h
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  rw [← hX2, ← hY2]
  have hfac : X ^ 2 - Y ^ 2 = (X - Y) * (X + Y) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg hX0 hY0)]
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg hX0 hY0)
  rw [abs_le]
  constructor <;> linarith

theorem abs_Q_sub_QT_le (T : ℝ) (n : ℕ) :
    |divisorMoment fareyF n - energyQT T n| ≤
      Real.sqrt (resT T n) * (Real.sqrt (divisorMoment fareyF n) + Real.sqrt (energyQT T n)) := by
  have hQ : divisorMoment fareyF n = ∑ d ∈ Icc 1 n, weight d * ‖(fareyF (n / d) : ℂ)‖ ^ 2 := by
    rw [divisorMoment]
    refine sum_congr rfl fun d _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hQ]
  exact abs_wsum_sq_sub_le (Icc 1 n) weight (fun d _ => weight_nonneg d)
    (fun d => (fareyF (n / d) : ℂ)) (fun d => hT T ((n : ℝ) / d))

/-! ### Dyadic means -/

/-- (1/N) ∑_{N<n≤2N} f(n). -/
def dyMean (f : ℕ → ℝ) (N : ℕ) : ℝ := (1 / (N : ℝ)) * ∑ n ∈ Ioc N (2 * N), f n

theorem card_Ioc_two_mul (N : ℕ) : (Ioc N (2 * N)).card = N := by
  rw [Nat.card_Ioc]
  omega

theorem dyMean_const (c : ℝ) {N : ℕ} (hN : 1 ≤ N) : dyMean (fun _ => c) N = c := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [dyMean, sum_const, card_Ioc_two_mul, nsmul_eq_mul, ← mul_assoc, one_div_mul_cancel hN0,
    one_mul]

theorem dyMean_mono {f g : ℕ → ℝ} (N : ℕ) (h : ∀ n ∈ Ioc N (2 * N), f n ≤ g n) :
    dyMean f N ≤ dyMean g N :=
  mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity)

theorem dyMean_add (f g : ℕ → ℝ) (N : ℕ) :
    dyMean (fun n => f n + g n) N = dyMean f N + dyMean g N := by
  rw [dyMean, dyMean, dyMean, sum_add_distrib, mul_add]

theorem dyMean_nonneg {f : ℕ → ℝ} (N : ℕ) (h : ∀ n, 0 ≤ f n) : 0 ≤ dyMean f N :=
  mul_nonneg (by positivity) (sum_nonneg fun n _ => h n)

/-- A convergent sequence has dyadic means of |f(n) − L| tending to zero. -/
theorem tendsto_dyMean_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (dyMean fun n => |f n - L|) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨n0, hn0⟩ := hf (ε / 2) (by positivity)
  refine ⟨max n0 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hle : dyMean (fun n => |f n - L|) N ≤ dyMean (fun _ => ε / 2) N := by
    refine dyMean_mono N fun n hn => ?_
    have hn : n0 ≤ n := by
      have := (mem_Ioc.mp hn).1
      have := le_trans (le_max_left _ _) hN
      omega
    have := hn0 n hn
    rw [Real.dist_eq] at this
    exact this.le
  rw [dyMean_const _ hN1] at hle
  have h0 := dyMean_nonneg (f := fun n => |f n - L|) N (fun n => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-- Cauchy–Schwarz on a dyadic mean. -/
theorem dyMean_mul_le {f g : ℕ → ℝ} (N : ℕ) :
    dyMean (fun n => f n * g n) N ≤
      Real.sqrt (dyMean (fun n => f n ^ 2) N) * Real.sqrt (dyMean (fun n => g n ^ 2) N) := by
  have h := sum_mul_sq_le_sq_mul_sq (Ioc N (2 * N)) f g
  have hc : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  have hsq : (dyMean (fun n => f n * g n) N) ^ 2 ≤
      dyMean (fun n => f n ^ 2) N * dyMean (fun n => g n ^ 2) N := by
    simp only [dyMean]
    have := mul_le_mul_of_nonneg_left h (sq_nonneg (1 / (N : ℝ)))
    calc (1 / (N : ℝ) * ∑ n ∈ Ioc N (2 * N), f n * g n) ^ 2
        = (1 / (N : ℝ)) ^ 2 * (∑ n ∈ Ioc N (2 * N), f n * g n) ^ 2 := by ring
      _ ≤ (1 / (N : ℝ)) ^ 2 * ((∑ n ∈ Ioc N (2 * N), f n ^ 2) * ∑ n ∈ Ioc N (2 * N), g n ^ 2) :=
        this
      _ = _ := by ring
  have h1 := Real.abs_le_sqrt hsq
  rw [Real.sqrt_mul (dyMean_nonneg N fun n => sq_nonneg (f n))] at h1
  exact (le_abs_self _).trans h1

/-! ### The dyadic mean of Q(n)/(n log n) and of the residual -/

private lemma log_mul_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (n : ℝ) * Real.log n := by
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact mul_pos (by linarith) (Real.log_pos h)

private lemma nlogn_le {N n : ℕ} (hN : 2 ≤ N) (hn : N < n) :
    (N : ℝ) * Real.log N ≤ (n : ℝ) * Real.log n := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn.le
  have hl : Real.log N ≤ Real.log n := Real.log_le_log (by linarith) hNn
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  exact mul_le_mul hNn hl hl0 (by linarith)

/-- The dyadic mean of g(n)/(n log n) for g ≥ 0 is at most ∑_{n≤2N} g(n)/(N² log N). -/
theorem dyMean_div_le {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {N : ℕ} (hN : 2 ≤ N) :
    dyMean (fun n => g n / (n * Real.log n)) N ≤
      (∑ n ∈ Icc 1 (2 * N), g n) / ((N : ℝ) ^ 2 * Real.log N) := by
  have hNl := log_mul_pos hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hterm : ∀ n ∈ Ioc N (2 * N), g n / (n * Real.log n) ≤ g n / (N * Real.log N) := by
    intro n hn
    exact div_le_div_of_nonneg_left (hg n) hNl (nlogn_le hN (mem_Ioc.mp hn).1)
  have hsub : ∑ n ∈ Ioc N (2 * N), g n ≤ ∑ n ∈ Icc 1 (2 * N), g n := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hg n
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    exact mem_Icc.mpr ⟨by omega, h2⟩
  calc dyMean (fun n => g n / (n * Real.log n)) N
      ≤ dyMean (fun n => g n / (N * Real.log N)) N := dyMean_mono N hterm
    _ = (1 / (N : ℝ)) * ((∑ n ∈ Ioc N (2 * N), g n) / (N * Real.log N)) := by
        rw [dyMean, sum_div]
    _ ≤ (1 / (N : ℝ)) * ((∑ n ∈ Icc 1 (2 * N), g n) / (N * Real.log N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_right hsub hNl.le
    _ = (∑ n ∈ Icc 1 (2 * N), g n) / ((N : ℝ) ^ 2 * Real.log N) := by
        have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
        have hl0 : Real.log N ≠ 0 := by
          have : 0 < Real.log N := by
            have h1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
            exact Real.log_pos h1
          exact this.ne'
        rw [one_div, ← div_eq_inv_mul, div_div]
        ring

private lemma log_four_mul_le {N : ℕ} (hN : 2 ≤ N) :
    Real.log (2 * ((2 * N : ℕ) : ℝ)) ≤ 3 * Real.log N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0 : ℝ) < 2 * ((2 * N : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * N by omega)
    linarith
  have e : 3 * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ 3) := by
    rw [Real.log_pow]
    norm_num
  rw [e]
  apply Real.log_le_log h0
  push_cast
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_right h4 (by linarith : (0 : ℝ) ≤ N)
  calc 2 * (2 * (N : ℝ)) = 4 * N := by ring
    _ ≤ (N : ℝ) ^ 2 * N := h5
    _ = (N : ℝ) ^ 3 := by ring

/-- The dyadic mean of Q(n)/(n log n) is bounded, from Theorem 7.1. -/
theorem dyMean_Q_le {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ Y : ℕ, 1 ≤ Y → discreteMoment fareyF Y ≤ C * Real.log (2 * Y)) {N : ℕ} (hN : 2 ≤ N) :
    dyMean (fun n => divisorMoment fareyF n / (n * Real.log n)) N ≤ 12 * C := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  refine (dyMean_div_le (divisorMoment_nonneg' fareyF) hN).trans ?_
  have h1 := divisor_average_upper fareyF (2 * N)
  have h2 := hC (2 * N) (by omega)
  have h3 := log_four_mul_le hN
  rw [div_le_iff₀ (mul_pos (pow_pos (by linarith) 2) hlogN)]
  have hD0 : 0 ≤ discreteMoment fareyF (2 * N) := sum_nonneg fun _ _ => sq_nonneg _
  calc ∑ n ∈ Icc 1 (2 * N), divisorMoment fareyF n
      ≤ ((2 * N : ℕ) : ℝ) ^ 2 * discreteMoment fareyF (2 * N) := h1
    _ ≤ ((2 * N : ℕ) : ℝ) ^ 2 * (C * (3 * Real.log N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h2.trans (mul_le_mul_of_nonneg_left h3 hC0)
    _ = 12 * C * ((N : ℝ) ^ 2 * Real.log N) := by
        push_cast
        ring

/-- The dyadic mean of R_T(n)/(n log n) is at most (64 ∫₀^{log(2N+1)} |…|² + 40(B_T + L_T)²)/log N. -/
theorem dyMean_R_le (T : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    dyMean (fun n => resT T n / (n * Real.log n)) N ≤
      (64 * (∫ u in (0 : ℝ)..Real.log ((2 * N + 1 : ℕ) : ℝ), residual T u) +
        40 * (bSpec T + lSpec T) ^ 2) / Real.log N := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  set K := bSpec T + lSpec T
  have hK0 : 0 ≤ K := add_nonneg (bSpec_nonneg T) (lSpec_nonneg T)
  refine (dyMean_div_le (resT_nonneg T) hN).trans ?_
  set g : ℕ → ℝ := fun j => ‖(fareyF j : ℂ) - hT T j‖
  have hsum : ∑ n ∈ Icc 1 (2 * N), resT T n ≤
      2 * ∑ n ∈ Icc 1 (2 * N), divisorMoment g n + 2 * K ^ 2 * ∑ n ∈ Icc 1 (2 * N), (n : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun n _ => resT_le T n
  have hdiv := divisor_average_upper g (2 * N)
  have hD := discreteMoment_resid_le T (2 * N)
  have hnsum : ∑ n ∈ Icc 1 (2 * N), (n : ℝ) ≤ 4 * (N : ℝ) ^ 2 := by
    calc ∑ n ∈ Icc 1 (2 * N), (n : ℝ) ≤ ∑ _n ∈ Icc 1 (2 * N), ((2 * N : ℕ) : ℝ) :=
          sum_le_sum fun n hn => by exact_mod_cast (mem_Icc.mp hn).2
      _ = 4 * (N : ℝ) ^ 2 := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
          push_cast
          ring
  set I := ∫ u in (0 : ℝ)..Real.log ((2 * N + 1 : ℕ) : ℝ), residual T u
  have hcast : ((2 * N + 1 : ℕ) : ℝ) = (((2 * N : ℕ) + 1 : ℕ) : ℝ) := rfl
  rw [div_le_div_iff₀ (mul_pos (pow_pos (by linarith) 2) hlogN) hlogN]
  have hNsq : (0 : ℝ) ≤ (N : ℝ) ^ 2 := by positivity
  have hDg0 : 0 ≤ discreteMoment g (2 * N) := sum_nonneg fun _ _ => sq_nonneg _
  calc (∑ n ∈ Icc 1 (2 * N), resT T n) * Real.log N
      ≤ (2 * (((2 * N : ℕ) : ℝ) ^ 2 * discreteMoment g (2 * N)) + 2 * K ^ 2 * (4 * (N : ℝ) ^ 2)) *
          Real.log N := by
        apply mul_le_mul_of_nonneg_right _ hlogN.le
        refine hsum.trans (add_le_add (mul_le_mul_of_nonneg_left hdiv (by norm_num)) ?_)
        exact mul_le_mul_of_nonneg_left hnsum (by positivity)
    _ ≤ (2 * (((2 * N : ℕ) : ℝ) ^ 2 * (8 * I + 4 * K ^ 2)) + 2 * K ^ 2 * (4 * (N : ℝ) ^ 2)) *
          Real.log N := by
        apply mul_le_mul_of_nonneg_right _ hlogN.le
        have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ 2)
        linarith
    _ = (64 * I + 40 * K ^ 2) * ((N : ℝ) ^ 2 * Real.log N) := by
        push_cast
        ring


/-! ### The dyadic limit (7.14) for Q(n)/(n log n) -/

/-- κ_F/ζ(3), written κ_F ∑ μ(a)/a³. -/
def kappaA : ℝ := kappaF * moebiusSum 3

/-- Q(n)/(n log n). -/
def qRat (n : ℕ) : ℝ := divisorMoment fareyF n / (n * Real.log n)

/-- Q_T(n)/(n log n). -/
def pRat (T : ℝ) (n : ℕ) : ℝ := energyQT T n / (n * Real.log n)

/-- R_T(n)/(n log n). -/
def rRat (T : ℝ) (n : ℕ) : ℝ := resT T n / (n * Real.log n)

private lemma nonneg_div_nlogn {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ x / (n * Real.log n) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · exact div_nonneg hx (log_mul_pos h).le

theorem qRat_nonneg (n : ℕ) : 0 ≤ qRat n := nonneg_div_nlogn (divisorMoment_nonneg' _ _) n

theorem pRat_nonneg (T : ℝ) (n : ℕ) : 0 ≤ pRat T n := nonneg_div_nlogn (energyQT_nonneg _ _) n

theorem rRat_nonneg (T : ℝ) (n : ℕ) : 0 ≤ rRat T n := nonneg_div_nlogn (resT_nonneg _ _) n

/-- The norm inequality divided by n log n. -/
theorem abs_qRat_sub_pRat_le (T : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    |qRat n - pRat T n| ≤ Real.sqrt (rRat T n) * (Real.sqrt (qRat n) + Real.sqrt (pRat T n)) := by
  have hnl := log_mul_pos hn
  have h := abs_Q_sub_QT_le T n
  set s := Real.sqrt (n * Real.log n) with hsdef
  have hspos : 0 < s := Real.sqrt_pos.mpr hnl
  have hss : s * s = n * Real.log n := Real.mul_self_sqrt hnl.le
  have hdiv : ∀ x : ℝ, 0 ≤ x → Real.sqrt (x / (n * Real.log n)) = Real.sqrt x / s :=
    fun x _ => Real.sqrt_div' x hnl.le
  rw [qRat, pRat, rRat, hdiv _ (resT_nonneg T n), hdiv _ (divisorMoment_nonneg' _ n),
    hdiv _ (energyQT_nonneg T n), ← sub_div, abs_div, abs_of_pos hnl, div_le_iff₀ hnl, ← hss]
  have e : Real.sqrt (resT T n) / s * (Real.sqrt (divisorMoment fareyF n) / s +
      Real.sqrt (energyQT T n) / s) * (s * s) =
      Real.sqrt (resT T n) * (Real.sqrt (divisorMoment fareyF n) + Real.sqrt (energyQT T n)) := by
    have hs0 : s ≠ 0 := hspos.ne'
    first | ring1 | (field_simp; ring1) | field_simp
  rw [e]
  exact h

theorem dyMean_const_mul (c : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    dyMean (fun n => c * f n) N = c * dyMean f N := by
  rw [dyMean, dyMean, ← mul_sum]
  ring

theorem tendsto_dyMean_Q {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    Tendsto (dyMean fun n => |qRat n - kappaA|) atTop (𝓝 0) := by
  have happrox := farey_spectral_approx h77 h78
  obtain ⟨CF, hCF0, hCF⟩ := logMoment_mertens_iff.mp ((weakMeanSquare_iff_logMoment _).mp h77)
  have hA0 : 0 < moebiusSum 3 := moebiusSum_pos (by norm_num)
  have hκ0 : 0 ≤ kappaF := tsum_nonneg fun _ => sq_nonneg _
  have hκA0 : 0 ≤ kappaA := mul_nonneg hκ0 hA0.le
  rw [Metric.tendsto_atTop]
  intro η hη
  set K0 := 24 * CF + 2 * (kappaA + 1) with hK0def
  have hK0 : 0 < K0 := by positivity
  set ε := η ^ 2 / (16 * 129 * K0) with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨T0, hT0⟩ := happrox ε hε
  have hκT := tendsto_kappaFT hC
  rw [Metric.tendsto_atTop] at hκT
  obtain ⟨T1, hT1⟩ := hκT (η / 4 / (moebiusSum 3 + 1)) (by positivity)
  set T := max T0 T1 with hTdef
  obtain ⟨Y0, hY0⟩ := hT0 T (le_max_left _ _)
  have hκTd : |kappaFT T * moebiusSum 3 - kappaA| ≤ η / 4 := by
    have h := hT1 T (le_max_right _ _)
    rw [Real.dist_eq] at h
    rw [kappaA, ← sub_mul, abs_mul, abs_of_pos hA0]
    have h2 : |kappaFT T - kappaF| * moebiusSum 3 ≤
        η / 4 / (moebiusSum 3 + 1) * (moebiusSum 3 + 1) :=
      mul_le_mul h.le (by linarith) hA0.le (by positivity)
    rwa [div_mul_cancel₀ _ (by positivity)] at h2
  -- the finite energy (7.18)
  have hp : Tendsto (pRat T) atTop (𝓝 (kappaFT T * moebiusSum 3)) := by
    have h := tendsto_energyT (zerosUpTo T) spectralCoeff
    refine h.congr fun n => ?_
    rw [pRat, energyQT_eq]
  have hpm := tendsto_dyMean_of_tendsto hp
  rw [Metric.tendsto_atTop] at hpm
  obtain ⟨N1, hN1⟩ := hpm (η / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := hpm 1 one_pos
  -- the residual (7.19)
  have hRlim : Tendsto (fun N : ℕ =>
      (64 * (2 * ε * Real.log N) + 40 * (bSpec T + lSpec T) ^ 2) / Real.log N) atTop
      (𝓝 (128 * ε)) := by
    have h1 := tendsto_const_div_log (40 * (bSpec T + lSpec T) ^ 2)
    have h2 := (tendsto_const_nhds (x := 128 * ε)).add h1
    rw [add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with N hN
    have hN0 : Real.log N ≠ 0 := hN.ne'
    rw [eq_div_iff hN0, add_mul, div_mul_cancel₀ _ hN0]
    ring
  rw [Metric.tendsto_atTop] at hRlim
  obtain ⟨N3, hN3⟩ := hRlim ε hε
  obtain ⟨N4, hN4⟩ : ∃ N4 : ℕ, ∀ N ≥ N4, max Y0 1 ≤ Real.log ((2 * N + 1 : ℕ) : ℝ) := by
    have h2N : Tendsto (fun N : ℕ => 2 * N + 1) atTop atTop :=
      tendsto_atTop_mono (fun N => (by omega : N ≤ 2 * N + 1)) tendsto_id
    have h := tendsto_log_nat.comp h2N
    exact (h.eventually (eventually_ge_atTop (max Y0 1))).exists_forall_of_atTop
  refine ⟨max (max (max N1 N2) (max N3 N4)) 3, fun N hN => ?_⟩
  have hN3' : 3 ≤ N := le_trans (le_max_right _ _) hN
  have hNbig : max (max N1 N2) (max N3 N4) ≤ N := le_trans (le_max_left _ _) hN
  have hNN1 : N1 ≤ N := by omega
  have hNN2 : N2 ≤ N := by omega
  have hNN3 : N3 ≤ N := by omega
  have hNN4 : N4 ≤ N := by omega
  have hN2' : 2 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3'
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  -- the three means
  have hmq : dyMean qRat N ≤ 12 * CF := dyMean_Q_le hCF0 hCF hN2'
  have hmp : dyMean (pRat T) N ≤ kappaA + 1 := by
    have h := hN2 N hNN2
    rw [Real.dist_eq, sub_zero] at h
    have h' := (le_abs_self _).trans h.le
    have hle : dyMean (pRat T) N ≤ dyMean (fun n => |pRat T n - kappaFT T * moebiusSum 3| +
        kappaFT T * moebiusSum 3) N :=
      dyMean_mono N fun n _ => by linarith [le_abs_self (pRat T n - kappaFT T * moebiusSum 3)]
    rw [dyMean_add, dyMean_const _ (by omega)] at hle
    have hκTle : kappaFT T * moebiusSum 3 ≤ kappaA :=
      mul_le_mul_of_nonneg_right (kappaFT_le_kappaF hC T) hA0.le
    linarith
  have hmr : dyMean (rRat T) N ≤ 129 * ε := by
    have h1 : dyMean (rRat T) N ≤ (64 * (∫ u in (0 : ℝ)..Real.log ((2 * N + 1 : ℕ) : ℝ),
        residual T u) + 40 * (bSpec T + lSpec T) ^ 2) / Real.log N := dyMean_R_le T hN2'
    have hY : Y0 ≤ Real.log ((2 * N + 1 : ℕ) : ℝ) := le_trans (le_max_left _ _) (hN4 N hNN4)
    have hYpos : 0 < Real.log ((2 * N + 1 : ℕ) : ℝ) :=
      lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (hN4 N hNN4))
    have hI' : (∫ u in (0 : ℝ)..Real.log ((2 * N + 1 : ℕ) : ℝ), residual T u) ≤
        ε * Real.log ((2 * N + 1 : ℕ) : ℝ) := by
      have hI := hY0 _ hY
      simp only [meanSq] at hI
      rw [one_div_mul_eq_div, div_le_iff₀ hYpos] at hI
      exact hI
    have hlog2 : Real.log ((2 * N + 1 : ℕ) : ℝ) ≤ 2 * Real.log N := by
      have e : 2 * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      rw [e]
      apply Real.log_le_log (by positivity)
      push_cast
      nlinarith
    have hRb := hN3 N hNN3
    rw [Real.dist_eq] at hRb
    have hRb' : (64 * (2 * ε * Real.log N) + 40 * (bSpec T + lSpec T) ^ 2) / Real.log N ≤
        129 * ε := by
      have := (le_abs_self _).trans hRb.le
      linarith
    refine h1.trans (le_trans ?_ hRb')
    apply div_le_div_of_nonneg_right _ hlogN.le
    have : (∫ u in (0 : ℝ)..Real.log ((2 * N + 1 : ℕ) : ℝ), residual T u) ≤
        2 * ε * Real.log N := by
      calc (∫ u in (0 : ℝ)..Real.log ((2 * N + 1 : ℕ) : ℝ), residual T u)
          ≤ ε * Real.log ((2 * N + 1 : ℕ) : ℝ) := hI'
        _ ≤ ε * (2 * Real.log N) := mul_le_mul_of_nonneg_left hlog2 hε.le
        _ = 2 * ε * Real.log N := by ring
    linarith
  -- |q − p| through Cauchy–Schwarz
  have hmqp : dyMean (fun n => |qRat n - pRat T n|) N ≤ η / 4 := by
    have h1 : dyMean (fun n => |qRat n - pRat T n|) N ≤
        dyMean (fun n => Real.sqrt (rRat T n) * (Real.sqrt (qRat n) + Real.sqrt (pRat T n))) N :=
      dyMean_mono N fun n hn =>
        abs_qRat_sub_pRat_le T (by have := (mem_Ioc.mp hn).1; omega)
    have h2 := dyMean_mul_le (f := fun n => Real.sqrt (rRat T n))
      (g := fun n => Real.sqrt (qRat n) + Real.sqrt (pRat T n)) N
    have hr2 : dyMean (fun n => Real.sqrt (rRat T n) ^ 2) N = dyMean (rRat T) N := by
      simp only [dyMean]
      congr 1
      refine sum_congr rfl fun n _ => ?_
      rw [Real.sq_sqrt (rRat_nonneg T n)]
    have hg2 : dyMean (fun n => (Real.sqrt (qRat n) + Real.sqrt (pRat T n)) ^ 2) N ≤
        2 * dyMean qRat N + 2 * dyMean (pRat T) N := by
      have h3 : dyMean (fun n => (Real.sqrt (qRat n) + Real.sqrt (pRat T n)) ^ 2) N ≤
          dyMean (fun n => 2 * qRat n + 2 * pRat T n) N := by
        refine dyMean_mono N fun n _ => ?_
        have hq' := Real.sq_sqrt (qRat_nonneg n)
        have hp' := Real.sq_sqrt (pRat_nonneg T n)
        nlinarith [sq_nonneg (Real.sqrt (qRat n) - Real.sqrt (pRat T n))]
      refine h3.trans (le_of_eq ?_)
      rw [dyMean_add, dyMean_const_mul, dyMean_const_mul]
    rw [hr2] at h2
    have hb : Real.sqrt (dyMean (rRat T) N) *
        Real.sqrt (dyMean (fun n => (Real.sqrt (qRat n) + Real.sqrt (pRat T n)) ^ 2) N) ≤
        Real.sqrt (129 * ε) * Real.sqrt K0 := by
      apply mul_le_mul (Real.sqrt_le_sqrt hmr) (Real.sqrt_le_sqrt _) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
      calc dyMean (fun n => (Real.sqrt (qRat n) + Real.sqrt (pRat T n)) ^ 2) N
          ≤ 2 * dyMean qRat N + 2 * dyMean (pRat T) N := hg2
        _ ≤ 2 * (12 * CF) + 2 * (kappaA + 1) := by linarith
        _ = K0 := by rw [hK0def]; ring
    have hval : Real.sqrt (129 * ε) * Real.sqrt K0 = η / 4 := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 129 * ε), hεdef]
      have hK0ne : K0 ≠ 0 := hK0.ne'
      have e : 129 * (η ^ 2 / (16 * 129 * K0)) * K0 = (η / 4) ^ 2 := by
        first | ring1 | (field_simp; ring1) | field_simp
      rw [e, Real.sqrt_sq (by positivity)]
    linarith
  have hmpk : dyMean (fun n => |pRat T n - kappaFT T * moebiusSum 3|) N ≤ η / 4 := by
    have h := hN1 N hNN1
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  have htri : dyMean (fun n => |qRat n - kappaA|) N ≤
      dyMean (fun n => |qRat n - pRat T n|) N +
        dyMean (fun n => |pRat T n - kappaFT T * moebiusSum 3|) N +
          |kappaFT T * moebiusSum 3 - kappaA| := by
    have h : dyMean (fun n => |qRat n - kappaA|) N ≤
        dyMean (fun n => (|qRat n - pRat T n| + |pRat T n - kappaFT T * moebiusSum 3|) +
          |kappaFT T * moebiusSum 3 - kappaA|) N := by
      refine dyMean_mono N fun n _ => ?_
      have e : qRat n - kappaA = (qRat n - pRat T n) + (pRat T n - kappaFT T * moebiusSum 3) +
          (kappaFT T * moebiusSum 3 - kappaA) := by ring
      rw [e]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    rw [dyMean_add, dyMean_add, dyMean_const _ (by omega)] at h
    exact h
  have h0 := dyMean_nonneg (f := fun n => |qRat n - kappaA|) N fun n => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

/-! ### From Q(n) to E(n): (7.14) -/

/-- C_F = π² κ_F/(36 ζ(3)) of (7.13). -/
def fareyConst : ℝ := Real.pi ^ 2 * kappaF / (36 * zetaReal 3)

theorem fareyConst_eq : fareyConst = Real.pi ^ 2 / 36 * kappaA := by
  rw [fareyConst, kappaA, moebiusSum_eq (by norm_num)]
  have := (zetaReal_pos (show 2 ≤ 3 by norm_num)).ne'
  first | ring1 | (field_simp; ring1) | field_simp

theorem fareyConst_pos {C : ℝ} (hC : NegativeMoment C) (hs : SimpleZeros) : 0 < fareyConst :=
  div_pos (mul_pos (pow_pos Real.pi_pos 2) (kappaF_pos hC hs))
    (mul_pos (by norm_num) (zetaReal_pos (show 2 ≤ 3 by norm_num)))

/-- a_n = n²/(12 m_n). -/
def nodeRatio (n : ℕ) : ℝ := (n : ℝ) ^ 2 / (12 * (positiveNodes n).card)

theorem card_pos_of_pos {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (positiveNodes n).card := by
  have h := (node_card_bounds n).1
  have h1 : 0 < 12 * (positiveNodes n).card := lt_of_lt_of_le (pow_pos hn 2) h
  have : 0 < (positiveNodes n).card := by omega
  exact_mod_cast this

theorem nodeRatio_nonneg (n : ℕ) : 0 ≤ nodeRatio n := by
  unfold nodeRatio
  positivity

theorem nodeRatio_le_one (n : ℕ) : nodeRatio n ≤ 1 := by
  unfold nodeRatio
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hc := card_pos_of_pos hn
    rw [div_le_one (mul_pos (by norm_num) hc)]
    exact_mod_cast (node_card_bounds n).1

theorem tendsto_nodeRatio : Tendsto nodeRatio atTop (𝓝 (Real.pi ^ 2 / 36)) := by
  have h := tendsto_card_positiveNodes
  have h12 : (12 : ℝ) * (3 / Real.pi ^ 2) ≠ 0 := by positivity
  have h2 := (h.const_mul 12).inv₀ h12
  have hval : (12 * (3 / Real.pi ^ 2))⁻¹ = Real.pi ^ 2 / 36 := by
    have : Real.pi ^ 2 ≠ 0 := by positivity
    first | ring1 | (field_simp; ring1) | field_simp
  rw [hval] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc := (card_pos_of_pos hn).ne'
  rw [nodeRatio]
  first | ring1 | (field_simp; ring1) | field_simp

/-- nE(n)/log n = a_n (Q(n)/(n log n) − 1/(n log n)). -/
theorem nE_div_log_eq {n : ℕ} (hn : 2 ≤ n) :
    n * nodeEnergy n / Real.log n = nodeRatio n * (qRat n - 1 / (n * Real.log n)) := by
  have hnl := log_mul_pos hn
  have hn1 : 1 ≤ n := by omega
  have hc := (card_pos_of_pos hn1).ne'
  have hlog : Real.log n ≠ 0 := by
    have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact (Real.log_pos h1).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hQ : divisorMoment fareyF n = 12 * (positiveNodes n).card * nodeEnergy n + 1 := by
    have h := lemma_2_1 n (by omega)
    exact (h.1.trans h.2).symm
  rw [nodeRatio, qRat, hQ]
  first | ring1 | (field_simp; ring1) | field_simp

/-- |nE(n)/log n − C_F| ≤ |Q(n)/(n log n) − κ_F/ζ(3)| + 1/(n log n) + |a_n − π²/36| κ_F/ζ(3). -/
theorem abs_nE_sub_le {n : ℕ} (hn : 2 ≤ n) :
    |n * nodeEnergy n / Real.log n - fareyConst| ≤
      |qRat n - kappaA| + |1 / (n * Real.log n) - 0| +
        kappaA * |nodeRatio n - Real.pi ^ 2 / 36| := by
  have hnl := log_mul_pos hn
  have ha0 := nodeRatio_nonneg n
  have ha1 := nodeRatio_le_one n
  rw [nE_div_log_eq hn, fareyConst_eq, sub_zero, abs_of_pos (one_div_pos.mpr hnl)]
  have hκA0 : 0 ≤ kappaA := mul_nonneg (tsum_nonneg fun _ => sq_nonneg _)
    (moebiusSum_pos (by norm_num)).le
  have e : nodeRatio n * (qRat n - 1 / (n * Real.log n)) - Real.pi ^ 2 / 36 * kappaA =
      nodeRatio n * (qRat n - kappaA) - nodeRatio n * (1 / (n * Real.log n)) +
        kappaA * (nodeRatio n - Real.pi ^ 2 / 36) := by ring
  rw [e]
  have h1 : |nodeRatio n * (qRat n - kappaA)| ≤ |qRat n - kappaA| := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact mul_le_of_le_one_left (abs_nonneg _) ha1
  have h2 : |nodeRatio n * (1 / (n * Real.log n))| ≤ 1 / (n * Real.log n) := by
    rw [abs_mul, abs_of_nonneg ha0, abs_of_pos (one_div_pos.mpr hnl)]
    exact mul_le_of_le_one_left (one_div_pos.mpr hnl).le ha1
  have h3 : |kappaA * (nodeRatio n - Real.pi ^ 2 / 36)| =
      kappaA * |nodeRatio n - Real.pi ^ 2 / 36| := by
    rw [abs_mul, abs_of_nonneg hκA0]
  calc |nodeRatio n * (qRat n - kappaA) - nodeRatio n * (1 / (n * Real.log n)) +
        kappaA * (nodeRatio n - Real.pi ^ 2 / 36)|
      ≤ |nodeRatio n * (qRat n - kappaA) - nodeRatio n * (1 / (n * Real.log n))| +
        |kappaA * (nodeRatio n - Real.pi ^ 2 / 36)| := abs_add_le _ _
    _ ≤ |nodeRatio n * (qRat n - kappaA)| + |nodeRatio n * (1 / (n * Real.log n))| +
        |kappaA * (nodeRatio n - Real.pi ^ 2 / 36)| := by
        have h4 := abs_add_le (nodeRatio n * (qRat n - kappaA)) (-(nodeRatio n * (1 / (n * Real.log n))))
        rw [abs_neg, ← sub_eq_add_neg] at h4
        linarith
    _ ≤ _ := by rw [h3]; linarith

theorem tendsto_one_div_nlogn : Tendsto (fun n : ℕ => 1 / ((n : ℝ) * Real.log n)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_const_div_log 1)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact (one_div_pos.mpr (log_mul_pos hn)).le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    apply one_div_le_one_div_of_le hlog
    nlinarith [mul_le_mul_of_nonneg_right hn1 hlog.le]

/-- (7.14): (1/N) ∑_{N<n≤2N} |nE(n)/log n − C_F| → 0. -/
theorem theorem_7_3_dyadic {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    Tendsto (dyMean fun n => |n * nodeEnergy n / Real.log n - fareyConst|) atTop (𝓝 0) := by
  have h1 := tendsto_dyMean_Q hC h77 h78
  have h2 := tendsto_dyMean_of_tendsto tendsto_one_div_nlogn
  have h3 := tendsto_dyMean_of_tendsto tendsto_nodeRatio
  have hsum := (h1.add h2).add (h3.const_mul kappaA)
  rw [mul_zero, add_zero, add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun N => dyMean_nonneg N fun n => abs_nonneg _) ?_
    hsum
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [← dyMean_const_mul, ← dyMean_add, ← dyMean_add]
  refine dyMean_mono N fun n hn => ?_
  exact abs_nE_sub_le (by have := (mem_Ioc.mp hn).1; omega)

/-! ### Density (7.15) -/

theorem icc_one_eq_ioc_zero (m : ℕ) : Icc 1 m = Ioc 0 m := by
  ext x
  simp only [mem_Icc, mem_Ioc]
  omega

/-- Dyadic means tending to zero give Cesàro means tending to zero. -/
theorem tendsto_cesaro_of_dyMean {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (dyMean a) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (1 / (X : ℝ)) * ∑ n ∈ Icc 1 X, a n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at h ⊢
  intro η hη
  obtain ⟨M0, hM0⟩ := h (η / 4) (by positivity)
  set N0 := max M0 1 with hN0def
  have hN01 : 1 ≤ N0 := le_max_right _ _
  have hblock : ∀ M, N0 ≤ M → ∑ n ∈ Ioc M (2 * M), a n ≤ M * (η / 4) := by
    intro M hM
    have hM1 : 1 ≤ M := le_trans hN01 hM
    have h1 := hM0 M (le_trans (le_max_left _ _) hM)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (dyMean_nonneg M ha), dyMean] at h1
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    rw [one_div_mul_eq_div, div_lt_iff₀ hMpos] at h1
    linarith
  set S0 := ∑ n ∈ Icc 1 N0, a n with hS0
  have hS00 : 0 ≤ S0 := sum_nonneg fun n _ => ha n
  have hdoub : ∀ k : ℕ, ∑ n ∈ Icc 1 (N0 * 2 ^ k), a n ≤ S0 + ((N0 * 2 ^ k : ℕ) : ℝ) * (η / 4) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      have : (0 : ℝ) ≤ (N0 : ℝ) * (η / 4) := by positivity
      linarith [hS0]
    | succ k ih =>
      have hsplit : ∑ n ∈ Icc 1 (N0 * 2 ^ (k + 1)), a n =
          ∑ n ∈ Icc 1 (N0 * 2 ^ k), a n + ∑ n ∈ Ioc (N0 * 2 ^ k) (2 * (N0 * 2 ^ k)), a n := by
        rw [show N0 * 2 ^ (k + 1) = 2 * (N0 * 2 ^ k) by ring, icc_one_eq_ioc_zero,
          icc_one_eq_ioc_zero, sum_Ioc_consecutive a (Nat.zero_le (N0 * 2 ^ k))
            (Nat.le_mul_of_pos_left (N0 * 2 ^ k) (by norm_num : 0 < 2))]
      have hb := hblock (N0 * 2 ^ k) (Nat.le_mul_of_pos_right _ (by positivity))
      rw [hsplit]
      have e : ((N0 * 2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((N0 * 2 ^ k : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e]
      linarith
  obtain ⟨X1, hX1⟩ := exists_nat_gt (4 * S0 / η)
  refine ⟨max N0 (max X1 1), fun X hX => ?_⟩
  have hXN0 : N0 ≤ X := le_trans (le_max_left _ _) hX
  have hXX1 : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX1' : 1 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX1'
  set m := X / N0 with hm
  have hm0 : m ≠ 0 := by
    have : 1 ≤ m := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hXN0)
    omega
  set k := Nat.log 2 m + 1 with hk
  have hk1 : X < N0 * 2 ^ k := by
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    have h2 := @Nat.lt_div_mul_add X N0 (by omega)
    have h3 : m + 1 ≤ 2 ^ k := h1
    calc X < X / N0 * N0 + N0 := h2
      _ = N0 * (m + 1) := by rw [hm]; ring
      _ ≤ N0 * 2 ^ k := Nat.mul_le_mul_left _ h3
  have hk2 : N0 * 2 ^ k ≤ 2 * X := by
    have h1 := Nat.pow_log_le_self 2 hm0
    have h2 : N0 * m ≤ X := by rw [hm]; exact Nat.mul_div_le X N0
    calc N0 * 2 ^ k = 2 * (N0 * 2 ^ Nat.log 2 m) := by rw [hk, pow_succ]; ring
      _ ≤ 2 * (N0 * m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)
      _ ≤ 2 * X := Nat.mul_le_mul_left _ h2
  have hsub : ∑ n ∈ Icc 1 X, a n ≤ ∑ n ∈ Icc 1 (N0 * 2 ^ k), a n :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hk1.le) fun n _ _ => ha n
  have hk2r : ((N0 * 2 ^ k : ℕ) : ℝ) ≤ 2 * X := by exact_mod_cast hk2
  have htot : ∑ n ∈ Icc 1 X, a n ≤ S0 + 2 * X * (η / 4) := by
    have h1 := hdoub k
    have h2 := mul_le_mul_of_nonneg_right hk2r (by positivity : (0 : ℝ) ≤ η / 4)
    linarith
  have hS0X : S0 / X < η / 4 := by
    rw [div_lt_iff₀ hXpos]
    have hX1r : (4 * S0 / η) < X := lt_of_lt_of_le hX1 (by exact_mod_cast hXX1)
    rw [div_lt_iff₀ hη] at hX1r
    nlinarith
  have hmean0 : 0 ≤ (1 / (X : ℝ)) * ∑ n ∈ Icc 1 X, a n :=
    mul_nonneg (by positivity) (sum_nonneg fun n _ => ha n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hmean0]
  have : (1 / (X : ℝ)) * ∑ n ∈ Icc 1 X, a n ≤ S0 / X + η / 2 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hXpos]
    have e : (S0 / X + η / 2) * X = S0 + 2 * X * (η / 4) := by
      have := hXpos.ne'
      first | ring1 | (field_simp; ring1) | field_simp
    rw [e]
    exact htot
  linarith

/-- Cesàro means tending to zero give density zero for {a > ε}. -/
theorem tendsto_density_of_cesaro {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun X : ℕ => (1 / (X : ℝ)) * ∑ n ∈ Icc 1 X, a n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ => (((Icc 1 X).filter fun n => ε < a n).card : ℝ) / X) atTop (𝓝 0) := by
  have hb : ∀ X : ℕ, (((Icc 1 X).filter fun n => ε < a n).card : ℝ) / X ≤
      (1 / ε) * ((1 / (X : ℝ)) * ∑ n ∈ Icc 1 X, a n) := by
    intro X
    have h1 : (((Icc 1 X).filter fun n => ε < a n).card : ℝ) * ε ≤ ∑ n ∈ Icc 1 X, a n := by
      calc (((Icc 1 X).filter fun n => ε < a n).card : ℝ) * ε
          = ∑ _n ∈ (Icc 1 X).filter fun n => ε < a n, ε := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ (Icc 1 X).filter fun n => ε < a n, a n :=
            sum_le_sum fun n hn => (mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ Icc 1 X, a n :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ => ha n
    rcases Nat.eq_zero_or_pos X with rfl | hX
    · simp
    · have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
      have e : (1 / ε) * ((1 / (X : ℝ)) * ∑ n ∈ Icc 1 X, a n) = (∑ n ∈ Icc 1 X, a n) / (ε * X) := by
        have := hε.ne'
        have := hXpos.ne'
        field_simp
      rw [e, div_le_div_iff₀ hXpos (by positivity)]
      calc (((Icc 1 X).filter fun n => ε < a n).card : ℝ) * (ε * X)
          = ((((Icc 1 X).filter fun n => ε < a n).card : ℝ) * ε) * X := by ring
        _ ≤ (∑ n ∈ Icc 1 X, a n) * X := mul_le_mul_of_nonneg_right h1 hXpos.le
  refine squeeze_zero (fun X => by positivity) hb ?_
  have := h.const_mul (1 / ε)
  rwa [mul_zero] at this

/-- One exceptional set of density zero, outside which a(n) → 0. -/
theorem exists_exceptional_set {a : ℕ → ℝ}
    (h : ∀ ε > 0, Tendsto (fun X : ℕ => (((Icc 1 X).filter fun n => ε < a n).card : ℝ) / X)
      atTop (𝓝 0)) :
    ∃ S : Set ℕ, Tendsto (fun X : ℕ => ((S ∩ Set.Icc 1 X).ncard : ℝ) / X) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, n ∉ S → a n ≤ ε := by
  classical
  have hX : ∀ k : ℕ, ∃ X0 : ℕ, ∀ Y ≥ X0,
      (((Icc 1 Y).filter fun n => 1 / ((k : ℝ) + 1) < a n).card : ℝ) ≤ Y / ((k : ℝ) + 1) := by
    intro k
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨X0, hX0⟩ := eventually_atTop.mp ((h _ hk).eventually (gt_mem_nhds hk))
    refine ⟨X0, fun Y hY => ?_⟩
    have hlt := hX0 Y hY
    rcases Nat.eq_zero_or_pos Y with rfl | hYpos
    · simp
    · have hYr : (0 : ℝ) < Y := by exact_mod_cast hYpos
      rw [div_lt_iff₀ hYr] at hlt
      have e : 1 / ((k : ℝ) + 1) * Y = Y / ((k : ℝ) + 1) := by ring
      linarith
  choose X0 hX0 using hX
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℕ, ∀ k, Z k = ∑ i ∈ range (k + 1), (X0 i + 1) :=
    ⟨_, fun k => rfl⟩
  have hZsucc : ∀ k, Z (k + 1) = Z k + (X0 (k + 1) + 1) := fun k => by
    rw [hZ, hZ, sum_range_succ (fun i => X0 i + 1) (k + 1)]
  have hZX : ∀ k, X0 k + 1 ≤ Z k := fun k => by
    rw [hZ, sum_range_succ]
    omega
  have hZk : ∀ k, k + 1 ≤ Z k := by
    intro k
    induction k with
    | zero => have := hZX 0; omega
    | succ k ih => rw [hZsucc]; omega
  have hZmono : StrictMono Z := strictMono_nat_of_lt_succ fun k => by rw [hZsucc]; omega
  let idx : ℕ → ℕ := fun n => Nat.findGreatest (fun k => Z k ≤ n) n
  have hidx_le : ∀ n, Z 0 ≤ n → Z (idx n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun k => Z k ≤ n) (Nat.zero_le n) hn
  have hidx_mono : ∀ k n, Z k ≤ n → k ≤ idx n := fun k n hkn =>
    Nat.le_findGreatest (P := fun k => Z k ≤ n) (by have := hZk k; omega) hkn
  set S : Set ℕ := {n | Z 0 ≤ n ∧ 1 / ((idx n : ℝ) + 1) < a n} with hS
  refine ⟨S, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / η)
    refine ⟨Z K, fun Y hY => ?_⟩
    have hYK : K ≤ idx Y := hidx_mono K Y hY
    have hZ0Y : Z 0 ≤ Y := le_trans (hZmono.monotone (Nat.zero_le K)) hY
    have hZkY : Z (idx Y) ≤ Y := hidx_le Y hZ0Y
    have hsub : S ∩ Set.Icc 1 Y ⊆
        ↑((Icc 1 Y).filter fun n => 1 / ((idx Y : ℝ) + 1) < a n) := by
      intro n hn
      obtain ⟨⟨hZn, han⟩, hn1⟩ := hn
      rw [mem_coe, mem_filter]
      refine ⟨mem_Icc.mpr hn1, lt_of_le_of_lt ?_ han⟩
      have hnY : n ≤ Y := hn1.2
      have hle : idx n ≤ idx Y := hidx_mono (idx n) Y (le_trans (hidx_le n hZn) hnY)
      apply one_div_le_one_div_of_le (by positivity)
      have : (idx n : ℝ) ≤ idx Y := by exact_mod_cast hle
      linarith
    have hcount := hX0 (idx Y) Y (by have := hZX (idx Y); omega)
    have hYpos : (0 : ℝ) < Y := by
      have := hZk K
      exact_mod_cast (show 0 < Y by omega)
    have hcard : ((S ∩ Set.Icc 1 Y).ncard : ℝ) ≤
        (((Icc 1 Y).filter fun n => 1 / ((idx Y : ℝ) + 1) < a n).card : ℝ) := by
      have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at this
      exact_mod_cast this
    have hK' : 1 / ((idx Y : ℝ) + 1) < η := by
      have h1 : (K : ℝ) ≤ idx Y := by exact_mod_cast hYK
      have h2 : 1 / η < (idx Y : ℝ) + 1 := by linarith
      exact (one_div_lt (by positivity) hη).mpr h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    calc ((S ∩ Set.Icc 1 Y).ncard : ℝ) / Y
        ≤ (((Icc 1 Y).filter fun n => 1 / ((idx Y : ℝ) + 1) < a n).card : ℝ) / Y :=
          div_le_div_of_nonneg_right hcard hYpos.le
      _ ≤ (Y / ((idx Y : ℝ) + 1)) / Y := div_le_div_of_nonneg_right hcount hYpos.le
      _ = 1 / ((idx Y : ℝ) + 1) := by
          have := hYpos.ne'
          first | ring1 | (field_simp; ring1) | field_simp
      _ < η := hK'
  · intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    filter_upwards [eventually_ge_atTop (Z K)] with n hn hnS
    have hZ0n : Z 0 ≤ n := le_trans (hZmono.monotone (Nat.zero_le K)) hn
    have hKn : K ≤ idx n := hidx_mono K n hn
    have hnot : ¬ (1 / ((idx n : ℝ) + 1) < a n) := fun h' => hnS ⟨hZ0n, h'⟩
    push_neg at hnot
    refine hnot.trans ?_
    have h1 : (K : ℝ) ≤ idx n := by exact_mod_cast hKn
    exact (one_div_le (by positivity) hε).mpr (by linarith)

/-! ### The dyadic sum (7.16) -/

theorem harmonicR_two_mul_sub (N : ℕ) :
    ∑ n ∈ Ioc N (2 * N), 1 / (n : ℝ) = harmonicR (2 * N) - harmonicR N := by
  rw [harmonicR, harmonicR, icc_one_eq_ioc_zero, icc_one_eq_ioc_zero,
    ← sum_Ioc_consecutive _ (Nat.zero_le N) (by omega : N ≤ 2 * N)]
  ring

theorem tendsto_sum_inv_Ioc : Tendsto (fun N : ℕ => ∑ n ∈ Ioc N (2 * N), 1 / (n : ℝ)) atTop
    (𝓝 (Real.log 2)) := by
  have hH : Tendsto (fun n : ℕ => harmonicR n - Real.log n) atTop (𝓝 Real.eulerMascheroniConstant) := by
    refine Real.tendsto_harmonic_sub_log.congr fun n => ?_
    rw [harmonicR_eq]
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => (by omega : n ≤ 2 * n)) tendsto_id
  have hd := ((hH.comp h2).sub hH).add (tendsto_const_nhds (x := Real.log 2))
  rw [sub_self, zero_add] at hd
  refine hd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [harmonicR_two_mul_sub]
  simp only [Function.comp]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have e : Real.log ((2 * N : ℕ) : ℝ) = Real.log 2 + Real.log N := by
    push_cast
    exact Real.log_mul (by norm_num) hN0
  rw [e]
  ring

theorem tendsto_log_two_mul_div_log :
    Tendsto (fun N : ℕ => Real.log ((2 * N : ℕ) : ℝ) / Real.log N) atTop (𝓝 1) := by
  have h := (tendsto_const_div_log (Real.log 2)).const_add 1
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hl0 : Real.log N ≠ 0 := hN.ne'
  push_cast
  rw [Real.log_mul (by norm_num) hN0]
  first | ring1 | (field_simp; ring1) | field_simp

theorem tendsto_sum_log_div_Ioc :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc N (2 * N), Real.log n / n) / Real.log N) atTop
      (𝓝 (Real.log 2)) := by
  have hup := tendsto_log_two_mul_div_log.mul tendsto_sum_inv_Ioc
  rw [one_mul] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_sum_inv_Ioc hup ?_ ?_
  · filter_upwards [tendsto_log_nat.eventually_gt_atTop 0, eventually_ge_atTop 1] with N hN hN1
    rw [le_div_iff₀ hN, sum_mul]
    refine sum_le_sum fun n hn => ?_
    have hNn : (N : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hl : Real.log N ≤ Real.log n := Real.log_le_log hNpos hNn.le
    rw [div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right hl (by linarith)
  · filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with N hN
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN, mul_sum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hl : Real.log n ≤ Real.log ((2 * N : ℕ) : ℝ) :=
      Real.log_le_log hnpos (by exact_mod_cast h2)
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hl hnpos.le

/-- (7.16): ∑_{N<n≤2N} E(n) / log N → C_F log 2. -/
theorem theorem_7_3_sum {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    Tendsto (fun N : ℕ => (∑ n ∈ Ioc N (2 * N), nodeEnergy n) / Real.log N) atTop
      (𝓝 (fareyConst * Real.log 2)) := by
  have hd := theorem_7_3_dyadic hC h77 h78
  have hmain := tendsto_sum_log_div_Ioc.const_mul fareyConst
  have herr : Tendsto (fun N : ℕ => ((∑ n ∈ Ioc N (2 * N), nodeEnergy n) -
      fareyConst * ∑ n ∈ Ioc N (2 * N), Real.log n / n) / Real.log N) atTop (𝓝 0) := by
    have hb := tendsto_log_two_mul_div_log.mul hd
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [tendsto_log_nat.eventually_gt_atTop 0, eventually_ge_atTop 1] with N hN hN1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN, mul_sum, ← sum_sub_distrib]
    have hterm : ∀ n ∈ Ioc N (2 * N), |nodeEnergy n - fareyConst * (Real.log n / n)| ≤
        Real.log ((2 * N : ℕ) : ℝ) / N * |n * nodeEnergy n / Real.log n - fareyConst| := by
      intro n hn
      obtain ⟨h1, h2⟩ := mem_Ioc.mp hn
      have hn2 : 2 ≤ n := by omega
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have e : nodeEnergy n - fareyConst * (Real.log n / n) =
          Real.log n / n * (n * nodeEnergy n / Real.log n - fareyConst) := by
        have := hnpos.ne'
        have := hlogn.ne'
        first | ring1 | (field_simp; ring1) | field_simp
      rw [e, abs_mul, abs_of_pos (div_pos hlogn hnpos)]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have hl : Real.log n ≤ Real.log ((2 * N : ℕ) : ℝ) :=
        Real.log_le_log hnpos (by exact_mod_cast h2)
      have hNn : (N : ℝ) ≤ n := by exact_mod_cast h1.le
      calc Real.log n / n ≤ Real.log ((2 * N : ℕ) : ℝ) / n :=
            div_le_div_of_nonneg_right hl hnpos.le
        _ ≤ Real.log ((2 * N : ℕ) : ℝ) / N :=
            div_le_div_of_nonneg_left (le_trans hlogn.le hl) hNpos hNn
    rw [div_le_iff₀ hN]
    calc |∑ n ∈ Ioc N (2 * N), (nodeEnergy n - fareyConst * (Real.log n / n))|
        ≤ ∑ n ∈ Ioc N (2 * N), |nodeEnergy n - fareyConst * (Real.log n / n)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ioc N (2 * N),
            Real.log ((2 * N : ℕ) : ℝ) / N * |n * nodeEnergy n / Real.log n - fareyConst| :=
          sum_le_sum hterm
      _ = Real.log ((2 * N : ℕ) : ℝ) / Real.log N *
            dyMean (fun n => |n * nodeEnergy n / Real.log n - fareyConst|) N * Real.log N := by
          rw [dyMean, ← mul_sum]
          have hl0 : Real.log N ≠ 0 := hN.ne'
          have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
          have key : ∀ S : ℝ, Real.log ((2 * N : ℕ) : ℝ) / N * S =
              Real.log ((2 * N : ℕ) : ℝ) / Real.log N * (1 / N * S) * Real.log N := by
            intro S
            first | ring1 | (field_simp; ring1) | field_simp
          exact key _
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with N hN
  have hl0 : Real.log N ≠ 0 := hN.ne'
  rw [mul_div_assoc', ← add_div]
  congr 1
  ring

/-! ### Theorem 7.3 -/

/-- F3, Theorem 7.3. Under (7.6), simplicity and Ng's inputs (7.7), (7.8):
C_F = π²κ_F/(36ζ(3)) is positive, (7.14) holds, nE(n)/log n → C_F in natural density (7.15),
and ∑_{N<n≤2N} E(n) ~ C_F (log 2) log N (7.16). -/
theorem theorem_7_3 {C : ℝ} (hC : NegativeMoment C) (hs : SimpleZeros)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    0 < fareyConst ∧
      Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
        ∑ n ∈ Ioc N (2 * N), |n * nodeEnergy n / Real.log n - fareyConst|) atTop (𝓝 0) ∧
      (∀ ε > 0, Tendsto (fun X : ℕ => (((Icc 2 X).filter fun n =>
        ε < |n * nodeEnergy n / Real.log n - fareyConst|).card : ℝ) / X) atTop (𝓝 0)) ∧
      Tendsto (fun N : ℕ => (∑ n ∈ Ioc N (2 * N), nodeEnergy n) / Real.log N) atTop
        (𝓝 (fareyConst * Real.log 2)) := by
  have hd := theorem_7_3_dyadic hC h77 h78
  refine ⟨fareyConst_pos hC hs, hd, fun ε hε => ?_, theorem_7_3_sum hC h77 h78⟩
  have hc := tendsto_cesaro_of_dyMean (fun n => abs_nonneg _) hd
  have hden := tendsto_density_of_cesaro (fun n => abs_nonneg _) hc hε
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) hden
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  exact_mod_cast card_le_card (filter_subset_filter _ (Icc_subset_Icc_left (by norm_num)))

/-- F3, Theorem 7.3, the exceptional set: there is one set S of natural density zero with
nE(n)/log n → C_F along the complement of S. -/
theorem theorem_7_3_exceptional {C : ℝ} (hC : NegativeMoment C)
    (h77 : WeakMeanSquare mertensReal) (h78 : SpectralApprox uMertens ngPoly) :
    ∃ S : Set ℕ, Tendsto (fun X : ℕ => ((S ∩ Set.Icc 1 X).ncard : ℝ) / X) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => n * nodeEnergy n / Real.log n) (atTop ⊓ 𝓟 Sᶜ) (𝓝 fareyConst) := by
  have hd := theorem_7_3_dyadic hC h77 h78
  have hc := tendsto_cesaro_of_dyMean (fun n => abs_nonneg _) hd
  obtain ⟨S, hS, hS'⟩ := exists_exceptional_set
    (fun ε hε => tendsto_density_of_cesaro (fun n => abs_nonneg _) hc hε)
  refine ⟨S, hS, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_inf_principal]
  filter_upwards [hS' (ε / 2) (by positivity)] with n hn hnS
  rw [Real.dist_eq]
  have h' : |n * nodeEnergy n / Real.log n - fareyConst| ≤ ε / 2 := hn hnS
  have h'' := le_abs_self (n * nodeEnergy n / Real.log n - fareyConst)
  have h''' := neg_abs_le (n * nodeEnergy n / Real.log n - fareyConst)
  rw [abs_lt]
  constructor <;> linarith

end
end Farey
