import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# B7 · The cutoff `b` and its Mellin transform `W(s)/s`

Statements follow arXiv:2612.25953v1, Section 2, the paragraph containing (2.2) and (2.3).
The paper defines, for `v > 0`,

  `b(v) = ∫₁² 1_{tv ≤ 1} dt`,  `W(s) = ∫₁² t^{-s} dt`,

and uses that `b` is nonnegative, equals `1` on `(0, 1/2]`, vanishes on `[1, ∞)`, has Mellin
transform `W(s)/s`, and that `W(s) = (2^{1-s} - 1)/(1 - s)` has all its zeros on `Re s = 1`
with `W(1) = log 2`.

Proved here, with `cutoffB` for `b` and `multiplierW` for `W`:

* `cutoffB_nonneg`, `cutoffB_le_one`: `0 ≤ b(v) ≤ 1` for every real `v`;
* `cutoffB_eq_one`: `b(v) = 1` for `v ≤ 1/2` (in particular on `(0, 1/2]`);
* `cutoffB_eq_of_mem`: `b(v) = 1/v - 1` for `1/2 ≤ v ≤ 1`;
* `cutoffB_eq_zero`: `b(v) = 0` for `v ≥ 1`;
* `mellin_cutoffB`: `∫₀^∞ b(v) v^{s-1} dv = W(s)/s` for `Re s > 0` (Mathlib's `mellin`),
  by Fubini over `(0, ∞) × (1, 2]` exactly as in the paper;
* `multiplierW_eq`: `W(s) = (2^{1-s} - 1)/(1 - s)` for `s ≠ 1`, and `multiplierW_one`:
  `W(1) = log 2`;
* `re_eq_one_of_multiplierW_eq_zero`: every zero of `W` has real part `1`;
* `norm_multiplierW_le`: `‖W(s)‖ ≤ 1` for `Re s ≥ 0` (used on the line `Re s = 1/2` in the
  proof of Theorem 3.1).

Not proved here: the signed sum `V`, the Dirichlet series `∑ f(j) j^{-s} = ζ(s+1)/ζ(s)`, the
Mellin identity (2.3) for `V`, and the statement about poles at zeta zeros. These are the
items B8, B9 and B4 of the roadmap.
-/

namespace Farey
noncomputable section
open MeasureTheory

/-- The cutoff `b(v) = ∫₁² 1_{tv ≤ 1} dt` of arXiv:2612.25953v1, Section 2. -/
def cutoffB (v : ℝ) : ℝ := ∫ t in (1 : ℝ)..2, if t * v ≤ 1 then (1 : ℝ) else 0

/-- The multiplier `W(s) = ∫₁² t^{-s} dt` of (2.2). -/
def multiplierW (s : ℂ) : ℂ := ∫ t in (1 : ℝ)..2, (t : ℂ) ^ (-s)

/-! ### Elementary properties of `b` -/

theorem cutoffB_nonneg (v : ℝ) : 0 ≤ cutoffB v := by
  apply intervalIntegral.integral_nonneg one_le_two
  intro t _
  by_cases h : t * v ≤ 1
  · simp [h]
  · simp [h]

theorem cutoffB_eq_one {v : ℝ} (hv : v ≤ 1 / 2) : cutoffB v = 1 := by
  have h : Set.EqOn (fun t : ℝ => if t * v ≤ 1 then (1 : ℝ) else 0) (fun _ => 1)
      (Set.uIcc 1 2) := by
    intro t ht
    rw [Set.uIcc_of_le one_le_two] at ht
    have htv : t * v ≤ 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 ht.1) (sub_nonneg.2 hv), ht.2]
    show (if t * v ≤ 1 then (1 : ℝ) else 0) = 1
    rw [ite_eq_left htv]
  rw [cutoffB, intervalIntegral.integral_congr h]
  norm_num

theorem cutoffB_eq_zero {v : ℝ} (hv : 1 ≤ v) : cutoffB v = 0 := by
  have h : Set.EqOn (fun t : ℝ => if t * v ≤ 1 then (1 : ℝ) else 0) (fun _ => 0)
      (Set.Ioc 1 2) := by
    intro t ht
    have htv : ¬ t * v ≤ 1 := by
      have ht0 : 0 ≤ t := by linarith [ht.1]
      exact not_le.2 (by nlinarith [mul_nonneg ht0 (sub_nonneg.2 hv), ht.1])
    show (if t * v ≤ 1 then (1 : ℝ) else 0) = 0
    rw [ite_eq_right htv]
  rw [cutoffB, intervalIntegral.integral_of_le one_le_two,
    setIntegral_congr_fun measurableSet_Ioc h]
  simp

theorem cutoffB_eq_of_mem {v : ℝ} (h1 : 1 / 2 ≤ v) (h2 : v ≤ 1) : cutoffB v = v⁻¹ - 1 := by
  have hv : 0 < v := by linarith
  have hvv : v * v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
  have hi : 0 < v⁻¹ := inv_pos.2 hv
  have hmem : v⁻¹ ∈ Set.Icc (1 : ℝ) 2 := by
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h2) hi.le]
    · nlinarith [mul_nonneg hi.le (by linarith : (0 : ℝ) ≤ 2 * v - 1)]
  have heq : (fun t : ℝ => if t * v ≤ 1 then (1 : ℝ) else 0) =
      Set.indicator {t | t ≤ v⁻¹} (fun _ => (1 : ℝ)) := by
    funext t
    have key : t * v ≤ 1 ↔ t ≤ v⁻¹ := by rw [← one_div, le_div_iff₀ hv]
    by_cases h : t ≤ v⁻¹
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | t ≤ v⁻¹} from h), ite_eq_left (key.2 h)]
    · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | t ≤ v⁻¹} from h),
        ite_eq_right (mt key.1 h)]
  rw [cutoffB, heq, intervalIntegral.integral_indicator hmem]
  simp

theorem cutoffB_le_one (v : ℝ) : cutoffB v ≤ 1 := by
  rcases le_or_gt v (1 / 2) with h | h
  · rw [cutoffB_eq_one h]
  · rcases le_or_gt v 1 with h' | h'
    · rw [cutoffB_eq_of_mem h.le h']
      have hv : 0 < v := by linarith
      have hvv : v * v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
      nlinarith [mul_nonneg (inv_pos.2 hv).le (by linarith : (0 : ℝ) ≤ 2 * v - 1)]
    · rw [cutoffB_eq_zero h'.le]
      norm_num

/-! ### The Mellin transform of `b` by Fubini -/

/-- The integrand `v^{s-1} 1_{tv ≤ 1}` of the Fubini argument. -/
private def cutoffKernel (s : ℂ) (v t : ℝ) : ℂ :=
  (v : ℂ) ^ (s - 1) * ((if t * v ≤ 1 then (1 : ℝ) else 0 : ℝ) : ℂ)

private lemma cutoffB_smul (s : ℂ) (v : ℝ) :
    (v : ℂ) ^ (s - 1) • (cutoffB v : ℂ) =
      ∫ t in Set.Ioc (1 : ℝ) 2, cutoffKernel s v t := by
  rw [smul_eq_mul, cutoffB, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le one_le_two]
  rfl

private lemma integrable_cutoffKernel {s : ℂ} (hs : 0 < s.re) :
    Integrable (Function.uncurry (cutoffKernel s))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (Set.Ioc (1 : ℝ) 2))) := by
  have hg : Integrable (Set.indicator (Set.Ioc (0 : ℝ) 1) fun v : ℝ => v ^ (s.re - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s.re - 1)
      (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact (h.integrable_indicator measurableSet_Ioc).restrict
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (1 : ℝ) 2)) :=
    integrable_const 1
  refine (hg.mul_prod hone).mono' ?_ ?_
  · have h1 : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) ^ (s - 1) :=
      (Complex.measurable_ofReal.comp measurable_fst).pow_const _
    have h2 : Measurable fun p : ℝ × ℝ =>
        ((if p.2 * p.1 ≤ 1 then (1 : ℝ) else 0 : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp
        (Measurable.ite (measurableSet_le (measurable_snd.mul measurable_fst) measurable_const)
          measurable_const measurable_const)
    exact (h1.mul h2).aestronglyMeasurable
  · rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioc)]
    refine Filter.Eventually.of_forall fun p hp => ?_
    obtain ⟨hv, ht⟩ := hp
    have hv' : 0 < p.1 := hv
    have ht' : 1 < p.2 := ht.1
    show ‖(p.1 : ℂ) ^ (s - 1) * ((if p.2 * p.1 ≤ 1 then (1 : ℝ) else 0 : ℝ) : ℂ)‖ ≤
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun v : ℝ => v ^ (s.re - 1)) p.1 * 1
    by_cases h : p.2 * p.1 ≤ 1
    · have hv1 : p.1 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hv', by nlinarith⟩
      have e : ‖(p.1 : ℂ) ^ (s - 1)‖ = p.1 ^ (s.re - 1) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hv', Complex.sub_re, Complex.one_re]
      refine le_of_eq ?_
      rw [ite_eq_left h, Complex.ofReal_one, mul_one, mul_one, Set.indicator_of_mem hv1, e]
    · rw [ite_eq_right h, Complex.ofReal_zero, mul_zero, norm_zero, mul_one]
      exact Set.indicator_nonneg (fun x hx => Real.rpow_nonneg hx.1.le _) _

private lemma integral_cutoffKernel {s : ℂ} (hs : 0 < s.re) {t : ℝ} (ht : 0 < t) :
    ∫ v in Set.Ioi (0 : ℝ), cutoffKernel s v t = (t : ℂ) ^ (-s) / s := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hti : 0 < t⁻¹ := inv_pos.2 ht
  have h1 : Set.EqOn (fun v => cutoffKernel s v t)
      (Set.indicator (Set.Iic t⁻¹) (fun v : ℝ => (v : ℂ) ^ (s - 1))) (Set.Ioi 0) := by
    intro v _
    have key : t * v ≤ 1 ↔ v ≤ t⁻¹ := by rw [← one_div, le_div_iff₀ ht, mul_comm]
    by_cases h : v ≤ t⁻¹
    · rw [Set.indicator_of_mem (show v ∈ Set.Iic t⁻¹ from h)]
      show (v : ℂ) ^ (s - 1) * ((if t * v ≤ 1 then (1 : ℝ) else 0 : ℝ) : ℂ) =
        (v : ℂ) ^ (s - 1)
      rw [ite_eq_left (key.2 h), Complex.ofReal_one, mul_one]
    · rw [Set.indicator_of_notMem (show v ∉ Set.Iic t⁻¹ from h)]
      show (v : ℂ) ^ (s - 1) * ((if t * v ≤ 1 then (1 : ℝ) else 0 : ℝ) : ℂ) = 0
      rw [ite_eq_right (mt key.1 h), Complex.ofReal_zero, mul_zero]
  have hre : -1 < (s - 1).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  rw [setIntegral_congr_fun measurableSet_Ioi h1, setIntegral_indicator measurableSet_Iic,
    Set.Ioi_inter_Iic, ← intervalIntegral.integral_of_le hti.le, integral_cpow (Or.inl hre),
    sub_add_cancel, Complex.ofReal_zero, Complex.zero_cpow hs0, sub_zero, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (Complex.arg_ofReal_of_nonneg ht.le ▸ Real.pi_pos.ne),
    Complex.cpow_neg]

/-- The Mellin transform of `b` is `W(s)/s` for `Re s > 0`:
`∫₀^∞ b(v) v^{s-1} dv = W(s)/s`. -/
theorem mellin_cutoffB {s : ℂ} (hs : 0 < s.re) :
    mellin (fun v => (cutoffB v : ℂ)) s = multiplierW s / s := by
  calc mellin (fun v => (cutoffB v : ℂ)) s
      = ∫ v in Set.Ioi (0 : ℝ), ∫ t in Set.Ioc (1 : ℝ) 2, cutoffKernel s v t := by
        unfold mellin
        congr 1
        funext v
        exact cutoffB_smul s v
    _ = ∫ t in Set.Ioc (1 : ℝ) 2, ∫ v in Set.Ioi (0 : ℝ), cutoffKernel s v t :=
        integral_integral_swap (integrable_cutoffKernel hs)
    _ = ∫ t in Set.Ioc (1 : ℝ) 2, (t : ℂ) ^ (-s) / s :=
        setIntegral_congr_fun measurableSet_Ioc fun t ht =>
          integral_cutoffKernel hs (lt_trans one_pos ht.1)
    _ = multiplierW s / s := by
        rw [integral_div, multiplierW, intervalIntegral.integral_of_le one_le_two]

/-! ### The multiplier `W` -/

theorem multiplierW_eq {s : ℂ} (hs : s ≠ 1) : multiplierW s = (2 ^ (1 - s) - 1) / (1 - s) := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) 2 := by
    rw [Set.uIcc_of_le one_le_two]
    norm_num
  have hne : -s ≠ -1 := fun h => hs (neg_inj.mp h)
  rw [multiplierW, integral_cpow (Or.inr ⟨hne, h0⟩), neg_add_eq_sub, Complex.ofReal_one,
    Complex.one_cpow, Complex.ofReal_ofNat]

theorem multiplierW_one : multiplierW 1 = (Real.log 2 : ℂ) := by
  have h : ∀ t : ℝ, (t : ℂ) ^ (-(1 : ℂ)) = ((t⁻¹ : ℝ) : ℂ) := fun t => by
    rw [Complex.cpow_neg_one, Complex.ofReal_inv]
  simp only [multiplierW, h, intervalIntegral.integral_ofReal]
  rw [integral_inv_of_pos one_pos two_pos, div_one]

theorem re_eq_one_of_multiplierW_eq_zero {s : ℂ} (h : multiplierW s = 0) : s.re = 1 := by
  by_contra hre
  have hs : s ≠ 1 := by
    rintro rfl
    exact hre Complex.one_re
  have hs' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  rw [multiplierW_eq hs, div_eq_zero_iff, or_iff_left hs', sub_eq_zero] at h
  have hn := congrArg norm h
  rw [norm_one, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos two_pos, Complex.sub_re, Complex.one_re] at hn
  rcases lt_trichotomy (1 - s.re) 0 with hlt | heq | hgt
  · have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hlt
    linarith
  · exact hre (by linarith)
  · have := Real.one_lt_rpow one_lt_two hgt
    linarith

theorem norm_multiplierW_le {s : ℂ} (hs : 0 ≤ s.re) : ‖multiplierW s‖ ≤ 1 := by
  have hb : ∀ t ∈ Set.uIoc (1 : ℝ) 2, ‖(t : ℂ) ^ (-s)‖ ≤ 1 := by
    intro t ht
    rw [Set.uIoc_of_le one_le_two] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht.1.le (by linarith)
  calc ‖multiplierW s‖ ≤ 1 * |(2 : ℝ) - 1| :=
        intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ = 1 := by norm_num

end
end Farey
