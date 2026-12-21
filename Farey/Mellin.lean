import Farey.Divisor
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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

The section on item B8 proves that the Dirichlet series of `f = μ * (1/j)` (`fareyf`,
Lemma 2.1) converges absolutely for `Re s > 1` and equals `ζ(s+1)/ζ(s)` there. The last section
(item B9) defines the signed sum `V` and proves the Mellin identity (2.3) for `Re s > 1`.

Not proved here: the statement about poles at zeta zeros, which needs the continuation of
`ζ(s+1)/ζ(s)` to `Re s ≤ 1`. This is item B4 of the roadmap.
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

/-! ### B8 · The Dirichlet series of `f = μ * (1/j)`

arXiv:2612.25953v1, Section 2: the Mellin identity (2.3) "follows from absolute convergence of
the divisor series", namely `∑_{j ≥ 1} f(j) j^{-s} = ζ(s+1)/ζ(s)` for `Re s > 1`, where
`f(j) = j⁻¹ ∏_{p ∣ j} (1 - p)` is `fareyf` from Lemma 2.1 (`Farey/Divisor.lean`).

Proved here, with Mathlib's `LSeries` (whose `n = 0` term is `0`) and `riemannZeta`:

* `fareyf_eq_convolution`: `f(n) = ∑_{ab = n} μ(a)/b` for `n ≥ 1`, i.e. `f = μ ⍟ (1/j)`;
* `abscissaOfAbsConv_fareyf_le`: the abscissa of absolute convergence is at most `1`;
* `lseriesSummable_fareyf`, `summable_norm_fareyf_div_cpow`: for `Re s > 1` the series
  `∑ f(j) j^{-s}` converges absolutely;
* `lseries_fareyf`, `lseriesHasSum_fareyf`, `hasSum_fareyf_div_cpow`: for `Re s > 1` its sum is
  `ζ(s+1)/ζ(s)`.

The proof multiplies the absolutely convergent series of `μ` (sum `1/ζ(s)`) and of `1/j`
(sum `ζ(s+1)`) with Mathlib's `LSeries_convolution'`. Nothing is claimed here about `Re s ≤ 1`,
about the meromorphic continuation of `ζ(s+1)/ζ(s)`, or about `V`.
-/

section DirichletSeries

open ArithmeticFunction
open scoped LSeries.notation

/-- The identity `e ↦ e` as a real arithmetic function. -/
private def natIdMellin : ArithmeticFunction ℝ := ⟨fun e => (e : ℝ), by simp⟩

private lemma natIdMellin_apply (e : ℕ) : natIdMellin e = (e : ℝ) := rfl

private lemma natIdMellin_mult : IsMultiplicative natIdMellin := by
  rw [IsMultiplicative.iff_ne_zero]
  exact ⟨by simp [natIdMellin_apply], fun {m n} _ _ _ => by simp [natIdMellin_apply]⟩

/-- `∑_{ab = n} μ(a)/b = f(n)` in `ℝ`, for `n ≥ 1`. -/
private lemma sum_antidiagonal_moebius_div {n : ℕ} (hn : n ≠ 0) :
    ∑ p ∈ n.divisorsAntidiagonal, (moebius p.1 : ℝ) * (1 / (p.2 : ℝ)) = fareyf n := by
  have hprod := sum_moebius_mul_eq_prod natIdMellin natIdMellin_mult hn
  simp only [natIdMellin_apply] at hprod
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (moebius a : ℝ) * (1 / (b : ℝ))), fareyf,
    ← hprod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Nat.dvd_of_mem_divisors ha
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
  rw [Nat.cast_div ha' ha0, one_div_div]
  ring

/-- B8. `f = μ ⍟ (1/j)` as complex sequences: `f(n) = ∑_{ab = n} μ(a)/b` for `n ≥ 1`. -/
theorem fareyf_eq_convolution {n : ℕ} (hn : n ≠ 0) :
    (fareyf n : ℂ) = ((fun m : ℕ => (moebius m : ℂ)) ⍟ (fun j : ℕ => 1 / (j : ℂ))) n := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) (sum_antidiagonal_moebius_div hn)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_intCast, Complex.ofReal_natCast] at h
  rw [LSeries.convolution_def]
  exact h.symm

private lemma norm_fareyf_le {n : ℕ} (hn : n ≠ 0) : ‖(fareyf n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_fareyf_le (Nat.pos_of_ne_zero hn)

/-- B8. The abscissa of absolute convergence of `∑ f(j) j^{-s}` is at most `1`. -/
theorem abscissaOfAbsConv_fareyf_le :
    LSeries.abscissaOfAbsConv (fun j : ℕ => (fareyf j : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun _ hn => norm_fareyf_le hn⟩

/-- B8. For `Re s > 1` the L-series of `f` converges (absolutely). -/
theorem lseriesSummable_fareyf {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun j : ℕ => (fareyf j : ℂ)) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ hn => norm_fareyf_le hn) hs

private lemma norm_inv_nat_le {n : ℕ} (hn : n ≠ 0) : ‖(1 : ℂ) / (n : ℂ)‖ ≤ 1 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  rw [norm_div, norm_one, Complex.norm_natCast, div_le_one (by linarith)]
  exact h1

private lemma lseriesSummable_inv_nat {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun j : ℕ => 1 / (j : ℂ)) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun _ hn => norm_inv_nat_le hn) hs

private lemma term_inv_nat (s : ℂ) (n : ℕ) :
    LSeries.term (fun j : ℕ => 1 / (j : ℂ)) s n = LSeries.term 1 (s + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    simp only [LSeries.term_of_ne_zero hn, Pi.one_apply]
    rw [Complex.cpow_add _ _ hn', Complex.cpow_one]
    ring

/-- `∑_{j ≥ 1} j⁻¹ j^{-s} = ζ(s+1)` for `Re s > 1`. -/
private lemma lseries_inv_nat {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun j : ℕ => 1 / (j : ℂ)) s = riemannZeta (s + 1) := by
  have hs1 : 1 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  exact tsum_congr (term_inv_nat s)

/-- `∑_{n ≥ 1} μ(n) n^{-s} = 1/ζ(s)` for `Re s > 1`. -/
private lemma lseries_moebius_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun m : ℕ => (moebius m : ℂ)) s = 1 / riemannZeta s := by
  have h := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at h
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)]
  exact (mul_comm _ _).trans h

/-- B8. `∑_{j ≥ 1} f(j) j^{-s} = ζ(s+1)/ζ(s)` for `Re s > 1` (Mathlib's `LSeries`). -/
theorem lseries_fareyf {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun j : ℕ => (fareyf j : ℂ)) s = riemannZeta (s + 1) / riemannZeta s := by
  rw [LSeries_congr (f := fun j : ℕ => (fareyf j : ℂ))
      (g := (fun m : ℕ => (moebius m : ℂ)) ⍟ (fun j : ℕ => 1 / (j : ℂ)))
      (fun hn => fareyf_eq_convolution hn) s,
    LSeries_convolution' (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
      (lseriesSummable_inv_nat hs),
    lseries_moebius_eq hs, lseries_inv_nat hs]
  ring

/-- B8. The L-series of `f` converges absolutely at `s` with sum `ζ(s+1)/ζ(s)` when
`Re s > 1`. -/
theorem lseriesHasSum_fareyf {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun j : ℕ => (fareyf j : ℂ)) s (riemannZeta (s + 1) / riemannZeta s) :=
  LSeriesHasSum_iff.mpr ⟨lseriesSummable_fareyf hs, lseries_fareyf hs⟩

private lemma term_fareyf (s : ℂ) (j : ℕ) :
    LSeries.term (fun j : ℕ => (fareyf j : ℂ)) s j = (fareyf j : ℂ) / (j : ℂ) ^ s := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp [fareyf]
  · simp only [LSeries.term_of_ne_zero hj]

/-- B8, explicit form: `∑_{j ≥ 0} f(j)/j^s = ζ(s+1)/ζ(s)` for `Re s > 1` (here `f(0) = 0`). -/
theorem hasSum_fareyf_div_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun j : ℕ => (fareyf j : ℂ) / (j : ℂ) ^ s)
      (riemannZeta (s + 1) / riemannZeta s) := by
  have h : HasSum (LSeries.term (fun j : ℕ => (fareyf j : ℂ)) s)
      (riemannZeta (s + 1) / riemannZeta s) := lseriesHasSum_fareyf hs
  have heq : LSeries.term (fun j : ℕ => (fareyf j : ℂ)) s =
      fun j : ℕ => (fareyf j : ℂ) / (j : ℂ) ^ s := funext (term_fareyf s)
  rw [heq] at h
  exact h

/-- B8, absolute convergence: `∑_{j ≥ 0} ‖f(j)/j^s‖ < ∞` for `Re s > 1`. -/
theorem summable_norm_fareyf_div_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun j : ℕ => ‖(fareyf j : ℂ) / (j : ℂ) ^ s‖ :=
  (hasSum_fareyf_div_cpow hs).summable.norm

end DirichletSeries

/-! ### B9 · The signed sum `V` and the Mellin identity (2.3)

arXiv:2612.25953v1, Section 2: for `X > 0`,

  `V(X) = ∑_{j ≥ 1} f(j) b(j/X) = ∫₁² F(X/t) dt`,

with `f = fareyf`, `F = fareyF` (real arguments floored, `F(x) = F(⌊x⌋)`) and `b = cutoffB`.
Since `b(j/X) = 0` for `j ≥ X`, the sum is finite; `signedV X` is defined as the sum over
`1 ≤ j ≤ ⌊X⌋`.

Proved here:

* `hasSum_signedV`: for `X > 0`, `∑_{j ≥ 0} f(j) b(j/X)` has sum `V(X)` (all terms with `j = 0`
  or `j > ⌊X⌋` vanish);
* `signedV_eq_integral`: `V(X) = ∫₁² F(⌊X/t⌋) dt` for every real `X`;
* `signedV_eq_zero`: `V(X) = 0` for `X < 1`; `abs_signedV_le`: `|V(X)| ≤ X` for `X ≥ 0`;
* `measurable_cutoffB`, `mellinConvergent_cutoffB` (`∫₀^∞ b(v) v^{s-1} dv` converges absolutely
  for `Re s > 0`), `measurable_signedV`;
* `mellinConvergent_signedV`: for `Re s > 1` the integral `∫₀^∞ V(X) X^{-s-1} dX` converges
  absolutely (Mathlib's `MellinConvergent` at `-s`);
* `mellin_signedV`, `integral_signedV_mul_cpow`: equation (2.3),
  `∫₀^∞ V(X) X^{-s-1} dX = W(s) ζ(s+1) / (s ζ(s))` for `Re s > 1`.

The proof of (2.3) integrates termwise: `∫₀^∞ b(j/X) X^{-s-1} dX = j^{-s} W(s)/s` by the
substitutions `X ↦ 1/X` and `X ↦ jX` in `mellin_cutoffB`, and the interchange of sum and
integral is justified by the absolute convergence `∑ |f(j)| j^{-Re s} < ∞` of item B8
(`hasSum_integral_of_summable_integral_norm`). Nothing is claimed here for `Re s ≤ 1`: the
continuation of the right side and its poles at zeta zeros are item B4.
-/

section SignedSum

/-- The signed sum `V(X) = ∑_{j ≥ 1} f(j) b(j/X)` of arXiv:2612.25953v1, Section 2. As
`b(j/X) = 0` for `j ≥ X`, only `1 ≤ j ≤ ⌊X⌋` contribute. -/
def signedV (X : ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, fareyf j * cutoffB ((j : ℝ) / X)

private lemma fareyf_zero : fareyf 0 = 0 := by simp [fareyf]

/-- B9. For `X > 0` the full series `∑_{j ≥ 0} f(j) b(j/X)` has sum `V(X)`. -/
theorem hasSum_signedV {X : ℝ} (hX : 0 < X) :
    HasSum (fun j : ℕ => fareyf j * cutoffB ((j : ℝ) / X)) (signedV X) := by
  unfold signedV
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hj
  rcases hj with hj | hj
  · obtain rfl : j = 0 := by omega
    rw [fareyf_zero, zero_mul]
  · have hXj : X < (j : ℝ) := Nat.lt_of_floor_lt hj
    rw [cutoffB_eq_zero ((one_le_div hX).mpr hXj.le), mul_zero]

/-- B9. `V(X) = 0` for `X < 1`. -/
theorem signedV_eq_zero {X : ℝ} (hX : X < 1) : signedV X = 0 := by
  rw [signedV, Nat.floor_eq_zero.mpr hX, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- B9. `|V(X)| ≤ X` for `X ≥ 0`, from `|f| ≤ 1` and `0 ≤ b ≤ 1`. -/
theorem abs_signedV_le {X : ℝ} (hX : 0 ≤ X) : |signedV X| ≤ X := by
  unfold signedV
  calc |∑ j ∈ Finset.Icc 1 ⌊X⌋₊, fareyf j * cutoffB ((j : ℝ) / X)|
      ≤ ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, |fareyf j * cutoffB ((j : ℝ) / X)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 ⌊X⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj0 : 0 < j := by
          have := (Finset.mem_Icc.mp hj).1
          omega
        rw [abs_mul, abs_of_nonneg (cutoffB_nonneg _)]
        exact (mul_le_mul (abs_fareyf_le hj0) (cutoffB_le_one _) (cutoffB_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
    _ = (⌊X⌋₊ : ℝ) := by simp
    _ ≤ X := Nat.floor_le hX

/-- For `X > 0` and `t ≥ 1`, `F(⌊X/t⌋) = ∑_{1 ≤ j ≤ ⌊X⌋} f(j) 1_{t (j/X) ≤ 1}`. -/
private lemma fareyF_floor_div {X t : ℝ} (hX : 0 < X) (ht : 1 ≤ t) :
    fareyF ⌊X / t⌋₊ = ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
      fareyf j * (if t * ((j : ℝ) / X) ≤ 1 then (1 : ℝ) else 0) := by
  have ht0 : 0 < t := by linarith
  have key : ∀ j : ℕ, t * ((j : ℝ) / X) ≤ 1 ↔ j ≤ ⌊X / t⌋₊ := by
    intro j
    rw [Nat.le_floor_iff (div_nonneg hX.le ht0.le), le_div_iff₀ ht0, ← mul_div_assoc,
      div_le_one hX, mul_comm t]
  have hsub : Finset.Icc 1 ⌊X / t⌋₊ ⊆ Finset.Icc 1 ⌊X⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor (div_le_self hX.le ht))
  rw [fareyF_eq_sum]
  calc ∑ j ∈ Finset.Icc 1 ⌊X / t⌋₊, fareyf j
      = ∑ j ∈ Finset.Icc 1 ⌊X / t⌋₊,
          fareyf j * (if t * ((j : ℝ) / X) ≤ 1 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ite_eq_left ((key j).2 (Finset.mem_Icc.mp hj).2), mul_one]
    _ = ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
          fareyf j * (if t * ((j : ℝ) / X) ≤ 1 then (1 : ℝ) else 0) := by
        refine Finset.sum_subset hsub fun j hj hj' => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjt : ¬ j ≤ ⌊X / t⌋₊ := fun h => hj' (Finset.mem_Icc.mpr ⟨hj1, h⟩)
        rw [ite_eq_right (mt (key j).1 hjt), mul_zero]

private lemma intervalIntegrable_cutoff_integrand (v : ℝ) :
    IntervalIntegrable (fun t : ℝ => if t * v ≤ 1 then (1 : ℝ) else 0) volume 1 2 := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun ?_ ?_
  · exact (Measurable.ite (measurableSet_le (measurable_id.mul_const v) measurable_const)
      measurable_const measurable_const).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    by_cases h : t * v ≤ 1 <;> simp [h]

/-- B9. `V(X) = ∫₁² F(X/t) dt` with `F(x) = F(⌊x⌋)`, for every real `X` (both sides vanish for
`X ≤ 0`). -/
theorem signedV_eq_integral (X : ℝ) :
    signedV X = ∫ t in (1 : ℝ)..2, fareyF ⌊X / t⌋₊ := by
  rcases le_or_gt X 0 with hX | hX
  · have h0 : Set.EqOn (fun t : ℝ => fareyF ⌊X / t⌋₊) (fun _ => 0) (Set.uIcc 1 2) := by
      intro t ht
      rw [Set.uIcc_of_le one_le_two] at ht
      have hXt : X / t < 1 := by
        have : X / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hX (by linarith [ht.1])
        linarith
      show fareyF ⌊X / t⌋₊ = 0
      rw [Nat.floor_eq_zero.mpr hXt, fareyF, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
        Finset.sum_empty]
    have hX1 : X < 1 := by linarith
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, signedV_eq_zero hX1]
  · have h1 : Set.EqOn (fun t : ℝ => fareyF ⌊X / t⌋₊)
        (fun t : ℝ => ∑ j ∈ Finset.Icc 1 ⌊X⌋₊,
          fareyf j * (if t * ((j : ℝ) / X) ≤ 1 then (1 : ℝ) else 0)) (Set.uIcc 1 2) := by
      intro t ht
      rw [Set.uIcc_of_le one_le_two] at ht
      exact fareyF_floor_div hX ht.1
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_finsetSum]
    · unfold signedV
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalIntegral.integral_const_mul]
      rfl
    · intro j _
      exact (intervalIntegrable_cutoff_integrand ((j : ℝ) / X)).const_mul (fareyf j)

/-! #### Measurability and absolute convergence -/

private lemma cutoffB_eq_ite (v : ℝ) :
    cutoffB v = if v ≤ 1 / 2 then 1 else if v ≤ 1 then v⁻¹ - 1 else 0 := by
  split_ifs with h1 h2
  · exact cutoffB_eq_one h1
  · exact cutoffB_eq_of_mem (not_le.mp h1).le h2
  · exact cutoffB_eq_zero (not_le.mp h2).le

/-- B9. `b` is measurable. -/
theorem measurable_cutoffB : Measurable cutoffB := by
  have h : cutoffB = fun v : ℝ => if v ≤ 1 / 2 then 1 else if v ≤ 1 then v⁻¹ - 1 else 0 :=
    funext cutoffB_eq_ite
  rw [h]
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_inv.sub_const 1) measurable_const)

/-- B9. The Mellin integral `∫₀^∞ b(v) v^{s-1} dv` converges absolutely for `Re s > 0`. -/
theorem mellinConvergent_cutoffB {s : ℂ} (hs : 0 < s.re) :
    MellinConvergent (fun v : ℝ => (cutoffB v : ℂ)) s := by
  have hg : Integrable (Set.indicator (Set.Ioc (0 : ℝ) 1) fun v : ℝ => v ^ (s.re - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := s.re - 1)
      (by linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h
    exact (h.integrable_indicator measurableSet_Ioc).restrict
  show Integrable (fun v : ℝ => (v : ℂ) ^ (s - 1) • (cutoffB v : ℂ))
    (volume.restrict (Set.Ioi (0 : ℝ)))
  refine hg.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.pow_const (s - 1)).smul
      (Complex.measurable_ofReal.comp measurable_cutoffB)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun v hv => ?_
    have hv' : 0 < v := hv
    show ‖(v : ℂ) ^ (s - 1) • (cutoffB v : ℂ)‖ ≤
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun v : ℝ => v ^ (s.re - 1)) v
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hv', Complex.sub_re, Complex.one_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffB_nonneg v)]
    by_cases h1 : v ≤ 1
    · rw [Set.indicator_of_mem (show v ∈ Set.Ioc (0 : ℝ) 1 from ⟨hv', h1⟩)]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hv'.le _) (cutoffB_le_one v)
    · rw [cutoffB_eq_zero (not_le.mp h1).le, mul_zero]
      exact Set.indicator_nonneg (fun x hx => Real.rpow_nonneg hx.1.le _) _

/-- B9. `V` is measurable. -/
theorem measurable_signedV : Measurable signedV := by
  have hN : ∀ N : ℕ, Measurable fun X : ℝ =>
      ∑ j ∈ Finset.Icc 1 N, fareyf j * cutoffB ((j : ℝ) / X) := fun N =>
    Finset.measurable_sum _ fun j _ =>
      measurable_const.mul (measurable_cutoffB.comp (measurable_const.div measurable_id))
  have h : Measurable fun p : ℝ × ℕ =>
      ∑ j ∈ Finset.Icc 1 p.2, fareyf j * cutoffB ((j : ℝ) / p.1) :=
    measurable_from_prod_countable_left hN
  have hfl : Measurable fun X : ℝ => (X, ⌊X⌋₊) := measurable_id.prodMk Nat.measurable_floor
  have e : signedV = (fun p : ℝ × ℕ =>
      ∑ j ∈ Finset.Icc 1 p.2, fareyf j * cutoffB ((j : ℝ) / p.1)) ∘ fun X : ℝ => (X, ⌊X⌋₊) := by
    funext X
    simp only [signedV, Function.comp_apply]
  rw [e]
  exact h.comp hfl

/-- B9. For `Re s > 1` the integral `∫₀^∞ V(X) X^{-s-1} dX` converges absolutely: `V = 0` on
`(0, 1)` and `|V(X) X^{-s-1}| ≤ X^{-Re s}`. -/
theorem mellinConvergent_signedV {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun X : ℝ => (signedV X : ℂ)) (-s) := by
  have hg : IntegrableOn (fun X : ℝ => X ^ (-s.re)) (Set.Ioi (1 / 2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
  have hg' : Integrable (Set.indicator (Set.Ioi (1 / 2 : ℝ)) fun X : ℝ => X ^ (-s.re))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr hg).restrict
  show Integrable (fun X : ℝ => (X : ℂ) ^ (-s - 1) • (signedV X : ℂ))
    (volume.restrict (Set.Ioi (0 : ℝ)))
  refine hg'.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.pow_const (-s - 1)).smul
      (Complex.measurable_ofReal.comp measurable_signedV)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun X hX => ?_
    have hX' : 0 < X := hX
    show ‖(X : ℂ) ^ (-s - 1) • (signedV X : ℂ)‖ ≤
      Set.indicator (Set.Ioi (1 / 2 : ℝ)) (fun X : ℝ => X ^ (-s.re)) X
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hX', Complex.norm_real, Real.norm_eq_abs,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    by_cases h1 : 1 / 2 < X
    · rw [Set.indicator_of_mem (show X ∈ Set.Ioi (1 / 2 : ℝ) from h1)]
      calc X ^ (-s.re - 1) * |signedV X| ≤ X ^ (-s.re - 1) * X :=
            mul_le_mul_of_nonneg_left (abs_signedV_le hX'.le) (Real.rpow_nonneg hX'.le _)
        _ = X ^ (-s.re) := by rw [← Real.rpow_add_one hX'.ne', sub_add_cancel]
    · have hX1 : X < 1 := by linarith [not_lt.mp h1]
      rw [signedV_eq_zero hX1, abs_zero, mul_zero]
      exact Set.indicator_nonneg
        (fun x (hx : 1 / 2 < x) => Real.rpow_nonneg (by linarith) _) _

/-! #### Termwise Mellin transforms -/

private lemma mellinConvergent_cutoffB_div {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    MellinConvergent (fun X : ℝ => (cutoffB (a / X) : ℂ)) (-s) := by
  have h0 : MellinConvergent (fun u : ℝ => (cutoffB (a * u) : ℂ)) s :=
    (MellinConvergent.comp_mul_left (f := fun v : ℝ => (cutoffB v : ℂ)) ha).mpr
      (mellinConvergent_cutoffB hs)
  have h1 := (MellinConvergent.comp_rpow (f := fun u : ℝ => (cutoffB (a * u) : ℂ))
    (s := -s) (a := -1) (by norm_num)).mpr (by
      rw [Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one, neg_neg]
      exact h0)
  simp only [Real.rpow_neg_one, ← div_eq_mul_inv] at h1
  exact h1

/-- `∫₀^∞ b(a/X) X^{-s-1} dX = a^{-s} W(s)/s` for `a > 0` and `Re s > 0`. -/
private lemma mellin_cutoffB_div {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    mellin (fun X : ℝ => (cutoffB (a / X) : ℂ)) (-s) = (a : ℂ) ^ (-s) * (multiplierW s / s) := by
  have h := mellin_comp_inv (fun u : ℝ => (cutoffB (a * u) : ℂ)) (-s)
  simp only [neg_neg, ← div_eq_mul_inv] at h
  rw [h, mellin_comp_mul_left (fun v : ℝ => (cutoffB v : ℂ)) s ha, mellin_cutoffB hs,
    smul_eq_mul]

/-- `∫₀^∞ |b(a/X) X^{-s-1}| dX = ‖a^{-σ} W(σ)/σ‖` with `σ = Re s`. -/
private lemma integral_norm_cutoff_div {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 < a) :
    ∫ X in Set.Ioi (0 : ℝ), ‖(X : ℂ) ^ (-s - 1) • (cutoffB (a / X) : ℂ)‖ =
      ‖(a : ℂ) ^ (-(s.re : ℂ)) * (multiplierW s.re / s.re)‖ := by
  have hσ : 0 < (s.re : ℂ).re := by rwa [Complex.ofReal_re]
  rw [← mellin_cutoffB_div hσ ha]
  have h1 : Set.EqOn (fun X : ℝ => ‖(X : ℂ) ^ (-s - 1) • (cutoffB (a / X) : ℂ)‖)
      (fun X : ℝ => X ^ (-s.re - 1) * cutoffB (a / X)) (Set.Ioi 0) := by
    intro X hX
    have hX' : 0 < X := hX
    show ‖(X : ℂ) ^ (-s - 1) • (cutoffB (a / X) : ℂ)‖ = X ^ (-s.re - 1) * cutoffB (a / X)
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hX', Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (cutoffB_nonneg _), Complex.sub_re, Complex.neg_re, Complex.one_re]
  have h2 : Set.EqOn (fun X : ℝ => (X : ℂ) ^ (-(s.re : ℂ) - 1) • (cutoffB (a / X) : ℂ))
      (fun X : ℝ => ((X ^ (-s.re - 1) * cutoffB (a / X) : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro X hX
    have hX' : 0 < X := hX
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow hX'.le, Complex.ofReal_sub,
      Complex.ofReal_neg, Complex.ofReal_one]
  rw [setIntegral_congr_fun measurableSet_Ioi h1, mellin,
    setIntegral_congr_fun measurableSet_Ioi h2, integral_complex_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg]
  exact setIntegral_nonneg measurableSet_Ioi fun X hX =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt hX) _) (cutoffB_nonneg _)

/-- The `j`-th term `f(j) X^{-s-1} b(j/X)` of the Mellin integrand of `V`. -/
private def vTerm (s : ℂ) (j : ℕ) (X : ℝ) : ℂ :=
  (fareyf j : ℂ) * ((X : ℂ) ^ (-s - 1) • (cutoffB ((j : ℝ) / X) : ℂ))

private lemma vTerm_zero (s : ℂ) : vTerm s 0 = fun _ => 0 := by
  funext X
  simp [vTerm, fareyf_zero]

private lemma integrable_vTerm {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    Integrable (vTerm s j) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [vTerm_zero]
    exact integrable_zero _ _ _
  · exact Integrable.const_mul (mellinConvergent_cutoffB_div hs (Nat.cast_pos.mpr hj))
      (fareyf j : ℂ)

private lemma integral_vTerm {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    ∫ X in Set.Ioi (0 : ℝ), vTerm s j X = (fareyf j : ℂ) / (j : ℂ) ^ s * (multiplierW s / s) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [vTerm_zero]
    simp [fareyf_zero]
  · have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have h : ∫ X in Set.Ioi (0 : ℝ), vTerm s j X =
        (fareyf j : ℂ) * mellin (fun X : ℝ => (cutoffB ((j : ℝ) / X) : ℂ)) (-s) := by
      simp only [vTerm, mellin]
      exact integral_const_mul _ _
    rw [h, mellin_cutoffB_div hs hj', Complex.ofReal_natCast, Complex.cpow_neg]
    ring

private lemma integral_norm_vTerm {s : ℂ} (hs : 0 < s.re) (j : ℕ) :
    ∫ X in Set.Ioi (0 : ℝ), ‖vTerm s j X‖ =
      ‖(fareyf j : ℂ) / (j : ℂ) ^ s‖ * ‖multiplierW s.re / s.re‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [vTerm_zero]
    simp [fareyf_zero]
  · have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have h : ∫ X in Set.Ioi (0 : ℝ), ‖vTerm s j X‖ = ‖(fareyf j : ℂ)‖ *
        ∫ X in Set.Ioi (0 : ℝ), ‖(X : ℂ) ^ (-s - 1) • (cutoffB ((j : ℝ) / X) : ℂ)‖ := by
      simp only [vTerm, norm_mul]
      exact integral_const_mul _ _
    rw [h, integral_norm_cutoff_div hs hj']
    simp only [norm_mul, norm_div, Complex.ofReal_natCast, Complex.norm_natCast_cpow_of_pos hj,
      Complex.neg_re, Complex.ofReal_re]
    rw [Real.rpow_neg hj'.le]
    ring

private lemma summable_integral_norm_vTerm {s : ℂ} (hs : 1 < s.re) :
    Summable fun j : ℕ => ∫ X in Set.Ioi (0 : ℝ), ‖vTerm s j X‖ :=
  ((summable_norm_fareyf_div_cpow hs).mul_right ‖multiplierW s.re / s.re‖).congr
    fun j => (integral_norm_vTerm (by linarith) j).symm

private lemma hasSum_vTerm (s : ℂ) {X : ℝ} (hX : 0 < X) :
    HasSum (fun j : ℕ => vTerm s j X) ((X : ℂ) ^ (-s - 1) • (signedV X : ℂ)) := by
  have h := (Complex.hasSum_ofReal.mpr (hasSum_signedV hX)).mul_left ((X : ℂ) ^ (-s - 1))
  have e : (fun j : ℕ => vTerm s j X) =
      fun j : ℕ => (X : ℂ) ^ (-s - 1) * ((fareyf j * cutoffB ((j : ℝ) / X) : ℝ) : ℂ) := by
    funext j
    simp only [vTerm, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [e, smul_eq_mul]
  exact h

/-- B9, equation (2.3) in Mathlib's `mellin` form: for `Re s > 1`,
`∫₀^∞ X^{-s-1} V(X) dX = W(s) ζ(s+1) / (s ζ(s))`. The integral converges absolutely
(`mellinConvergent_signedV`). -/
theorem mellin_signedV {s : ℂ} (hs : 1 < s.re) :
    mellin (fun X : ℝ => (signedV X : ℂ)) (-s) =
      multiplierW s * riemannZeta (s + 1) / (s * riemannZeta s) := by
  have hs0 : 0 < s.re := by linarith
  have hsum := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (integrable_vTerm hs0)
    (summable_integral_norm_vTerm hs)
  have hint : ∫ X in Set.Ioi (0 : ℝ), ∑' j : ℕ, vTerm s j X =
      mellin (fun X : ℝ => (signedV X : ℂ)) (-s) := by
    rw [mellin]
    exact setIntegral_congr_fun measurableSet_Ioi fun X hX => (hasSum_vTerm s hX).tsum_eq
  have hfun : (fun j : ℕ => ∫ X in Set.Ioi (0 : ℝ), vTerm s j X) =
      fun j : ℕ => (fareyf j : ℂ) / (j : ℂ) ^ s * (multiplierW s / s) :=
    funext (integral_vTerm hs0)
  rw [hint, hfun] at hsum
  rw [hsum.unique ((hasSum_fareyf_div_cpow hs).mul_right (multiplierW s / s))]
  ring

/-- B9, equation (2.3) as written in the paper: for `Re s > 1`,
`∫₀^∞ V(X) X^{-s-1} dX = W(s) ζ(s+1) / (s ζ(s))`. -/
theorem integral_signedV_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    ∫ X in Set.Ioi (0 : ℝ), (signedV X : ℂ) * (X : ℂ) ^ (-s - 1) =
      multiplierW s * riemannZeta (s + 1) / (s * riemannZeta s) := by
  rw [← mellin_signedV hs, mellin]
  congr 1
  funext X
  rw [smul_eq_mul, mul_comm]

end SignedSum

end
end Farey
