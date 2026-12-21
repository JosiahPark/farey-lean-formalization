import Farey.Mellin
import Farey.Strip
import Farey.Poles
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Basic.Real.Sign

/-!
# C11 · The quadratic integrand on the critical line

Source: arXiv:2612.25953v1, Section 3, definition (3.2) of I_{X;H,T} and the paragraph
"The quadratic term" in the proof of Theorem 3.1. There the quadratic contour integral is shifted
to Re s = 1/2. On that line |W(s)| ≤ 1, |ζ(s+1)| ≤ 3, |D_H(s)| ≤ 2√H and |ζ(s)/s| ≤ 4, so the
normalized vertical tail is at most 20 H e^(−T²/2)/T, and pairing the two conjugate halves of the
line gives the sign and coefficient of I_{X;H,T}.

Notation: `mobiusPoly H s` is D_H(s) = ∑_{a ≤ H} μ(a) a^(−s); `quadWeight H s` is
e^(s²/2) W(s)/s · ζ(s+1) ζ(s) D_H(s)² (W is `multiplierW`, ζ is Mathlib's `riemannZeta`);
`quadIntegrand X H s` is that weight times X^s; `halfPoint t` is s_t = 1/2 + it;
`criticalIntegrand X H t` is the integrand of (3.2), the weight at s_t times X^(it);
`criticalI X H T` is I_{X;H,T} = π⁻¹ Re ∫₀^T (integrand) dt as in (3.2); and
`criticalTail X H T` is π⁻¹ Re ∫_T^∞ (integrand) dt.

Proved here:

* `norm_mobiusPoly_le`: |D_H(s)| ≤ 2√H for Re s ≥ 1/2 (from ∑_{a ≤ H} a^(−1/2) ≤ 2√H).
* `norm_quadWeight_half_le`: on s = 1/2 + it,
  |e^(s²/2) W(s)/s · ζ(s+1)ζ(s)D_H(s)²| ≤ 48 e^(1/8) H e^(−t²/2), from the C6 bounds
  `norm_zeta_div_le_four` and `norm_zeta_add_one_le_three` and the B7 bound `norm_multiplierW_le`.
* `norm_criticalIntegrand_le` and `integrable_criticalIntegrand`: the same bound for the
  integrand of (3.2) (|X^(it)| = 1 for X > 0), hence integrability on ℝ.
* `quadIntegrand_halfPoint`: q(1/2 + it) = √X · (integrand of (3.2)) for X > 0.
* `criticalIntegrand_neg`: the integrand at −t is the complex conjugate of the integrand at t,
  because ζ (Mathlib's `riemannZeta_conj`), W and D_H have real coefficients.
* `critical_line_pairing`: for X > 0 and every real T,
  (2π)⁻¹ ∫_ℝ q(1/2 + it) dt = √X (I_{X;H,T} + `criticalTail X H T`).
* `abs_criticalTail_le`: for X > 0 and T > 0, |`criticalTail X H T`| ≤ 20 H e^(−T²/2)/T,
  using ∫_T^∞ e^(−t²/2) dt ≤ e^(−T²/2)/T and 48 e^(1/8)/π ≤ 20.

Together these give the paper's statement for the new line: the normalized line integral equals
I_{X;H,T} up to an error of at most 20 H e^(−T²/2)/T. The paper takes integer H ≥ 1 and T ≥ 1;
here H is any natural number (D_0 = 0) and T > 0 suffices.

Not proved here: the contour shift from Re s = c > 1 to Re s = 1/2 itself (item C7). The residue
C_* X D_H(1)² at s = 1 and the decay of the integrand in the strip (item C12), the strip shift for
holomorphic functions (C13) and the line integrals of the Gaussian pole (C14) are proved in later
sections of this file.
-/

namespace Farey
noncomputable section
open MeasureTheory Set Real
open scoped ComplexConjugate

/-- C11. The Möbius polynomial D_H(s) = ∑_{a ≤ H} μ(a) a^(−s). -/
def mobiusPoly (H : ℕ) (s : ℂ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius a : ℂ) * (a : ℂ) ^ (-s)

/-- C11. The weight e^(s²/2) W(s)/s · ζ(s+1) ζ(s) D_H(s)² of the quadratic term. -/
def quadWeight (H : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (s ^ 2 / 2) * (multiplierW s / s) * riemannZeta (s + 1) * riemannZeta s *
    mobiusPoly H s ^ 2

/-- C11. The quadratic integrand e^(s²/2) W(s)/s · ζ(s+1) ζ(s) D_H(s)² X^s. -/
def quadIntegrand (X : ℝ) (H : ℕ) (s : ℂ) : ℂ := quadWeight H s * (X : ℂ) ^ s

/-- C11. The point s_t = 1/2 + it of the critical line. -/
def halfPoint (t : ℝ) : ℂ := ((1 / 2 : ℝ) : ℂ) + t * Complex.I

/-- C11. The integrand of (3.2): the quadratic weight at s_t times X^(it). -/
def criticalIntegrand (X : ℝ) (H : ℕ) (t : ℝ) : ℂ :=
  quadWeight H (halfPoint t) * (X : ℂ) ^ ((t : ℂ) * Complex.I)

/-- C11. Equation (3.2): I_{X;H,T} = π⁻¹ Re ∫₀^T (integrand) dt. -/
def criticalI (X : ℝ) (H : ℕ) (T : ℝ) : ℝ :=
  π⁻¹ * (∫ t in (0 : ℝ)..T, criticalIntegrand X H t).re

/-- C11. The part of the paired critical-line integral above height T. -/
def criticalTail (X : ℝ) (H : ℕ) (T : ℝ) : ℝ :=
  π⁻¹ * (∫ t in Ioi T, criticalIntegrand X H t).re

private lemma re_halfPoint (t : ℝ) : (halfPoint t).re = 1 / 2 := by
  simp [halfPoint]

private lemma halfPoint_ne_one (t : ℝ) : halfPoint t ≠ 1 := fun h => by
  have h' := congrArg Complex.re h
  rw [re_halfPoint, Complex.one_re] at h'
  norm_num at h'

private lemma halfPoint_ne_zero (t : ℝ) : halfPoint t ≠ 0 := fun h => by
  have h' := congrArg Complex.re h
  rw [re_halfPoint, Complex.zero_re] at h'
  norm_num at h'

private lemma sum_inv_sqrt_le (H : ℕ) :
    ∑ a ∈ Finset.Icc 1 H, (Real.sqrt a)⁻¹ ≤ 2 * Real.sqrt H := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hu0 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hu2 : Real.sqrt ((n : ℝ) + 1) ^ 2 = n + 1 := Real.sq_sqrt (by linarith)
    have hv2 : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn
    have hi : (Real.sqrt ((n : ℝ) + 1))⁻¹ * Real.sqrt ((n : ℝ) + 1) = 1 :=
      inv_mul_cancel₀ hu0.ne'
    have key : 2 * Real.sqrt n + (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt ((n : ℝ) + 1) := by
      nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n), Real.sqrt_nonneg (n : ℝ)]
    linarith

/-- C11. |D_H(s)| ≤ 2√H for Re s ≥ 1/2. -/
theorem norm_mobiusPoly_le (H : ℕ) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖mobiusPoly H s‖ ≤ 2 * Real.sqrt H := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a ha => ?_).trans (sum_inv_sqrt_le H))
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re, Complex.norm_intCast]
  have hμ : |((ArithmeticFunction.moebius a : ℤ) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have hp : (a : ℝ) ^ (-s.re) ≤ (Real.sqrt a)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg a)]
    exact Real.rpow_le_rpow_of_exponent_le ha0 (by linarith)
  exact (mul_le_mul hμ hp (by positivity) zero_le_one).trans_eq (one_mul _)

private lemma norm_exp_halfPoint (t : ℝ) :
    ‖Complex.exp (halfPoint t ^ 2 / 2)‖ = Real.exp (1 / 8) * Real.exp (-(1 / 2) * t ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [halfPoint, pow_two, Complex.div_ofNat_re, Complex.mul_re, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.mul_im]
  ring

/-- C11. Gaussian decay of the quadratic weight on the critical line. -/
theorem norm_quadWeight_half_le (H : ℕ) (t : ℝ) :
    ‖quadWeight H (halfPoint t)‖ ≤ 48 * Real.exp (1 / 8) * H * Real.exp (-(1 / 2) * t ^ 2) := by
  have hre := re_halfPoint t
  have hW : ‖multiplierW (halfPoint t)‖ ≤ 1 := norm_multiplierW_le (by rw [hre]; norm_num)
  have hZ : ‖riemannZeta (halfPoint t) / halfPoint t‖ ≤ 4 := norm_zeta_div_le_four hre
  have hZ1 : ‖riemannZeta (halfPoint t + 1)‖ ≤ 3 := norm_zeta_add_one_le_three hre.symm.le
  have hD : ‖mobiusPoly H (halfPoint t)‖ ≤ 2 * Real.sqrt H := norm_mobiusPoly_le H hre.symm.le
  have heq : ‖quadWeight H (halfPoint t)‖ = Real.exp (1 / 8) * Real.exp (-(1 / 2) * t ^ 2) *
      ‖multiplierW (halfPoint t)‖ * ‖riemannZeta (halfPoint t) / halfPoint t‖ *
      ‖riemannZeta (halfPoint t + 1)‖ * ‖mobiusPoly H (halfPoint t)‖ ^ 2 := by
    simp only [quadWeight, norm_mul, norm_div, norm_pow, norm_exp_halfPoint]
    ring
  rw [heq]
  calc _ ≤ Real.exp (1 / 8) * Real.exp (-(1 / 2) * t ^ 2) * 1 * 4 * 3 * (2 * Real.sqrt H) ^ 2 := by
        gcongr
    _ = 48 * Real.exp (1 / 8) * H * Real.exp (-(1 / 2) * t ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
        ring

/-- C11. The same Gaussian bound for the integrand of (3.2). -/
theorem norm_criticalIntegrand_le {X : ℝ} (hX : 0 < X) (H : ℕ) (t : ℝ) :
    ‖criticalIntegrand X H t‖ ≤ 48 * Real.exp (1 / 8) * H * Real.exp (-(1 / 2) * t ^ 2) := by
  have h1 : ‖(X : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
    simp
  rw [criticalIntegrand, norm_mul, h1, mul_one]
  exact norm_quadWeight_half_le H t

/-- C11. On the critical line the integrand is √X times the integrand of (3.2). -/
theorem quadIntegrand_halfPoint {X : ℝ} (hX : 0 < X) (H : ℕ) (t : ℝ) :
    quadIntegrand X H (halfPoint t) = (Real.sqrt X : ℂ) * criticalIntegrand X H t := by
  have h : (X : ℂ) ^ halfPoint t = (Real.sqrt X : ℂ) * (X : ℂ) ^ ((t : ℂ) * Complex.I) := by
    rw [halfPoint, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hX.ne'),
      ← Complex.ofReal_cpow hX.le, ← Real.sqrt_eq_rpow]
  rw [quadIntegrand, criticalIntegrand, h]
  ring

private lemma cpow_ofReal_conj {X : ℝ} (hX : 0 ≤ X) (z : ℂ) :
    (X : ℂ) ^ conj z = conj ((X : ℂ) ^ z) := by
  rw [Complex.cpow_conj (X : ℂ) z
      (by rw [Complex.arg_ofReal_of_nonneg hX]; exact Real.pi_ne_zero.symm),
    Complex.conj_ofReal]

private lemma halfPoint_neg (t : ℝ) : halfPoint (-t) = conj (halfPoint t) := by
  apply Complex.ext <;> simp [halfPoint]

private lemma multiplierW_conj (s : ℂ) : multiplierW (conj s) = conj (multiplierW s) := by
  rw [multiplierW, multiplierW, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun x hx => ?_
  have hx0 : 0 ≤ x := by
    rw [Set.uIcc_of_le one_le_two] at hx
    linarith [hx.1]
  show (x : ℂ) ^ (-conj s) = conj ((x : ℂ) ^ (-s))
  rw [show -(conj s) = conj (-s) from (map_neg _ s).symm, cpow_ofReal_conj hx0]

private lemma mobiusPoly_conj (H : ℕ) (s : ℂ) : mobiusPoly H (conj s) = conj (mobiusPoly H s) := by
  rw [mobiusPoly, mobiusPoly, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_intCast, show -(conj s) = conj (-s) from (map_neg _ s).symm,
    ← Complex.ofReal_natCast, cpow_ofReal_conj (Nat.cast_nonneg a)]

private lemma quadWeight_conj (H : ℕ) (s : ℂ) : quadWeight H (conj s) = conj (quadWeight H s) := by
  have h1 : conj s + 1 = conj (s + 1) := by rw [map_add, map_one]
  have h2 : conj s ^ 2 / 2 = conj (s ^ 2 / 2) := by rw [map_div₀, map_pow, map_ofNat]
  rw [quadWeight, quadWeight, h1, h2, Complex.exp_conj, riemannZeta_conj, riemannZeta_conj,
    multiplierW_conj, mobiusPoly_conj]
  simp only [map_mul, map_div₀, map_pow]

/-- C11. Conjugate symmetry of the integrand of (3.2). -/
theorem criticalIntegrand_neg {X : ℝ} (hX : 0 ≤ X) (H : ℕ) (t : ℝ) :
    criticalIntegrand X H (-t) = conj (criticalIntegrand X H t) := by
  have h : ((-t : ℝ) : ℂ) * Complex.I = conj ((t : ℂ) * Complex.I) := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  rw [criticalIntegrand, criticalIntegrand, halfPoint_neg, quadWeight_conj, h,
    cpow_ofReal_conj hX, map_mul]

private lemma continuousAt_multiplierW {s : ℂ} (hs : s ≠ 1) : ContinuousAt multiplierW s := by
  have h : (fun z : ℂ => (2 ^ (1 - z) - 1) / (1 - z)) =ᶠ[nhds s] multiplierW := by
    filter_upwards [isOpen_ne.mem_nhds hs] with z hz using (multiplierW_eq hz).symm
  refine ContinuousAt.congr ?_ h
  have hn : ContinuousAt (fun z : ℂ => (2 : ℂ) ^ (1 - z) - 1) s := by
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  exact hn.div (by fun_prop) (sub_ne_zero.mpr hs.symm)

private lemma continuous_mobiusPoly (H : ℕ) : Continuous (mobiusPoly H) := by
  have h : mobiusPoly H = fun s => ∑ a ∈ Finset.Icc 1 H,
      (ArithmeticFunction.moebius a : ℂ) * (a : ℂ) ^ (-s) := rfl
  rw [h]
  refine continuous_finsetSum _ fun a ha => ?_
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ha).1; omega)
  exact continuous_const.mul (continuous_neg.const_cpow (Or.inl ha0))

private lemma continuous_criticalIntegrand {X : ℝ} (hX : 0 < X) (H : ℕ) :
    Continuous (criticalIntegrand X H) := by
  have hp : Continuous halfPoint := by unfold halfPoint; fun_prop
  have hx : Continuous fun t : ℝ => (X : ℂ) ^ ((t : ℂ) * Complex.I) :=
    (by fun_prop : Continuous fun t : ℝ => (t : ℂ) * Complex.I).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))
  rw [continuous_iff_continuousAt]
  intro t
  have h1 := halfPoint_ne_one t
  have h0 := halfPoint_ne_zero t
  have h2 : halfPoint t + 1 ≠ 1 := fun h => h0 (by simpa using h)
  have hz1 : ContinuousAt (fun s : ℂ => riemannZeta (s + 1)) (halfPoint t) :=
    ContinuousAt.comp (g := riemannZeta) (f := fun s : ℂ => s + 1)
      (differentiableAt_riemannZeta h2).continuousAt (by fun_prop)
  have he : ContinuousAt (fun s : ℂ => Complex.exp (s ^ 2 / 2)) (halfPoint t) := by fun_prop
  have hq : ContinuousAt (quadWeight H) (halfPoint t) :=
    (((he.mul ((continuousAt_multiplierW h1).div continuousAt_id h0)).mul hz1).mul
      (differentiableAt_riemannZeta h1).continuousAt).mul
      (((continuous_mobiusPoly H).continuousAt).pow 2)
  exact (hq.comp hp.continuousAt).mul hx.continuousAt

/-- C11. The integrand of (3.2) is integrable on the whole line. -/
theorem integrable_criticalIntegrand {X : ℝ} (hX : 0 < X) (H : ℕ) :
    Integrable (criticalIntegrand X H) :=
  ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (48 * Real.exp (1 / 8) * H)).mono' (continuous_criticalIntegrand hX H).aestronglyMeasurable
    (ae_of_all _ (norm_criticalIntegrand_le hX H))

private lemma integral_eq_two_re {f : ℝ → ℂ} (hf : Integrable f)
    (hc : ∀ t, f (-t) = conj (f t)) :
    ∫ t, f t = 2 * ((∫ t in Ioi (0 : ℝ), f t).re : ℂ) := by
  have h : ∫ t in Iic (0 : ℝ), f t = conj (∫ t in Ioi (0 : ℝ), f t) := by
    have e := integral_comp_neg_Ioi 0 f
    rw [neg_zero] at e
    rw [← e, ← integral_conj]
    simp_rw [hc]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hf.integrableOn hf.integrableOn, h,
    add_comm, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- C11. Pairing the conjugate halves of the critical line: the normalized line integral of
the quadratic integrand is √X times I_{X;H,T} plus the tail above height T. -/
theorem critical_line_pairing {X : ℝ} (hX : 0 < X) (H : ℕ) (T : ℝ) :
    (2 * π : ℂ)⁻¹ * ∫ t : ℝ, quadIntegrand X H (halfPoint t) =
      ((Real.sqrt X * (criticalI X H T + criticalTail X H T) : ℝ) : ℂ) := by
  have hi := integrable_criticalIntegrand hX H
  simp_rw [quadIntegrand_halfPoint hX]
  rw [integral_const_mul, integral_eq_two_re hi (criticalIntegrand_neg hX.le H),
    ← intervalIntegral.integral_interval_add_Ioi (b := T) hi.integrableOn hi.integrableOn,
    Complex.add_re]
  simp only [criticalI, criticalTail]
  push_cast
  ring

/-- C11. The vertical tail: |π⁻¹ Re ∫_T^∞ (integrand) dt| ≤ 20 H e^(−T²/2)/T. -/
theorem abs_criticalTail_le {X T : ℝ} (hX : 0 < X) (hT : 0 < T) (H : ℕ) :
    |criticalTail X H T| ≤ 20 * H * Real.exp (-(1 / 2) * T ^ 2) / T := by
  have hb : ∀ t ∈ Ioi T, ‖criticalIntegrand X H t‖ ≤
      48 * Real.exp (1 / 8) * H * Real.exp (T ^ 2 / 2) * Real.exp (-T * t) := by
    intro t _
    refine (norm_criticalIntegrand_le hX H t).trans ?_
    rw [mul_assoc (48 * Real.exp (1 / 8) * (H : ℝ)), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t - T)]))
      (by positivity)
  have hg : Integrable (fun t => 48 * Real.exp (1 / 8) * H * Real.exp (T ^ 2 / 2) *
      Real.exp (-T * t)) (volume.restrict (Ioi T)) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hT) T) _
  have hn : ‖∫ t in Ioi T, criticalIntegrand X H t‖ ≤
      48 * Real.exp (1 / 8) * H * Real.exp (-(1 / 2) * T ^ 2) / T := by
    refine (norm_integral_le_of_norm_le hg
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hb))).trans (le_of_eq ?_)
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hT) T, neg_div_neg_eq,
      ← mul_div_assoc, mul_assoc _ (Real.exp (T ^ 2 / 2)), ← Real.exp_add,
      show T ^ 2 / 2 + -T * T = -(1 / 2) * T ^ 2 by ring]
  have h8 : Real.exp (1 / 8) < 8 / 7 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 8) (by norm_num) (by norm_num)
    have e : (1 : ℝ) / (1 - 1 / 8) = 8 / 7 := by norm_num
    rwa [e] at h
  have hc : 48 * Real.exp (1 / 8) / π ≤ 20 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hY : 0 ≤ (H : ℝ) * Real.exp (-(1 / 2) * T ^ 2) / T := div_nonneg (by positivity) hT.le
  rw [criticalTail, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  calc π⁻¹ * |(∫ t in Ioi T, criticalIntegrand X H t).re|
      ≤ π⁻¹ * (48 * Real.exp (1 / 8) * H * Real.exp (-(1 / 2) * T ^ 2) / T) :=
        mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hn)
          (inv_nonneg.mpr Real.pi_pos.le)
    _ = 48 * Real.exp (1 / 8) / π * ((H : ℝ) * Real.exp (-(1 / 2) * T ^ 2) / T) := by ring
    _ ≤ 20 * ((H : ℝ) * Real.exp (-(1 / 2) * T ^ 2) / T) := mul_le_mul_of_nonneg_right hc hY
    _ = 20 * H * Real.exp (-(1 / 2) * T ^ 2) / T := by ring

/-! ## C12 · The residue at one and decay in the strip

Source: arXiv:2612.25953v1, Section 3, definition (3.2) (where C_* = e^(1/2) ζ(2) log 2 and the
second term of J_{H,T}(X) is "the residue at s = 1 in the contour reconstruction") and the
paragraph "The quadratic term" in the proof of Theorem 3.1: the only pole crossed when the
quadratic contour moves to Re s = 1/2 is s = 1, with residue C_* X D_H(1)², and the horizontal
sides vanish by Gaussian decay.

Notation: `residueConst` is C_* = e^(1/2) (π²/6) log 2 (real; `residueConst_eq` identifies π²/6
with Mathlib's `riemannZeta 2`); `quadNumerator X H s` is
g(s) = e^(s²/2) W(s)/s · ζ(s+1) · `regularZeta`(s) · D_H(s)² X^s, where `regularZeta` (B4,
`Farey/Poles.lean`) is (s−1)ζ(s) with its removable singularity at s = 1 filled by 1;
`poleTerm X H s` is C_* X D_H(1)² e^((s−1)²/2)/(s−1); and `quadRegular X H` is the `dslope` at 1
of s ↦ g(s) − g(1) e^((s−1)²/2), i.e. (g(s) − g(1)e^((s−1)²/2))/(s−1) away from 1.

Proved here:

* `differentiableAt_quadIntegrand`: for X > 0 the quadratic integrand q(s) of C11 is complex
  differentiable at every s with Re s > 0 and s ≠ 1. On the way, W is shown to be entire (it is
  −`dslope` of s ↦ 2^(1−s) at 1).
* `residueConst_eq`, `residueConst_pos`: C_* = e^(1/2) ζ(2) log 2 > 0.
* `quadNumerator_one`: g(1) = C_* X D_H(1)², the residue of q at 1.
* `differentiableOn_quadRegular`: for X > 0 the remainder is complex differentiable on the whole
  half-plane Re s > 0 (including s = 1).
* `quadIntegrand_eq_poleTerm_add`: q(s) = C_* X D_H(1)² e^((s−1)²/2)/(s−1) + remainder(s) for
  every s ≠ 1 (any X, H), and `quadIntegrand_residue` packages the two statements as the
  existence of a holomorphic extension across s = 1 of q(s) minus the Gaussian pole term.
* `norm_quadIntegrand_le`: for X ≥ 1, 1/2 ≤ Re s ≤ c and |Im s| ≥ 1,
  |q(s)| ≤ 36 H X^c e^(c²/2) e^(−(Im s)²/2), from |W| ≤ 1, |ζ(s)/s| ≤ |s−1|⁻¹ + 1/Re s ≤ 3,
  |ζ(s+1)| ≤ 3, |D_H(s)| ≤ 2√H and |X^s| ≤ X^c.
* `norm_poleTerm_le`: for X > 0 and |Im s| ≥ 1,
  |C_* X D_H(1)² e^((s−1)²/2)/(s−1)| ≤ C_* X |D_H(1)|² e^((Re s−1)²/2) e^(−(Im s)²/2), the
  Gaussian decay of the pole term needed with the previous bound for the horizontal sides.

Nothing in the paper needed weakening; H may be any natural number. The Cauchy integral argument
on the strip (C13) and the line integrals of the Gaussian pole (C14) are the next two sections of
this file. Not proved here: the combination into the contour shift (C7).
-/

private lemma hasDerivAt_twoPow (s : ℂ) :
    HasDerivAt (fun z : ℂ => Complex.exp (Complex.log 2 * (1 - z)))
      (-(Complex.log 2) * Complex.exp (Complex.log 2 * (1 - s))) s := by
  have h : HasDerivAt (fun z : ℂ => Complex.log 2 * (1 - z)) (Complex.log 2 * (-1)) s :=
    ((hasDerivAt_id' s).const_sub 1).const_mul (Complex.log 2)
  exact h.cexp.congr_deriv (by ring)

private lemma multiplierW_eq_neg_dslope :
    multiplierW = fun s => -dslope (fun z : ℂ => Complex.exp (Complex.log 2 * (1 - z))) 1 s := by
  funext s
  rcases eq_or_ne s 1 with rfl | hs
  · rw [dslope_same, (hasDerivAt_twoPow 1).deriv, multiplierW_one,
      Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  · have e : Complex.exp (Complex.log 2 * (1 - 1)) = 1 := by simp
    have h1 : (1 : ℂ) - s = -(s - 1) := by ring
    rw [dslope_of_ne _ hs, slope_def_field, multiplierW_eq hs,
      Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0), e, h1, div_neg]

private lemma differentiable_multiplierW : Differentiable ℂ multiplierW := by
  have hd : DifferentiableOn ℂ
      (dslope (fun z : ℂ => Complex.exp (Complex.log 2 * (1 - z))) 1) univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr
      fun z _ => (hasDerivAt_twoPow z).differentiableAt.differentiableWithinAt
  rw [multiplierW_eq_neg_dslope]
  intro s
  exact (hd.differentiableAt Filter.univ_mem).fun_neg

private lemma differentiableAt_mobiusPoly (H : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (mobiusPoly H) s := by
  have h : mobiusPoly H = fun z => ∑ a ∈ Finset.Icc 1 H,
      (ArithmeticFunction.moebius a : ℂ) * (a : ℂ) ^ (-z) := rfl
  rw [h]
  refine DifferentiableAt.fun_sum fun a ha => ?_
  have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp ha).1; omega)
  exact (differentiableAt_const _).fun_mul
    ((by fun_prop : DifferentiableAt ℂ (fun z : ℂ => -z) s).const_cpow (Or.inl ha0))

private lemma differentiableAt_quadFactor {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z ^ 2 / 2) * (multiplierW z / z) *
      riemannZeta (z + 1)) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h2 : s + 1 ≠ 1 := fun h => hs0 (by simpa using h)
  have he : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z ^ 2 / 2)) s := by fun_prop
  have hw : DifferentiableAt ℂ (fun z : ℂ => multiplierW z / z) s :=
    (differentiable_multiplierW s).fun_div differentiableAt_id hs0
  have hz : DifferentiableAt ℂ (fun z : ℂ => riemannZeta (z + 1)) s :=
    DifferentiableAt.fun_comp' (f := fun z : ℂ => z + 1) s (differentiableAt_riemannZeta h2)
      (by fun_prop)
  exact (he.fun_mul hw).fun_mul hz

private lemma differentiableAt_cpow_ofReal {X : ℝ} (hX : 0 < X) (s : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (X : ℂ) ^ z) s :=
  (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => z) s).const_cpow
    (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))

/-- C12. The quadratic integrand is holomorphic on Re s > 0 away from s = 1. -/
theorem differentiableAt_quadIntegrand {X : ℝ} (hX : 0 < X) (H : ℕ) {s : ℂ} (hs : 0 < s.re)
    (hs1 : s ≠ 1) : DifferentiableAt ℂ (quadIntegrand X H) s := by
  have hq : DifferentiableAt ℂ (quadWeight H) s :=
    ((differentiableAt_quadFactor hs).fun_mul (differentiableAt_riemannZeta hs1)).fun_mul
      ((differentiableAt_mobiusPoly H s).fun_pow 2)
  exact hq.fun_mul (differentiableAt_cpow_ofReal hX s)

/-- C12. The constant C_* = e^(1/2) ζ(2) log 2 of (3.2), with ζ(2) = π²/6. -/
def residueConst : ℝ := Real.exp (1 / 2) * (π ^ 2 / 6) * Real.log 2

/-- C12. C_* = e^(1/2) ζ(2) log 2 with Mathlib's ζ(2). -/
theorem residueConst_eq :
    (residueConst : ℂ) = Complex.exp (1 / 2) * riemannZeta 2 * (Real.log 2 : ℂ) := by
  rw [riemannZeta_two, residueConst]
  push_cast
  ring

/-- C12. C_* > 0. -/
theorem residueConst_pos : 0 < residueConst := by
  unfold residueConst
  exact mul_pos (mul_pos (Real.exp_pos _) (by positivity)) (Real.log_pos one_lt_two)

/-- C12. The numerator g(s) = e^(s²/2) W(s)/s · ζ(s+1) · (s−1)ζ(s) · D_H(s)² X^s, with the
removable singularity of (s−1)ζ(s) at s = 1 filled by `regularZeta`. -/
def quadNumerator (X : ℝ) (H : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (s ^ 2 / 2) * (multiplierW s / s) * riemannZeta (s + 1) * regularZeta s *
    mobiusPoly H s ^ 2 * (X : ℂ) ^ s

/-- C12. The Gaussian pole term C_* X D_H(1)² e^((s−1)²/2)/(s−1). -/
def poleTerm (X : ℝ) (H : ℕ) (s : ℂ) : ℂ :=
  (residueConst : ℂ) * X * mobiusPoly H 1 ^ 2 * Complex.exp ((s - 1) ^ 2 / 2) / (s - 1)

/-- C12. The remainder q(s) − (pole term), as the `dslope` at 1 of g(s) − g(1) e^((s−1)²/2). -/
def quadRegular (X : ℝ) (H : ℕ) : ℂ → ℂ :=
  dslope (fun s => quadNumerator X H s - quadNumerator X H 1 * Complex.exp ((s - 1) ^ 2 / 2)) 1

private lemma differentiableAt_quadNumerator {X : ℝ} (hX : 0 < X) (H : ℕ) {s : ℂ}
    (hs : 0 < s.re) : DifferentiableAt ℂ (quadNumerator X H) s :=
  ((((differentiableAt_quadFactor hs).fun_mul (analyticAt_regularZeta s).differentiableAt).fun_mul
    ((differentiableAt_mobiusPoly H s).fun_pow 2)).fun_mul (differentiableAt_cpow_ofReal hX s))

/-- C12. The value g(1) = C_* X D_H(1)² is the residue of the quadratic integrand at 1. -/
theorem quadNumerator_one (X : ℝ) (H : ℕ) :
    quadNumerator X H 1 = residueConst * X * mobiusPoly H 1 ^ 2 := by
  have hr : regularZeta 1 = 1 := by simp [regularZeta]
  rw [quadNumerator, hr, multiplierW_one, one_add_one_eq_two, residueConst_eq,
    Complex.cpow_one, one_pow, div_one]
  ring

/-- C12. The remainder is holomorphic on the half-plane Re s > 0, across s = 1. -/
theorem differentiableOn_quadRegular {X : ℝ} (hX : 0 < X) (H : ℕ) :
    DifferentiableOn ℂ (quadRegular X H) {s : ℂ | 0 < s.re} := by
  have hU : {s : ℂ | 0 < s.re} ∈ nhds (1 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  unfold quadRegular
  refine (Complex.differentiableOn_dslope hU).mpr fun s hs => ?_
  have h : DifferentiableAt ℂ (fun z : ℂ => quadNumerator X H z -
      quadNumerator X H 1 * Complex.exp ((z - 1) ^ 2 / 2)) s :=
    (differentiableAt_quadNumerator hX H hs).fun_sub (by fun_prop)
  exact h.differentiableWithinAt

/-- C12. Away from s = 1 the quadratic integrand is the Gaussian pole term plus the remainder. -/
theorem quadIntegrand_eq_poleTerm_add {s : ℂ} (hs : s ≠ 1) (X : ℝ) (H : ℕ) :
    quadIntegrand X H s = poleTerm X H s + quadRegular X H s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hr : regularZeta s = (s - 1) * riemannZeta s := by
    rw [regularZeta, Function.update_of_ne hs]
  have key : quadNumerator X H s = (s - 1) * quadIntegrand X H s := by
    rw [quadNumerator, quadIntegrand, quadWeight, hr]
    ring
  have hz : Complex.exp (((1 : ℂ) - 1) ^ 2 / 2) = 1 := by norm_num
  rw [quadRegular, dslope_of_ne _ hs, slope_def_field, poleTerm, ← quadNumerator_one, key, hz,
    ← add_div, eq_div_iff h1]
  ring

/-- C12. The residue statement: q(s) minus the Gaussian pole term C_* X D_H(1)² e^((s−1)²/2)/(s−1)
extends holomorphically to the half-plane Re s > 0. -/
theorem quadIntegrand_residue {X : ℝ} (hX : 0 < X) (H : ℕ) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s : ℂ | 0 < s.re} ∧ ∀ s : ℂ, s ≠ 1 →
      quadIntegrand X H s = (residueConst : ℂ) * X * mobiusPoly H 1 ^ 2 *
        Complex.exp ((s - 1) ^ 2 / 2) / (s - 1) + g s :=
  ⟨quadRegular X H, differentiableOn_quadRegular hX H,
    fun _ hs => quadIntegrand_eq_poleTerm_add hs X H⟩

private lemma one_le_norm_sub_one {s : ℂ} (ht : 1 ≤ |s.im|) : 1 ≤ ‖s - 1‖ := by
  have h := Complex.abs_im_le_norm (s - 1)
  rw [Complex.sub_im, Complex.one_im, sub_zero] at h
  linarith

/-- C12. Gaussian decay of the quadratic integrand in the strip 1/2 ≤ Re s ≤ c, |Im s| ≥ 1. -/
theorem norm_quadIntegrand_le {X c : ℝ} (hX : 1 ≤ X) (H : ℕ) {s : ℂ} (hσ : 1 / 2 ≤ s.re)
    (hσc : s.re ≤ c) (ht : 1 ≤ |s.im|) :
    ‖quadIntegrand X H s‖ ≤
      36 * H * X ^ c * Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2) := by
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX
  have hre0 : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at ht
  have hsub := one_le_norm_sub_one ht
  have hZ : ‖riemannZeta s / s‖ ≤ 3 := by
    have h := norm_zeta_div_le hre0 hs1
    have h1 : ‖s - 1‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsub
    have h2 : 1 / s.re ≤ 2 := by
      rw [div_le_iff₀ hre0]
      linarith
    linarith
  have hW : ‖multiplierW s‖ ≤ 1 := norm_multiplierW_le hre0.le
  have hZ1 : ‖riemannZeta (s + 1)‖ ≤ 3 := norm_zeta_add_one_le_three hσ
  have hD : ‖mobiusPoly H s‖ ≤ 2 * Real.sqrt H := norm_mobiusPoly_le H hσ
  have hE : ‖Complex.exp (s ^ 2 / 2)‖ ≤
      Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hre : (s ^ 2 / 2).re = (s.re ^ 2 - s.im ^ 2) / 2 := by
      simp only [pow_two, Complex.div_ofNat_re, Complex.mul_re]
    rw [hre]
    nlinarith [mul_le_mul hσc hσc hre0.le (by linarith : (0 : ℝ) ≤ c)]
  have hXs : ‖(X : ℂ) ^ s‖ ≤ X ^ c := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX0]
    exact Real.rpow_le_rpow_of_exponent_le hX hσc
  have heq : ‖quadIntegrand X H s‖ = ‖Complex.exp (s ^ 2 / 2)‖ * ‖multiplierW s‖ *
      ‖riemannZeta s / s‖ * ‖riemannZeta (s + 1)‖ * ‖mobiusPoly H s‖ ^ 2 * ‖(X : ℂ) ^ s‖ := by
    simp only [quadIntegrand, quadWeight, norm_mul, norm_div, norm_pow]
    ring
  rw [heq]
  calc _ ≤ (Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2)) * 1 * 3 * 3 *
        (2 * Real.sqrt H) ^ 2 * X ^ c := by gcongr
    _ = 36 * H * X ^ c * Real.exp (c ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg H)]
        ring

/-- C12. Gaussian decay of the pole term for |Im s| ≥ 1. -/
theorem norm_poleTerm_le {X : ℝ} (hX : 0 < X) (H : ℕ) {s : ℂ} (ht : 1 ≤ |s.im|) :
    ‖poleTerm X H s‖ ≤ residueConst * X * ‖mobiusPoly H 1‖ ^ 2 *
      Real.exp ((s.re - 1) ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2) := by
  have hsub := one_le_norm_sub_one ht
  have hE : ‖Complex.exp ((s - 1) ^ 2 / 2)‖ =
      Real.exp ((s.re - 1) ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    simp only [pow_two, Complex.div_ofNat_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im]
    ring
  have hA : ‖(residueConst : ℂ) * X * mobiusPoly H 1 ^ 2 * Complex.exp ((s - 1) ^ 2 / 2)‖ =
      residueConst * X * ‖mobiusPoly H 1‖ ^ 2 *
        Real.exp ((s.re - 1) ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2) := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, hE, Complex.norm_of_nonneg residueConst_pos.le,
      Complex.norm_of_nonneg hX.le]
    ring
  have h0 : 0 ≤ residueConst * X * ‖mobiusPoly H 1‖ ^ 2 *
      Real.exp ((s.re - 1) ^ 2 / 2) * Real.exp (-(1 / 2) * s.im ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg residueConst_pos.le hX.le) (sq_nonneg _))
      (Real.exp_pos _).le) (Real.exp_pos _).le
  rw [poleTerm, norm_div, hA]
  exact div_le_self h0 hsub

/-! ## C13 · Holomorphic strip shift

Source: arXiv:2612.25953v1, Section 3, the paragraph "The quadratic term" in the proof of
Theorem 3.1, where the quadratic contour integral is moved from Re s = c > 1 to Re s = 1/2 and the
horizontal sides vanish by Gaussian decay. This section isolates the Cauchy-theorem step for a
function without poles in the strip; the pole at s = 1 is split off by C12 and integrated by C14.

Proved here, for real a ≤ b and f : ℂ → ℂ:

* `integral_vertical_eq_of_strip`: if f is continuous on the closed strip a ≤ Re s ≤ b, complex
  differentiable on the open strip a < Re s < b, integrable on the two lines t ↦ f(a + it) and
  t ↦ f(b + it), and |f(σ + it)| → 0 as |t| → ∞ uniformly in σ ∈ [a, b], then
  ∫ f(a + it) dt = ∫ f(b + it) dt (integrals over ℝ). The proof applies Mathlib's Cauchy–Goursat
  rectangle result
  (`Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn`)
  on [a, b] × [−U, U], bounds each horizontal side by (b − a) sup |f| and lets U → ∞ with
  `MeasureTheory.intervalIntegral_tendsto_integral` on the vertical sides.
* `integral_vertical_eq_of_differentiableOn`: the same conclusion when f is complex differentiable
  on the closed strip, for instance holomorphic on an open set containing it (the form of the
  roadmap item).
* `strip_decay_of_le` and `strip_decay_of_gaussian`: the uniform decay hypothesis follows from a
  bound |f(σ + it)| ≤ g(|t|) for σ ∈ [a, b] and |t| ≥ T₀ with g(u) → 0 as u → ∞, in particular
  from a Gaussian bound |f(σ + it)| ≤ K e^(−t²/2), which is the shape of `norm_quadIntegrand_le`
  and `norm_poleTerm_le` (C12).

The uniform decay is written as: for every ε > 0 there is U₀ with |f(σ + it)| ≤ ε for all
σ ∈ [a, b] and |t| ≥ U₀, which is equivalent to sup_{a≤σ≤b} |f(σ + it)| → 0 as |t| → ∞. Nothing
is weaker than the roadmap statement: a ≤ b replaces a < b, and holomorphy on the open strip with
continuity up to its boundary suffices. The line integrals of the Gaussian pole (C14) are the
next section. Not proved here: the application to the quadratic integrand (C7).
-/

open Filter Topology

/-- C13. A horizontal side ∫_a^b f(x + iu) dx tends to 0 when |u| → ∞. -/
private lemma tendsto_horizontal_side {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hdecay : ∀ ε > 0, ∃ U₀ : ℝ, ∀ σ ∈ Icc a b, ∀ t : ℝ, U₀ ≤ |t| →
      ‖f (σ + t * Complex.I)‖ ≤ ε)
    {u : ℝ → ℝ} (hu : Tendsto (fun U => |u U|) atTop atTop) :
    Tendsto (fun U => ∫ x : ℝ in a..b, f ((x : ℂ) + (u U : ℂ) * Complex.I)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < b - a + 1 := by linarith
  have hδ : 0 < ε / (b - a + 1) := div_pos hε hpos
  obtain ⟨U₀, hU₀⟩ := hdecay _ hδ
  filter_upwards [hu.eventually (eventually_ge_atTop U₀)] with U hU
  rw [dist_zero_right]
  have hbound : ∀ x ∈ Set.uIoc a b,
      ‖f ((x : ℂ) + (u U : ℂ) * Complex.I)‖ ≤ ε / (b - a + 1) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    exact hU₀ x (Set.Ioc_subset_Icc_self hx) (u U) hU
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
  have h2 : ε / (b - a + 1) * (b - a + 1) = ε := div_mul_cancel₀ ε hpos.ne'
  have h3 : ε / (b - a + 1) * (b - a) < ε / (b - a + 1) * (b - a + 1) :=
    mul_lt_mul_of_pos_left (by linarith) hδ
  exact h1.trans_lt (h3.trans_eq h2)

/-- C13. Holomorphic strip shift: ∫ f(a + it) dt = ∫ f(b + it) dt over ℝ when f is continuous on
the closed strip a ≤ Re s ≤ b, holomorphic on its interior, integrable on both lines and uniformly
small high up in the strip. -/
theorem integral_vertical_eq_of_strip {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (hd : DifferentiableOn ℂ f {s : ℂ | a < s.re ∧ s.re < b})
    (ha : Integrable (fun t : ℝ => f (a + t * Complex.I)))
    (hb : Integrable (fun t : ℝ => f (b + t * Complex.I)))
    (hdecay : ∀ ε > 0, ∃ U₀ : ℝ, ∀ σ ∈ Icc a b, ∀ t : ℝ, U₀ ≤ |t| →
      ‖f (σ + t * Complex.I)‖ ≤ ε) :
    ∫ t : ℝ, f (a + t * Complex.I) = ∫ t : ℝ, f (b + t * Complex.I) := by
  have hrect : ∀ U : ℝ,
      (∫ x : ℝ in a..b, f ((x : ℂ) + ((-U : ℝ) : ℂ) * Complex.I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (U : ℂ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-U)..U, f ((b : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-U)..U, f ((a : ℂ) + (y : ℂ) * Complex.I)) = 0 := fun U =>
    Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f ⟨a, -U⟩ ⟨b, U⟩
      (hc.mono fun s hs => by
        have h1 : s.re ∈ Set.uIcc a b := (Complex.mem_reProdIm.mp hs).1
        rw [Set.uIcc_of_le hab] at h1
        exact h1)
      (hd.mono fun s hs => by
        have h1 : s.re ∈ Set.Ioo (min a b) (max a b) := (Complex.mem_reProdIm.mp hs).1
        rw [min_eq_left hab, max_eq_right hab] at h1
        exact h1)
  have hA := intervalIntegral_tendsto_integral (a := fun U : ℝ => -U) (b := fun U : ℝ => U) ha
    tendsto_neg_atTop_atBot tendsto_id
  have hB := intervalIntegral_tendsto_integral (a := fun U : ℝ => -U) (b := fun U : ℝ => U) hb
    tendsto_neg_atTop_atBot tendsto_id
  have hL := tendsto_horizontal_side hab hdecay (u := fun U => -U)
    (by simpa only [abs_neg] using
      (tendsto_abs_atTop_atTop : Tendsto (fun U : ℝ => |U|) atTop atTop))
  have hT := tendsto_horizontal_side hab hdecay (u := fun U => U)
    (tendsto_abs_atTop_atTop : Tendsto (fun U : ℝ => |U|) atTop atTop)
  have hlim := ((hL.sub hT).add (hB.const_smul Complex.I)).sub (hA.const_smul Complex.I)
  have h0 := tendsto_nhds_unique (hlim.congr hrect) tendsto_const_nhds
  simp only [sub_zero, zero_add, smul_eq_mul] at h0
  exact (mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.mp h0)).symm

/-- C13. The strip shift for f complex differentiable on the closed strip a ≤ Re s ≤ b. -/
theorem integral_vertical_eq_of_differentiableOn {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : DifferentiableOn ℂ f {s : ℂ | a ≤ s.re ∧ s.re ≤ b})
    (ha : Integrable (fun t : ℝ => f (a + t * Complex.I)))
    (hb : Integrable (fun t : ℝ => f (b + t * Complex.I)))
    (hdecay : ∀ ε > 0, ∃ U₀ : ℝ, ∀ σ ∈ Icc a b, ∀ t : ℝ, U₀ ≤ |t| →
      ‖f (σ + t * Complex.I)‖ ≤ ε) :
    ∫ t : ℝ, f (a + t * Complex.I) = ∫ t : ℝ, f (b + t * Complex.I) :=
  integral_vertical_eq_of_strip hab hf.continuousOn
    (hf.mono fun _ hs => ⟨hs.1.le, hs.2.le⟩) ha hb hdecay

/-- C13. Uniform decay in the strip from a bound |f(σ + it)| ≤ g(|t|) with g(u) → 0. -/
theorem strip_decay_of_le {f : ℂ → ℂ} {a b T₀ : ℝ} {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ σ ∈ Icc a b, ∀ t : ℝ, T₀ ≤ |t| → ‖f (σ + t * Complex.I)‖ ≤ g |t|) :
    ∀ ε > 0, ∃ U₀ : ℝ, ∀ σ ∈ Icc a b, ∀ t : ℝ, U₀ ≤ |t| → ‖f (σ + t * Complex.I)‖ ≤ ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds hε))
  refine ⟨max N T₀, fun σ hσ t ht => ?_⟩
  exact (h σ hσ t ((le_max_right N T₀).trans ht)).trans
    (hN |t| ((le_max_left N T₀).trans ht)).le

/-- C13. Uniform decay in the strip from a Gaussian bound |f(σ + it)| ≤ K e^(−t²/2). -/
theorem strip_decay_of_gaussian {f : ℂ → ℂ} {a b T₀ K : ℝ}
    (h : ∀ σ ∈ Icc a b, ∀ t : ℝ, T₀ ≤ |t| →
      ‖f (σ + t * Complex.I)‖ ≤ K * Real.exp (-(1 / 2) * t ^ 2)) :
    ∀ ε > 0, ∃ U₀ : ℝ, ∀ σ ∈ Icc a b, ∀ t : ℝ, U₀ ≤ |t| → ‖f (σ + t * Complex.I)‖ ≤ ε := by
  have h0 : Tendsto (fun u : ℝ => 1 / 2 * u ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
  have h1 : Tendsto (fun u : ℝ => Real.exp (-(1 / 2 * u ^ 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp h0
  have h2 := h1.const_mul K
  rw [mul_zero] at h2
  refine strip_decay_of_le (T₀ := T₀) h2 fun σ hσ t ht => ?_
  rw [sq_abs, ← neg_mul]
  exact h σ hσ t ht


/-! ## C14 · Gaussian pole

Source: arXiv:2612.25953v1, Section 3, the paragraph "The quadratic term" in the proof of
Theorem 3.1. When the quadratic contour integral is moved from Re s = c > 1 to Re s = 1/2, the
only crossed pole is s = 1, where the integrand behaves like the Gaussian pole term
C_* X D_H(1)² e^((s−1)²/2)/(s−1) split off in C12. This section integrates that term exactly on
vertical lines, so that the remainder can be shifted by the holomorphic strip shift of C13.

Notation: `gaussPole a t` is e^(w²/2)/w at w = a + it (a, t real).

Proved here:

* `integrable_gaussPole`: for a ≠ 0, t ↦ e^((a+it)²/2)/(a+it) is integrable on ℝ, from the
  bound |e^(w²/2)/w| ≤ |a|⁻¹ e^(a²/2) e^(−t²/2).
* `integral_gaussPole_of_pos`: for a > 0, ∫ e^((a+it)²/2)/(a+it) dt = π over ℝ. The proof is
  the one in the roadmap: 1/w = ∫₀^∞ e^(−wy) dy for Re w = a > 0; Fubini on ℝ × (0, ∞), where
  the integrand is bounded by e^(a²/2) e^(−t²/2) e^(−ay); the Gaussian integral in t,
  ∫ e^((a+it)²/2 − (a+it)y) dt = √(2π) e^(−y²/2) (Mathlib's `integral_cexp_quadratic`); and
  ∫₀^∞ √(2π) e^(−y²/2) dy = π (Mathlib's `integral_gaussian_complex_Ioi`).
* `integral_gaussPole_of_neg`: for a < 0 the integral is −π. Oddness in a is used pointwise:
  the integrand at a is minus the complex conjugate of the integrand at −a, so no change of
  variables is needed.
* `integral_gaussPole`: for a ≠ 0 the integral is π · sign(a), with Mathlib's `Real.sign`.
* `integral_gaussPole_sub`: for a < 0 < b the integrals on the lines Re w = b and Re w = a
  differ by 2π.
* `integral_gaussPole_shift`: for σ₁ < 1 < σ₂, the integrals over t of e^((s−1)²/2)/(s−1) on
  s = σ₂ + it and on s = σ₁ + it differ by 2π. With σ₂ = c > 1 and σ₁ = 1/2 this is the
  statement of the roadmap item: the contribution 2π of the simple pole at s = 1 (its residue 1
  times 2πi, measured in dt with ds = i dt).
* `integrable_poleTerm` and `integral_poleTerm_sub`: the same for the pole term of C12
  (`poleTerm X H s` = C_* X D_H(1)² e^((s−1)²/2)/(s−1)): it is integrable on every vertical
  line Re s = σ ≠ 1, and its integrals over Re s = σ₂ > 1 and Re s = σ₁ < 1 differ by
  2π C_* X D_H(1)².

Nothing in the paper needed weakening; any σ₁ < 1 < σ₂ is allowed. Not proved here: the
combination of these integrals with the strip shift (C13) and the residue decomposition (C12)
into the contour shift of the quadratic term (C7).
-/

/-- C14. The Gaussian pole integrand e^(w²/2)/w at w = a + it. -/
def gaussPole (a t : ℝ) : ℂ :=
  Complex.exp (((a : ℂ) + t * Complex.I) ^ 2 / 2) / ((a : ℂ) + t * Complex.I)

/-- C14. The integrand e^(w²/2) e^(−wy) of the Fubini step, at w = a + it. -/
private def gaussKernel (a t y : ℝ) : ℂ :=
  Complex.exp (((a : ℂ) + t * Complex.I) ^ 2 / 2) *
    Complex.exp (-((a : ℂ) + t * Complex.I) * y)

private lemma re_gaussLine (a t : ℝ) : ((a : ℂ) + t * Complex.I).re = a := by simp

private lemma gaussLine_ne_zero {a : ℝ} (ha : a ≠ 0) (t : ℝ) : (a : ℂ) + t * Complex.I ≠ 0 :=
  fun h => ha (by simpa using congrArg Complex.re h)

private lemma norm_gaussExp (a t : ℝ) :
    ‖Complex.exp (((a : ℂ) + t * Complex.I) ^ 2 / 2)‖ =
      Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp only [pow_two, Complex.div_ofNat_re, Complex.mul_re, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  ring

private lemma norm_gaussPole_le {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ‖gaussPole a t‖ ≤ |a|⁻¹ * (Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2)) := by
  have hw : |a| ≤ ‖(a : ℂ) + t * Complex.I‖ := by
    have h := Complex.abs_re_le_norm ((a : ℂ) + t * Complex.I)
    rwa [re_gaussLine] at h
  rw [gaussPole, norm_div, norm_gaussExp, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.mpr ha) hw) (by positivity)

/-- C14. The Gaussian pole integrand is integrable on every vertical line Re w = a ≠ 0. -/
theorem integrable_gaussPole {a : ℝ} (ha : a ≠ 0) : Integrable (gaussPole a) := by
  have hg : Integrable (fun t : ℝ =>
      |a|⁻¹ * (Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2))) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (Real.exp (a ^ 2 / 2))).const_mul |a|⁻¹
  have hc : Continuous (gaussPole a) := by
    have e : gaussPole a = fun t : ℝ =>
        Complex.exp (((a : ℂ) + t * Complex.I) ^ 2 / 2) / ((a : ℂ) + t * Complex.I) := rfl
    rw [e]
    exact Continuous.div₀ (by fun_prop) (by fun_prop) (gaussLine_ne_zero ha)
  exact hg.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall (norm_gaussPole_le ha))

/-- C14. 1/w = ∫₀^∞ e^(−wy) dy for Re w = a > 0, times e^(w²/2). -/
private lemma gaussPole_eq_integral {a : ℝ} (ha : 0 < a) (t : ℝ) :
    gaussPole a t = ∫ y in Ioi (0 : ℝ), gaussKernel a t y := by
  have hre : (-((a : ℂ) + t * Complex.I)).re < 0 := by
    rw [Complex.neg_re, re_gaussLine]
    linarith
  have h := integral_exp_mul_complex_Ioi hre 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h
  unfold gaussKernel
  rw [integral_const_mul, h, gaussPole, neg_div_neg_eq, mul_one_div]

private lemma norm_gaussKernel (a t y : ℝ) :
    ‖gaussKernel a t y‖ =
      Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2) * Real.exp (-a * y) := by
  have h : (-((a : ℂ) + t * Complex.I) * y).re = -a * y := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, re_gaussLine, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [gaussKernel, norm_mul, norm_gaussExp, Complex.norm_exp, h]

private lemma integrable_gaussKernel {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℝ × ℝ => gaussKernel a z.1 z.2)
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioi 0))) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (a ^ 2 / 2) * Real.exp (-(1 / 2) * t ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.exp (a ^ 2 / 2))
  have h2 : Integrable (fun y : ℝ => Real.exp (-a * y)) ((volume : Measure ℝ).restrict (Ioi 0)) :=
    exp_neg_integrableOn_Ioi 0 ha
  have hc : Continuous (fun z : ℝ × ℝ => gaussKernel a z.1 z.2) := by
    unfold gaussKernel
    fun_prop
  refine (h1.mul_prod h2).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  exact (norm_gaussKernel a z.1 z.2).le

/-- C14. The Gaussian integral in t: ∫ e^(w²/2) e^(−wy) dt = √(2π) e^(−y²/2), w = a + it. -/
private lemma integral_gaussKernel (a y : ℝ) :
    ∫ t : ℝ, gaussKernel a t y =
      ((π : ℂ) / (1 / 2)) ^ (1 / 2 : ℂ) * Complex.exp (-(1 / 2) * (y : ℂ) ^ 2) := by
  have h : ∀ t : ℝ, gaussKernel a t y = Complex.exp (-(1 / 2) * (t : ℂ) ^ 2 +
      Complex.I * ((a : ℂ) - y) * t + ((a : ℂ) ^ 2 / 2 - a * y)) := by
    intro t
    rw [gaussKernel, ← Complex.exp_add]
    congr 1
    linear_combination ((t : ℂ) ^ 2 / 2) * Complex.I_sq
  have hb : (-(1 / 2 : ℂ)).re < 0 := by norm_num
  have hI : (Complex.I * ((a : ℂ) - y)) ^ 2 = -((a : ℂ) - y) ^ 2 := by
    rw [mul_pow, Complex.I_sq]
    ring
  simp_rw [h]
  rw [integral_cexp_quadratic hb, neg_neg, hI]
  congr 2
  ring

/-- C14. For a > 0, ∫ e^((a+it)²/2)/(a+it) dt = π. -/
theorem integral_gaussPole_of_pos {a : ℝ} (ha : 0 < a) : ∫ t : ℝ, gaussPole a t = π := by
  have hz : (π : ℂ) / (1 / 2) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by norm_num)
  have hsq : ((π : ℂ) / (1 / 2)) ^ (1 / 2 : ℂ) * ((π : ℂ) / (1 / 2)) ^ (1 / 2 : ℂ) =
      (π : ℂ) / (1 / 2) := by
    rw [← Complex.cpow_add _ _ hz, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.cpow_one]
  have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  calc ∫ t : ℝ, gaussPole a t = ∫ t : ℝ, ∫ y in Ioi (0 : ℝ), gaussKernel a t y :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => gaussPole_eq_integral ha t)
    _ = ∫ y in Ioi (0 : ℝ), ∫ t : ℝ, gaussKernel a t y :=
        integral_integral_swap (f := gaussKernel a) (integrable_gaussKernel ha)
    _ = ∫ y in Ioi (0 : ℝ),
          ((π : ℂ) / (1 / 2)) ^ (1 / 2 : ℂ) * Complex.exp (-(1 / 2) * (y : ℂ) ^ 2) :=
        integral_congr_ae (Filter.Eventually.of_forall fun y => integral_gaussKernel a y)
    _ = ((π : ℂ) / (1 / 2)) ^ (1 / 2 : ℂ) * (((π : ℂ) / (1 / 2)) ^ (1 / 2 : ℂ) / 2) := by
        rw [integral_const_mul, integral_gaussian_complex_Ioi hb]
    _ = π := by
        rw [← mul_div_assoc, hsq]
        ring

/-- C14. The integrand at a is minus the complex conjugate of the integrand at −a. -/
private lemma gaussPole_neg (a t : ℝ) : gaussPole a t = -conj (gaussPole (-a) t) := by
  have e : conj (((-a : ℝ) : ℂ) + (t : ℂ) * Complex.I) = -((a : ℂ) + t * Complex.I) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  unfold gaussPole
  rw [map_div₀, ← Complex.exp_conj, map_div₀, map_pow, e, map_ofNat, neg_sq, div_neg,
    neg_neg]

/-- C14. For a < 0, ∫ e^((a+it)²/2)/(a+it) dt = −π. -/
theorem integral_gaussPole_of_neg {a : ℝ} (ha : a < 0) : ∫ t : ℝ, gaussPole a t = -π := by
  have h : ∫ t : ℝ, gaussPole a t = -conj (∫ t : ℝ, gaussPole (-a) t) := by
    rw [← integral_conj, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => gaussPole_neg a t)
  rw [h, integral_gaussPole_of_pos (neg_pos.mpr ha), Complex.conj_ofReal]

/-- C14. For real a ≠ 0, ∫ e^((a+it)²/2)/(a+it) dt = π · sign(a). -/
theorem integral_gaussPole {a : ℝ} (ha : a ≠ 0) :
    ∫ t : ℝ, gaussPole a t = (π : ℂ) * (Real.sign a : ℂ) := by
  rcases ha.lt_or_gt with h | h
  · rw [integral_gaussPole_of_neg h, Real.sign_of_neg h]
    simp
  · rw [integral_gaussPole_of_pos h, Real.sign_of_pos h]
    simp

/-- C14. For a < 0 < b the Gaussian pole integrals on Re w = b and Re w = a differ by 2π. -/
theorem integral_gaussPole_sub {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    (∫ t : ℝ, gaussPole b t) - ∫ t : ℝ, gaussPole a t = 2 * π := by
  rw [integral_gaussPole_of_pos hb, integral_gaussPole_of_neg ha]
  ring

private lemma shift_gaussLine (σ t : ℝ) :
    (σ : ℂ) + t * Complex.I - 1 = ((σ - 1 : ℝ) : ℂ) + t * Complex.I := by
  push_cast
  ring

/-- C14. For σ₁ < 1 < σ₂ the line integrals of e^((s−1)²/2)/(s−1) on Re s = σ₂ and Re s = σ₁
differ by 2π, the contribution of the simple pole at s = 1. -/
theorem integral_gaussPole_shift {σ₁ σ₂ : ℝ} (h₁ : σ₁ < 1) (h₂ : 1 < σ₂) :
    (∫ t : ℝ, Complex.exp (((σ₂ : ℂ) + t * Complex.I - 1) ^ 2 / 2) /
        ((σ₂ : ℂ) + t * Complex.I - 1)) -
      ∫ t : ℝ, Complex.exp (((σ₁ : ℂ) + t * Complex.I - 1) ^ 2 / 2) /
        ((σ₁ : ℂ) + t * Complex.I - 1) = 2 * π := by
  simp_rw [shift_gaussLine]
  exact integral_gaussPole_sub (a := σ₁ - 1) (b := σ₂ - 1) (by linarith) (by linarith)

private lemma poleTerm_line (X : ℝ) (H : ℕ) (σ t : ℝ) :
    poleTerm X H ((σ : ℂ) + t * Complex.I) =
      ((residueConst : ℂ) * X * mobiusPoly H 1 ^ 2) * gaussPole (σ - 1) t := by
  rw [poleTerm, gaussPole, shift_gaussLine, mul_div_assoc]

/-- C14. The pole term of C12 is integrable on every vertical line Re s = σ ≠ 1. -/
theorem integrable_poleTerm (X : ℝ) (H : ℕ) {σ : ℝ} (hσ : σ ≠ 1) :
    Integrable (fun t : ℝ => poleTerm X H ((σ : ℂ) + t * Complex.I)) := by
  simp_rw [poleTerm_line]
  exact (integrable_gaussPole (sub_ne_zero.mpr hσ)).const_mul _

/-- C14. The pole term integrals over Re s = σ₂ > 1 and Re s = σ₁ < 1 differ by
2π C_* X D_H(1)². -/
theorem integral_poleTerm_sub (X : ℝ) (H : ℕ) {σ₁ σ₂ : ℝ} (h₁ : σ₁ < 1) (h₂ : 1 < σ₂) :
    (∫ t : ℝ, poleTerm X H ((σ₂ : ℂ) + t * Complex.I)) -
      ∫ t : ℝ, poleTerm X H ((σ₁ : ℂ) + t * Complex.I) =
      2 * π * ((residueConst : ℂ) * X * mobiusPoly H 1 ^ 2) := by
  simp_rw [poleTerm_line, integral_const_mul]
  rw [← mul_sub, integral_gaussPole_sub (a := σ₁ - 1) (b := σ₂ - 1) (by linarith) (by linarith)]
  ring

end

end Farey
