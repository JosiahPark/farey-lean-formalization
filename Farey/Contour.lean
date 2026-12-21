import Farey.Mellin
import Farey.Strip
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds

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

Not proved here: the contour shift from Re s = c > 1 to Re s = 1/2 itself, the residue
C_* X D_H(1)² at s = 1 and the vanishing of the horizontal sides (items C12–C14 and C7).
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

end

end Farey
