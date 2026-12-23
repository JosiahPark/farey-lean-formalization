import Farey.InertPrimes
import Farey.Gaussian
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# E10, E11, E8 · The Perron identity: (6.7), the character expansion (6.6) and their combination

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. Writing L_D(s) for the
Dirichlet series of the nonnegative coefficients of (6.1), the paper states the absolutely
convergent smoothed Perron inversion

  (6.7)  S_D(y) = (2πi)⁻¹ ∫_{(2)} L_D(s) y^(s−1)/(s(s−1)) ds   (y ≥ 1),

since the inverse Mellin kernel of 1/(s(s−1)) is (x − 1)_+, which vanishes at x = 1.

This file proves:

* `mellin_inertCut`: the kernel g(v) = max(0, v⁻¹ − 1), equal to v⁻¹ − 1 on (0, 1] and to 0 for
  v ≥ 1, has Mellin transform ∫₀¹ v^(s−1)(v⁻¹ − 1) dv = 1/(s(s−1)) for Re s > 1, with absolute
  convergence (Mathlib's `hasMellin_cpow_Ioc` and `hasMellin_one_Ioc`).
* `integrable_cpow_div_mul_sub_one`: for v > 0 and c > 1, t ↦ v^(−s)/(s(s−1)) is integrable on
  the line s = c + it; its norm is at most v^(−c)/((c − 1)² + t²).
* `inertCut_eq_contour` (Mathlib's Mellin inversion theorem `mellinInv_mellin_eq`; g is
  continuous on (0, ∞)) and `max_sub_one_eq_contour`: for x > 0 and c > 1,
  (x − 1)_+ = (2π)⁻¹ ∫ x^s/(s(s−1)) dt on s = c + it. This is the paper's kernel statement; at
  x = 1 both sides vanish, so integer endpoints need no separate treatment.
* `weightedSum_eq_contour`: for real coefficients a with ∑ |a(m)| m^(−c) < ∞ (Mathlib's
  `LSeriesSummable`) and c > 1, and for every y > 0,
  ∑_{1 ≤ m ≤ y} a(m)(m⁻¹ − y⁻¹) = (2π)⁻¹ ∫ L(a, s) y^(s−1)/(s(s−1)) dt on s = c + it.
  The series is integrated term by term; the interchange is justified by
  ∑_m ∫ |a(m) m^(−s) y^(s−1)/(s(s−1))| dt ≤ y^(c−1) ∑_m |a(m)| m^(−c) ∫ dt/((c − 1)² + t²) < ∞.
  `integrable_weightedSum_integrand`: the integrand is absolutely integrable on the line.
* `inertLSeries q D s` is L_D(s) = ∑_{m ≥ 1} a(m) m^(−s) for the coefficients `inertCoeff q D` of
  (6.1) (item E6); `lseriesSummable_inertCoeff`: it converges absolutely for Re s > 1, since
  0 ≤ a(m) ≤ 2Λ(m); `inertSum_eq_contour` is (6.7) on Re s = 2,
  S_D(y) = (2π)⁻¹ ∫ L_D(2 + it) y^(1+it)/((2 + it)(1 + it)) dt for every y > 0, and
  `integrable_inertSum_integrand` gives its absolute convergence.

The paper writes (2πi)⁻¹ ∫_{(2)} … ds; with s = 2 + it and ds = i dt this is the integral
(2π)⁻¹ ∫ … dt used here. The paper takes y ≥ 1; the identity holds for every y > 0 (for y < 1 the
sum S_D(y) is empty). The identity holds for every modulus q and every D; nothing here uses that
D is prime or that D ∤ q.

The last part of the file (item E11) proves the character expansion stated before (6.7),

  (6.6)  L_D(s) = φ(q)⁻¹ ∑_{ψ mod q} [−L′/L(s, ψ) + L′/L(s, ψχ_D)]   (Re s > 1),

with Mathlib's Dirichlet characters and their L-functions `DirichletCharacter.LFunction`:

* `inertChar D` is χ_D, the quadratic character of ZMod D for a prime D (`[Fact D.Prime]`), with
  complex values; `inertChar_apply`: χ_D(m) is the Legendre symbol (m/D), which the coefficients
  `inertCoeff` of (6.1) write as the Jacobi symbol `jacobiSym m D`.
* `inertTwist D ψ` is ψχ_D for a character ψ modulo q: the product of ψ and χ_D, both lifted to
  the modulus qD (Mathlib's `DirichletCharacter.changeLevel`). This character is in general
  imprimitive; `inertTwist_apply`: its value at every natural number m is exactly ψ(m)χ_D(m)
  (both sides vanish when m is not coprime to qD), so the identity below is exact also at the
  powers of D and of the primes dividing q.
* `inertCoeff_eq_sum_characters`: for q ≥ 1, a(m) = φ(q)⁻¹ ∑_ψ (ψ(m) − ψχ_D(m)) Λ(m), by Mathlib's
  orthogonality relation ∑_ψ ψ(m) = φ(q)·1_{m ≡ 1 (mod q)} (`DirichletCharacter.sum_characters_eq`).
* `inertLSeries_eq_logDeriv`: (6.6) for q ≥ 1, a prime D and Re s > 1, by Mathlib's
  L-series of Λ twisted by a character, ∑ χ(m)Λ(m) m^(−s) = −L′/L(s, χ)
  (`DirichletCharacter.LSeries_twist_vonMangoldt_eq`), applied to ψ and to ψχ_D.

The expansion holds for every q ≥ 1 and every prime D; it does not use D ∤ q (the paper's
D ≡ 9239 (mod 18480) gives D ∤ q, which matters only for the pole structure in item E9).

The final part of the file (item E8) combines the two: the Perron identity (6.7) with L_D(s)
written by (6.6) on the line Re s = 2, and the same identity split into one absolutely convergent
contour integral for each L-function, the form in which each contour is shifted in item E9.

* `integrable_LSeries_contour_integrand`: for complex coefficients f with ∑ |f(m)| m^(−c) < ∞,
  c > 1 and y > 0, t ↦ L(f, s) y^(s−1)/(s(s−1)) is integrable on s = c + it (the complex-valued
  form of `integrable_weightedSum_integrand`).
* `neg_logDeriv_LFunction_eq`: −L′/L(s, χ) = ∑ χ(m)Λ(m) m^(−s) for a character χ modulo N ≥ 1 and
  Re s > 1, with Mathlib's `DirichletCharacter.LFunction`;
  `integrable_logDeriv_contour_integrand`: t ↦ −L′/L(s, χ) y^(s−1)/(s(s−1)) is integrable on
  s = c + it for c > 1 and y > 0.
* `inertSum_eq_contour_logDeriv`: for q ≥ 1, a prime D and every y > 0,
  S_D(y) = (2π)⁻¹ ∫ φ(q)⁻¹ ∑_ψ [−L′/L(s, ψ) + L′/L(s, ψχ_D)] y^(s−1)/(s(s−1)) dt on s = 2 + it;
  `integrable_inertSum_logDeriv_integrand`: this integrand is absolutely integrable.
* `inertSum_eq_sum_character_contours`: for q ≥ 1, a prime D and y > 0,
  S_D(y) = φ(q)⁻¹ ∑_ψ [I(ψ) − I(ψχ_D)] with I(χ) = (2π)⁻¹ ∫ −L′/L(s, χ) y^(s−1)/(s(s−1)) dt on
  s = 2 + it, each integral absolutely convergent.

As in E10, the integrals are written (2π)⁻¹ ∫ … dt on s = 2 + it rather than (2πi)⁻¹ ∫_{(2)} … ds,
and the identities hold for every y > 0 (the paper takes y ≥ 1). Nothing here assumes GRH or
D ∤ q.

Not proved here: the contour shift to Re s = 1/4 and the zero sum (6.8) under Dirichlet GRH
(item E9), which needs the local formula for L′/L and the unit-height zero count for Dirichlet
L-functions. Nothing in the paper was contradicted or weakened.
-/

namespace Farey
noncomputable section

open MeasureTheory Filter

/-! ### The kernel and its Mellin transform -/

/-- E10. The Perron kernel of (6.7) in Mellin form: max(0, v⁻¹ − 1), equal to v⁻¹ − 1 on (0, 1]
and to 0 for v ≥ 1. Its Mellin transform is 1/(s(s−1)). -/
def inertCut (v : ℝ) : ℝ := max 0 (v⁻¹ - 1)

private lemma inertCut_eq_indicator {t : ℝ} (ht : 0 < t) :
    ((inertCut t : ℝ) : ℂ) =
      Set.indicator (Set.Ioc 0 1) (fun u : ℝ => (u : ℂ) ^ (-1 : ℂ)) t -
        Set.indicator (Set.Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) t := by
  rcases le_or_gt t 1 with h | h
  · have hm : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht, h⟩
    rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Complex.cpow_neg_one, inertCut,
      max_eq_right (sub_nonneg.mpr ((one_le_inv₀ ht).mpr h)), Complex.ofReal_sub,
      Complex.ofReal_inv, Complex.ofReal_one]
  · have hm : t ∉ Set.Ioc (0 : ℝ) 1 := fun hm => (not_le.mpr h) hm.2
    rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, inertCut,
      max_eq_left (sub_nonpos.mpr (inv_lt_one_of_one_lt₀ h).le)]
    simp

/-- E10. The Mellin pair ∫₀¹ v^(s−1)(v⁻¹ − 1) dv = 1/(s(s−1)) for Re s > 1, with absolute
convergence. -/
theorem mellin_inertCut {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (fun v : ℝ => ((inertCut v : ℝ) : ℂ)) s ∧
      mellin (fun v : ℝ => ((inertCut v : ℝ) : ℂ)) s = 1 / (s * (s - 1)) := by
  have h1 := hasMellin_cpow_Ioc (-1 : ℂ) (s := s) (by
    rw [Complex.neg_re, Complex.one_re]
    linarith)
  have h2 := hasMellin_one_Ioc (s := s) (by linarith)
  have h := hasMellin_sub h1.1 h2.1
  have hEq : Set.EqOn
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • (Set.indicator (Set.Ioc 0 1)
        (fun u : ℝ => (u : ℂ) ^ (-1 : ℂ)) t - Set.indicator (Set.Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) t))
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((inertCut t : ℝ) : ℂ)) (Set.Ioi 0) := by
    intro t ht
    simp only [inertCut_eq_indicator (Set.mem_Ioi.mp ht)]
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    have h0' := congrArg Complex.re h0
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at h0'
    linarith
  refine ⟨IntegrableOn.congr_fun h.1 hEq measurableSet_Ioi, ?_⟩
  calc mellin (fun v : ℝ => ((inertCut v : ℝ) : ℂ)) s
      = mellin (fun t : ℝ => Set.indicator (Set.Ioc 0 1) (fun u : ℝ => (u : ℂ) ^ (-1 : ℂ)) t -
          Set.indicator (Set.Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) t) s :=
        (setIntegral_congr_fun measurableSet_Ioi hEq).symm
    _ = 1 / (s + -1) - 1 / s := h.2.trans (by rw [h1.2, h2.2])
    _ = 1 / (s * (s - 1)) := by
        rw [← sub_eq_add_neg, div_sub_div _ _ hs1 hs0]
        ring

private lemma inert_point_re (c t : ℝ) : (contourPoint c t).re = c := by
  simp [contourPoint]

private lemma inert_denom_ne_zero {c : ℝ} (hc : 1 < c) (t : ℝ) :
    contourPoint c t * (contourPoint c t - 1) ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have h' := congrArg Complex.re h
    rw [inert_point_re, Complex.zero_re] at h'
    linarith
  · have h' := congrArg Complex.re h
    rw [Complex.sub_re, inert_point_re, Complex.one_re, Complex.zero_re] at h'
    linarith

private lemma integrable_inv_sub_one_sq_add_sq {c : ℝ} (hc : 1 < c) :
    Integrable (fun t : ℝ => ((c - 1) ^ 2 + t ^ 2)⁻¹) := by
  have hc' : 0 < c - 1 := by linarith
  refine ((integrable_inv_one_add_sq.comp_div hc'.ne').const_mul ((c - 1) ^ 2)⁻¹).congr
    (ae_of_all _ fun t => ?_)
  show ((c - 1) ^ 2)⁻¹ * (1 + (t / (c - 1)) ^ 2)⁻¹ = ((c - 1) ^ 2 + t ^ 2)⁻¹
  rw [← mul_inv, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hc'.ne')]

private lemma norm_inv_mul_sub_one_le {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖(contourPoint c t * (contourPoint c t - 1))⁻¹‖ ≤ ((c - 1) ^ 2 + t ^ 2)⁻¹ := by
  have h1 : ‖contourPoint c t - 1‖ ^ 2 = (c - 1) ^ 2 + t ^ 2 := by
    have hw : contourPoint c t - 1 = ((c - 1 : ℝ) : ℂ) + t * Complex.I := by
      rw [contourPoint]
      push_cast
      ring
    rw [Complex.sq_norm, hw, Complex.normSq_add_mul_I]
  have h2 : ‖contourPoint c t‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, contourPoint, Complex.normSq_add_mul_I]
  have hpos : 0 < (c - 1) ^ 2 + t ^ 2 :=
    add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2) (sq_nonneg t)
  have hle : ‖contourPoint c t - 1‖ ≤ ‖contourPoint c t‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by
      rw [h1, h2]
      nlinarith)
  rw [norm_inv, norm_mul]
  apply inv_anti₀ hpos
  rw [← h1, sq]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma continuous_inert_point (c : ℝ) : Continuous (fun t : ℝ => contourPoint c t) := by
  unfold contourPoint
  fun_prop

/-- E10. For v > 0 and c > 1, t ↦ v^(−s)/(s(s−1)) is integrable on the line s = c + it. -/
theorem integrable_cpow_div_mul_sub_one {v c : ℝ} (hv : 0 < v) (hc : 1 < c) :
    Integrable (fun t : ℝ => (v : ℂ) ^ (-contourPoint c t) /
      (contourPoint c t * (contourPoint c t - 1))) := by
  have hp := continuous_inert_point c
  have hcont : Continuous (fun t : ℝ => (v : ℂ) ^ (-contourPoint c t) /
      (contourPoint c t * (contourPoint c t - 1))) :=
    Continuous.div₀ (hp.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hv.ne')))
      (hp.mul (hp.sub continuous_const)) (inert_denom_ne_zero hc)
  have hnorm (t : ℝ) : ‖(v : ℂ) ^ (-contourPoint c t) /
      (contourPoint c t * (contourPoint c t - 1))‖ ≤ v ^ (-c) * ((c - 1) ^ 2 + t ^ 2)⁻¹ := by
    rw [div_eq_mul_inv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.neg_re,
      inert_point_re]
    exact mul_le_mul_of_nonneg_left (norm_inv_mul_sub_one_le hc t) (by positivity)
  exact ((integrable_inv_sub_one_sq_add_sq hc).const_mul (v ^ (-c))).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall hnorm)

private lemma continuousAt_inertCut {v : ℝ} (hv : 0 < v) :
    ContinuousAt (fun u : ℝ => ((inertCut u : ℝ) : ℂ)) v := by
  have h : ContinuousAt (fun u : ℝ => max 0 (u⁻¹ - 1)) v :=
    continuousAt_const.max ((continuousAt_id.inv₀ hv.ne').sub continuousAt_const)
  exact Complex.continuous_ofReal.continuousAt.comp h

private lemma verticalIntegrable_inertCut {c : ℝ} (hc : 1 < c) :
    Complex.VerticalIntegrable (mellin (fun u : ℝ => ((inertCut u : ℝ) : ℂ))) c := by
  have h : Integrable (fun t : ℝ =>
      mellin (fun u : ℝ => ((inertCut u : ℝ) : ℂ)) ((c : ℂ) + t * Complex.I)) := by
    refine (integrable_cpow_div_mul_sub_one one_pos hc).congr (ae_of_all _ fun t => ?_)
    have hs : 1 < (contourPoint c t).re := by rw [inert_point_re]; exact hc
    show ((1 : ℝ) : ℂ) ^ (-contourPoint c t) / (contourPoint c t * (contourPoint c t - 1)) =
      mellin (fun u : ℝ => ((inertCut u : ℝ) : ℂ)) (contourPoint c t)
    rw [(mellin_inertCut hs).2, Complex.ofReal_one, Complex.one_cpow]
  exact h

/-- E10. Mellin inversion of the kernel: for v > 0 and c > 1,
max(0, v⁻¹ − 1) = (2π)⁻¹ ∫ v^(−s)/(s(s−1)) dt on s = c + it. -/
theorem inertCut_eq_contour {v c : ℝ} (hv : 0 < v) (hc : 1 < c) :
    ((inertCut v : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      (v : ℂ) ^ (-contourPoint c t) / (contourPoint c t * (contourPoint c t - 1)) := by
  have hc' : 1 < ((c : ℂ)).re := by rw [Complex.ofReal_re]; exact hc
  have h := mellinInv_mellin_eq c (fun u : ℝ => ((inertCut u : ℝ) : ℂ)) hv
    (mellin_inertCut hc').1 (verticalIntegrable_inertCut hc) (continuousAt_inertCut hv)
  have hI : (∫ t : ℝ, (v : ℂ) ^ (-contourPoint c t) /
      (contourPoint c t * (contourPoint c t - 1))) =
      ∫ t : ℝ, (v : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
        mellin (fun u : ℝ => ((inertCut u : ℝ) : ℂ)) ((c : ℂ) + t * Complex.I) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have hs : 1 < (contourPoint c t).re := by rw [inert_point_re]; exact hc
    show (v : ℂ) ^ (-contourPoint c t) / (contourPoint c t * (contourPoint c t - 1)) =
      (v : ℂ) ^ (-contourPoint c t) *
        mellin (fun u : ℝ => ((inertCut u : ℝ) : ℂ)) (contourPoint c t)
    rw [(mellin_inertCut hs).2]
    ring
  have hk : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by
    rw [one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hI, ← hk]
  exact h.symm

private lemma inert_cpow_ratio {y X : ℝ} (hy : 0 < y) (hX : 0 < X) (s : ℂ) :
    (X : ℂ) ^ s / (y : ℂ) ^ s = ((y / X : ℝ) : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hy hX).ne'),
    ← Complex.ofReal_log hX.le, ← Complex.ofReal_log hy.le,
    ← Complex.ofReal_log (div_pos hy hX).le, Real.log_div hy.ne' hX.ne', ← Complex.exp_sub,
    Complex.ofReal_sub]
  congr 1
  ring

/-- E10. The kernel of (6.7): for x > 0 and c > 1, (x − 1)_+ = (2π)⁻¹ ∫ x^s/(s(s−1)) dt on
s = c + it. -/
theorem max_sub_one_eq_contour {x c : ℝ} (hx : 0 < x) (hc : 1 < c) :
    ((max 0 (x - 1) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      (x : ℂ) ^ contourPoint c t / (contourPoint c t * (contourPoint c t - 1)) := by
  have h := inertCut_eq_contour (one_div_pos.mpr hx) hc
  have hcut : inertCut (1 / x) = max 0 (x - 1) := by rw [inertCut, one_div, inv_inv]
  rw [hcut] at h
  rw [h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  show ((1 / x : ℝ) : ℂ) ^ (-contourPoint c t) / (contourPoint c t * (contourPoint c t - 1)) =
    (x : ℂ) ^ contourPoint c t / (contourPoint c t * (contourPoint c t - 1))
  rw [← inert_cpow_ratio one_pos hx, Complex.ofReal_one, Complex.one_cpow, div_one]

/-! ### Termwise integration -/

/-- The m-th term a(m) m^(−s) y^(s−1)/(s(s−1)) of the Perron integrand on s = c + it. -/
private def inertPerronTerm (a : ℕ → ℝ) (y c : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  LSeries.term (fun m : ℕ => (a m : ℂ)) (contourPoint c t) m *
    ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1)))

private lemma perronTerm_eq {a : ℕ → ℝ} {y : ℝ} (hy : 0 < y) (c : ℝ) {m : ℕ} (hm : m ≠ 0)
    (t : ℝ) : inertPerronTerm a y c m t = ((a m : ℂ) * (y : ℂ)⁻¹) *
      ((((m : ℝ) / y : ℝ) : ℂ) ^ (-contourPoint c t) /
        (contourPoint c t * (contourPoint c t - 1))) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [← inert_cpow_ratio hm' hy, Complex.ofReal_natCast, inertPerronTerm,
    LSeries.term_of_ne_zero hm, Complex.cpow_sub _ _ hy0, Complex.cpow_one]
  ring

private lemma continuous_term_contour (f : ℕ → ℂ) (c : ℝ) (m : ℕ) :
    Continuous (fun t : ℝ => LSeries.term f (contourPoint c t) m) := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact continuous_const.congr fun t => (LSeries.term_zero f (contourPoint c t)).symm
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    exact (Continuous.div₀ continuous_const
      ((continuous_inert_point c).const_cpow (Or.inl hm0))
      (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl hm0))).congr
        fun t => (LSeries.term_of_ne_zero hm f (contourPoint c t)).symm

/-- E10. The integrand L(a, s) y^(s−1)/(s(s−1)) of the Perron identity is absolutely integrable on
the line s = c + it when c > 1 and ∑ |a(m)| m^(−c) < ∞. -/
theorem integrable_weightedSum_integrand {a : ℕ → ℝ} {c y : ℝ} (hc : 1 < c) (hy : 0 < y)
    (ha : LSeriesSummable (fun m : ℕ => (a m : ℂ)) c) :
    Integrable (fun t : ℝ => LSeries (fun m : ℕ => (a m : ℂ)) (contourPoint c t) *
      ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1)))) := by
  set f : ℕ → ℂ := fun m => (a m : ℂ)
  have hs : Summable (fun m => ‖LSeries.term f c m‖) := summable_norm_iff.mpr ha
  have hnorm (m : ℕ) (t : ℝ) :
      ‖LSeries.term f (contourPoint c t) m‖ = ‖LSeries.term f c m‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, inert_point_re, Complex.ofReal_re]
  have hp := continuous_inert_point c
  have hL : Continuous (fun t : ℝ => LSeries f (contourPoint c t)) :=
    continuous_tsum (fun m => continuous_term_contour f c m) hs (fun m t => (hnorm m t).le)
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hcont : Continuous (fun t : ℝ => LSeries f (contourPoint c t) *
      ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1)))) :=
    hL.mul (Continuous.div₀ ((hp.sub continuous_const).const_cpow (Or.inl hy0))
      (hp.mul (hp.sub continuous_const)) (inert_denom_ne_zero hc))
  have hbound (t : ℝ) : ‖LSeries f (contourPoint c t) *
      ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1)))‖ ≤
      ((∑' m, ‖LSeries.term f c m‖) * y ^ (c - 1)) * ((c - 1) ^ 2 + t ^ 2)⁻¹ := by
    have h1 : ‖LSeries f (contourPoint c t)‖ ≤ ∑' m, ‖LSeries.term f c m‖ := by
      have h := norm_tsum_le_tsum_norm (f := fun m => LSeries.term f (contourPoint c t) m)
        (hs.congr fun m => (hnorm m t).symm)
      simp only [hnorm] at h
      exact h
    have h2 : ‖(y : ℂ) ^ (contourPoint c t - 1)‖ = y ^ (c - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, inert_point_re,
        Complex.one_re]
    rw [norm_mul, div_eq_mul_inv, norm_mul, h2, mul_assoc]
    exact mul_le_mul h1
      (mul_le_mul_of_nonneg_left (norm_inv_mul_sub_one_le hc t) (by positivity))
      (by positivity) (tsum_nonneg fun m => norm_nonneg _)
  exact ((integrable_inv_sub_one_sq_add_sq hc).const_mul
    ((∑' m, ‖LSeries.term f c m‖) * y ^ (c - 1))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

private lemma inertCut_mem {y : ℝ} (hy : 0 < y) {m : ℕ} (h1 : 1 ≤ m) (h2 : (m : ℝ) ≤ y) :
    y⁻¹ * inertCut ((m : ℝ) / y) = (m : ℝ)⁻¹ - y⁻¹ := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hq : (m : ℝ) / y ≤ 1 := (div_le_one hy).mpr h2
  have hq0 : 0 < (m : ℝ) / y := div_pos hm' hy
  rw [inertCut, max_eq_right (sub_nonneg.mpr ((one_le_inv₀ hq0).mpr hq)), inv_div, mul_sub,
    mul_one, ← mul_div_assoc, inv_mul_cancel₀ hy.ne', one_div]

private lemma inertCut_gt {y : ℝ} (hy : 0 < y) {m : ℕ} (h : y < m) :
    inertCut ((m : ℝ) / y) = 0 := by
  have hq : 1 < (m : ℝ) / y := (one_lt_div hy).mpr h
  rw [inertCut, max_eq_left (sub_nonpos.mpr (inv_lt_one_of_one_lt₀ hq).le)]

private lemma inertCut_zero : inertCut 0 = 0 := by
  rw [inertCut, inv_zero, zero_sub, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0)]

/-- E10. The smoothed Perron identity: for real coefficients a with ∑ |a(m)| m^(−c) < ∞, c > 1
and y > 0, ∑_{1 ≤ m ≤ y} a(m)(m⁻¹ − y⁻¹) = (2π)⁻¹ ∫ L(a, s) y^(s−1)/(s(s−1)) dt on
s = c + it. -/
theorem weightedSum_eq_contour {a : ℕ → ℝ} {c y : ℝ} (hc : 1 < c) (hy : 0 < y)
    (ha : LSeriesSummable (fun m : ℕ => (a m : ℂ)) c) :
    (weightedSum a y : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      LSeries (fun m : ℕ => (a m : ℂ)) (contourPoint c t) *
        ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1))) := by
  have hint (m : ℕ) : Integrable (inertPerronTerm a y c m) := by
    rcases eq_or_ne m 0 with rfl | hm
    · have h0 : inertPerronTerm a y c 0 = fun _ => (0 : ℂ) := funext fun t => by simp [inertPerronTerm]
      rw [h0]
      exact integrable_zero _ _ _
    · have hv : (0 : ℝ) < (m : ℝ) / y := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) hy
      exact ((integrable_cpow_div_mul_sub_one hv hc).const_mul ((a m : ℂ) * (y : ℂ)⁻¹)).congr
        (ae_of_all _ fun t => (perronTerm_eq hy c hm t).symm)
  have hbound (m : ℕ) (t : ℝ) : ‖inertPerronTerm a y c m t‖ ≤
      (y ^ (c - 1) * ‖LSeries.term (fun m : ℕ => (a m : ℂ)) c m‖) *
        ((c - 1) ^ 2 + t ^ 2)⁻¹ := by
    have h1 : ‖LSeries.term (fun m : ℕ => (a m : ℂ)) (contourPoint c t) m‖ =
        ‖LSeries.term (fun m : ℕ => (a m : ℂ)) c m‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, inert_point_re, Complex.ofReal_re]
    have h2 : ‖(y : ℂ) ^ (contourPoint c t - 1)‖ = y ^ (c - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, inert_point_re,
        Complex.one_re]
    rw [inertPerronTerm, norm_mul, h1, div_eq_mul_inv, norm_mul, h2]
    calc ‖LSeries.term (fun m : ℕ => (a m : ℂ)) c m‖ *
          (y ^ (c - 1) * ‖(contourPoint c t * (contourPoint c t - 1))⁻¹‖)
        ≤ ‖LSeries.term (fun m : ℕ => (a m : ℂ)) c m‖ *
          (y ^ (c - 1) * ((c - 1) ^ 2 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_inv_mul_sub_one_le hc t) (by positivity))
            (norm_nonneg _)
      _ = (y ^ (c - 1) * ‖LSeries.term (fun m : ℕ => (a m : ℂ)) c m‖) *
            ((c - 1) ^ 2 + t ^ 2)⁻¹ := by ring
  have hg := integrable_inv_sub_one_sq_add_sq hc
  have hs : Summable (fun m => ‖LSeries.term (fun m : ℕ => (a m : ℂ)) c m‖) :=
    summable_norm_iff.mpr ha
  have hsum : Summable (fun m => ∫ t, ‖inertPerronTerm a y c m t‖) := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun t => norm_nonneg _)
      (fun m => ?_) ((hs.mul_left (y ^ (c - 1))).mul_right (∫ t : ℝ, ((c - 1) ^ 2 + t ^ 2)⁻¹))
    calc (∫ t, ‖inertPerronTerm a y c m t‖)
        ≤ ∫ t, (y ^ (c - 1) * ‖LSeries.term (fun m : ℕ => (a m : ℂ)) c m‖) *
            ((c - 1) ^ 2 + t ^ 2)⁻¹ :=
          integral_mono (hint m).norm (hg.const_mul _) (hbound m)
      _ = _ := integral_const_mul _ _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have htsum (t : ℝ) : ∑' m, inertPerronTerm a y c m t =
      LSeries (fun m : ℕ => (a m : ℂ)) (contourPoint c t) *
        ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1))) := by
    simp only [inertPerronTerm]
    exact tsum_mul_right
  simp_rw [htsum] at hS
  have hterm (m : ℕ) : (2 * Real.pi : ℂ)⁻¹ * ∫ t, inertPerronTerm a y c m t =
      (a m : ℂ) * ((y⁻¹ * inertCut ((m : ℝ) / y) : ℝ) : ℂ) := by
    rcases eq_or_ne m 0 with rfl | hm
    · rw [Nat.cast_zero, zero_div, inertCut_zero, mul_zero, Complex.ofReal_zero, mul_zero]
      simp [inertPerronTerm]
    · have hv : (0 : ℝ) < (m : ℝ) / y := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) hy
      simp only [perronTerm_eq hy c hm]
      rw [integral_const_mul, Complex.ofReal_mul, inertCut_eq_contour hv hc, Complex.ofReal_inv]
      ring
  have hS' := hS.mul_left (2 * Real.pi : ℂ)⁻¹
  simp only [hterm] at hS'
  have hzero : ∀ m ∉ Finset.Icc 1 ⌊y⌋₊,
      (a m : ℂ) * ((y⁻¹ * inertCut ((m : ℝ) / y) : ℝ) : ℂ) = 0 := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.cast_zero, zero_div, inertCut_zero, mul_zero, Complex.ofReal_zero, mul_zero]
    · have hym : y < m := by
        have hnot : ¬ m ≤ ⌊y⌋₊ := fun h =>
          hm (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, h⟩)
        exact Nat.lt_of_floor_lt (not_le.mp hnot)
      rw [inertCut_gt hy hym, mul_zero, Complex.ofReal_zero, mul_zero]
  have hfin : HasSum (fun m : ℕ => (a m : ℂ) * ((y⁻¹ * inertCut ((m : ℝ) / y) : ℝ) : ℂ))
      (∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (a m : ℂ) * ((y⁻¹ * inertCut ((m : ℝ) / y) : ℝ) : ℂ)) :=
    hasSum_sum_of_ne_finset_zero hzero
  have hsumeq : (weightedSum a y : ℂ) =
      ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (a m : ℂ) * ((y⁻¹ * inertCut ((m : ℝ) / y) : ℝ) : ℂ) := by
    rw [weightedSum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    have hmy : (m : ℝ) ≤ y := (Nat.le_floor_iff hy.le).mp h2
    rw [inertCut_mem hy h1 hmy, Complex.ofReal_mul]
  rw [hsumeq]
  exact hfin.unique hS'

/-! ### The inert-prime series L_D and (6.7) -/

/-- E10. L_D(s) = ∑_{m ≥ 1} a(m) m^(−s), the Dirichlet series of the coefficients of (6.1). -/
def inertLSeries (q D : ℕ) (s : ℂ) : ℂ := LSeries (fun m : ℕ => (inertCoeff q D m : ℂ)) s

/-- E10. The Dirichlet series L_D(s) converges absolutely for Re s > 1, since 0 ≤ a(m) ≤ 2Λ(m). -/
theorem lseriesSummable_inertCoeff (q D : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun m : ℕ => (inertCoeff q D m : ℂ)) s := by
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt hs
  rw [LSeriesSummable, ← summable_norm_iff] at hΛ ⊢
  refine (hΛ.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (inertCoeff_nonneg q D n),
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc']
    exact div_le_div_of_nonneg_right (inertCoeff_le q D n) (by positivity)

/-- E10. (6.7): for every y > 0, S_D(y) = (2π)⁻¹ ∫ L_D(2 + it) y^(1+it)/((2 + it)(1 + it)) dt,
the paper's (2πi)⁻¹ ∫_{(2)} L_D(s) y^(s−1)/(s(s−1)) ds. -/
theorem inertSum_eq_contour (q D : ℕ) {y : ℝ} (hy : 0 < y) :
    (inertSum q D y : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      inertLSeries q D (contourPoint 2 t) *
        ((y : ℂ) ^ (contourPoint 2 t - 1) / (contourPoint 2 t * (contourPoint 2 t - 1))) := by
  have hs : 1 < ((2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact one_lt_two
  exact weightedSum_eq_contour (a := inertCoeff q D) one_lt_two hy
    (lseriesSummable_inertCoeff q D hs)

/-- E10. The integral in (6.7) converges absolutely. -/
theorem integrable_inertSum_integrand (q D : ℕ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => inertLSeries q D (contourPoint 2 t) *
      ((y : ℂ) ^ (contourPoint 2 t - 1) / (contourPoint 2 t * (contourPoint 2 t - 1)))) := by
  have hs : 1 < ((2 : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact one_lt_two
  exact integrable_weightedSum_integrand (a := inertCoeff q D) one_lt_two hy
    (lseriesSummable_inertCoeff q D hs)

/-! ### The character expansion (6.6) -/

section CharacterExpansion

open scoped LSeries.notation ArithmeticFunction.vonMangoldt

/-- E11. χ_D, the quadratic character modulo the prime D with complex values. Its value at m is
the Legendre symbol (m/D) (`inertChar_apply`). -/
def inertChar (D : ℕ) [Fact D.Prime] : DirichletCharacter ℂ D :=
  (quadraticChar (ZMod D)).ringHomComp (Int.castRingHom ℂ)

/-- E11. ψχ_D for a Dirichlet character ψ modulo q: the product of ψ and χ_D, both lifted to the
modulus qD. It is in general imprimitive; its value at m is ψ(m)χ_D(m) (`inertTwist_apply`). -/
def inertTwist (D : ℕ) [Fact D.Prime] {q : ℕ} (ψ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (q * D) :=
  DirichletCharacter.changeLevel (dvd_mul_right q D) ψ *
    DirichletCharacter.changeLevel (dvd_mul_left D q) (inertChar D)

/-- The modulus qD of ψχ_D is nonzero when q is nonzero and D is prime. -/
instance inertModulus_neZero (q D : ℕ) [NeZero q] [Fact D.Prime] : NeZero (q * D) :=
  ⟨mul_ne_zero (NeZero.ne q) (Nat.Prime.ne_zero Fact.out)⟩

/-- E11. χ_D(m) is the Legendre symbol (m/D), written as the Jacobi symbol as in the coefficients
of (6.1). -/
theorem inertChar_apply (D : ℕ) [Fact D.Prime] (m : ℕ) :
    inertChar D m = (jacobiSym m D : ℂ) := by
  have h : legendreSym D (m : ℤ) = quadraticChar (ZMod D) (m : ZMod D) :=
    congrArg (quadraticChar (ZMod D)) (Int.cast_natCast m)
  rw [← jacobiSym.legendreSym.to_jacobiSym, h]
  first
    | rfl
    | simp only [inertChar, MulChar.ringHomComp_apply, eq_intCast]
    | simp [inertChar]

private lemma changeLevel_natCast_of_coprime {d n : ℕ} (χ : DirichletCharacter ℂ d) (hd : d ∣ n)
    {m : ℕ} (hm : m.Coprime n) :
    DirichletCharacter.changeLevel hd χ (m : ZMod n) = χ (m : ZMod d) := by
  have h := DirichletCharacter.changeLevel_eq_cast_of_dvd χ hd (ZMod.unitOfCoprime m hm)
  rwa [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hd] at h

/-- E11. ψχ_D(m) = ψ(m)χ_D(m) for every natural number m: both sides vanish when m is not coprime
to qD. -/
theorem inertTwist_apply (D : ℕ) [Fact D.Prime] {q : ℕ} (ψ : DirichletCharacter ℂ q) (m : ℕ) :
    inertTwist D ψ m = ψ m * inertChar D m := by
  by_cases h : m.Coprime (q * D)
  · rw [inertTwist, MulChar.mul_apply, changeLevel_natCast_of_coprime _ _ h,
      changeLevel_natCast_of_coprime _ _ h]
  · have hu : ¬ IsUnit (m : ZMod (q * D)) := by rwa [ZMod.isUnit_iff_coprime]
    rw [MulChar.map_nonunit _ hu]
    by_cases hq : m.Coprime q
    · have hD : ¬ m.Coprime D := fun hD => h (Nat.Coprime.mul_right hq hD)
      have hu' : ¬ IsUnit (m : ZMod D) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hu', mul_zero]
    · have hu' : ¬ IsUnit (m : ZMod q) := by rwa [ZMod.isUnit_iff_coprime]
      rw [MulChar.map_nonunit _ hu', zero_mul]

/-- E11. Orthogonality for the coefficients of (6.1): for q ≥ 1 and a prime D,
a(m) = φ(q)⁻¹ ∑_{ψ mod q} (ψ(m) − ψχ_D(m)) Λ(m). -/
theorem inertCoeff_eq_sum_characters (q D : ℕ) [NeZero q] [Fact D.Prime] (m : ℕ) :
    (inertCoeff q D m : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ q, (ψ m - inertTwist D ψ m) * (Λ m : ℂ) := by
  have hφ : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have hsum : ∑ ψ : DirichletCharacter ℂ q, (ψ m - inertTwist D ψ m) * (Λ m : ℂ) =
      (∑ ψ : DirichletCharacter ℂ q, ψ m) * ((1 - inertChar D m) * (Λ m : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [inertTwist_apply]
    ring
  rw [hsum, DirichletCharacter.sum_characters_eq ℂ (m : ZMod q), inertChar_apply, inertCoeff]
  by_cases h : (m : ZMod q) = 1
  · rw [if_pos h, if_pos h, inv_mul_cancel_left₀ hφ]
    push_cast
    ring
  · rw [if_neg h, if_neg h]
    simp

/-- E11. Equation (6.6): for q ≥ 1, a prime D and Re s > 1,
L_D(s) = φ(q)⁻¹ ∑_{ψ mod q} [−L′/L(s, ψ) + L′/L(s, ψχ_D)], with Mathlib's Dirichlet
L-functions. -/
theorem inertLSeries_eq_logDeriv (q D : ℕ) [NeZero q] [Fact D.Prime] {s : ℂ} (hs : 1 < s.re) :
    inertLSeries q D s = (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
      (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s) +
        deriv (DirichletCharacter.LFunction (inertTwist D ψ)) s /
          DirichletCharacter.LFunction (inertTwist D ψ) s) := by
  have hψ (ψ : DirichletCharacter ℂ q) :
      -(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s) +
        deriv (DirichletCharacter.LFunction (inertTwist D ψ)) s /
          DirichletCharacter.LFunction (inertTwist D ψ) s =
      LSeries (↗ψ * ↗Λ - ↗(inertTwist D ψ) * ↗Λ) s := by
    rw [LSeries_sub (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs)
        (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (inertTwist D ψ) hs),
      DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hs,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq (inertTwist D ψ) hs,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hs,
      DirichletCharacter.LFunction_eq_LSeries ψ hs,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (inertTwist D ψ) hs,
      DirichletCharacter.LFunction_eq_LSeries (inertTwist D ψ) hs]
    ring
  have hsum : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      LSeriesSummable (↗ψ * ↗Λ - ↗(inertTwist D ψ) * ↗Λ) s := fun ψ _ =>
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hs).sub
      (DirichletCharacter.LSeriesSummable_twist_vonMangoldt (inertTwist D ψ) hs)
  have hL : LSeries ((q.totient : ℂ)⁻¹ •
      ∑ ψ : DirichletCharacter ℂ q, (↗ψ * ↗Λ - ↗(inertTwist D ψ) * ↗Λ)) s =
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        LSeries (↗ψ * ↗Λ - ↗(inertTwist D ψ) * ↗Λ) s := by
    rw [LSeries_smul, LSeries_sum hsum]
  rw [Finset.sum_congr rfl fun ψ _ => hψ ψ, ← hL, inertLSeries]
  refine LSeries_congr (fun {m} _ => ?_) s
  show (inertCoeff q D m : ℂ) = _
  rw [inertCoeff_eq_sum_characters q D m]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun ψ _ => ?_
  ring

end CharacterExpansion

/-! ### E8 · The Perron identity: (6.7) with L_D expanded by (6.6) -/

section PerronIdentity

open scoped LSeries.notation ArithmeticFunction.vonMangoldt

/-- E8. For c > 1, y > 0 and complex coefficients f with ∑ |f(m)| m^(−c) < ∞, the integrand
L(f, s) y^(s−1)/(s(s−1)) is absolutely integrable on the line s = c + it. -/
theorem integrable_LSeries_contour_integrand {f : ℕ → ℂ} {c y : ℝ} (hc : 1 < c) (hy : 0 < y)
    (hf : LSeriesSummable f c) :
    Integrable (fun t : ℝ => LSeries f (contourPoint c t) *
      ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1)))) := by
  have hs : Summable (fun m => ‖LSeries.term f c m‖) := summable_norm_iff.mpr hf
  have hnorm (m : ℕ) (t : ℝ) :
      ‖LSeries.term f (contourPoint c t) m‖ = ‖LSeries.term f c m‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, inert_point_re, Complex.ofReal_re]
  have hp := continuous_inert_point c
  have hL : Continuous (fun t : ℝ => LSeries f (contourPoint c t)) :=
    continuous_tsum (fun m => continuous_term_contour f c m) hs (fun m t => (hnorm m t).le)
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hcont : Continuous (fun t : ℝ => LSeries f (contourPoint c t) *
      ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1)))) :=
    hL.mul (Continuous.div₀ ((hp.sub continuous_const).const_cpow (Or.inl hy0))
      (hp.mul (hp.sub continuous_const)) (inert_denom_ne_zero hc))
  have hbound (t : ℝ) : ‖LSeries f (contourPoint c t) *
      ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1)))‖ ≤
      ((∑' m, ‖LSeries.term f c m‖) * y ^ (c - 1)) * ((c - 1) ^ 2 + t ^ 2)⁻¹ := by
    have h1 : ‖LSeries f (contourPoint c t)‖ ≤ ∑' m, ‖LSeries.term f c m‖ := by
      have h := norm_tsum_le_tsum_norm (f := fun m => LSeries.term f (contourPoint c t) m)
        (hs.congr fun m => (hnorm m t).symm)
      simp only [hnorm] at h
      exact h
    have h2 : ‖(y : ℂ) ^ (contourPoint c t - 1)‖ = y ^ (c - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Complex.sub_re, inert_point_re,
        Complex.one_re]
    rw [norm_mul, div_eq_mul_inv, norm_mul, h2, mul_assoc]
    exact mul_le_mul h1
      (mul_le_mul_of_nonneg_left (norm_inv_mul_sub_one_le hc t) (by positivity))
      (by positivity) (tsum_nonneg fun m => norm_nonneg _)
  exact ((integrable_inv_sub_one_sq_add_sq hc).const_mul
    ((∑' m, ‖LSeries.term f c m‖) * y ^ (c - 1))).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- E8. −L′/L(s, χ) = ∑_{m ≥ 1} χ(m)Λ(m) m^(−s) for a Dirichlet character χ modulo N ≥ 1 and
Re s > 1, with Mathlib's Dirichlet L-function. -/
theorem neg_logDeriv_LFunction_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) =
      LSeries (↗χ * ↗Λ) s := by
  rw [DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    DirichletCharacter.LFunction_eq_LSeries χ hs]
  ring

/-- E8. For a Dirichlet character χ modulo N ≥ 1, c > 1 and y > 0, the integrand
−L′/L(s, χ) y^(s−1)/(s(s−1)) is absolutely integrable on the line s = c + it. -/
theorem integrable_logDeriv_contour_integrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {c y : ℝ} (hc : 1 < c) (hy : 0 < y) :
    Integrable (fun t : ℝ =>
      -(deriv (DirichletCharacter.LFunction χ) (contourPoint c t) /
          DirichletCharacter.LFunction χ (contourPoint c t)) *
        ((y : ℂ) ^ (contourPoint c t - 1) / (contourPoint c t * (contourPoint c t - 1)))) := by
  have hc' : 1 < ((c : ℝ) : ℂ).re := by
    rw [Complex.ofReal_re]
    exact hc
  refine (integrable_LSeries_contour_integrand hc hy
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hc')).congr
    (ae_of_all _ fun t => ?_)
  have hs : 1 < (contourPoint c t).re := by
    rw [inert_point_re]
    exact hc
  dsimp only
  rw [neg_logDeriv_LFunction_eq χ hs]

/-- E8. The Perron identity, (6.7) with L_D expanded by (6.6): for q ≥ 1, a prime D and every
y > 0, S_D(y) = (2π)⁻¹ ∫ φ(q)⁻¹ ∑_{ψ mod q} [−L′/L(s, ψ) + L′/L(s, ψχ_D)] y^(s−1)/(s(s−1)) dt on
s = 2 + it. -/
theorem inertSum_eq_contour_logDeriv (q D : ℕ) [NeZero q] [Fact D.Prime] {y : ℝ} (hy : 0 < y) :
    (inertSum q D y : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      ((q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        (-(deriv (DirichletCharacter.LFunction ψ) (contourPoint 2 t) /
            DirichletCharacter.LFunction ψ (contourPoint 2 t)) +
          deriv (DirichletCharacter.LFunction (inertTwist D ψ)) (contourPoint 2 t) /
            DirichletCharacter.LFunction (inertTwist D ψ) (contourPoint 2 t))) *
        ((y : ℂ) ^ (contourPoint 2 t - 1) / (contourPoint 2 t * (contourPoint 2 t - 1))) := by
  rw [inertSum_eq_contour q D hy]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hs : 1 < (contourPoint 2 t).re := by
    rw [inert_point_re]
    exact one_lt_two
  dsimp only
  rw [inertLSeries_eq_logDeriv q D hs]

/-- E8. The integral of the Perron identity converges absolutely. -/
theorem integrable_inertSum_logDeriv_integrand (q D : ℕ) [NeZero q] [Fact D.Prime] {y : ℝ}
    (hy : 0 < y) :
    Integrable (fun t : ℝ =>
      ((q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        (-(deriv (DirichletCharacter.LFunction ψ) (contourPoint 2 t) /
            DirichletCharacter.LFunction ψ (contourPoint 2 t)) +
          deriv (DirichletCharacter.LFunction (inertTwist D ψ)) (contourPoint 2 t) /
            DirichletCharacter.LFunction (inertTwist D ψ) (contourPoint 2 t))) *
        ((y : ℂ) ^ (contourPoint 2 t - 1) / (contourPoint 2 t * (contourPoint 2 t - 1)))) := by
  refine (integrable_inertSum_integrand q D hy).congr (ae_of_all _ fun t => ?_)
  have hs : 1 < (contourPoint 2 t).re := by
    rw [inert_point_re]
    exact one_lt_two
  dsimp only
  rw [inertLSeries_eq_logDeriv q D hs]

/-- E8. The Perron identity character by character: for q ≥ 1, a prime D and y > 0,
S_D(y) = φ(q)⁻¹ ∑_{ψ mod q} [I(ψ) − I(ψχ_D)], where
I(χ) = (2π)⁻¹ ∫ −L′/L(s, χ) y^(s−1)/(s(s−1)) dt on s = 2 + it, each integral absolutely
convergent (`integrable_logDeriv_contour_integrand`). -/
theorem inertSum_eq_sum_character_contours (q D : ℕ) [NeZero q] [Fact D.Prime] {y : ℝ}
    (hy : 0 < y) :
    (inertSum q D y : ℂ) = (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
      ((2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ,
          -(deriv (DirichletCharacter.LFunction ψ) (contourPoint 2 t) /
              DirichletCharacter.LFunction ψ (contourPoint 2 t)) *
            ((y : ℂ) ^ (contourPoint 2 t - 1) / (contourPoint 2 t * (contourPoint 2 t - 1)))) -
        (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
          -(deriv (DirichletCharacter.LFunction (inertTwist D ψ)) (contourPoint 2 t) /
              DirichletCharacter.LFunction (inertTwist D ψ) (contourPoint 2 t)) *
            ((y : ℂ) ^ (contourPoint 2 t - 1) /
              (contourPoint 2 t * (contourPoint 2 t - 1)))) := by
  rw [inertSum_eq_contour_logDeriv q D hy]
  refine Eq.trans (b := (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
          (-(deriv (DirichletCharacter.LFunction ψ) (contourPoint 2 t) /
              DirichletCharacter.LFunction ψ (contourPoint 2 t)) *
            ((y : ℂ) ^ (contourPoint 2 t - 1) / (contourPoint 2 t * (contourPoint 2 t - 1))) -
          -(deriv (DirichletCharacter.LFunction (inertTwist D ψ)) (contourPoint 2 t) /
              DirichletCharacter.LFunction (inertTwist D ψ) (contourPoint 2 t)) *
            ((y : ℂ) ^ (contourPoint 2 t - 1) /
              (contourPoint 2 t * (contourPoint 2 t - 1))))) ?_ ?_
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [mul_assoc (q.totient : ℂ)⁻¹, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun ψ _ => ?_
    ring
  · rw [integral_const_mul, integral_finsetSum]
    · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [integral_sub (integrable_logDeriv_contour_integrand ψ (c := 2) one_lt_two hy)
        (integrable_logDeriv_contour_integrand (inertTwist D ψ) (c := 2) one_lt_two hy)]
      ring
    · exact fun ψ _ => (integrable_logDeriv_contour_integrand ψ (c := 2) one_lt_two hy).sub
        (integrable_logDeriv_contour_integrand (inertTwist D ψ) (c := 2) one_lt_two hy)

end PerronIdentity

end

end Farey
