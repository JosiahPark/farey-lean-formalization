import Farey.HalfPlane
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# E6, E7 · Character sums for the weighted inert-prime sum and their Perron formula

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT], Section 6. For a modulus q and an odd prime D
not dividing q, equation (6.1) defines

  S_D(y) = ∑_{m ≤ y, m ≡ 1 (mod q)} Λ(m)(1 − χ_D(m))(1/m − 1/y),

with χ_D the Legendre symbol modulo D. (The paper takes q = 18480 and D ≡ 9239 (mod q).)

## Proved here (E6)

* `inertSum q D y`: S_D(y).
* `characterSum χ y`: P_χ(y) = ∑_{m ≤ y} Λ(m) χ(m)(1/m − 1/y) for a Dirichlet character χ.
* `legendreChar D`: χ_D as a complex Dirichlet character modulo D, and `inertTwist q D ψ`: ψχ_D as
  a Dirichlet character modulo qD, with `inertTwist_natCast`: its value at m is ψ(m)χ_D(m).
* `inertSum_eq_characterSum`: S_D(y) = φ(q)⁻¹ ∑_{ψ mod q} (P_ψ(y) − P_{ψχ_D}(y)), by the
  orthogonality of characters.

## Proved here (E7)

* `invCut u` = max(0, 1/u − 1), with `hasMellin_invCut`: its Mellin transform is 1/(s(s−1)) for
  Re s > 1, and `invCut_eq_contour`: the inverse transform.
* `characterSum_eq_contour`: for y > 0 and c > 1, equation (6.7) for one character,
  P_χ(y) = (2π)⁻¹ ∫ (−L′/L)(s, χ) y^(s−1)/(s(s−1)) dt on s = c + it.

Not proved here: the estimates for L′/L under GRH and Theorem 6.1.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

namespace Farey

/-- E6. S_D(y) = ∑_{m ≤ y, m ≡ 1 (mod q)} Λ(m)(1 − χ_D(m))(1/m − 1/y), equation (6.1). -/
noncomputable def inertSum (q D : ℕ) [Fact D.Prime] (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, if (m : ZMod q) = 1 then
    Λ m * (1 - (legendreSym D m : ℝ)) * (1 / m - 1 / y) else 0

/-- E6. P_χ(y) = ∑_{m ≤ y} Λ(m) χ(m)(1/m − 1/y). -/
noncomputable def characterSum {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Λ m : ℂ) * χ m * ((1 / m - 1 / y : ℝ) : ℂ)

/-- E6. The Legendre symbol modulo D as a complex Dirichlet character. -/
noncomputable def legendreChar (D : ℕ) [Fact D.Prime] : DirichletCharacter ℂ D :=
  (quadraticChar (ZMod D)).ringHomComp (Int.castRingHom ℂ)

/-- E6. The value of `legendreChar D` at m is the Legendre symbol (m/D). -/
theorem legendreChar_natCast (D : ℕ) [Fact D.Prime] (m : ℕ) :
    legendreChar D (m : ZMod D) = ((legendreSym D m : ℤ) : ℂ) := by
  unfold legendreChar legendreSym
  rw [MulChar.ringHomComp_apply]
  simp

/-- E6. ψχ_D as a Dirichlet character modulo qD. -/
noncomputable def inertTwist (q D : ℕ) [Fact D.Prime] (ψ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (q * D) :=
  DirichletCharacter.changeLevel (dvd_mul_right q D) ψ *
    DirichletCharacter.changeLevel (dvd_mul_left D q) (legendreChar D)

/-- E6. The value of ψχ_D at m is ψ(m)χ_D(m), also when m is not coprime to qD. -/
theorem inertTwist_natCast (q D : ℕ) [Fact D.Prime] (ψ : DirichletCharacter ℂ q) (m : ℕ) :
    inertTwist q D ψ (m : ZMod (q * D)) = ψ (m : ZMod q) * legendreChar D (m : ZMod D) := by
  by_cases h : m.Coprime (q * D)
  · have hZ : IsCoprime (m : ℤ) ((q * D : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (dvd_mul_right q D) hZ
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (legendreChar D)
      (dvd_mul_left D q) hZ
    simp only [Int.cast_natCast] at h1 h2
    unfold inertTwist
    rw [MulChar.mul_apply, h1, h2]
  · have h0 : ¬ IsUnit (m : ZMod (q * D)) := fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp hu)
    rw [MulChar.map_nonunit _ h0]
    by_cases hq : m.Coprime q
    · have hD : ¬ IsUnit (m : ZMod D) := fun hu =>
        h (hq.mul_right ((ZMod.isUnit_iff_coprime _ _).mp hu))
      rw [MulChar.map_nonunit (legendreChar D) hD, mul_zero]
    · have hq' : ¬ IsUnit (m : ZMod q) := fun hu => hq ((ZMod.isUnit_iff_coprime _ _).mp hu)
      rw [MulChar.map_nonunit ψ hq', zero_mul]

/-- E6. Orthogonality: S_D(y) = φ(q)⁻¹ ∑_{ψ mod q} (P_ψ(y) − P_{ψχ_D}(y)). -/
theorem inertSum_eq_characterSum (q D : ℕ) [NeZero q] [Fact D.Prime] (y : ℝ) :
    (inertSum q D y : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ q, (characterSum ψ y - characterSum (inertTwist q D ψ) y) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have h1 : ∀ ψ : DirichletCharacter ℂ q,
      characterSum ψ y - characterSum (inertTwist q D ψ) y =
        ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ψ (m : ZMod q) *
          ((Λ m : ℂ) * (1 - ((legendreSym D m : ℤ) : ℂ)) * ((1 / m - 1 / y : ℝ) : ℂ)) := by
    intro ψ
    unfold characterSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inertTwist_natCast, legendreChar_natCast]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold inertSum
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_mul, DirichletCharacter.sum_characters_eq ℂ (m : ZMod q)]
  by_cases hm : (m : ZMod q) = 1
  · simp only [hm, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ hφ, one_mul]
    push_cast
    ring
  · simp only [hm, if_false, zero_mul, mul_zero, Complex.ofReal_zero]

/-! ## E7 · Perron formula for P_χ -/

section Perron

open MeasureTheory Set
open Complex (I)

/-- E7. The kernel u ↦ max(0, 1/u − 1). -/
noncomputable def invCut (u : ℝ) : ℝ := max 0 (u⁻¹ - 1)

private lemma indicator_sub_eq_invCut {t : ℝ} (ht : 0 < t) :
    indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) t -
      indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) t = ((invCut t : ℝ) : ℂ) := by
  rcases le_or_gt t 1 with h | h
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, invCut,
      max_eq_right (sub_nonneg.mpr ((one_le_inv₀ ht).mpr h)), Complex.cpow_neg_one]
    push_cast
    ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun hm => (not_le.mpr h) hm.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, invCut,
      max_eq_left (sub_nonpos.mpr (inv_le_one_of_one_le₀ h.le))]
    simp

/-- E7. The Mellin pair ∫₀¹ (1/u − 1) u^(s−1) du = 1/(s(s−1)) for Re s > 1. -/
theorem hasMellin_invCut {s : ℂ} (hs : 1 < s.re) :
    HasMellin (fun u : ℝ => ((invCut u : ℝ) : ℂ)) s (1 / (s * (s - 1))) := by
  have h1 := hasMellin_cpow_Ioc (-1) (s := s) (by
    rw [Complex.neg_re, Complex.one_re]
    linarith)
  have h2 := hasMellin_one_Ioc (s := s) (by linarith)
  have h3 := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h3
  have hEq : EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) •
      (indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) t -
        indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) t))
      (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((invCut t : ℝ) : ℂ)) (Ioi 0) := by
    intro t ht
    change (t : ℂ) ^ (s - 1) • (indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ (-1 : ℂ)) t -
      indicator (Ioc 0 1) (fun _ : ℝ => (1 : ℂ)) t) = (t : ℂ) ^ (s - 1) • ((invCut t : ℝ) : ℂ)
    rw [indicator_sub_eq_invCut ht]
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Complex.zero_re] at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h0 := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at h0
    linarith
  refine ⟨IntegrableOn.congr_fun h3.1 hEq measurableSet_Ioi, ?_⟩
  refine (setIntegral_congr_fun measurableSet_Ioi hEq).symm.trans (h3.2.trans ?_)
  rw [← sub_eq_add_neg]
  field_simp
  ring

private lemma line_re (c t : ℝ) : ((c : ℂ) + t * I).re = c := by simp

private lemma line_im (c t : ℝ) : ((c : ℂ) + t * I).im = t := by simp

private lemma integrable_inv_sq_add {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => (a ^ 2 + t ^ 2)⁻¹) := by
  refine ((integrable_inv_one_add_sq.comp_div ha.ne').const_mul (a ^ 2)⁻¹).congr
    (ae_of_all _ fun t => ?_)
  change (a ^ 2)⁻¹ * (1 + (t / a) ^ 2)⁻¹ = (a ^ 2 + t ^ 2)⁻¹
  rw [← mul_inv, div_pow, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 ha.ne')]

private lemma norm_inv_line_le {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1))‖ ≤ ((c - 1) ^ 2 + t ^ 2)⁻¹ := by
  have hc0 : 0 < c - 1 := by linarith
  have hr : ((c : ℂ) + t * I - 1).re = c - 1 := by simp
  rw [one_div, norm_inv]
  refine inv_anti₀ (by positivity) (le_norm_mul hc0 ?_ ?_ (by simp) (by simp))
  · rw [line_re]
    exact (by linarith : c - 1 ≤ c).trans (le_abs_self _)
  · rw [hr]
    exact le_abs_self _

private lemma line_mul_ne_zero {c : ℝ} (hc : 1 < c) (t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1) ≠ 0 := by
  have hr : ((c : ℂ) + t * I - 1).re = c - 1 := by simp
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have h0 := congrArg Complex.re h
    rw [line_re, Complex.zero_re] at h0
    linarith
  · have h0 := congrArg Complex.re h
    rw [hr, Complex.zero_re] at h0
    linarith

private lemma integrable_cpow_line {v c : ℝ} (hv : 0 < v) (hc : 1 < c) :
    Integrable (fun t : ℝ => (v : ℂ) ^ (-((c : ℂ) + t * I)) *
      (1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1)))) := by
  have hp : Continuous (fun t : ℝ => (c : ℂ) + t * I) := by fun_prop
  have hcont : Continuous (fun t : ℝ => (v : ℂ) ^ (-((c : ℂ) + t * I)) *
      (1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1)))) :=
    (hp.neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hv.ne'))).mul
      (continuous_const.div₀ (hp.mul (hp.sub continuous_const)) fun t => line_mul_ne_zero hc t)
  refine ((integrable_inv_sq_add (by linarith : 0 < c - 1)).const_mul (v ^ (-c))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv, Complex.neg_re, line_re]
  exact mul_le_mul_of_nonneg_left (norm_inv_line_le hc t) (Real.rpow_nonneg hv.le _)

/-- E7. Mellin inversion of the kernel: for v > 0 and c > 1,
max(0, 1/v − 1) = (2π)⁻¹ ∫ v^(−s)/(s(s−1)) dt on s = c + it. -/
theorem invCut_eq_contour {v c : ℝ} (hv : 0 < v) (hc : 1 < c) :
    ((invCut v : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, (v : ℂ) ^ (-((c : ℂ) + t * I)) *
      (1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1))) := by
  have hmel : ∀ t : ℝ, mellin (fun u : ℝ => ((invCut u : ℝ) : ℂ)) ((c : ℂ) + t * I) =
      1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1)) := fun t =>
    (hasMellin_invCut (by rw [line_re]; exact hc)).2
  have hvert : Complex.VerticalIntegrable (mellin (fun u : ℝ => ((invCut u : ℝ) : ℂ))) c := by
    have h : Integrable (fun t : ℝ =>
        mellin (fun u : ℝ => ((invCut u : ℝ) : ℂ)) ((c : ℂ) + t * I)) := by
      refine (integrable_cpow_line one_pos hc).congr (ae_of_all _ fun t => ?_)
      change ((1 : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) *
        (1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1))) = _
      rw [hmel, Complex.ofReal_one, Complex.one_cpow, one_mul]
    exact h
  have hcont : ContinuousAt (fun u : ℝ => ((invCut u : ℝ) : ℂ)) v := by
    have h : ContinuousAt (fun u : ℝ => max 0 (u⁻¹ - 1)) v :=
      continuousAt_const.max ((continuousAt_inv₀ hv.ne').sub continuousAt_const)
    exact Complex.continuous_ofReal.continuousAt.comp h
  have h := mellinInv_mellin_eq c (fun u : ℝ => ((invCut u : ℝ) : ℂ)) hv
    (hasMellin_invCut (by rw [Complex.ofReal_re]; exact hc)).1 hvert hcont
  have hI : (∫ t : ℝ, (v : ℂ) ^ (-((c : ℂ) + t * I)) *
      (1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1)))) =
      ∫ t : ℝ, (v : ℂ) ^ (-((c : ℂ) + t * I)) *
        mellin (fun u : ℝ => ((invCut u : ℝ) : ℂ)) ((c : ℂ) + t * I) := by
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change _ = (v : ℂ) ^ (-((c : ℂ) + t * I)) *
      mellin (fun u : ℝ => ((invCut u : ℝ) : ℂ)) ((c : ℂ) + t * I)
    rw [hmel]
  have hk : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by
    rw [one_div, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hI, ← hk]
  exact h.symm

private lemma cpow_ratio' {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (s : ℂ) :
    (y : ℂ) ^ s / (x : ℂ) ^ s = ((x / y : ℝ) : ℂ) ^ (-s) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hx hy).ne'),
    ← Complex.ofReal_log hy.le, ← Complex.ofReal_log hx.le,
    ← Complex.ofReal_log (div_pos hx hy).le, Real.log_div hx.ne' hy.ne', ← Complex.exp_sub,
    Complex.ofReal_sub]
  congr 1
  ring

/-- The n-th term of the Perron integrand of P_χ. -/
private noncomputable def perronTerm (a : ℕ → ℂ) (y c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term a ((c : ℂ) + t * I) n * perronWeight y ((c : ℂ) + t * I)

private lemma perronTerm_eq (a : ℕ → ℂ) {y c : ℝ} (hy : 0 < y) {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    perronTerm a y c n t = (a n * (y : ℂ)⁻¹) *
      ((((n : ℝ) / y : ℝ) : ℂ) ^ (-((c : ℂ) + t * I)) *
        (1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  rw [← cpow_ratio' hn' hy, Complex.ofReal_natCast, perronTerm, LSeries.term_of_ne_zero hn,
    perronWeight, Complex.cpow_sub _ _ hy0, Complex.cpow_one]
  ring

/-- E7. The Perron formula, equation (6.7) for one character: for y > 0 and c > 1,
P_χ(y) = (2π)⁻¹ ∫ (−L′/L)(s, χ) y^(s−1)/(s(s−1)) dt on s = c + it. -/
theorem characterSum_eq_contour {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {y c : ℝ}
    (hy : 0 < y) (hc : 1 < c) :
    characterSum χ y = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
      (-deriv (DirichletCharacter.LFunction χ) ((c : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((c : ℂ) + t * I)) * perronWeight y ((c : ℂ) + t * I) := by
  have hc1 : 0 < c - 1 := by linarith
  set a : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod N)) * fun n : ℕ => (Λ n : ℂ) with ha
  have hsumm : LSeriesSummable a (c : ℂ) :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (by rw [Complex.ofReal_re]; exact hc)
  have hint (n : ℕ) : Integrable (perronTerm a y c n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · have h0 : perronTerm a y c 0 = fun _ => (0 : ℂ) := funext fun t => by simp [perronTerm]
      rw [h0]
      exact integrable_zero _ _ _
    · have hv : (0 : ℝ) < (n : ℝ) / y := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy
      exact ((integrable_cpow_line hv hc).const_mul (a n * (y : ℂ)⁻¹)).congr
        (ae_of_all _ fun t => (perronTerm_eq a hy hn t).symm)
  have hbound (n : ℕ) (t : ℝ) : ‖perronTerm a y c n t‖ ≤
      (y ^ (c - 1) * ‖LSeries.term a c n‖) * ((c - 1) ^ 2 + t ^ 2)⁻¹ := by
    have h1 : ‖LSeries.term a ((c : ℂ) + t * I) n‖ = ‖LSeries.term a c n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq, line_re, Complex.ofReal_re]
    have h2 : ‖perronWeight y ((c : ℂ) + t * I)‖ ≤ y ^ (c - 1) * ((c - 1) ^ 2 + t ^ 2)⁻¹ := by
      have hr : ((c : ℂ) + t * I - 1).re = c - 1 := by simp
      unfold perronWeight
      rw [div_eq_mul_one_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, hr]
      exact mul_le_mul_of_nonneg_left (norm_inv_line_le hc t) (Real.rpow_nonneg hy.le _)
    rw [perronTerm, norm_mul, h1]
    calc ‖LSeries.term a c n‖ * ‖perronWeight y ((c : ℂ) + t * I)‖
        ≤ ‖LSeries.term a c n‖ * (y ^ (c - 1) * ((c - 1) ^ 2 + t ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  have hg := integrable_inv_sq_add hc1
  have hs : Summable (fun n => ‖LSeries.term a c n‖) := summable_norm_iff.mpr hsumm
  have hsum : Summable (fun n => ∫ t, ‖perronTerm a y c n t‖) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _)
      (fun n => ?_) ((hs.mul_left (y ^ (c - 1))).mul_right (∫ t : ℝ, ((c - 1) ^ 2 + t ^ 2)⁻¹))
    calc (∫ t, ‖perronTerm a y c n t‖)
        ≤ ∫ t, (y ^ (c - 1) * ‖LSeries.term a c n‖) * ((c - 1) ^ 2 + t ^ 2)⁻¹ :=
          integral_mono (hint n).norm (hg.const_mul _) (hbound n)
      _ = _ := integral_const_mul _ _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have htsum (t : ℝ) : ∑' n, perronTerm a y c n t =
      (-deriv (DirichletCharacter.LFunction χ) ((c : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((c : ℂ) + t * I)) * perronWeight y ((c : ℂ) + t * I) := by
    have hs1 : 1 < ((c : ℂ) + t * I).re := by rw [line_re]; exact hc
    simp only [perronTerm]
    rw [tsum_mul_right]
    change LSeries a ((c : ℂ) + t * I) * perronWeight y ((c : ℂ) + t * I) = _
    rw [ha, DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1,
      DirichletCharacter.LFunction_eq_LSeries χ hs1,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1]
  simp_rw [htsum] at hS
  have hterm (n : ℕ) : (2 * Real.pi : ℂ)⁻¹ * ∫ t, perronTerm a y c n t =
      a n * (y : ℂ)⁻¹ * ((if n = 0 then 0 else invCut (n / y) : ℝ) : ℂ) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [perronTerm]
    · have hv : (0 : ℝ) < (n : ℝ) / y := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hy
      rw [if_neg hn, invCut_eq_contour hv hc]
      simp only [perronTerm_eq a hy hn]
      rw [integral_const_mul]
      ring
  have hS' := hS.mul_left (2 * Real.pi : ℂ)⁻¹
  simp only [hterm] at hS'
  have hzero : ∀ n ∉ Finset.Icc 1 ⌊y⌋₊,
      a n * (y : ℂ)⁻¹ * ((if n = 0 then 0 else invCut (n / y) : ℝ) : ℂ) = 0 := by
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hyn : y < n := by
        have hnot : ¬ n ≤ ⌊y⌋₊ := fun h =>
          hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, h⟩)
        exact Nat.lt_of_floor_lt (not_le.mp hnot)
      have h1 : (1 : ℝ) ≤ n / y := (one_le_div hy).mpr hyn.le
      rw [if_neg hn0, invCut, max_eq_left (sub_nonpos.mpr (inv_le_one_of_one_le₀ h1)),
        Complex.ofReal_zero, mul_zero]
  have hfin := hasSum_sum_of_ne_finset_zero hzero
  have hsumeq : characterSum χ y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      a n * (y : ℂ)⁻¹ * ((if n = 0 then 0 else invCut (n / y) : ℝ) : ℂ) := by
    unfold characterSum
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy.le).mp h2
    have hv : (0 : ℝ) < (n : ℝ) / y := div_pos hn' hy
    have hcut : invCut (n / y) = y * (1 / n - 1 / y) := by
      rw [invCut, max_eq_right
        (sub_nonneg.mpr ((one_le_inv₀ hv).mpr ((div_le_one hy).mpr hny)))]
      field_simp
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have han : a n = χ (n : ZMod N) * (Λ n : ℂ) := rfl
    rw [if_neg hn0, hcut, Complex.ofReal_mul, han]
    calc (Λ n : ℂ) * χ (n : ZMod N) * ((1 / n - 1 / y : ℝ) : ℂ)
        = χ (n : ZMod N) * (Λ n : ℂ) * ((y : ℂ)⁻¹ * y) * ((1 / n - 1 / y : ℝ) : ℂ) := by
          rw [inv_mul_cancel₀ hyC]
          ring
      _ = _ := by ring
  rw [hsumeq]
  exact hfin.unique hS'

end Perron

end Farey
