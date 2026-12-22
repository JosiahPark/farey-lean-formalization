import Farey.Contour
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# E10 · A positivity estimate on the boundary of a half-plane

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT], Section 6. The proof of Theorem 6.1 (E5) shifts
the Perron integral of L′/L with the kernel y^(s−1)/(s(s−1)) past the line Re s = 1/2 and
bounds the resulting sum over zeros absolutely. This file gives the estimate that replaces the
sum over zeros here. It is the analogue of Carathéodory's inequality |a_n| ≤ 2 Re a₀ for the
coefficients of a function with nonnegative real part.

## Proved here (E10)

* `perronWeight y s` = y^(s−1)/(s(s−1)).
* `norm_integral_perronWeight_le`: let 1/2 ≤ σ ≤ 5/8 and y ≥ 1, and let G be complex
  differentiable on σ ≤ Re s ≤ 3/4 with Re G ≥ 0 on Re s = σ, |G(s)| ≤ K(1 + (Im s)²)^(1/4) in the
  strip and |G(3/4 + it)| ≤ B(1 + t²)^(1/4). Then
  |∫ G(σ + it) y^(σ+it−1)/((σ+it)(σ+it−1)) dt| ≤ 192 B c y^(σ−1) with c = ∫ (1 + t²)^(−3/4) dt.
  The bound does not involve K, which may depend on σ.

The proof writes G = 2 Re G − conj G on the line. The conjugate of the integral of conj G is the
integral of G(s) y^(2σ−s−1)/((2σ−s)(2σ−s−1)), whose integrand is holomorphic for σ ≤ Re s ≤ 3/4, so
it can be moved to Re s = 3/4. The integral of 2 Re G is at most
2y^(σ−1) ∫ Re G(σ + it)/(9/64 + t²) dt, and this is the real part of the integral of
G(s)/((3/8)² − (s − σ)²), which can be moved to Re s = 3/4 as well.
-/

open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Farey

/-- E10. The Perron kernel y^(s−1)/(s(s−1)). -/
noncomputable def perronWeight (y : ℝ) (s : ℂ) : ℂ := (y : ℂ) ^ (s - 1) / (s * (s - 1))

/-- The weight (1 + t²)^(−3/4). -/
noncomputable def lineWeight (t : ℝ) : ℝ := (1 + t ^ 2) ^ (-(3 / 4) : ℝ)

private lemma lineWeight_nonneg (t : ℝ) : 0 ≤ lineWeight t :=
  Real.rpow_nonneg (by positivity) _

private lemma lineWeight_abs (t : ℝ) : lineWeight |t| = lineWeight t := by
  unfold lineWeight
  rw [sq_abs]

/-- E10. (1 + t²)^(−3/4) is integrable on ℝ. -/
theorem integrable_lineWeight : Integrable lineWeight := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
    (by rw [Module.finrank_self]; norm_num)
  refine (integrable_congr (ae_of_all _ fun t => ?_)).mp h
  change ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2) / 2 : ℝ) = (1 + t ^ 2) ^ (-(3 / 4) : ℝ)
  rw [Real.norm_eq_abs, sq_abs]
  norm_num

private lemma tendsto_lineWeight : Tendsto lineWeight atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ => 1 + u ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp h1

private lemma rpow_quarter_mul_inv (t : ℝ) :
    (1 + t ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2)⁻¹ = lineWeight t := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  unfold lineWeight
  rw [← Real.rpow_neg_one, ← Real.rpow_add h]
  norm_num

/-- |zw| ≥ a² + t² when |Re z|, |Re w| ≥ a > 0 and |Im z| = |Im w| = |t|. -/
private lemma le_norm_mul {a t : ℝ} {z w : ℂ} (ha : 0 < a) (hz : a ≤ |z.re|) (hw : a ≤ |w.re|)
    (hzt : z.im ^ 2 = t ^ 2) (hwt : w.im ^ 2 = t ^ 2) : a ^ 2 + t ^ 2 ≤ ‖z * w‖ := by
  have key : ∀ v : ℂ, a ≤ |v.re| → v.im ^ 2 = t ^ 2 → a ^ 2 + t ^ 2 ≤ ‖v‖ ^ 2 := by
    intro v hv hvt
    have h1 : a ^ 2 ≤ v.re ^ 2 := by
      rw [← sq_abs v.re]
      exact pow_le_pow_left₀ ha.le hv 2
    have h2 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [h2, hvt]
    linarith
  have h3 : (a ^ 2 + t ^ 2) ^ 2 ≤ (‖z‖ * ‖w‖) ^ 2 := by
    rw [mul_pow, sq (a ^ 2 + t ^ 2)]
    exact mul_le_mul (key z hz hzt) (key w hw hwt) (by positivity) (by positivity)
  rw [norm_mul]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h3

private lemma norm_inv_mul_le {a t : ℝ} {z w : ℂ} (ha : 1 / 8 ≤ a) (hz : a ≤ |z.re|)
    (hw : a ≤ |w.re|) (hzt : z.im ^ 2 = t ^ 2) (hwt : w.im ^ 2 = t ^ 2) :
    ‖(z * w)⁻¹‖ ≤ (a ^ 2 + t ^ 2)⁻¹ ∧ (a ^ 2 + t ^ 2)⁻¹ ≤ 64 * (1 + t ^ 2)⁻¹ := by
  have ha0 : 0 < a := by linarith
  constructor
  · rw [norm_inv]
    exact inv_anti₀ (by positivity) (le_norm_mul ha0 hz hw hzt hwt)
  · have h1 : (1 + t ^ 2) / 64 ≤ a ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
    calc (a ^ 2 + t ^ 2)⁻¹ ≤ ((1 + t ^ 2) / 64)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 64 * (1 + t ^ 2)⁻¹ := by rw [inv_div, div_eq_mul_inv]

/-- Moving ∫ Gφ from Re s = σ to Re s = 3/4. -/
private lemma shift_right {G φ : ℂ → ℂ} {σ K C : ℝ} (hσ : σ ≤ 3 / 4)
    (hG : DifferentiableOn ℂ G {s : ℂ | σ ≤ s.re ∧ s.re ≤ 3 / 4})
    (hφ : DifferentiableOn ℂ φ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 3 / 4})
    (hK : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 / 4 → ‖G s‖ ≤ K * (1 + s.im ^ 2) ^ (1 / 4 : ℝ))
    (hC : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 / 4 → ‖φ s‖ ≤ C * (1 + s.im ^ 2)⁻¹) :
    Integrable (fun t : ℝ => G (σ + t * I) * φ (σ + t * I)) ∧
      ∫ t : ℝ, G (σ + t * I) * φ (σ + t * I) =
        ∫ t : ℝ, G ((3 / 4 : ℝ) + t * I) * φ ((3 / 4 : ℝ) + t * I) := by
  have hd : DifferentiableOn ℂ (fun s => G s * φ s) {s : ℂ | σ ≤ s.re ∧ s.re ≤ 3 / 4} :=
    hG.mul hφ
  have hb : ∀ x ∈ Icc σ (3 / 4), ∀ t : ℝ,
      ‖G ((x : ℂ) + t * I) * φ ((x : ℂ) + t * I)‖ ≤ K * C * lineWeight t := by
    intro x hx t
    have hre : ((x : ℂ) + t * I).re = x := by simp
    have him : ((x : ℂ) + t * I).im = t := by simp
    have h1 := hK ((x : ℂ) + t * I) (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2)
    have h2 := hC ((x : ℂ) + t * I) (by rw [hre]; exact hx.1) (by rw [hre]; exact hx.2)
    rw [him] at h1 h2
    rw [norm_mul]
    calc ‖G ((x : ℂ) + t * I)‖ * ‖φ ((x : ℂ) + t * I)‖
        ≤ (K * (1 + t ^ 2) ^ (1 / 4 : ℝ)) * (C * (1 + t ^ 2)⁻¹) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = K * C * ((1 + t ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2)⁻¹) := by ring
      _ = K * C * lineWeight t := by rw [rpow_quarter_mul_inv]
  have hint : ∀ x ∈ Icc σ (3 / 4),
      Integrable (fun t : ℝ => G ((x : ℂ) + t * I) * φ ((x : ℂ) + t * I)) := by
    intro x hx
    have hcont : Continuous (fun t : ℝ => G ((x : ℂ) + t * I) * φ ((x : ℂ) + t * I)) :=
      hd.continuousOn.comp_continuous (f := fun t : ℝ => (x : ℂ) + t * I) (by fun_prop)
        fun t => by
          have hre : ((x : ℂ) + t * I).re = x := by simp
          exact ⟨by rw [hre]; exact hx.1, by rw [hre]; exact hx.2⟩
    exact (integrable_lineWeight.const_mul (K * C)).mono' hcont.aestronglyMeasurable
      (ae_of_all _ (hb x hx))
  have hdecay := strip_decay_of_le (f := fun s => G s * φ s) (a := σ) (b := 3 / 4) (T₀ := 0)
    (g := fun u => K * C * lineWeight u)
    (by simpa only [mul_zero] using tendsto_lineWeight.const_mul (K * C))
    (fun x hx t _ => by
      rw [lineWeight_abs]
      exact hb x hx t)
  refine ⟨hint σ ⟨le_rfl, hσ⟩, ?_⟩
  exact integral_vertical_eq_of_differentiableOn hσ hd (hint σ ⟨le_rfl, hσ⟩)
    (hint (3 / 4) ⟨hσ, le_rfl⟩) hdecay

/-- The integral on Re s = 3/4 is at most BC ∫ (1 + t²)^(−3/4) dt. -/
private lemma norm_right_le {G φ : ℂ → ℂ} {B C : ℝ}
    (hB : ∀ t : ℝ, ‖G ((3 / 4 : ℝ) + t * I)‖ ≤ B * (1 + t ^ 2) ^ (1 / 4 : ℝ))
    (hC : ∀ t : ℝ, ‖φ ((3 / 4 : ℝ) + t * I)‖ ≤ C * (1 + t ^ 2)⁻¹) :
    ‖∫ t : ℝ, G ((3 / 4 : ℝ) + t * I) * φ ((3 / 4 : ℝ) + t * I)‖ ≤
      B * C * ∫ t : ℝ, lineWeight t := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_lineWeight.const_mul (B * C))
    (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  calc ‖G ((3 / 4 : ℝ) + t * I)‖ * ‖φ ((3 / 4 : ℝ) + t * I)‖
      ≤ (B * (1 + t ^ 2) ^ (1 / 4 : ℝ)) * (C * (1 + t ^ 2)⁻¹) :=
        mul_le_mul (hB t) (hC t) (norm_nonneg _) ((norm_nonneg _).trans (hB t))
    _ = B * C * ((1 + t ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2)⁻¹) := by ring
    _ = B * C * lineWeight t := by rw [rpow_quarter_mul_inv]

private lemma conj_ofReal_cpow {y : ℝ} (hy : 0 < y) (z : ℂ) :
    conj ((y : ℂ) ^ z) = (y : ℂ) ^ (conj z) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [Complex.cpow_def_of_ne_zero hy0, Complex.cpow_def_of_ne_zero hy0, ← Complex.exp_conj,
    map_mul, ← Complex.ofReal_log hy.le, Complex.conj_ofReal]

private lemma conj_perronWeight {y : ℝ} (hy : 0 < y) (s : ℂ) :
    conj (perronWeight y s) = perronWeight y (conj s) := by
  unfold perronWeight
  rw [map_div₀, conj_ofReal_cpow hy, map_mul, map_sub, map_one]

/-- E10. Let 1/2 ≤ σ ≤ 5/8, y ≥ 1, and let G be complex differentiable on σ ≤ Re s ≤ 3/4 with
Re G ≥ 0 on Re s = σ, |G(s)| ≤ K(1 + (Im s)²)^(1/4) in the strip and
|G(3/4 + it)| ≤ B(1 + t²)^(1/4). Then
|∫ G(σ + it) y^(σ+it−1)/((σ+it)(σ+it−1)) dt| ≤ 192 B y^(σ−1) ∫ (1 + t²)^(−3/4) dt.
The bound does not involve K. -/
theorem norm_integral_perronWeight_le {G : ℂ → ℂ} {σ y B K : ℝ} (hσ : 1 / 2 ≤ σ)
    (hσ' : σ ≤ 5 / 8) (hy : 1 ≤ y)
    (hG : DifferentiableOn ℂ G {s : ℂ | σ ≤ s.re ∧ s.re ≤ 3 / 4})
    (hre : ∀ t : ℝ, 0 ≤ (G (σ + t * I)).re)
    (hK : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 / 4 → ‖G s‖ ≤ K * (1 + s.im ^ 2) ^ (1 / 4 : ℝ))
    (hB : ∀ t : ℝ, ‖G ((3 / 4 : ℝ) + t * I)‖ ≤ B * (1 + t ^ 2) ^ (1 / 4 : ℝ)) :
    ‖∫ t : ℝ, G (σ + t * I) * perronWeight y (σ + t * I)‖ ≤
      192 * B * y ^ (σ - 1) * ∫ t : ℝ, lineWeight t := by
  have hy0 : 0 < y := by linarith
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hσ34 : σ ≤ 3 / 4 := by linarith
  set c := ∫ t : ℝ, lineWeight t with hc
  have hpow : 0 < y ^ (σ - 1) := Real.rpow_pos_of_pos hy0 _
  -- the Poisson-type kernel
  let P : ℂ → ℂ := fun s => (((3 / 8 : ℝ) - (s - σ)) * ((3 / 8 : ℝ) + (s - σ)))⁻¹
  have hPb : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 / 4 → ‖P s‖ ≤ 64 * (1 + s.im ^ 2)⁻¹ := by
    intro s h1 h2
    have hr1 : ((3 / 8 : ℝ) - (s - σ) : ℂ).re = 3 / 8 - (s.re - σ) := by simp
    have hr2 : ((3 / 8 : ℝ) + (s - σ) : ℂ).re = 3 / 8 + (s.re - σ) := by simp
    have h := norm_inv_mul_le (a := 1 / 8) (t := s.im) (z := (3 / 8 : ℝ) - (s - σ))
      (w := (3 / 8 : ℝ) + (s - σ)) le_rfl
      (by rw [hr1]; exact (by linarith : (1 / 8 : ℝ) ≤ 3 / 8 - (s.re - σ)).trans (le_abs_self _))
      (by rw [hr2]; exact (by linarith : (1 / 8 : ℝ) ≤ 3 / 8 + (s.re - σ)).trans (le_abs_self _))
      (by simp) (by simp)
    exact h.1.trans h.2
  have hPd : DifferentiableOn ℂ P {s : ℂ | σ ≤ s.re ∧ s.re ≤ 3 / 4} := by
    refine DifferentiableOn.inv (by fun_prop) fun s hs => ?_
    have hr1 : ((3 / 8 : ℝ) - (s - σ) : ℂ).re = 3 / 8 - (s.re - σ) := by simp
    have hr2 : ((3 / 8 : ℝ) + (s - σ) : ℂ).re = 3 / 8 + (s.re - σ) := by simp
    refine mul_ne_zero (fun h => ?_) (fun h => ?_)
    · have h0 := congrArg Complex.re h
      rw [hr1, Complex.zero_re] at h0
      linarith [hs.2]
    · have h0 := congrArg Complex.re h
      rw [hr2, Complex.zero_re] at h0
      linarith [hs.1]
  have hPline : ∀ t : ℝ, P (σ + t * I) = (((3 / 8 : ℝ) ^ 2 + t ^ 2 : ℝ) : ℂ)⁻¹ := by
    intro t
    change (((3 / 8 : ℝ) - ((σ : ℂ) + t * I - σ)) * ((3 / 8 : ℝ) + ((σ : ℂ) + t * I - σ)))⁻¹ = _
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  obtain ⟨hPint, hPeq⟩ := shift_right hσ34 hG hPd hK hPb
  have hPright : ‖∫ t : ℝ, G (σ + t * I) * P (σ + t * I)‖ ≤ B * 64 * c := by
    rw [hPeq]
    refine norm_right_le hB fun t => ?_
    have hre' : (((3 / 4 : ℝ) : ℂ) + t * I).re = 3 / 4 := by simp
    have him : (((3 / 4 : ℝ) : ℂ) + t * I).im = t := by simp
    have h := hPb (((3 / 4 : ℝ) : ℂ) + t * I) (by rw [hre']; exact hσ34) (by rw [hre'])
    rwa [him] at h
  -- the reflected kernel
  let Φ : ℂ → ℂ := fun s => perronWeight y (2 * σ - s)
  have hΦb : ∀ s : ℂ, σ ≤ s.re → s.re ≤ 3 / 4 →
      ‖Φ s‖ ≤ y ^ (σ - 1) * 64 * (1 + s.im ^ 2)⁻¹ := by
    intro s h1 h2
    have hr1 : (2 * σ - s : ℂ).re = 2 * σ - s.re := by simp
    have hr2 : (2 * σ - s - 1 : ℂ).re = 2 * σ - s.re - 1 := by simp
    have h := norm_inv_mul_le (a := 1 / 8) (t := s.im) (z := 2 * σ - s) (w := 2 * σ - s - 1)
      le_rfl
      (by rw [hr1]; exact (by linarith : (1 / 8 : ℝ) ≤ 2 * σ - s.re).trans (le_abs_self _))
      (by
        rw [hr2, abs_of_neg (by linarith)]
        linarith)
      (by simp) (by simp)
    have h3 : ‖(y : ℂ) ^ (2 * σ - s - 1 : ℂ)‖ ≤ y ^ (σ - 1) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy0, hr2]
      exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)
    change ‖(y : ℂ) ^ (2 * σ - s - 1 : ℂ) / ((2 * σ - s) * (2 * σ - s - 1))‖ ≤ _
    rw [div_eq_mul_inv, norm_mul, mul_assoc]
    exact mul_le_mul h3 (h.1.trans h.2) (norm_nonneg _) hpow.le
  have hΦd : DifferentiableOn ℂ Φ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 3 / 4} := by
    have hnum : Differentiable ℂ fun s : ℂ => (y : ℂ) ^ (2 * σ - s - 1 : ℂ) := by
      intro s
      exact ((differentiableAt_const _).sub differentiableAt_id).sub_const 1 |>.const_cpow
        (Or.inl hyC)
    refine DifferentiableOn.div hnum.differentiableOn (by fun_prop) fun s hs => ?_
    have hr1 : (2 * σ - s : ℂ).re = 2 * σ - s.re := by simp
    have hr2 : (2 * σ - s - 1 : ℂ).re = 2 * σ - s.re - 1 := by simp
    refine mul_ne_zero (fun h => ?_) (fun h => ?_)
    · have h0 := congrArg Complex.re h
      rw [hr1, Complex.zero_re] at h0
      linarith [hs.2]
    · have h0 := congrArg Complex.re h
      rw [hr2, Complex.zero_re] at h0
      linarith [hs.1]
  obtain ⟨hΦint, hΦeq⟩ := shift_right hσ34 hG hΦd hK hΦb
  have hΦright : ‖∫ t : ℝ, G (σ + t * I) * Φ (σ + t * I)‖ ≤ B * (y ^ (σ - 1) * 64) * c := by
    rw [hΦeq]
    refine norm_right_le hB fun t => ?_
    have hre' : (((3 / 4 : ℝ) : ℂ) + t * I).re = 3 / 4 := by simp
    have him : (((3 / 4 : ℝ) : ℂ) + t * I).im = t := by simp
    have h := hΦb (((3 / 4 : ℝ) : ℂ) + t * I) (by rw [hre']; exact hσ34) (by rw [hre'])
    rwa [him] at h
  have hΦconj : ∀ t : ℝ, Φ (σ + t * I) = conj (perronWeight y (σ + t * I)) := by
    intro t
    rw [conj_perronWeight hy0]
    change perronWeight y (2 * σ - ((σ : ℂ) + t * I)) = _
    congr 1
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  -- the integral of conj G against the kernel
  have hJ : ∫ t : ℝ, conj (G (σ + t * I)) * perronWeight y (σ + t * I) =
      conj (∫ t : ℝ, G (σ + t * I) * Φ (σ + t * I)) := by
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change _ = conj (G (σ + t * I) * Φ (σ + t * I))
    rw [map_mul, hΦconj, Complex.conj_conj]
  have hJint : Integrable fun t : ℝ => conj (G (σ + t * I)) * perronWeight y (σ + t * I) := by
    have h := (Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap).integrable_comp hΦint
    refine (integrable_congr (ae_of_all _ fun t => ?_)).mp h
    change conj (G (σ + t * I) * Φ (σ + t * I)) = _
    rw [map_mul, hΦconj, Complex.conj_conj]
  -- pointwise bound for the kernel on the line
  have hkline : ∀ t : ℝ, ‖perronWeight y (σ + t * I)‖ ≤
      y ^ (σ - 1) * ((3 / 8 : ℝ) ^ 2 + t ^ 2)⁻¹ := by
    intro t
    have hr1 : ((σ : ℂ) + t * I).re = σ := by simp
    have hr2 : ((σ : ℂ) + t * I - 1).re = σ - 1 := by simp
    have h := norm_inv_mul_le (a := 3 / 8) (t := t) (z := (σ : ℂ) + t * I)
      (w := (σ : ℂ) + t * I - 1) (by norm_num)
      (by rw [hr1]; exact (by linarith : (3 / 8 : ℝ) ≤ σ).trans (le_abs_self _))
      (by
        rw [hr2, abs_of_neg (by linarith)]
        linarith)
      (by simp) (by simp)
    unfold perronWeight
    rw [div_eq_mul_inv, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0, hr2]
    exact mul_le_mul_of_nonneg_left h.1 hpow.le
  -- the integral of 2 Re G against the kernel
  have hreal : ∀ t : ℝ, (G (σ + t * I) * P (σ + t * I)).re =
      (G (σ + t * I)).re * ((3 / 8 : ℝ) ^ 2 + t ^ 2)⁻¹ := by
    intro t
    rw [hPline, ← Complex.ofReal_inv, Complex.re_mul_ofReal]
  have hsum : ‖∫ t : ℝ, ((2 * (G (σ + t * I)).re : ℝ) : ℂ) * perronWeight y (σ + t * I)‖ ≤
      2 * y ^ (σ - 1) * (B * 64 * c) := by
    have hint : Integrable fun t : ℝ =>
        2 * y ^ (σ - 1) * (G (σ + t * I) * P (σ + t * I)).re := hPint.re.const_mul _
    refine (norm_integral_le_of_norm_le hint (ae_of_all _ fun t => ?_)).trans ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hre t]), hreal]
      calc 2 * (G (σ + t * I)).re * ‖perronWeight y (σ + t * I)‖
          ≤ 2 * (G (σ + t * I)).re * (y ^ (σ - 1) * ((3 / 8 : ℝ) ^ 2 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left (hkline t) (by linarith [hre t])
        _ = 2 * y ^ (σ - 1) * ((G (σ + t * I)).re * ((3 / 8 : ℝ) ^ 2 + t ^ 2)⁻¹) := by ring
    · rw [integral_const_mul]
      have h1 : ∫ t : ℝ, (G (σ + t * I) * P (σ + t * I)).re =
          (∫ t : ℝ, G (σ + t * I) * P (σ + t * I)).re := integral_re hPint
      rw [h1]
      exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans hPright) (by positivity)
  have hsumint : Integrable fun t : ℝ =>
      ((2 * (G (σ + t * I)).re : ℝ) : ℂ) * perronWeight y (σ + t * I) := by
    have hI : Integrable fun t : ℝ => G (σ + t * I) * perronWeight y (σ + t * I) := by
      refine (hJint.norm).mono' ?_ (ae_of_all _ fun t => ?_)
      · have hGc : Continuous fun t : ℝ => G (σ + t * I) :=
          hG.continuousOn.comp_continuous (f := fun t : ℝ => (σ : ℂ) + t * I) (by fun_prop)
            fun t => by
              have hr : ((σ : ℂ) + t * I).re = σ := by simp
              exact ⟨by rw [hr], by rw [hr]; exact hσ34⟩
        have hkm : AEStronglyMeasurable (fun t : ℝ => perronWeight y (σ + t * I)) volume := by
          unfold perronWeight
          exact (by fun_prop : Measurable fun t : ℝ => (y : ℂ) ^ ((σ : ℂ) + t * I - 1) /
            (((σ : ℂ) + t * I) * ((σ : ℂ) + t * I - 1))).aestronglyMeasurable
        exact hGc.aestronglyMeasurable.mul hkm
      · rw [norm_mul, norm_mul, Complex.norm_conj]
    refine (integrable_congr (ae_of_all _ fun t => ?_)).mp (hI.add hJint)
    change G (σ + t * I) * perronWeight y (σ + t * I) +
      conj (G (σ + t * I)) * perronWeight y (σ + t * I) = _
    rw [← add_mul, Complex.add_conj]
  have hdecomp : ∫ t : ℝ, G (σ + t * I) * perronWeight y (σ + t * I) =
      (∫ t : ℝ, ((2 * (G (σ + t * I)).re : ℝ) : ℂ) * perronWeight y (σ + t * I)) -
        ∫ t : ℝ, conj (G (σ + t * I)) * perronWeight y (σ + t * I) := by
    rw [← integral_sub hsumint hJint]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change _ = ((2 * (G (σ + t * I)).re : ℝ) : ℂ) * perronWeight y (σ + t * I) -
      conj (G (σ + t * I)) * perronWeight y (σ + t * I)
    rw [← Complex.add_conj]
    ring
  rw [hdecomp]
  calc ‖(∫ t : ℝ, ((2 * (G (σ + t * I)).re : ℝ) : ℂ) * perronWeight y (σ + t * I)) -
        ∫ t : ℝ, conj (G (σ + t * I)) * perronWeight y (σ + t * I)‖
      ≤ 2 * y ^ (σ - 1) * (B * 64 * c) + B * (y ^ (σ - 1) * 64) * c := by
        refine (norm_sub_le _ _).trans (add_le_add hsum ?_)
        rw [hJ, Complex.norm_conj]
        exact hΦright
    _ = 192 * B * y ^ (σ - 1) * c := by ring

end Farey
