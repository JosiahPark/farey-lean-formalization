import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 2.2 for positive measures

The sign convention is X ≤ 0, so the kernel is exp(s X). No finiteness
of the underlying measure is needed. The Taylor expansion takes place
strictly to the right of the abscissa. Positivity then permits Tonelli
at a point strictly to its left.
-/

namespace Farey
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
noncomputable section

/-- A finite abscissa, allowing either behavior at the endpoint. -/
def IsAbscissa (P : ℝ → Prop) (c : ℝ) : Prop :=
  (∀ t, c < t → P t) ∧ (∀ t, t < c → ¬ P t)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- Tonelli for the nonnegative terms of a pointwise series. -/
private lemma integrable_of_positive_series {G : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hG : ∀ n, Integrable (G n) μ) (hp : ∀ᵐ x ∂μ, ∀ n, 0 ≤ G n x)
    (hs : Summable (fun n => ∫ x, G n x ∂μ)) (hg : ∀ x, HasSum (fun n => G n x) (g x)) :
    Integrable g μ := by
  have hm : AEStronglyMeasurable g μ := by
    have he : g = fun x => ∑' n, G n x := funext fun x => (hg x).tsum_eq.symm
    rw [he]
    exact AEStronglyMeasurable.tsum (fun n => (hG n).1)
  refine ⟨hm, (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
  · filter_upwards [hp] with x hx
    exact (hg x).nonneg hx
  have he : (fun x => ENNReal.ofReal (g x)) =ᵐ[μ]
      fun x => ∑' n, ENNReal.ofReal (G n x) := by
    filter_upwards [hp] with x hx
    rw [← (hg x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg hx (hg x).summable]
  rw [lintegral_congr_ae he, lintegral_tsum (fun n => (hG n).1.aemeasurable.ennreal_ofReal)]
  have hi (n : ℕ) : ∫⁻ x, ENNReal.ofReal (G n x) ∂μ = ENNReal.ofReal (∫ x, G n x ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hG n) (hp.mono fun x hx => hx n)).symm
  simp_rw [hi]
  exact hs.tsum_ofReal_lt_top

/-- B5. The Laplace transform of a positive measure is singular at its finite abscissa. -/
theorem laplace_singular_at_abscissa (hX : ∀ᵐ x ∂μ, X x ≤ 0) {c : ℝ}
    (hc : IsAbscissa (fun t => t ∈ integrableExpSet X μ) c)
    {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) ε)) :
    ¬ Set.EqOn f (complexMGF X μ) (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) := by
  intro hEq
  -- Expand around `x₀ = c + ε/4` and evaluate at `x₀ - δ = c - ε/4`, where `δ = ε/2`.
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = c + ε / 4 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = ε / 2 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hdist : ∀ x y : ℝ, dist (x : ℂ) (y : ℂ) = |x - y| := by
    intro x y
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hsub : Metric.ball (x₀ : ℂ) (3 * ε / 4) ⊆ Metric.ball (c : ℂ) ε := by
    intro w hw
    rw [Metric.mem_ball] at hw ⊢
    have h1 : dist (x₀ : ℂ) (c : ℂ) = ε / 4 := by
      rw [hdist, hx₀, show c + ε / 4 - c = ε / 4 by ring,
        abs_of_pos (show (0 : ℝ) < ε / 4 by positivity)]
    linarith [dist_triangle w (x₀ : ℂ) (c : ℂ)]
  have hz : ((x₀ - δ : ℝ) : ℂ) ∈ Metric.ball (x₀ : ℂ) (3 * ε / 4) := by
    rw [Metric.mem_ball, hdist, show x₀ - δ - x₀ = -δ by ring, abs_neg, abs_of_pos hδpos, hδ]
    linarith
  have hzx : ((x₀ - δ : ℝ) : ℂ) - (x₀ : ℂ) = -(δ : ℂ) := by push_cast; ring
  have hx : c < x₀ := by rw [hx₀]; linarith
  have hint : x₀ ∈ interior (integrableExpSet X μ) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioi_mem_nhds hx) (fun t ht => hc.1 t ht))
  have he : f =ᶠ[𝓝 (x₀ : ℂ)] complexMGF X μ := by
    have hopen : IsOpen (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) :=
      Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
    exact eventuallyEq_of_mem (hopen.mem_nhds
      ⟨hsub (Metric.mem_ball_self (by positivity)), hx⟩) hEq
  let G (n : ℕ) (x : Ω) : ℝ :=
    ((n.factorial : ℝ)⁻¹ * (-δ) ^ n) * (X x ^ n * Real.exp (x₀ * X x))
  have hi (n : ℕ) : Integrable (G n) μ :=
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hint n).const_mul _
  have hp : ∀ᵐ x ∂μ, ∀ n, 0 ≤ G n x := by
    filter_upwards [hX] with x hx'
    intro n
    dsimp [G]
    rw [mul_assoc, ← mul_assoc ((-δ) ^ n), ← mul_pow]
    exact mul_nonneg (by positivity) (mul_nonneg
      (pow_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) hx') _) (Real.exp_pos _).le)
  have ht : HasSum (fun n : ℕ => ((∫ x, G n x ∂μ : ℝ) : ℂ)) (f ((x₀ - δ : ℝ) : ℂ)) := by
    convert Complex.hasSum_taylorSeries_on_ball (hf.mono hsub) hz using 1
    funext n
    rw [smul_eq_mul, smul_eq_mul, he.iteratedDeriv_eq n,
      iteratedDeriv_complexMGF (z := (x₀ : ℂ)) hint n, hzx]
    dsimp only [G]
    rw [integral_const_mul, Complex.ofReal_mul, ← integral_complex_ofReal]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp,
      Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_natCast, mul_assoc]
  have hg (x : Ω) : HasSum (fun n => G n x) (Real.exp ((x₀ - δ) * X x)) := by
    have h : HasSum (fun n : ℕ => (-δ * X x) ^ n / (n.factorial : ℝ))
        (Real.exp (-δ * X x)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp _
    convert h.mul_right (Real.exp (x₀ * X x)) using 1
    · funext n
      dsimp [G]
      rw [mul_pow]
      ring
    · rw [← Real.exp_add]
      congr 1
      ring
  exact hc.2 (x₀ - δ) (by rw [hx₀, hδ]; linarith)
    (integrable_of_positive_series hi hp (Complex.summable_ofReal.mp ht.summable) hg)

/-- A continuation regular on the real ray bounds the abscissa. -/
theorem laplace_abscissa_le_of_regular (hX : ∀ᵐ x ∂μ, X x ≤ 0) {c θ : ℝ}
    (hc : IsAbscissa (fun t => t ∈ integrableExpSet X μ) c)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hreal : ∀ y : ℝ, θ < y → (y : ℂ) ∈ U)
    (hEq : ∀ s ∈ U, c < s.re → f s = complexMGF X μ s) : c ≤ θ := by
  by_contra! h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (c : ℂ) (hreal c h)
  exact laplace_singular_at_abscissa hX hc hε (hf.mono hball)
    (fun s hs => hEq s (hball hs.1) hs.2)

/-! ### B11 · Weighted samples -/

/-- The generalized Dirichlet series, with no spacing or ordering assumption. -/
def sampledSeries (w u : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n, (w n : ℂ) * Complex.exp (-s * (u n : ℂ))

private def sampleMeasure (w : ℕ → ℝ) : Measure ℕ :=
  Measure.sum fun n => ENNReal.ofReal (w n) • Measure.dirac n

private lemma sample_boundary {w u : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {c : ℝ}
    (hc : IsAbscissa (fun t => Summable (fun n => w n * Real.exp (-t * u n))) c) :
    IsAbscissa (fun t => t ∈ integrableExpSet (fun n => -u n) (sampleMeasure w)) c := by
  have he (t : ℝ) : t ∈ integrableExpSet (fun n => -u n) (sampleMeasure w) ↔
      Summable (fun n => w n * Real.exp (-t * u n)) := by
    change Integrable (fun n => Real.exp (t * -u n)) (sampleMeasure w) ↔ _
    rw [sampleMeasure, integrable_sum_dirac_iff (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hw _), Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_neg, neg_mul]
  exact ⟨fun t h => (he t).mpr (hc.1 t h), fun t h hi => hc.2 t h ((he t).mp hi)⟩

private lemma sample_eq {w u : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) {s : ℂ}
    (hs : Summable (fun n => w n * Real.exp (-s.re * u n))) :
    sampledSeries w u s = complexMGF (fun n => -u n) (sampleMeasure w) s := by
  rw [complexMGF, sampleMeasure, integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top)]
  · unfold sampledSeries
    refine tsum_congr fun n => ?_
    rw [ENNReal.toReal_ofReal (hw n), Complex.real_smul, Complex.ofReal_neg, mul_neg, neg_mul]
  · refine hs.congr fun n => ?_
    simp [ENNReal.toReal_ofReal (hw n), Complex.norm_exp, Complex.mul_re]

theorem sampled_singular_at_abscissa {w u : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, 0 ≤ u n)
    {c : ℝ} (hc : IsAbscissa (fun t => Summable (fun n => w n * Real.exp (-t * u n))) c)
    {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) ε)) :
    ¬ Set.EqOn f (sampledSeries w u) (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) := by
  intro h
  apply laplace_singular_at_abscissa (Eventually.of_forall fun n => neg_nonpos.mpr (hu n))
    (sample_boundary hw hc) hε hf
  exact fun s hs => (h hs).trans (sample_eq hw (hc.1 s.re hs.2))

theorem sampled_abscissa_le_of_regular {w u : ℕ → ℝ} (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, 0 ≤ u n)
    {c θ : ℝ} (hc : IsAbscissa (fun t => Summable (fun n => w n * Real.exp (-t * u n))) c)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hreal : ∀ y : ℝ, θ < y → (y : ℂ) ∈ U)
    (hEq : ∀ s ∈ U, c < s.re → f s = sampledSeries w u s) : c ≤ θ := by
  apply laplace_abscissa_le_of_regular (Eventually.of_forall fun n => neg_nonpos.mpr (hu n))
    (sample_boundary hw hc) hU hf hreal
  exact fun s hs h => (hEq s hs h).trans (sample_eq hw (hc.1 s.re h))

/-! ### B12 · Mellin transforms on [1, ∞) -/

open Set

/-- The transform with the paper's sign and measure dx / x. -/
def positiveMellin (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x in Ici (1 : ℝ), (g x : ℂ) * (x : ℂ) ^ (-s - 1)

private def mellinMeasure (g : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici 1)).withDensity (fun x => ENNReal.ofReal (g x / x))

private lemma mellin_density {g : ℝ → ℝ}
    (hm : AEMeasurable g (volume.restrict (Ici 1))) :
    AEMeasurable (fun x => ENNReal.ofReal (g x / x)) (volume.restrict (Ici 1)) :=
  (hm.div aemeasurable_id).ennreal_ofReal

private lemma mellin_support {g : ℝ → ℝ}
    (hm : AEMeasurable g (volume.restrict (Ici 1))) :
    ∀ᵐ x ∂mellinMeasure g, -Real.log x ≤ 0 := by
  apply (ae_withDensity_iff' (mellin_density hm)).mpr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with x hx
  exact fun _ => neg_nonpos.mpr (Real.log_nonneg hx)

private lemma mellin_boundary {g : ℝ → ℝ}
    (hm : AEMeasurable g (volume.restrict (Ici 1)))
    (hg : ∀ᵐ x ∂volume.restrict (Ici 1), 0 ≤ g x)
    {c : ℝ} (hc : IsAbscissa (fun t => IntegrableOn
      (fun x : ℝ => g x * x ^ (-t - 1)) (Ici 1)) c) :
    IsAbscissa (fun t => t ∈ integrableExpSet (fun x => -Real.log x) (mellinMeasure g)) c := by
  have he (t : ℝ) : t ∈ integrableExpSet (fun x => -Real.log x) (mellinMeasure g) ↔
      IntegrableOn (fun x : ℝ => g x * x ^ (-t - 1)) (Ici 1) := by
    change Integrable (fun x => Real.exp (t * -Real.log x)) (mellinMeasure g) ↔ _
    rw [mellinMeasure, integrable_withDensity_iff_integrable_smul₀'
      (mellin_density hm) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integrable_congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici, hg] with x hx hxg
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    change (ENNReal.ofReal (g x / x)).toReal * Real.exp (t * -Real.log x) = _
    rw [ENNReal.toReal_ofReal (div_nonneg hxg hx0.le), Real.rpow_sub hx0, Real.rpow_one,
      Real.rpow_def_of_pos hx0, show t * -Real.log x = Real.log x * -t by ring]
    ring
  exact ⟨fun t h => (he t).mpr (hc.1 t h), fun t h hi => hc.2 t h ((he t).mp hi)⟩

private lemma positiveMellin_eq {g : ℝ → ℝ}
    (hm : AEMeasurable g (volume.restrict (Ici 1)))
    (hg : ∀ᵐ x ∂volume.restrict (Ici 1), 0 ≤ g x) (s : ℂ) :
    positiveMellin g s = complexMGF (fun x => -Real.log x) (mellinMeasure g) s := by
  rw [positiveMellin, complexMGF, mellinMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (mellin_density hm) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici, hg] with x hx hxg
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  change (g x : ℂ) * (x : ℂ) ^ (-s - 1) =
    (ENNReal.ofReal (g x / x)).toReal • Complex.exp (s * ((-Real.log x : ℝ) : ℂ))
  rw [ENNReal.toReal_ofReal (div_nonneg hxg hx0.le), Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_log hx0.le,
    Complex.cpow_sub _ _ hne, Complex.cpow_one, Complex.cpow_def_of_ne_zero hne,
    show s * -Complex.log x = Complex.log x * -s by ring]
  ring

theorem mellin_singular_at_abscissa {g : ℝ → ℝ}
    (hm : AEMeasurable g (volume.restrict (Ici 1)))
    (hg : ∀ᵐ x ∂volume.restrict (Ici 1), 0 ≤ g x)
    {c : ℝ} (hc : IsAbscissa (fun t => IntegrableOn
      (fun x : ℝ => g x * x ^ (-t - 1)) (Ici 1)) c)
    {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) ε)) :
    ¬ Set.EqOn f (positiveMellin g) (Metric.ball (c : ℂ) ε ∩ {s : ℂ | c < s.re}) := by
  intro h
  exact laplace_singular_at_abscissa (mellin_support hm) (mellin_boundary hm hg hc) hε hf
    (fun s hs => (h hs).trans (positiveMellin_eq hm hg s))

theorem mellin_abscissa_le_of_regular {g : ℝ → ℝ}
    (hm : AEMeasurable g (volume.restrict (Ici 1)))
    (hg : ∀ᵐ x ∂volume.restrict (Ici 1), 0 ≤ g x)
    {c θ : ℝ} (hc : IsAbscissa (fun t => IntegrableOn
      (fun x : ℝ => g x * x ^ (-t - 1)) (Ici 1)) c)
    {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hreal : ∀ y : ℝ, θ < y → (y : ℂ) ∈ U)
    (hEq : ∀ s ∈ U, c < s.re → f s = positiveMellin g s) : c ≤ θ :=
  laplace_abscissa_le_of_regular (mellin_support hm) (mellin_boundary hm hg hc) hU hf hreal
    (fun s hs h => (hEq s hs h).trans (positiveMellin_eq hm hg s))

end
end Farey
