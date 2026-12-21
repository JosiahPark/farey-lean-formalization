import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# C26 · Logarithmic derivatives in a zero-free disc

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT]. The proof of Theorem 3.1 cites the
Vinogradov–Korobov bound M(t) ≪ t exp(−c (log t)^(3/5) (log log t)^(−1/5)) for the Mertens
function. In this repository that bound is C18. Under the zero-free region C22 (the hypothesis
`VinogradovKorobovRegion` of `Farey/Mertens.lean`) it is proved as C21. C22 is split into

* C26 (this file): Borel–Carathéodory bounds for logarithmic derivatives in a zero-free disc;
* C27: Landau's lemma with zeros (Titchmarsh, Lemma 3.9 α), from C26 and the Blaschke product
  of the zeros in a disc;
* C28: Landau's method (Titchmarsh, §§3.10–3.11): the region and the bound for 1/ζ from a
  growth bound for ζ near Re s = 1, taken as an explicit hypothesis;
* C29: the Vinogradov–Korobov growth bound for ζ near Re s = 1.

## Proved here (C26)

Throughout, R > 0 and discs are open.

* `norm_le_of_re_le` (Borel–Carathéodory, centred at c): if g is holomorphic on |s − c| < R,
  g(c) = 0 and Re g ≤ M there, then |g(s)| ≤ 2M |s − c|/(R − |s − c|). This is Mathlib's
  `Complex.borelCaratheodory_zero` moved to the centre c and extended from M > 0 to M ≥ 0
  (M ≥ 0 is forced by Re g(c) = 0).
* `norm_deriv_le_of_re_le`: under the same hypotheses, |g′(c)| ≤ 2M/R, by Cauchy's estimate on
  the circles |s − c| = δ and δ → 0.
* `norm_deriv_le_of_re_le_of_mem_ball`: |g′(s)| ≤ 4M (R + ρ)/(R − ρ)² for ρ = |s − c| < R,
  by Cauchy's estimate on the circle of radius (R − ρ)/2 around s.
* `exists_log_of_zeroFree`: if f is holomorphic and zero-free on |s − s₀| < R, then
  f = f(s₀) exp L there for some L with L(s₀) = 0 and L′ = f′/f (a primitive of f′/f from
  Mathlib's `DifferentiableOn.isExactOn_ball`).
* If moreover |f(s)| ≤ e^M |f(s₀)| on the disc, then
  - `norm_logDeriv_le_of_zeroFree`: |f′(s₀)/f(s₀)| ≤ 2M/R;
  - `norm_logDeriv_le_of_zeroFree_of_mem_ball`: |f′(s)/f(s)| ≤ 4M (R + ρ)/(R − ρ)² for
    ρ = |s − s₀| < R;
  - `norm_ge_of_zeroFree`: |f(s)| ≥ |f(s₀)| exp(−2Mρ/(R − ρ)).

These are statements about arbitrary holomorphic functions. Nothing here concerns ζ: the
treatment of zeros inside the disc (C27), the zero-free region and the bound for 1/ζ (C28),
and the Vinogradov–Korobov growth bound (C29) are not proved here, so C22 and C18 remain open.
-/

namespace Farey
noncomputable section
open Complex Metric Set Filter
open scoped Topology

/-- If `a ≤ F ε` for all small `ε > 0` and `F` is continuous, then `a ≤ F 0`. -/
private lemma le_of_forall_small {a δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hF : Continuous F)
    (h : ∀ ε, 0 < ε → ε < δ → a ≤ F ε) : a ≤ F 0 :=
  ge_of_tendsto (hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    (by filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε using h ε hε.1 hε.2)

/-- If `F ε ≤ b` for all small `ε > 0` and `F` is continuous, then `F 0 ≤ b`. -/
private lemma ge_of_forall_small {b δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ) (hF : Continuous F)
    (h : ∀ ε, 0 < ε → ε < δ → F ε ≤ b) : F 0 ≤ b :=
  le_of_tendsto (hF.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    (by filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε using h ε hε.1 hε.2)

/-- The Borel–Carathéodory majorant `2M a/(R − a)` increases with `a ∈ [0, R)`. -/
private lemma bc_mono {M R a b : ℝ} (hM : 0 ≤ M) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < R) :
    2 * M * a / (R - a) ≤ 2 * M * b / (R - b) := by
  have h1 : 0 < R - b := by linarith
  have h2 : 0 < R - a := by linarith
  rw [div_le_div_iff₀ h2 h1]
  have : 0 ≤ M * (R * (b - a)) := mul_nonneg hM (mul_nonneg (by linarith) (by linarith))
  nlinarith

/-- C26. Borel–Carathéodory centred at `c`: if `g` is holomorphic on the disc `|s − c| < R`,
vanishes at `c` and has real part at most `M` there, then `|g(s)| ≤ 2M|s − c|/(R − |s − c|)`. -/
theorem norm_le_of_re_le {g : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hg : DifferentiableOn ℂ g (ball c R)) (hg0 : g c = 0)
    (hre : ∀ s ∈ ball c R, (g s).re ≤ M) {s : ℂ} (hs : s ∈ ball c R) :
    ‖g s‖ ≤ 2 * M * ‖s - c‖ / (R - ‖s - c‖) := by
  have hR : 0 < R := pos_of_mem_ball hs
  have hM : 0 ≤ M := by simpa [hg0] using hre c (mem_ball_self hR)
  have hGd : DifferentiableOn ℂ (fun z => g (z + c)) (ball 0 R) := by
    intro z hz
    have hzc : z + c ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hz
    exact ((hg.differentiableAt (isOpen_ball.mem_nhds hzc)).comp z
      (differentiableAt_id.add_const c)).differentiableWithinAt
  have hz : s - c ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_eq_norm] using hs
  have key : ∀ ε, 0 < ε → ε < 1 → ‖g s‖ ≤ 2 * (M + ε) * ‖s - c‖ / (R - ‖s - c‖) := by
    intro ε hε _
    have h := Complex.borelCaratheodory_zero (f := fun z => g (z + c)) (M := M + ε)
      (by linarith) hGd
      (fun z hz => by
        have hzc : z + c ∈ ball c R := by simpa [mem_ball, dist_eq_norm] using hz
        simp only [Set.mem_ofPred_eq]
        linarith [hre _ hzc]) hR hz (by simp [hg0])
    simpa using h
  have := le_of_forall_small (F := fun ε => 2 * (M + ε) * ‖s - c‖ / (R - ‖s - c‖)) one_pos
    (by fun_prop) key
  simpa using this

/-- Cauchy's estimate on the circle of radius `δ` around `z`, combined with
Borel–Carathéodory on the larger disc. -/
private lemma bc_deriv_aux {g : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hg : DifferentiableOn ℂ g (ball c R)) (hg0 : g c = 0)
    (hre : ∀ s ∈ ball c R, (g s).re ≤ M) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hzδ : ‖z - c‖ + δ < R) :
    ‖deriv g z‖ ≤ 2 * M * (‖z - c‖ + δ) / (R - (‖z - c‖ + δ)) / δ := by
  have hR : 0 < R := by linarith [norm_nonneg (z - c)]
  have hM : 0 ≤ M := by simpa [hg0] using hre c (mem_ball_self hR)
  have hsub : closedBall z δ ⊆ ball c R := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub w z c
      _ < R := by linarith
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ (hg.diffContOnCl_ball hsub) ?_
  intro w hw
  have hwb : w ∈ ball c R := hsub (sphere_subset_closedBall hw)
  rw [mem_sphere, dist_eq_norm] at hw
  have hw' : ‖w - c‖ ≤ ‖z - c‖ + δ := by
    calc ‖w - c‖ ≤ ‖w - z‖ + ‖z - c‖ := norm_sub_le_norm_sub_add_norm_sub w z c
      _ = ‖z - c‖ + δ := by rw [hw]; ring
  calc ‖g w‖ ≤ 2 * M * ‖w - c‖ / (R - ‖w - c‖) := norm_le_of_re_le hg hg0 hre hwb
    _ ≤ 2 * M * (‖z - c‖ + δ) / (R - (‖z - c‖ + δ)) :=
      bc_mono hM (norm_nonneg _) hw' hzδ

/-- C26. Borel–Carathéodory for the derivative at the centre: if `g` is holomorphic on
`|s − c| < R`, `g(c) = 0` and `Re g ≤ M` there, then `|g′(c)| ≤ 2M/R`. -/
theorem norm_deriv_le_of_re_le {g : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (hg0 : g c = 0)
    (hre : ∀ s ∈ ball c R, (g s).re ≤ M) :
    ‖deriv g c‖ ≤ 2 * M / R := by
  have key : ∀ δ, 0 < δ → δ < R → ‖deriv g c‖ * (R - δ) ≤ 2 * M := by
    intro δ hδ hδR
    have hRδ : 0 < R - δ := by linarith
    have h := bc_deriv_aux (z := c) hg hg0 hre hδ (by simpa using hδR)
    rw [sub_self, norm_zero, zero_add] at h
    have h1 : δ ≠ 0 := hδ.ne'
    have h2 : R - δ ≠ 0 := hRδ.ne'
    calc ‖deriv g c‖ * (R - δ) ≤ 2 * M * δ / (R - δ) / δ * (R - δ) :=
          mul_le_mul_of_nonneg_right h hRδ.le
      _ = 2 * M := by field_simp
  have := ge_of_forall_small (F := fun δ => ‖deriv g c‖ * (R - δ)) hR (by fun_prop) key
  rw [le_div_iff₀ hR]
  simpa using this

/-- C26. Borel–Carathéodory for the derivative inside the disc: if `g` is holomorphic on
`|s − c| < R`, `g(c) = 0` and `Re g ≤ M` there, then `|g′(z)| ≤ 4M(R + ρ)/(R − ρ)²` with
`ρ = |z − c| < R`. -/
theorem norm_deriv_le_of_re_le_of_mem_ball {g : ℂ → ℂ} {c : ℂ} {R M : ℝ}
    (hg : DifferentiableOn ℂ g (ball c R)) (hg0 : g c = 0)
    (hre : ∀ s ∈ ball c R, (g s).re ≤ M) {z : ℂ} (hz : z ∈ ball c R) :
    ‖deriv g z‖ ≤ 4 * M * (R + ‖z - c‖) / (R - ‖z - c‖) ^ 2 := by
  have hρ : ‖z - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
  have hδ : 0 < (R - ‖z - c‖) / 2 := by linarith
  have h := bc_deriv_aux (z := z) hg hg0 hre hδ (by linarith)
  have hRρ : R - ‖z - c‖ ≠ 0 := (by linarith : 0 < R - ‖z - c‖).ne'
  calc ‖deriv g z‖
      ≤ 2 * M * (‖z - c‖ + (R - ‖z - c‖) / 2) / (R - (‖z - c‖ + (R - ‖z - c‖) / 2)) /
          ((R - ‖z - c‖) / 2) := h
    _ = 4 * M * (R + ‖z - c‖) / (R - ‖z - c‖) ^ 2 := by
      rw [show ‖z - c‖ + (R - ‖z - c‖) / 2 = (R + ‖z - c‖) / 2 by ring,
        show R - (R + ‖z - c‖) / 2 = (R - ‖z - c‖) / 2 by ring]
      field_simp
      ring

/-- C26. A holomorphic logarithm on a zero-free disc: if `f` is holomorphic and has no zeros
on `|s − s₀| < R`, then `f = f(s₀) exp L` there, where `L(s₀) = 0` and `L′ = f′/f`. -/
theorem exists_log_of_zeroFree {f : ℂ → ℂ} {s₀ : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball s₀ R)) (hne : ∀ s ∈ ball s₀ R, f s ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧ (∀ s ∈ ball s₀ R, HasDerivAt L (deriv f s / f s) s) ∧
      ∀ s ∈ ball s₀ R, f s = f s₀ * Complex.exp (L s) := by
  have hd : DifferentiableOn ℂ (fun s => deriv f s / f s) (ball s₀ R) :=
    (hf.deriv isOpen_ball).div hf hne
  obtain ⟨L, hL0, hL'⟩ := hd.isExactOn_ball.with_val_at s₀ 0
  have hL : ∀ s ∈ ball s₀ R, HasDerivAt L (deriv f s / f s) s := hL'
  refine ⟨L, hL0, hL, ?_⟩
  intro s hs
  have hR : 0 < R := pos_of_mem_ball hs
  have hφ : ∀ w ∈ ball s₀ R,
      HasDerivAt (fun w => f w * Complex.exp (-L w)) 0 w := by
    intro w hw
    have hfw : HasDerivAt f (deriv f w) w :=
      (hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hLn : HasDerivAt (fun x => -L x) (-(deriv f w / f w)) w := (hL w hw).neg
    have h := hfw.mul hLn.cexp
    convert h using 1
    rw [show f w * (Complex.exp (-L w) * -(deriv f w / f w)) =
        -(deriv f w * Complex.exp (-L w)) * (f w / f w) by ring, div_self (hne w hw), mul_one,
      add_neg_cancel]
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero
    (f := fun w => f w * Complex.exp (-L w)) (convex_ball s₀ R).isPreconnected
    (fun w hw => (hφ w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hφ w hw).deriv) hs (mem_ball_self hR)
  simp only [hL0, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- The logarithm of `C26` has real part at most `M` when `|f| ≤ e^M |f(s₀)|`. -/
private lemma log_aux {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hf : DifferentiableOn ℂ f (ball s₀ R)) (hne : ∀ s ∈ ball s₀ R, f s ≠ 0)
    (hM : ∀ s ∈ ball s₀ R, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧ (∀ s ∈ ball s₀ R, HasDerivAt L (deriv f s / f s) s) ∧
      (∀ s ∈ ball s₀ R, (L s).re ≤ M) ∧ ∀ s ∈ ball s₀ R, f s = f s₀ * Complex.exp (L s) := by
  obtain ⟨L, hL0, hL, hfL⟩ := exists_log_of_zeroFree hf hne
  refine ⟨L, hL0, hL, fun s hs => ?_, hfL⟩
  have hR : 0 < R := pos_of_mem_ball hs
  have hpos : 0 < ‖f s₀‖ := norm_pos_iff.mpr (hne s₀ (mem_ball_self hR))
  have h1 := hM s hs
  rw [hfL s hs, norm_mul, Complex.norm_exp, mul_comm (Real.exp M)] at h1
  exact Real.exp_le_exp.mp (le_of_mul_le_mul_left h1 hpos)

/-- C26. Logarithmic derivative at the centre of a zero-free disc: if `f` is holomorphic and
zero-free on `|s − s₀| < R` with `|f(s)| ≤ e^M |f(s₀)|` there, then `|f′(s₀)/f(s₀)| ≤ 2M/R`. -/
theorem norm_logDeriv_le_of_zeroFree {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball s₀ R)) (hne : ∀ s ∈ ball s₀ R, f s ≠ 0)
    (hM : ∀ s ∈ ball s₀ R, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ‖deriv f s₀ / f s₀‖ ≤ 2 * M / R := by
  obtain ⟨L, hL0, hL, hre, -⟩ := log_aux hf hne hM
  have hLd : DifferentiableOn ℂ L (ball s₀ R) := fun w hw =>
    (hL w hw).differentiableAt.differentiableWithinAt
  rw [← (hL s₀ (mem_ball_self hR)).deriv]
  exact norm_deriv_le_of_re_le hR hLd hL0 hre

/-- C26. Logarithmic derivative inside a zero-free disc: under the hypotheses of
`norm_logDeriv_le_of_zeroFree`, `|f′(s)/f(s)| ≤ 4M(R + ρ)/(R − ρ)²` with `ρ = |s − s₀| < R`. -/
theorem norm_logDeriv_le_of_zeroFree_of_mem_ball {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hf : DifferentiableOn ℂ f (ball s₀ R)) (hne : ∀ s ∈ ball s₀ R, f s ≠ 0)
    (hM : ∀ s ∈ ball s₀ R, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) {s : ℂ} (hs : s ∈ ball s₀ R) :
    ‖deriv f s / f s‖ ≤ 4 * M * (R + ‖s - s₀‖) / (R - ‖s - s₀‖) ^ 2 := by
  obtain ⟨L, hL0, hL, hre, -⟩ := log_aux hf hne hM
  have hLd : DifferentiableOn ℂ L (ball s₀ R) := fun w hw =>
    (hL w hw).differentiableAt.differentiableWithinAt
  rw [← (hL s hs).deriv]
  exact norm_deriv_le_of_re_le_of_mem_ball hLd hL0 hre hs

/-- C26. Lower bound in a zero-free disc: under the hypotheses of
`norm_logDeriv_le_of_zeroFree`, `|f(s)| ≥ |f(s₀)| exp(−2Mρ/(R − ρ))` with `ρ = |s − s₀| < R`. -/
theorem norm_ge_of_zeroFree {f : ℂ → ℂ} {s₀ : ℂ} {R M : ℝ}
    (hf : DifferentiableOn ℂ f (ball s₀ R)) (hne : ∀ s ∈ ball s₀ R, f s ≠ 0)
    (hM : ∀ s ∈ ball s₀ R, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) {s : ℂ} (hs : s ∈ ball s₀ R) :
    ‖f s₀‖ * Real.exp (-(2 * M * ‖s - s₀‖ / (R - ‖s - s₀‖))) ≤ ‖f s‖ := by
  obtain ⟨L, hL0, hL, hre, hfL⟩ := log_aux hf hne hM
  have hLd : DifferentiableOn ℂ L (ball s₀ R) := fun w hw =>
    (hL w hw).differentiableAt.differentiableWithinAt
  have hb := norm_le_of_re_le hLd hL0 hre hs
  rw [hfL s hs, norm_mul, Complex.norm_exp]
  gcongr
  linarith [neg_abs_le (L s).re, Complex.abs_re_le_norm (L s)]

end
end Farey
