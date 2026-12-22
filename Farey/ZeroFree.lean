import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.Order
import Farey.ZetaLogDeriv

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

## Proved here (C27)

Landau's lemma with zeros (Titchmarsh, *The theory of the Riemann zeta-function*, Lemma 3.9 α).
Let r > 0, let f be complex differentiable on the closed disc |s − s₀| ≤ r (for instance
holomorphic on an open set containing it), f(s₀) ≠ 0 and |f(s)| ≤ e^M |f(s₀)| there.

* `exists_zeros_factor`: there are n, points z₀, …, z_{n−1} in |s − s₀| ≤ r/2 and g
  differentiable on the closed disc with f(s) = ∏ (s − zᵢ) · g(s) there, g ≠ 0 on
  |s − s₀| ≤ r/2 and n log 2 ≤ M. The zeros are removed one at a time with `dslope`; the
  bound n log 2 ≤ M (`card_mul_log_two_le`, Jensen's inequality) comes from the maximum
  modulus principle for g(s) ∏ (r² − conj(zᵢ − s₀)(s − s₀)), whose modulus on |s − s₀| = r is
  rⁿ|f(s)|, and it stops the extraction.
* `analyticOrderNatAt_eq_card_of_factor`: in such a factorization the number of i with zᵢ = ρ
  is Mathlib's order of vanishing `analyticOrderNatAt f ρ` whenever g(ρ) ≠ 0. So the zᵢ are
  exactly the zeros of f in |s − s₀| ≤ r/2, counted with multiplicity.
* `norm_logDeriv_sub_sum_le`: |f′(s)/f(s) − ∑ 1/(s − zᵢ)| ≤ 48M/r for |s − s₀| ≤ r/4 with
  f(s) ≠ 0, and `norm_logDeriv_sub_sum_le_center`: the same with 4M/r at s = s₀. Both apply
  C26 to g on |s − s₀| < r/2, where |g| ≤ e^M |g(s₀)| by the maximum modulus principle.
* `landau_zeros` bundles these (the constant A of the item is 48), and `landau_zeros_re`
  gives the one-sided forms −Re f′(s)/f(s) ≤ 48M/r − ∑ Re 1/(s − zᵢ) and
  −Re f′(s₀)/f(s₀) ≤ 4M/r − ∑ Re 1/(s₀ − zᵢ).

These are statements about arbitrary holomorphic functions.

## Proved here (C32)

Zero exclusion at one height, the core of Landau's method (Titchmarsh, §3.10). Let σ₀ > 1,
0 < r < |γ|, and Re(−ζ′/ζ(σ₀)) ≤ 1/(σ₀ − 1) + A (C31 gives such an A for σ₀ ≤ 2).

* `neg_re_logDeriv_zeta_le_of_zero`: at a centre s₀ with Re s₀ > 1 whose closed disc of radius
  r avoids 1 and on which |ζ| ≤ e^M |ζ(s₀)|, one has −Re ζ′/ζ(s₀) ≤ 4M/r, and
  −Re ζ′/ζ(s₀) ≤ 4M/r − Re 1/(s₀ − ρ) for every zero ρ of ζ with |s₀ − ρ| ≤ r/2. This applies
  C27 (`exists_zeros_factor`, `norm_logDeriv_sub_sum_le_center`) to ζ: every zᵢ of the
  factorization is a zero of ζ, so Re zᵢ < 1 < Re s₀ (`riemannZeta_ne_zero_of_one_le_re`) and
  each Re 1/(s₀ − zᵢ) is nonnegative; ρ is one of the zᵢ because g(ρ) ≠ 0.
* `zero_exclusion_at_height`: if moreover the growth bound holds on both discs about
  σ₀ + iγ and σ₀ + 2iγ, ζ(β + iγ) = 0 and σ₀ − β ≤ r/2, then
  4/(σ₀ − β) ≤ 3/(σ₀ − 1) + 3A + 20M/r, by the 3–4–1 inequality of C30.

The growth bound on the two discs is an explicit hypothesis; it is what C28 will supply from the
Vinogradov–Korobov growth bound C29. The zero-free region and the bound for 1/ζ (C28, C33) and
C29 are not proved here, so C22 and C18 remain open.
-/

namespace Farey
noncomputable section
open Complex Metric Set Filter
open scoped Topology ComplexConjugate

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


/-! ## C27 · Landau's lemma with zeros

Titchmarsh, Lemma 3.9 α, for the Landau argument behind C22 in arXiv:2612.25953v1. The zeros
of f in |s − s₀| ≤ r/2 are listed with multiplicity as z : Fin n → ℂ, f = ∏ (s − zᵢ) · g with g
zero-free there, n log 2 ≤ M, and f′/f − ∑ 1/(s − zᵢ) = g′/g is bounded by C26. Nothing about ζ
is proved here. -/

/-- The derivative of `∏ (w − zᵢ)` at a point `s` different from every `zᵢ`. -/
private lemma hasDerivAt_prod_sub : ∀ {n : ℕ} (z : Fin n → ℂ) {s : ℂ}, (∀ i, s ≠ z i) →
    HasDerivAt (fun w => ∏ i, (w - z i)) ((∏ i, (s - z i)) * ∑ i, 1 / (s - z i)) s
  | 0, z, s, _ => by simpa using hasDerivAt_const s (1 : ℂ)
  | n + 1, z, s, hs => by
    have ih := hasDerivAt_prod_sub (fun i => z i.succ) (fun i => hs i.succ)
    have h0 : s - z 0 ≠ 0 := sub_ne_zero.mpr (hs 0)
    have h1 : (s - z 0) * (1 / (s - z 0)) = 1 := mul_one_div_cancel h0
    simp only [Fin.prod_univ_succ, Fin.sum_univ_succ]
    refine ((hasDerivAt_id' (x := s)).sub_const (z 0)).mul ih |>.congr_deriv ?_
    linear_combination (-(∏ i : Fin n, (s - z i.succ))) * h1

/-- Points on the sphere `|s − s₀| = r` are at distance at least `r/2` from the `zᵢ`. -/
private lemma prod_norm_sub_ge {n : ℕ} {z : Fin n → ℂ} {s₀ s : ℂ} {r : ℝ}
    (hz : ∀ i, z i ∈ closedBall s₀ (r / 2)) (hs : ‖s - s₀‖ = r) :
    (r / 2) ^ n ≤ ∏ i, ‖s - z i‖ := by
  have h : ∀ i, r / 2 ≤ ‖s - z i‖ := fun i => by
    have h1 := hz i
    rw [mem_closedBall, dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (s - s₀) (z i - s₀)
    rw [show s - s₀ - (z i - s₀) = s - z i by ring] at h2
    linarith
  have hr : 0 ≤ r / 2 := by linarith [norm_nonneg (s - s₀)]
  calc (r / 2) ^ n = ∏ _i : Fin n, (r / 2) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i, ‖s - z i‖ := Finset.prod_le_prod₀ (fun _ _ => hr) (fun i _ => h i)

/-- The centre is at distance at most `r/2` from the `zᵢ`. -/
private lemma prod_norm_sub_le {n : ℕ} {z : Fin n → ℂ} {s₀ : ℂ} {r : ℝ}
    (hz : ∀ i, z i ∈ closedBall s₀ (r / 2)) : ∏ i, ‖s₀ - z i‖ ≤ (r / 2) ^ n := by
  calc ∏ i, ‖s₀ - z i‖ ≤ ∏ _i : Fin n, (r / 2) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => by
          have h1 := hz i
          rwa [mem_closedBall, dist_eq_norm, norm_sub_rev] at h1)
    _ = (r / 2) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Maximum modulus on a closed disc. -/
private lemma norm_le_of_sphere {g : ℂ → ℂ} {s₀ : ℂ} {r C : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall s₀ r)) (hC : ∀ s ∈ sphere s₀ r, ‖g s‖ ≤ C)
    {s : ℂ} (hs : s ∈ closedBall s₀ r) : ‖g s‖ ≤ C :=
  Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hg.diffContOnCl_ball subset_rfl) (by rwa [frontier_ball s₀ hr.ne'])
    (by rwa [closure_ball s₀ hr.ne'])

/-- On the circle `|u| = r`, `|r² − conj(w) u| = r |u − w|`. -/
private lemma norm_blaschke {u w : ℂ} {r : ℝ} (hu : ‖u‖ = r) :
    ‖(r : ℂ) ^ 2 - conj w * u‖ = r * ‖u - w‖ := by
  have h : (r : ℂ) ^ 2 - conj w * u = u * conj (u - w) := by
    rw [map_sub, mul_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_conj, hu]

/-- C27. Jensen's inequality for a factorization `f = ∏ (s − zᵢ) · g` with all `zᵢ` in
`|s − s₀| ≤ r/2`: if `f(s₀) ≠ 0` and `|f| ≤ e^M |f(s₀)|` on `|s − s₀| ≤ r`, then
`n log 2 ≤ M`. -/
theorem card_mul_log_two_le {f g : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} {n : ℕ} {z : Fin n → ℂ}
    (hr : 0 < r) (hz : ∀ i, z i ∈ closedBall s₀ (r / 2))
    (hg : DifferentiableOn ℂ g (closedBall s₀ r))
    (hfg : ∀ s ∈ closedBall s₀ r, f s = (∏ i, (s - z i)) * g s) (hf0 : f s₀ ≠ 0)
    (hM : ∀ s ∈ closedBall s₀ r, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    n * Real.log 2 ≤ M := by
  have hs₀ : s₀ ∈ closedBall s₀ r := mem_closedBall_self hr.le
  have hd : DifferentiableOn ℂ
      (fun s => g s * ∏ i, ((r : ℂ) ^ 2 - conj (z i - s₀) * (s - s₀))) (closedBall s₀ r) :=
    hg.mul (DifferentiableOn.fun_finsetProd fun i _ => by fun_prop)
  have hsph : ∀ s ∈ sphere s₀ r,
      ‖g s * ∏ i, ((r : ℂ) ^ 2 - conj (z i - s₀) * (s - s₀))‖ ≤
        r ^ n * (Real.exp M * ‖f s₀‖) := by
    intro s hs
    have hsr : ‖s - s₀‖ = r := by rwa [mem_sphere, dist_eq_norm] at hs
    have hB : ∀ i, ‖(r : ℂ) ^ 2 - conj (z i - s₀) * (s - s₀)‖ = r * ‖s - z i‖ := fun i => by
      rw [norm_blaschke hsr, show s - s₀ - (z i - s₀) = s - z i by ring]
    have hfs := hM s (sphere_subset_closedBall hs)
    rw [hfg s (sphere_subset_closedBall hs), norm_mul, norm_prod] at hfs
    rw [norm_mul, norm_prod]
    simp only [hB]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc ‖g s‖ * (r ^ n * ∏ i, ‖s - z i‖) = r ^ n * ((∏ i, ‖s - z i‖) * ‖g s‖) := by ring
      _ ≤ r ^ n * (Real.exp M * ‖f s₀‖) := mul_le_mul_of_nonneg_left hfs (by positivity)
  have hmax : ‖g s₀ * ∏ i, ((r : ℂ) ^ 2 - conj (z i - s₀) * (s₀ - s₀))‖ ≤
      r ^ n * (Real.exp M * ‖f s₀‖) := norm_le_of_sphere hr hd hsph hs₀
  have hB0 : ‖∏ i : Fin n, ((r : ℂ) ^ 2 - conj (z i - s₀) * (s₀ - s₀))‖ = r ^ n * r ^ n := by
    simp only [sub_self, mul_zero, sub_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, norm_pow, Complex.norm_of_nonneg hr.le]
    ring
  rw [norm_mul, hB0] at hmax
  have hf0' : ‖f s₀‖ = (∏ i, ‖s₀ - z i‖) * ‖g s₀‖ := by
    rw [hfg s₀ hs₀, norm_mul, norm_prod]
  have hg0 : 0 < ‖g s₀‖ := by
    refine norm_pos_iff.mpr fun h => hf0 ?_
    rw [hfg s₀ hs₀, h, mul_zero]
  have hP := prod_norm_sub_le hz
  have hX : 0 < ‖g s₀‖ * (r ^ n * r ^ n) := by positivity
  have key : ‖g s₀‖ * (r ^ n * r ^ n) * 2 ^ n ≤ ‖g s₀‖ * (r ^ n * r ^ n) * Real.exp M := by
    calc ‖g s₀‖ * (r ^ n * r ^ n) * 2 ^ n ≤ r ^ n * (Real.exp M * ‖f s₀‖) * 2 ^ n :=
          mul_le_mul_of_nonneg_right hmax (by positivity)
      _ ≤ r ^ n * (Real.exp M * ((r / 2) ^ n * ‖g s₀‖)) * 2 ^ n := by
          rw [hf0']
          gcongr
      _ = ‖g s₀‖ * (r ^ n * r ^ n) * Real.exp M := by
          rw [div_pow]
          field_simp
  have h2 : (2 : ℝ) ^ n ≤ Real.exp M := le_of_mul_le_mul_left key hX
  calc (n : ℝ) * Real.log 2 = Real.log (2 ^ n) := (Real.log_pow 2 n).symm
    _ ≤ Real.log (Real.exp M) := Real.log_le_log (by positivity) h2
    _ = M := Real.log_exp M

/-- Maximum modulus for the zero-free factor `g`: `|g| ≤ e^M |g(s₀)|` on `|s − s₀| ≤ r`. -/
private lemma norm_le_of_factor {f g : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} {n : ℕ} {z : Fin n → ℂ}
    (hr : 0 < r) (hz : ∀ i, z i ∈ closedBall s₀ (r / 2))
    (hg : DifferentiableOn ℂ g (closedBall s₀ r))
    (hfg : ∀ s ∈ closedBall s₀ r, f s = (∏ i, (s - z i)) * g s)
    (hM : ∀ s ∈ closedBall s₀ r, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ∀ s ∈ closedBall s₀ r, ‖g s‖ ≤ Real.exp M * ‖g s₀‖ := by
  intro s hs
  refine norm_le_of_sphere hr hg (fun s hs => ?_) hs
  have hsr : ‖s - s₀‖ = r := by rwa [mem_sphere, dist_eq_norm] at hs
  have h1 := prod_norm_sub_ge hz hsr
  have h2 := prod_norm_sub_le hz
  have hfs : ‖f s‖ = (∏ i, ‖s - z i‖) * ‖g s‖ := by
    rw [hfg s (sphere_subset_closedBall hs), norm_mul, norm_prod]
  have hf0 : ‖f s₀‖ = (∏ i, ‖s₀ - z i‖) * ‖g s₀‖ := by
    rw [hfg s₀ (mem_closedBall_self hr.le), norm_mul, norm_prod]
  have hpos : 0 < (r / 2) ^ n := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  calc (r / 2) ^ n * ‖g s‖ ≤ (∏ i, ‖s - z i‖) * ‖g s‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖f s‖ := hfs.symm
    _ ≤ Real.exp M * ‖f s₀‖ := hM s (sphere_subset_closedBall hs)
    _ = Real.exp M * ((∏ i, ‖s₀ - z i‖) * ‖g s₀‖) := by rw [hf0]
    _ ≤ Real.exp M * ((r / 2) ^ n * ‖g s₀‖) := by gcongr
    _ = (r / 2) ^ n * (Real.exp M * ‖g s₀‖) := by ring

/-- Removing one zero `c` of `g` in `|s − s₀| ≤ r/2` with `dslope`. -/
private lemma factor_step {f g : ℂ → ℂ} {s₀ c : ℂ} {r : ℝ} {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ i, z i ∈ closedBall s₀ (r / 2)) (hg : DifferentiableOn ℂ g (closedBall s₀ r))
    (hfg : ∀ s ∈ closedBall s₀ r, f s = (∏ i, (s - z i)) * g s)
    (hc : c ∈ closedBall s₀ (r / 2)) (hgc : g c = 0) (hr : 0 < r) :
    (∀ i, (Fin.cons c z : Fin (n + 1) → ℂ) i ∈ closedBall s₀ (r / 2)) ∧
      DifferentiableOn ℂ (dslope g c) (closedBall s₀ r) ∧
      ∀ s ∈ closedBall s₀ r,
        f s = (∏ i, (s - (Fin.cons c z : Fin (n + 1) → ℂ) i)) * dslope g c s := by
  have hcb : c ∈ ball s₀ r := by
    rw [mem_closedBall] at hc
    rw [mem_ball]
    linarith
  refine ⟨Fin.forall_fin_succ.mpr ⟨by simpa using hc, fun j => by simpa using hz j⟩,
    (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem hcb)).mpr hg, fun s hs => ?_⟩
  rw [Fin.prod_univ_succ, hfg s hs]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have h := sub_smul_dslope g c s
  rw [hgc, sub_zero, smul_eq_mul] at h
  rw [← h]
  ring

/-- C27. Removing the zeros in `|s − s₀| ≤ r/2`: if `f` is differentiable on `|s − s₀| ≤ r`,
`f(s₀) ≠ 0` and `|f| ≤ e^M |f(s₀)|` there, then `f = ∏ (s − zᵢ) · g` on that disc with all
`zᵢ` in `|s − s₀| ≤ r/2`, `g` differentiable and zero-free on `|s − s₀| ≤ r/2`, and
`n log 2 ≤ M`. -/
theorem exists_zeros_factor {f : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall s₀ r)) (hf0 : f s₀ ≠ 0)
    (hM : ∀ s ∈ closedBall s₀ r, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ∃ (n : ℕ) (z : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, z i ∈ closedBall s₀ (r / 2)) ∧
      DifferentiableOn ℂ g (closedBall s₀ r) ∧
      (∀ s ∈ closedBall s₀ r, f s = (∏ i, (s - z i)) * g s) ∧
      (∀ s ∈ closedBall s₀ (r / 2), g s ≠ 0) ∧ n * Real.log 2 ≤ M := by
  by_contra hne
  have step : ∀ n : ℕ, ∃ (z : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, z i ∈ closedBall s₀ (r / 2)) ∧
      DifferentiableOn ℂ g (closedBall s₀ r) ∧
      ∀ s ∈ closedBall s₀ r, f s = (∏ i, (s - z i)) * g s := by
    intro n
    induction n with
    | zero => exact ⟨Fin.elim0, f, fun i => i.elim0, hf, fun s _ => by simp⟩
    | succ k ih =>
      obtain ⟨z, g, hz, hg, hfg⟩ := ih
      have hzero : ∃ c ∈ closedBall s₀ (r / 2), g c = 0 := by
        by_contra h0
        exact hne ⟨k, z, g, hz, hg, hfg, fun s hs hgs => h0 ⟨s, hs, hgs⟩,
          card_mul_log_two_le hr hz hg hfg hf0 hM⟩
      obtain ⟨c, hc, hgc⟩ := hzero
      obtain ⟨h1, h2, h3⟩ := factor_step hz hg hfg hc hgc hr
      exact ⟨_, _, h1, h2, h3⟩
  obtain ⟨z, g, hz, hg, hfg⟩ := step (⌊M / Real.log 2⌋₊ + 1)
  have hb := card_mul_log_two_le hr hz hg hfg hf0 hM
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt := Nat.lt_floor_add_one (M / Real.log 2)
  rw [div_lt_iff₀ hl] at hlt
  push_cast at hb
  linarith

/-- C27. Multiplicities: if `f = ∏ (s − zᵢ) · g` near `ρ` with `g` analytic at `ρ` and
`g(ρ) ≠ 0`, then the order of vanishing of `f` at `ρ` is the number of `i` with `zᵢ = ρ`. -/
theorem analyticOrderNatAt_eq_card_of_factor {f g : ℂ → ℂ} {n : ℕ} {z : Fin n → ℂ} {ρ : ℂ}
    (hg : AnalyticAt ℂ g ρ) (hgρ : g ρ ≠ 0)
    (hfg : f =ᶠ[𝓝 ρ] fun s => (∏ i, (s - z i)) * g s) :
    analyticOrderNatAt f ρ = (Finset.univ.filter fun i => z i = ρ).card := by
  have hP : ∀ s, ∏ i, (s - z i) = (s - ρ) ^ (Finset.univ.filter fun i => z i = ρ).card *
      ∏ i ∈ Finset.univ.filter (fun i => ¬ z i = ρ), (s - z i) := by
    intro s
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => z i = ρ)]
    congr 1
    exact Finset.prod_eq_pow_card fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have hQ : AnalyticAt ℂ
      (fun s => (∏ i ∈ Finset.univ.filter (fun i => ¬ z i = ρ), (s - z i)) * g s) ρ :=
    (Finset.analyticAt_fun_prod _ fun i _ => by fun_prop).mul hg
  have hfA : AnalyticAt ℂ f ρ := by
    rw [analyticAt_congr hfg]
    exact (Finset.analyticAt_fun_prod _ fun i _ => by fun_prop).mul hg
  have hord : analyticOrderAt f ρ = ((Finset.univ.filter fun i => z i = ρ).card : ℕ∞) := by
    rw [hfA.analyticOrderAt_eq_natCast]
    refine ⟨_, hQ, ?_, ?_⟩
    · exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi =>
        sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hi).2)) hgρ
    · filter_upwards [hfg] with s hs
      rw [hs, hP, smul_eq_mul, mul_assoc]
  simp [analyticOrderNatAt, hord]

/-- `f′/f − ∑ 1/(s − zᵢ) = g′/g` for `f = ∏ (s − zᵢ) · g` at an interior point with
`f(s) ≠ 0`. -/
private lemma logDeriv_factor {f g : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} {n : ℕ} {z : Fin n → ℂ}
    (hg : DifferentiableOn ℂ g (closedBall s₀ r))
    (hfg : ∀ s ∈ closedBall s₀ r, f s = (∏ i, (s - z i)) * g s)
    {s : ℂ} (hs : s ∈ ball s₀ r) (hfs : f s ≠ 0) :
    deriv f s / f s - ∑ i, 1 / (s - z i) = deriv g s / g s := by
  have hU : closedBall s₀ r ∈ 𝓝 s := closedBall_mem_nhds_of_mem hs
  have hsU : s ∈ closedBall s₀ r := ball_subset_closedBall hs
  have hP0 : ∏ i, (s - z i) ≠ 0 := by
    intro h
    apply hfs
    rw [hfg s hsU, h, zero_mul]
  have hg0 : g s ≠ 0 := by
    intro h
    apply hfs
    rw [hfg s hsU, h, mul_zero]
  have hzs : ∀ i, s ≠ z i := fun i h =>
    hP0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, sub_self]))
  have hd : HasDerivAt (fun w => (∏ i, (w - z i)) * g w)
      ((∏ i, (s - z i)) * (∑ i, 1 / (s - z i)) * g s + (∏ i, (s - z i)) * deriv g s) s :=
    (hasDerivAt_prod_sub z hzs).mul (hg.differentiableAt hU).hasDerivAt
  have hfeq : f =ᶠ[𝓝 s] fun w => (∏ i, (w - z i)) * g w := Filter.eventually_of_mem hU hfg
  rw [hfeq.deriv_eq, hd.deriv, hfg s hsU]
  have h1 : ((∏ i, (s - z i)) * (∑ i, 1 / (s - z i)) * g s + (∏ i, (s - z i)) * deriv g s) /
      ((∏ i, (s - z i)) * g s) = (∑ i, 1 / (s - z i)) + deriv g s / g s := by
    rw [show (∏ i, (s - z i)) * (∑ i, 1 / (s - z i)) * g s + (∏ i, (s - z i)) * deriv g s =
        (∏ i, (s - z i)) * ((∑ i, 1 / (s - z i)) * g s + deriv g s) by ring,
      mul_div_mul_left _ _ hP0, add_div, mul_div_assoc, div_self hg0, mul_one]
  rw [h1]
  ring

/-- `M ≥ 0` is forced by `|g(s₀)| ≤ e^M |g(s₀)|` with `g(s₀) ≠ 0`. -/
private lemma nonneg_of_norm_le_exp {a M : ℝ} (ha : 0 < a) (h : a ≤ Real.exp M * a) :
    0 ≤ M := by
  by_contra hneg
  have h1 : Real.exp M < Real.exp 0 := Real.exp_lt_exp.mpr (not_le.mp hneg)
  rw [Real.exp_zero] at h1
  nlinarith

/-- C27. Landau's lemma inside the quarter disc: for `f = ∏ (s − zᵢ) · g` as in
`exists_zeros_factor`, `|f′(s)/f(s) − ∑ 1/(s − zᵢ)| ≤ 48M/r` for `|s − s₀| ≤ r/4` with
`f(s) ≠ 0`. -/
theorem norm_logDeriv_sub_sum_le {f g : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} {n : ℕ} {z : Fin n → ℂ}
    (hr : 0 < r) (hz : ∀ i, z i ∈ closedBall s₀ (r / 2))
    (hg : DifferentiableOn ℂ g (closedBall s₀ r))
    (hfg : ∀ s ∈ closedBall s₀ r, f s = (∏ i, (s - z i)) * g s)
    (hg0 : ∀ s ∈ closedBall s₀ (r / 2), g s ≠ 0)
    (hM : ∀ s ∈ closedBall s₀ r, ‖f s‖ ≤ Real.exp M * ‖f s₀‖)
    {s : ℂ} (hs : s ∈ closedBall s₀ (r / 4)) (hfs : f s ≠ 0) :
    ‖deriv f s / f s - ∑ i, 1 / (s - z i)‖ ≤ 48 * M / r := by
  have hρ : ‖s - s₀‖ ≤ r / 4 := by rwa [mem_closedBall, dist_eq_norm] at hs
  have hρ0 := norm_nonneg (s - s₀)
  have hsb : s ∈ ball s₀ (r / 2) := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hsr : s ∈ ball s₀ r := ball_subset_ball (by linarith) hsb
  have hsub : ball s₀ (r / 2) ⊆ closedBall s₀ r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [logDeriv_factor hg hfg hsr hfs]
  have hgb := norm_le_of_factor hr hz hg hfg hM
  have hM0 : 0 ≤ M := nonneg_of_norm_le_exp
    (norm_pos_iff.mpr (hg0 s₀ (mem_closedBall_self (by linarith))))
    (hgb s₀ (mem_closedBall_self hr.le))
  have hh := norm_logDeriv_le_of_zeroFree_of_mem_ball (hg.mono hsub)
    (fun w hw => hg0 w (ball_subset_closedBall hw)) (fun w hw => hgb w (hsub hw)) hsb
  refine hh.trans ?_
  have hpos : 0 < (r / 2 - ‖s - s₀‖) ^ 2 := pow_pos (by linarith) 2
  rw [div_le_div_iff₀ hpos hr]
  nlinarith [mul_nonneg hM0 (mul_nonneg (by linarith : (0 : ℝ) ≤ r / 4 - ‖s - s₀‖)
    (by linarith : (0 : ℝ) ≤ 5 * r / 6 - ‖s - s₀‖))]

/-- C27. Landau's lemma at the centre: under the hypotheses of `norm_logDeriv_sub_sum_le` and
`f(s₀) ≠ 0`, `|f′(s₀)/f(s₀) − ∑ 1/(s₀ − zᵢ)| ≤ 4M/r`. -/
theorem norm_logDeriv_sub_sum_le_center {f g : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} {n : ℕ}
    {z : Fin n → ℂ} (hr : 0 < r) (hz : ∀ i, z i ∈ closedBall s₀ (r / 2))
    (hg : DifferentiableOn ℂ g (closedBall s₀ r))
    (hfg : ∀ s ∈ closedBall s₀ r, f s = (∏ i, (s - z i)) * g s)
    (hg0 : ∀ s ∈ closedBall s₀ (r / 2), g s ≠ 0) (hf0 : f s₀ ≠ 0)
    (hM : ∀ s ∈ closedBall s₀ r, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ‖deriv f s₀ / f s₀ - ∑ i, 1 / (s₀ - z i)‖ ≤ 4 * M / r := by
  have hsub : ball s₀ (r / 2) ⊆ closedBall s₀ r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  rw [logDeriv_factor hg hfg (mem_ball_self hr) hf0]
  have hgb := norm_le_of_factor hr hz hg hfg hM
  have hh := norm_logDeriv_le_of_zeroFree (R := r / 2) (by linarith) (hg.mono hsub)
    (fun w hw => hg0 w (ball_subset_closedBall hw)) (fun w hw => hgb w (hsub hw))
  calc ‖deriv g s₀ / g s₀‖ ≤ 2 * M / (r / 2) := hh
    _ = 4 * M / r := by rw [div_div_eq_mul_div]; ring

/-- C27. Landau's lemma with zeros (Titchmarsh, Lemma 3.9 α). Let `f` be differentiable on
`|s − s₀| ≤ r`, `f(s₀) ≠ 0` and `|f| ≤ e^M |f(s₀)|` there. Then `z : Fin n → ℂ` lists the
zeros of `f` in `|s − s₀| ≤ r/2` with multiplicity, `n log 2 ≤ M`,
`|f′(s₀)/f(s₀) − ∑ 1/(s₀ − zᵢ)| ≤ 4M/r` and `|f′(s)/f(s) − ∑ 1/(s − zᵢ)| ≤ 48M/r` for
`|s − s₀| ≤ r/4` with `f(s) ≠ 0`. -/
theorem landau_zeros {f : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall s₀ r)) (hf0 : f s₀ ≠ 0)
    (hM : ∀ s ∈ closedBall s₀ r, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ∃ (n : ℕ) (z : Fin n → ℂ), (∀ i, z i ∈ closedBall s₀ (r / 2)) ∧
      (∀ ρ ∈ closedBall s₀ (r / 2),
        analyticOrderNatAt f ρ = (Finset.univ.filter fun i => z i = ρ).card) ∧
      n * Real.log 2 ≤ M ∧
      ‖deriv f s₀ / f s₀ - ∑ i, 1 / (s₀ - z i)‖ ≤ 4 * M / r ∧
      ∀ s ∈ closedBall s₀ (r / 4), f s ≠ 0 →
        ‖deriv f s / f s - ∑ i, 1 / (s - z i)‖ ≤ 48 * M / r := by
  obtain ⟨n, z, g, hz, hg, hfg, hg0, hn⟩ := exists_zeros_factor hr hf hf0 hM
  refine ⟨n, z, hz, fun ρ hρ => ?_, hn,
    norm_logDeriv_sub_sum_le_center hr hz hg hfg hg0 hf0 hM,
    fun s hs hfs => norm_logDeriv_sub_sum_le hr hz hg hfg hg0 hM hs hfs⟩
  have hρb : ρ ∈ ball s₀ r := by
    rw [mem_closedBall] at hρ
    rw [mem_ball]
    linarith
  have hU : closedBall s₀ r ∈ 𝓝 ρ := closedBall_mem_nhds_of_mem hρb
  exact analyticOrderNatAt_eq_card_of_factor (hg.analyticAt hU) (hg0 ρ hρ)
    (Filter.eventually_of_mem hU hfg)

/-- `−Re a ≤ C − Re b` when `|a − b| ≤ C`. -/
private lemma neg_re_le_of_norm_sub_le {a b : ℂ} {C : ℝ} (h : ‖a - b‖ ≤ C) :
    -a.re ≤ C - b.re := by
  have h1 := Complex.abs_re_le_norm (a - b)
  rw [Complex.sub_re] at h1
  linarith [neg_abs_le (a.re - b.re)]

/-- C27. The one-sided form of Landau's lemma used in the 3–4–1 argument:
`−Re f′(s₀)/f(s₀) ≤ 4M/r − ∑ Re 1/(s₀ − zᵢ)` and `−Re f′(s)/f(s) ≤ 48M/r − ∑ Re 1/(s − zᵢ)` for
`|s − s₀| ≤ r/4` with `f(s) ≠ 0`, where `z` lists the zeros of `f` in `|s − s₀| ≤ r/2` with
multiplicity. -/
theorem landau_zeros_re {f : ℂ → ℂ} {s₀ : ℂ} {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (closedBall s₀ r)) (hf0 : f s₀ ≠ 0)
    (hM : ∀ s ∈ closedBall s₀ r, ‖f s‖ ≤ Real.exp M * ‖f s₀‖) :
    ∃ (n : ℕ) (z : Fin n → ℂ), (∀ i, z i ∈ closedBall s₀ (r / 2)) ∧
      (∀ ρ ∈ closedBall s₀ (r / 2),
        analyticOrderNatAt f ρ = (Finset.univ.filter fun i => z i = ρ).card) ∧
      n * Real.log 2 ≤ M ∧
      -(deriv f s₀ / f s₀).re ≤ 4 * M / r - ∑ i, (1 / (s₀ - z i)).re ∧
      ∀ s ∈ closedBall s₀ (r / 4), f s ≠ 0 →
        -(deriv f s / f s).re ≤ 48 * M / r - ∑ i, (1 / (s - z i)).re := by
  obtain ⟨n, z, hz, hmult, hn, h0, h1⟩ := landau_zeros hr hf hf0 hM
  refine ⟨n, z, hz, hmult, hn, ?_, fun s hs hfs => ?_⟩
  · rw [← Complex.re_sum]
    exact neg_re_le_of_norm_sub_le h0
  · rw [← Complex.re_sum]
    exact neg_re_le_of_norm_sub_le (h1 s hs hfs)


/-- C32. Landau's lemma for ζ at one centre. Let `Re s₀ > 1`, `0 < r < |s₀ − 1|` and
`|ζ(s)| ≤ e^M |ζ(s₀)|` for `|s − s₀| ≤ r`. Then `−Re ζ′/ζ(s₀) ≤ 4M/r`, and
`−Re ζ′/ζ(s₀) ≤ 4M/r − Re 1/(s₀ − ρ)` for every zero `ρ` of ζ with `|s₀ − ρ| ≤ r/2`. -/
theorem neg_re_logDeriv_zeta_le_of_zero {s₀ : ℂ} {r M : ℝ} (hs₀ : 1 < s₀.re) (hr : 0 < r)
    (h1 : r < ‖s₀ - 1‖)
    (hM : ∀ s ∈ closedBall s₀ r, ‖riemannZeta s‖ ≤ Real.exp M * ‖riemannZeta s₀‖) :
    -(deriv riemannZeta s₀ / riemannZeta s₀).re ≤ 4 * M / r ∧
      ∀ ρ ∈ closedBall s₀ (r / 2), riemannZeta ρ = 0 →
        -(deriv riemannZeta s₀ / riemannZeta s₀).re ≤ 4 * M / r - (1 / (s₀ - ρ)).re := by
  have hdiff : DifferentiableOn ℂ riemannZeta (closedBall s₀ r) := by
    intro s hs
    have hs1 : s ≠ 1 := by
      rintro rfl
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hs
      linarith
    exact (differentiableAt_riemannZeta hs1).differentiableWithinAt
  have hz0 : riemannZeta s₀ ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs₀
  obtain ⟨n, z, g, hz, hg, hfg, hg0, -⟩ := exists_zeros_factor hr hdiff hz0 hM
  have hc := neg_re_le_of_norm_sub_le
    (norm_logDeriv_sub_sum_le_center hr hz hg hfg hg0 hz0 hM)
  rw [Complex.re_sum] at hc
  have hsub : closedBall s₀ (r / 2) ⊆ closedBall s₀ r :=
    closedBall_subset_closedBall (by linarith)
  have hzre : ∀ i, (z i).re < 1 := by
    intro i
    by_contra hge
    have hp : ∏ j, (z i - z j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (z i))
    have hzi : riemannZeta (z i) = 0 := by
      rw [hfg (z i) (hsub (hz i)), hp, zero_mul]
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hzi
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (1 / (s₀ - z i)).re := by
    intro i _
    rw [one_div, Complex.inv_re, Complex.sub_re]
    exact div_nonneg (by linarith [hzre i]) (Complex.normSq_nonneg _)
  have hsum : 0 ≤ ∑ i, (1 / (s₀ - z i)).re := Finset.sum_nonneg hterm
  refine ⟨by linarith, fun ρ hρ hζρ => ?_⟩
  have hprod : ∏ i, (ρ - z i) = 0 := by
    have h := hfg ρ (hsub hρ)
    rw [hζρ] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hg0 ρ hρ)
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hzi : z i = ρ := (sub_eq_zero.mp hi).symm
  have hle := Finset.single_le_sum hterm (Finset.mem_univ i)
  rw [hzi] at hle
  linarith

/-- C32. Zero exclusion at one height (Titchmarsh, §3.10). Let `σ₀ > 1`, `0 < r < |γ|`,
`Re(−ζ′/ζ(σ₀)) ≤ 1/(σ₀ − 1) + A`, and `|ζ(s)| ≤ e^M |ζ(s₀)|` for `|s − s₀| ≤ r`, both for
`s₀ = σ₀ + iγ` and for `s₀ = σ₀ + 2iγ`. If `ζ(β + iγ) = 0` and `σ₀ − β ≤ r/2`, then
`4/(σ₀ − β) ≤ 3/(σ₀ − 1) + 3A + 20M/r`. -/
theorem zero_exclusion_at_height {σ₀ γ β r M A : ℝ} (hσ₀ : 1 < σ₀) (hr : 0 < r)
    (hrγ : r < |γ|)
    (hA : (-deriv riemannZeta (σ₀ : ℂ) / riemannZeta (σ₀ : ℂ)).re ≤ 1 / (σ₀ - 1) + A)
    (hM1 : ∀ s ∈ closedBall ((σ₀ : ℂ) + γ * I) r,
      ‖riemannZeta s‖ ≤ Real.exp M * ‖riemannZeta ((σ₀ : ℂ) + γ * I)‖)
    (hM2 : ∀ s ∈ closedBall ((σ₀ : ℂ) + 2 * γ * I) r,
      ‖riemannZeta s‖ ≤ Real.exp M * ‖riemannZeta ((σ₀ : ℂ) + 2 * γ * I)‖)
    (hβ : riemannZeta ((β : ℂ) + γ * I) = 0) (hβr : σ₀ - β ≤ r / 2) :
    4 / (σ₀ - β) ≤ 3 / (σ₀ - 1) + 3 * A + 20 * M / r := by
  have hre1 : 1 < ((σ₀ : ℂ) + γ * I).re := by simpa using hσ₀
  have hre2 : 1 < ((σ₀ : ℂ) + 2 * γ * I).re := by simpa using hσ₀
  have hd1 : r < ‖(σ₀ : ℂ) + γ * I - 1‖ := by
    have h := Complex.abs_im_le_norm ((σ₀ : ℂ) + γ * I - 1)
    have him : ((σ₀ : ℂ) + γ * I - 1).im = γ := by simp
    rw [him] at h
    linarith
  have hd2 : r < ‖(σ₀ : ℂ) + 2 * γ * I - 1‖ := by
    have h := Complex.abs_im_le_norm ((σ₀ : ℂ) + 2 * γ * I - 1)
    have him : ((σ₀ : ℂ) + 2 * γ * I - 1).im = 2 * γ := by simp <;> ring
    rw [him, abs_mul, abs_two] at h
    linarith [abs_nonneg γ]
  have hβ1 : β < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (by simpa using not_lt.mp hge) hβ
  have hpos : 0 < σ₀ - β := by linarith
  have hρ : (β : ℂ) + γ * I ∈ closedBall ((σ₀ : ℂ) + γ * I) (r / 2) := by
    rw [mem_closedBall, dist_eq_norm,
      show (β : ℂ) + γ * I - ((σ₀ : ℂ) + γ * I) = ((β - σ₀ : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_pos hpos]
    exact hβr
  have hval : (1 / ((σ₀ : ℂ) + γ * I - ((β : ℂ) + γ * I))).re = 1 / (σ₀ - β) := by
    rw [show (σ₀ : ℂ) + γ * I - ((β : ℂ) + γ * I) = ((σ₀ - β : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  obtain ⟨-, h1⟩ := neg_re_logDeriv_zeta_le_of_zero hre1 hr hd1 hM1
  have hb1 := h1 _ hρ hβ
  rw [hval] at hb1
  obtain ⟨hb2, -⟩ := neg_re_logDeriv_zeta_le_of_zero hre2 hr hd2 hM2
  have h341 := three_four_one_logDeriv_zeta hσ₀ γ
  simp only [neg_div, Complex.neg_re] at h341 hA
  have e1 : 4 * M / r = 4 * (M / r) := by ring
  rw [e1] at hb1 hb2
  rw [show 4 / (σ₀ - β) = 4 * (1 / (σ₀ - β)) by ring,
    show 3 / (σ₀ - 1) = 3 * (1 / (σ₀ - 1)) by ring, show 20 * M / r = 20 * (M / r) by ring]
  linarith

end
end Farey
