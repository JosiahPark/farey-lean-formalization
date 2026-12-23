import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv

/-!
# E15 · Residues in rectangles

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1, the paragraphs
"Contour shift" and "Residues". The smoothed Perron integral of the inert-prime sum is moved from
Re s = 2 to a line left of the critical line; the poles crossed are the double pole at s = 1 (the
simple pole of the logarithmic derivatives times the factor 1/(s − 1) of the Perron kernel) and
simple poles at the zeros on the critical line. Item E9 does this on rectangles of finite height,
and this file supplies the residue theorem it needs for such rectangles. Mathlib proves
Cauchy's theorem for rectangles but has no residue theorem for them.

## Notation

`rectIntegral f z w` is the integral of f over the positively oriented boundary of the rectangle
with lower left corner z and upper right corner w, written as in Mathlib's
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`:
∫_{Re z}^{Re w} f(x + i Im z) dx − ∫_{Re z}^{Re w} f(x + i Im w) dx
+ i ∫_{Im z}^{Im w} f(Re w + iy) dy − i ∫_{Im z}^{Im w} f(Re z + iy) dy.
For z = a + iT₁ and w = b + iT₂ this is the boundary of [a, b] × [T₁, T₂].
`principalPart r r' ρ s` is r/(s − ρ) + r′/(s − ρ)².

## Proved here

* `rectIntegral_eq_zero_of_differentiableOn`: Cauchy's theorem in this notation (Mathlib).
* `differentiableAt_principalPart`: the principal part is holomorphic at every s ≠ ρ.
* `rectIntegral_principalPart`: for ρ in the open rectangle (Re z < Re ρ < Re w,
  Im z < Im ρ < Im w), the boundary integral of r/(s − ρ) + r′/(s − ρ)² is 2πi r. The proof is
  the fundamental theorem of calculus on each side: −r′/(s − ρ) is a primitive of r′/(s − ρ)²
  everywhere off ρ, and r log(s − ρ) is a primitive of r/(s − ρ) on the bottom, top and right
  sides, where s − ρ stays off the closed negative real axis, while r log(ρ − s) is one on the
  left side. The four sides telescope to r(log v − log(−v)) at the two left corners, which is
  πi r at the upper corner (Im v > 0) and −πi r at the lower one (Im v < 0).
* `rectIntegral_eq_residues` (the item): let S be a finite set of points of the open rectangle,
  let f be complex differentiable at every point of the closed rectangle outside S, and at each
  ρ ∈ S let f(s) − r(ρ)/(s − ρ) − r′(ρ)/(s − ρ)² agree on a punctured neighbourhood of ρ with a
  function complex differentiable at ρ. Then the boundary integral of f is 2πi ∑_{ρ∈S} r(ρ).
  Subtracting all principal parts and filling in the removable singularities gives a function
  complex differentiable on the closed rectangle (Cauchy's theorem applies), equal to
  f − ∑ principal parts on the boundary, which avoids S; the principal parts are integrated by
  `rectIntegral_principalPart`.
* `rectIntegral_eq_residues_of_isOpen`: the same with f holomorphic on an open set containing the
  closed rectangle except at S, the wording of the roadmap item.
* `rectIntegral_eq_residues_of_simple`: the case of simple poles (r′ = 0), the form produced at
  the zeros by `neg_logDeriv_LFunction_eq_residue_add` (E12).

Nothing is weaker than the roadmap statement: no ordering of the corners is assumed beyond what
the poles force, and the hypothesis at each pole asks only for complex differentiability at ρ of
the regular part. The proof does not use the Gaussian route suggested in the roadmap (C13, C14):
explicit primitives make the vertical limits unnecessary. Not proved here: the contour shift of
the Perron integral with the zero sum (item E9), the local formula for L′/L (E14) and the bounds
on the horizontal sides.
-/

namespace Farey

open Complex Set Filter Topology
open scoped Interval Real

noncomputable section

/-! ### The boundary integral of a rectangle -/

/-- E15. The integral of f over the positively oriented boundary of the rectangle with lower left
corner z and upper right corner w, in the form of Mathlib's Cauchy theorem for rectangles. -/
def rectIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, f (re z + y * I))

/-- E15. The principal part r/(s − ρ) + r′/(s − ρ)² of a pole at ρ with residue r. -/
def principalPart (r r' ρ s : ℂ) : ℂ := r / (s - ρ) + r' / (s - ρ) ^ 2

/-- E15. Cauchy's theorem for rectangles: the boundary integral of a function complex
differentiable on the closed rectangle vanishes. -/
theorem rectIntegral_eq_zero_of_differentiableOn {f : ℂ → ℂ} {z w : ℂ}
    (hf : DifferentiableOn ℂ f ([[z.re, w.re]] ×ℂ [[z.im, w.im]])) : rectIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w hf

/-- E15. The four sides of the rectangle: points of the closed rectangle on one of its four
lines. -/
private def rectSides (z w : ℂ) : Set ℂ :=
  {s | s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]] ∧
    (s.re = z.re ∨ s.re = w.re ∨ s.im = z.im ∨ s.im = w.im)}

private lemma mem_rectSides {z w s : ℂ} : s ∈ rectSides z w ↔
    s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]] ∧
      (s.re = z.re ∨ s.re = w.re ∨ s.im = z.im ∨ s.im = w.im) := Iff.rfl

private lemma bottom_mem {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + z.im * I ∈ rectSides z w :=
  mem_rectSides.mpr ⟨mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩, by simp⟩

private lemma top_mem {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) :
    (x : ℂ) + w.im * I ∈ rectSides z w :=
  mem_rectSides.mpr ⟨mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩, by simp⟩

private lemma right_mem {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (w.re : ℂ) + y * I ∈ rectSides z w :=
  mem_rectSides.mpr ⟨mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩, by simp⟩

private lemma left_mem {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) :
    (z.re : ℂ) + y * I ∈ rectSides z w :=
  mem_rectSides.mpr ⟨mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩, by simp⟩

/-- E15. A point of the open rectangle is not on its sides. -/
private lemma rectSides_ne {z w ρ s : ℂ} (hs : s ∈ rectSides z w) (h₁ : z.re < ρ.re)
    (h₂ : ρ.re < w.re) (h₃ : z.im < ρ.im) (h₄ : ρ.im < w.im) : s ≠ ρ := by
  rintro rfl
  rcases (mem_rectSides.mp hs).2 with h | h | h | h <;> linarith

private lemma continuousOn_bottom {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectSides z w)) :
    ContinuousOn (fun x : ℝ => f (x + z.im * I)) [[z.re, w.re]] :=
  ContinuousOn.comp' (f := fun x : ℝ => (x : ℂ) + z.im * I) hf (by fun_prop)
    fun _ hx => bottom_mem hx

private lemma continuousOn_top {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectSides z w)) :
    ContinuousOn (fun x : ℝ => f (x + w.im * I)) [[z.re, w.re]] :=
  ContinuousOn.comp' (f := fun x : ℝ => (x : ℂ) + w.im * I) hf (by fun_prop)
    fun _ hx => top_mem hx

private lemma continuousOn_right {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectSides z w)) :
    ContinuousOn (fun y : ℝ => f (re w + y * I)) [[z.im, w.im]] :=
  ContinuousOn.comp' (f := fun y : ℝ => (w.re : ℂ) + y * I) hf (by fun_prop)
    fun _ hy => right_mem hy

private lemma continuousOn_left {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectSides z w)) :
    ContinuousOn (fun y : ℝ => f (re z + y * I)) [[z.im, w.im]] :=
  ContinuousOn.comp' (f := fun y : ℝ => (z.re : ℂ) + y * I) hf (by fun_prop)
    fun _ hy => left_mem hy

/-- E15. The boundary integral only sees the values of f on the sides. -/
private lemma rectIntegral_congr {f g : ℂ → ℂ} {z w : ℂ} (h : EqOn f g (rectSides z w)) :
    rectIntegral f z w = rectIntegral g z w := by
  have e₁ : ∫ x : ℝ in z.re..w.re, f (x + z.im * I) = ∫ x : ℝ in z.re..w.re, g (x + z.im * I) :=
    intervalIntegral.integral_congr fun x hx => h (bottom_mem hx)
  have e₂ : ∫ x : ℝ in z.re..w.re, f (x + w.im * I) = ∫ x : ℝ in z.re..w.re, g (x + w.im * I) :=
    intervalIntegral.integral_congr fun x hx => h (top_mem hx)
  have e₃ : ∫ y : ℝ in z.im..w.im, f (re w + y * I) = ∫ y : ℝ in z.im..w.im, g (re w + y * I) :=
    intervalIntegral.integral_congr fun y hy => h (right_mem hy)
  have e₄ : ∫ y : ℝ in z.im..w.im, f (re z + y * I) = ∫ y : ℝ in z.im..w.im, g (re z + y * I) :=
    intervalIntegral.integral_congr fun y hy => h (left_mem hy)
  rw [rectIntegral, rectIntegral, e₁, e₂, e₃, e₄]

/-- E15. Additivity of the boundary integral for functions continuous on the sides. -/
private lemma rectIntegral_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectSides z w))
    (hg : ContinuousOn g (rectSides z w)) :
    rectIntegral (fun s => f s + g s) z w = rectIntegral f z w + rectIntegral g z w := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_add (continuousOn_bottom hf).intervalIntegrable
      (continuousOn_bottom hg).intervalIntegrable,
    intervalIntegral.integral_add (continuousOn_top hf).intervalIntegrable
      (continuousOn_top hg).intervalIntegrable,
    intervalIntegral.integral_add (continuousOn_right hf).intervalIntegrable
      (continuousOn_right hg).intervalIntegrable,
    intervalIntegral.integral_add (continuousOn_left hf).intervalIntegrable
      (continuousOn_left hg).intervalIntegrable]
  simp only [smul_eq_mul]
  ring

/-- E15. The boundary integral of a finite sum of functions continuous on the sides. -/
private lemma rectIntegral_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {z w : ℂ}
    (hf : ∀ i ∈ S, ContinuousOn (f i) (rectSides z w)) :
    rectIntegral (fun s => ∑ i ∈ S, f i s) z w = ∑ i ∈ S, rectIntegral (f i) z w := by
  simp only [rectIntegral]
  rw [intervalIntegral.integral_finsetSum fun i hi =>
      (continuousOn_bottom (hf i hi)).intervalIntegrable,
    intervalIntegral.integral_finsetSum fun i hi =>
      (continuousOn_top (hf i hi)).intervalIntegrable,
    intervalIntegral.integral_finsetSum fun i hi =>
      (continuousOn_right (hf i hi)).intervalIntegrable,
    intervalIntegral.integral_finsetSum fun i hi =>
      (continuousOn_left (hf i hi)).intervalIntegrable,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum,
    Finset.smul_sum]

/-! ### Primitives on the sides -/

/-- E15. A horizontal side: ∫_a^b f(x + ci) dx = F(b + ci) − F(a + ci) when F′ = f on it. -/
private lemma integral_horizontal_of_hasDerivAt {f F : ℂ → ℂ} {a b c : ℝ}
    (hF : ∀ x ∈ [[a, b]], HasDerivAt F (f (x + c * I)) (x + c * I))
    (hf : ContinuousOn (fun x : ℝ => f (x + c * I)) [[a, b]]) :
    ∫ x : ℝ in a..b, f (x + c * I) = F (b + c * I) - F (a + c * I) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => F (x + c * I))
    (f' := fun x : ℝ => f (x + c * I))
    (fun x hx => ((hF x hx).comp_add_const (x : ℂ) ((c : ℂ) * I)).comp_ofReal)
    hf.intervalIntegrable

/-- E15. A vertical side: i ∫_c^d f(r + iy) dy = F(r + di) − F(r + ci) when F′ = f on it. -/
private lemma integral_vertical_of_hasDerivAt {f F : ℂ → ℂ} {c d r : ℝ}
    (hF : ∀ y ∈ [[c, d]], HasDerivAt F (f (r + y * I)) (r + y * I))
    (hf : ContinuousOn (fun y : ℝ => f (r + y * I)) [[c, d]]) :
    I • ∫ y : ℝ in c..d, f (r + y * I) = F (r + d * I) - F (r + c * I) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y : ℝ => F (r + y * I)) (f' := fun y : ℝ => f (r + y * I) * I)
    (fun y hy => by
      have h₁ : HasDerivAt (fun y : ℝ => (r : ℂ) + (y : ℂ) * I) I y := by
        simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (r : ℂ)
      exact HasDerivAt.comp (h := fun y : ℝ => (r : ℂ) + (y : ℂ) * I) y (hF y hy) h₁)
    (hf.mul continuousOn_const).intervalIntegrable
  rw [smul_eq_mul, ← intervalIntegral.integral_const_mul, ← h]
  exact intervalIntegral.integral_congr fun y _ => mul_comm _ _

/-- E15. The boundary integral from primitives: F on the bottom, top and right sides and G on the
left side. Everything telescopes to the two left corners. -/
private lemma rectIntegral_of_primitives {f F G : ℂ → ℂ} {z w : ℂ}
    (hf : ContinuousOn f (rectSides z w))
    (hb : ∀ x ∈ [[z.re, w.re]], HasDerivAt F (f (x + z.im * I)) (x + z.im * I))
    (ht : ∀ x ∈ [[z.re, w.re]], HasDerivAt F (f (x + w.im * I)) (x + w.im * I))
    (hr : ∀ y ∈ [[z.im, w.im]], HasDerivAt F (f (w.re + y * I)) (w.re + y * I))
    (hl : ∀ y ∈ [[z.im, w.im]], HasDerivAt G (f (z.re + y * I)) (z.re + y * I)) :
    rectIntegral f z w = (F (z.re + w.im * I) - G (z.re + w.im * I)) -
      (F (z.re + z.im * I) - G (z.re + z.im * I)) := by
  rw [rectIntegral, integral_horizontal_of_hasDerivAt hb (continuousOn_bottom hf),
    integral_horizontal_of_hasDerivAt ht (continuousOn_top hf),
    integral_vertical_of_hasDerivAt hr (continuousOn_right hf),
    integral_vertical_of_hasDerivAt hl (continuousOn_left hf)]
  ring

/-! ### The principal parts -/

/-- E15. The primitive r log(s − ρ) − r′/(s − ρ) of the principal part. -/
private def logPrim (ρ r r' s : ℂ) : ℂ := r * log (s - ρ) - r' * (s - ρ)⁻¹

/-- E15. The primitive r log(ρ − s) − r′/(s − ρ) of the principal part, used left of ρ. -/
private def logPrimNeg (ρ r r' s : ℂ) : ℂ := r * log (-(s - ρ)) - r' * (s - ρ)⁻¹

private lemma hasDerivAt_logPrim (r r' : ℂ) {ρ s : ℂ} (hs : s - ρ ∈ slitPlane) :
    HasDerivAt (logPrim ρ r r') (principalPart r r' ρ s) s := by
  have hne : s - ρ ≠ 0 := slitPlane_ne_zero hs
  have h₁ : HasDerivAt (fun y : ℂ => y - ρ) 1 s := (hasDerivAt_id' s).sub_const ρ
  have h := ((h₁.clog hs).const_mul r).fun_sub ((h₁.fun_inv hne).const_mul r')
  refine h.congr_deriv ?_
  simp only [principalPart]
  ring

private lemma hasDerivAt_logPrimNeg (r r' : ℂ) {ρ s : ℂ} (hs : -(s - ρ) ∈ slitPlane) :
    HasDerivAt (logPrimNeg ρ r r') (principalPart r r' ρ s) s := by
  have hne : s - ρ ≠ 0 := neg_ne_zero.mp (slitPlane_ne_zero hs)
  have h₁ : HasDerivAt (fun y : ℂ => y - ρ) 1 s := (hasDerivAt_id' s).sub_const ρ
  have h₂ : HasDerivAt (fun y : ℂ => -(y - ρ)) (-1) s := h₁.fun_neg
  have h := ((h₂.clog hs).const_mul r).fun_sub ((h₁.fun_inv hne).const_mul r')
  refine h.congr_deriv ?_
  rw [neg_div_neg_eq]
  simp only [principalPart]
  ring

/-- E15. log v − log(−v) = πi in the upper half-plane. -/
private lemma log_sub_log_neg_of_im_pos {v : ℂ} (hv : 0 < v.im) :
    log v - log (-v) = π * I := by
  apply Complex.ext
  · rw [sub_re, log_re, log_re, norm_neg]
    simp
  · rw [sub_im, log_im, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hv]
    simp

/-- E15. log v − log(−v) = −πi in the lower half-plane. -/
private lemma log_sub_log_neg_of_im_neg {v : ℂ} (hv : v.im < 0) :
    log v - log (-v) = -(π * I) := by
  apply Complex.ext
  · rw [sub_re, log_re, log_re, norm_neg]
    simp
  · rw [sub_im, log_im, log_im, arg_neg_eq_arg_add_pi_of_im_neg hv]
    simp

/-- E15. The principal part r/(s − ρ) + r′/(s − ρ)² is complex differentiable at every s ≠ ρ. -/
theorem differentiableAt_principalPart (r r' : ℂ) {ρ s : ℂ} (hs : s ≠ ρ) :
    DifferentiableAt ℂ (principalPart r r' ρ) s := by
  have hne : s - ρ ≠ 0 := sub_ne_zero.mpr hs
  have h₁ : DifferentiableAt ℂ (fun y : ℂ => y - ρ) s := differentiableAt_id.sub_const ρ
  exact ((differentiableAt_const r).fun_div h₁ hne).fun_add
    ((differentiableAt_const r').fun_div (h₁.fun_pow 2) (pow_ne_zero 2 hne))

/-- E15. For ρ in the open rectangle, the boundary integral of r/(s − ρ) + r′/(s − ρ)² is 2πi r. -/
theorem rectIntegral_principalPart {z w ρ : ℂ} (h₁ : z.re < ρ.re) (h₂ : ρ.re < w.re)
    (h₃ : z.im < ρ.im) (h₄ : ρ.im < w.im) (r r' : ℂ) :
    rectIntegral (principalPart r r' ρ) z w = 2 * π * I * r := by
  have hcont : ContinuousOn (principalPart r r' ρ) (rectSides z w) := fun s hs =>
    (differentiableAt_principalPart r r'
      (rectSides_ne hs h₁ h₂ h₃ h₄)).continuousAt.continuousWithinAt
  rw [rectIntegral_of_primitives (F := logPrim ρ r r') (G := logPrimNeg ρ r r') hcont
    (fun _ _ => hasDerivAt_logPrim r r'
      (mem_slitPlane_iff.mpr (Or.inr (by simp; intro h; linarith))))
    (fun _ _ => hasDerivAt_logPrim r r'
      (mem_slitPlane_iff.mpr (Or.inr (by simp; intro h; linarith))))
    (fun _ _ => hasDerivAt_logPrim r r' (mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))))
    (fun _ _ => hasDerivAt_logPrimNeg r r'
      (mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))))]
  have e₁ := log_sub_log_neg_of_im_pos (v := (z.re : ℂ) + w.im * I - ρ) (by simp; linarith)
  have e₂ := log_sub_log_neg_of_im_neg (v := (z.re : ℂ) + z.im * I - ρ) (by simp; linarith)
  simp only [logPrim, logPrimNeg]
  linear_combination r * e₁ - r * e₂

/-! ### The residue theorem for rectangles -/

/-- E15. Residue theorem for rectangles. Let S be a finite set of points of the open rectangle with
corners z and w, let f be complex differentiable at every point of the closed rectangle outside
S, and at each ρ ∈ S let f(s) − r(ρ)/(s − ρ) − r′(ρ)/(s − ρ)² agree near ρ (for s ≠ ρ) with a
function complex differentiable at ρ. Then the integral of f over the positively oriented
boundary is 2πi ∑_{ρ∈S} r(ρ). -/
theorem rectIntegral_eq_residues {f : ℂ → ℂ} {z w : ℂ} (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im)
    (hf : ∀ s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]], s ∉ S → DifferentiableAt ℂ f s)
    (r r' : ℂ → ℂ)
    (hpole : ∀ ρ ∈ S, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, f s = r ρ / (s - ρ) + r' ρ / (s - ρ) ^ 2 + g s) :
    rectIntegral f z w = 2 * π * I * ∑ ρ ∈ S, r ρ := by
  classical
  choose! g hg hgf using hpole
  -- the regular part: f minus all principal parts, with the removable singularities filled in
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, H = fun s => if s ∈ S then
      g s s - ∑ ρ ∈ S.erase s, principalPart (r ρ) (r' ρ) ρ s
      else f s - ∑ ρ ∈ S, principalPart (r ρ) (r' ρ) ρ s := ⟨_, rfl⟩
  have hHd : ∀ s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]], DifferentiableAt ℂ H s := by
    intro s hs
    by_cases hsS : s ∈ S
    · have h₁ : ∀ᶠ u in 𝓝 s, u ∉ S.erase s :=
        (S.erase s).finite_toSet.isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase s S)
      have hev : H =ᶠ[𝓝 s] fun u => g s u - ∑ ρ ∈ S.erase s, principalPart (r ρ) (r' ρ) ρ u := by
        filter_upwards [h₁, eventually_nhdsWithin_iff.mp (hgf s hsS)] with u hu₁ hu₂
        by_cases hus : u = s
        · rw [hus]
          simp only [hH, hsS, ↓reduceIte]
        · have huS : u ∉ S := fun h => hu₁ (Finset.mem_erase.mpr ⟨hus, h⟩)
          simp only [hH, huS, ↓reduceIte]
          rw [← Finset.add_sum_erase S (fun ρ => principalPart (r ρ) (r' ρ) ρ u) hsS,
            hu₂ (Set.mem_compl_singleton_iff.mpr hus),
            show principalPart (r s) (r' s) s u = r s / (u - s) + r' s / (u - s) ^ 2 from rfl]
          ring
      have hd : DifferentiableAt ℂ
          (fun u => g s u - ∑ ρ ∈ S.erase s, principalPart (r ρ) (r' ρ) ρ u) s :=
        (hg s hsS).fun_sub (DifferentiableAt.fun_sum fun ρ hρ =>
          differentiableAt_principalPart (r ρ) (r' ρ) (Finset.ne_of_mem_erase hρ).symm)
      exact hd.congr_of_eventuallyEq hev
    · have hev : H =ᶠ[𝓝 s] fun u => f u - ∑ ρ ∈ S, principalPart (r ρ) (r' ρ) ρ u := by
        filter_upwards [S.finite_toSet.isClosed.isOpen_compl.mem_nhds hsS] with u hu
        have hu' : u ∉ S := hu
        simp only [hH, hu', ↓reduceIte]
      have hd : DifferentiableAt ℂ
          (fun u => f u - ∑ ρ ∈ S, principalPart (r ρ) (r' ρ) ρ u) s :=
        (hf s hs hsS).fun_sub (DifferentiableAt.fun_sum fun ρ hρ =>
          differentiableAt_principalPart (r ρ) (r' ρ) fun h => hsS (h ▸ hρ))
      exact hd.congr_of_eventuallyEq hev
  have hHon : DifferentiableOn ℂ H ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) :=
    fun s hs => (hHd s hs).differentiableWithinAt
  have hside : ∀ s ∈ rectSides z w, s ∉ S := fun s hs hsS => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hS s hsS
    exact rectSides_ne hs h₁ h₂ h₃ h₄ rfl
  have hPc : ∀ ρ ∈ S, ContinuousOn (principalPart (r ρ) (r' ρ) ρ) (rectSides z w) :=
    fun ρ hρ s hs => (differentiableAt_principalPart (r ρ) (r' ρ) (ρ := ρ) (s := s)
      fun h => hside s hs (h ▸ hρ)).continuousAt.continuousWithinAt
  have hfeq : EqOn f (fun s => H s + ∑ ρ ∈ S, principalPart (r ρ) (r' ρ) ρ s)
      (rectSides z w) := by
    intro s hs
    have hs' : s ∉ S := hside s hs
    simp only [hH, hs', ↓reduceIte, sub_add_cancel]
  rw [rectIntegral_congr hfeq,
    rectIntegral_add (hHon.continuousOn.mono fun s hs => (mem_rectSides.mp hs).1)
      (continuousOn_finsetSum S hPc),
    rectIntegral_eq_zero_of_differentiableOn hHon, zero_add, rectIntegral_finset_sum S hPc,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hS ρ hρ
  exact rectIntegral_principalPart h₁ h₂ h₃ h₄ (r ρ) (r' ρ)

/-- E15. Residue theorem for rectangles, for f holomorphic on an open set U containing the closed
rectangle except at the finite set S of the open rectangle. -/
theorem rectIntegral_eq_residues_of_isOpen {f : ℂ → ℂ} {z w : ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im)
    (hf : DifferentiableOn ℂ f (U \ S)) (r r' : ℂ → ℂ)
    (hpole : ∀ ρ ∈ S, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, f s = r ρ / (s - ρ) + r' ρ / (s - ρ) ^ 2 + g s) :
    rectIntegral f z w = 2 * π * I * ∑ ρ ∈ S, r ρ :=
  rectIntegral_eq_residues S hS (fun s hs hsS => (hf s ⟨hrect hs, hsS⟩).differentiableAt
    ((hU.sdiff S.finite_toSet.isClosed).mem_nhds ⟨hrect hs, hsS⟩)) r r' hpole

/-- E15. Residue theorem for rectangles with simple poles: f(s) − r(ρ)/(s − ρ) agrees near each
ρ ∈ S (for s ≠ ρ) with a function complex differentiable at ρ. -/
theorem rectIntegral_eq_residues_of_simple {f : ℂ → ℂ} {z w : ℂ} (S : Finset ℂ)
    (hS : ∀ ρ ∈ S, z.re < ρ.re ∧ ρ.re < w.re ∧ z.im < ρ.im ∧ ρ.im < w.im)
    (hf : ∀ s ∈ [[z.re, w.re]] ×ℂ [[z.im, w.im]], s ∉ S → DifferentiableAt ℂ f s)
    (r : ℂ → ℂ)
    (hpole : ∀ ρ ∈ S, ∃ g : ℂ → ℂ, DifferentiableAt ℂ g ρ ∧
      ∀ᶠ s in 𝓝[≠] ρ, f s = r ρ / (s - ρ) + g s) :
    rectIntegral f z w = 2 * π * I * ∑ ρ ∈ S, r ρ := by
  refine rectIntegral_eq_residues S hS hf r 0 fun ρ hρ => ?_
  obtain ⟨g, hg, hev⟩ := hpole ρ hρ
  refine ⟨g, hg, hev.mono fun s hs => ?_⟩
  rw [hs, Pi.zero_apply, zero_div, add_zero]

end

end Farey
