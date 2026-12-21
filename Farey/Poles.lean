import Farey.Mellin
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# B4 · Poles of the signed Mellin transform

We continue (2.3) by multiplying both numerator and denominator by s − 1.
The factor (s − 1) W(s) is 1 − 2^(1−s). The denominator uses the residue
of ζ at one. Thus the value at one is genuinely regular, independently of
the value assigned to `riemannZeta 1`. Statements at poles concern germs
on punctured neighborhoods, not values of division by zero.
-/

namespace Farey
open Filter
open scoped Topology
noncomputable section

/-- Remove the pole of ζ at one using its residue. -/
def regularZeta : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

private lemma regularZeta_near {s : ℂ} (hs : s ≠ 1) :
    regularZeta =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
  filter_upwards [isOpen_ne.mem_nhds hs] with z hz
  exact Function.update_of_ne hz _ _

private lemma regularZeta_away {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ regularZeta s := by
  have h : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  exact (h.mul (analyticOn_riemannZeta s hs)).congr (regularZeta_near hs).symm

theorem analyticAt_regularZeta (s : ℂ) : AnalyticAt ℂ regularZeta s := by
  rcases eq_or_ne s 1 with rfl | hs
  · apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (regularZeta_away hz).differentiableAt
    · simpa only [regularZeta, continuousAt_update_same] using riemannZeta_residue_one
  · exact regularZeta_away hs

private def signedNumerator (s : ℂ) : ℂ :=
  (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta (s + 1) / s

private lemma signedNumerator_eq {s : ℂ} (hs : s ≠ 1) :
    signedNumerator s = (s - 1) * multiplierW s * riemannZeta (s + 1) / s := by
  have h : 1 - (2 : ℂ) ^ (1 - s) = (s - 1) * multiplierW s := by
    rw [multiplierW_eq hs, show s - 1 = -(1 - s) by ring, neg_mul,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hs.symm), neg_sub]
  rw [signedNumerator, h]

private lemma analyticAt_signedNumerator {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ signedNumerator s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h1 : s + 1 ≠ 1 := by simpa using hs0
  have hz : AnalyticAt ℂ (fun z => riemannZeta (z + 1)) s :=
    (analyticOn_riemannZeta _ h1).comp (f := fun z : ℂ => z + 1) (by fun_prop)
  have hw : AnalyticAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s := by
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  exact (hw.mul hz).div analyticAt_id hs0

/-- Meromorphic continuation of the signed Mellin transform in (2.3). -/
def signedTransform : ℂ → ℂ := signedNumerator / regularZeta

theorem signedTransform_eq {s : ℂ} (hs : s ≠ 1) :
    signedTransform s = multiplierW s * riemannZeta (s + 1) / (s * riemannZeta s) := by
  rw [signedTransform, Pi.div_apply, signedNumerator_eq hs, regularZeta,
    Function.update_of_ne hs]
  have h : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (s - 1) * (s - 1)⁻¹ *
        (multiplierW s * riemannZeta (s + 1) * ((riemannZeta s)⁻¹ * s⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ h, one_mul]

theorem signedTransform_one : signedTransform 1 = 0 := by
  simp [signedTransform, signedNumerator]

theorem meromorphicAt_signedTransform {s : ℂ} (hs : 0 < s.re) :
    MeromorphicAt signedTransform s :=
  (analyticAt_signedNumerator hs).meromorphicAt.div (analyticAt_regularZeta s).meromorphicAt

theorem analyticAt_signedTransform {s : ℂ} (hs : 0 < s.re) (hz : riemannZeta s ≠ 0) :
    AnalyticAt ℂ signedTransform s := by
  apply (analyticAt_signedNumerator hs).div (analyticAt_regularZeta s)
  rcases eq_or_ne s 1 with rfl | h
  · simp [regularZeta]
  · rw [regularZeta, Function.update_of_ne h]
    exact mul_ne_zero (sub_ne_zero.mpr h) hz

/-- No cancellation at a zero. The equality keeps the full multiplicity. -/
theorem signedTransform_order {s : ℂ} (hs : 0 < s.re) (hz : riemannZeta s = 0) :
    meromorphicOrderAt signedTransform s = -meromorphicOrderAt riemannZeta s := by
  have hl : s.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have h1 : s ≠ 1 := fun h => by simp [h] at hl
  have hw : multiplierW s ≠ 0 := fun h => hl.ne (re_eq_one_of_multiplierW_eq_zero h)
  have hshift : 1 < (s + 1).re := by simpa using hs
  have hn : signedNumerator s ≠ 0 := by
    rw [signedNumerator_eq h1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) hw)
      (riemannZeta_ne_zero_of_one_lt_re hshift)) (fun he => by simp [he] at hs)
  have hreg : meromorphicOrderAt regularZeta s = meromorphicOrderAt riemannZeta s := by
    have ha : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
    exact (meromorphicOrderAt_congr ((regularZeta_near h1).filter_mono nhdsWithin_le_nhds)).trans
      (meromorphicOrderAt_mul_of_ne_zero ha (sub_ne_zero.mpr h1))
  rw [signedTransform, div_eq_mul_inv, meromorphicOrderAt_mul_of_ne_zero
    (analyticAt_signedNumerator hs) hn, meromorphicOrderAt_inv, hreg]

/-- Precisely the zeta zeros in the open right half-plane are poles. -/
theorem signedTransform_pole_iff {s : ℂ} (hs : 0 < s.re) :
    meromorphicOrderAt signedTransform s < 0 ↔ riemannZeta s = 0 := by
  constructor
  · intro hp
    by_contra hz
    exact hp.not_ge (analyticAt_signedTransform hs hz).meromorphicOrderAt_nonneg
  · intro hz
    have h1 : s ≠ 1 := fun h => riemannZeta_one_ne_zero (h ▸ hz)
    have ha := analyticOn_riemannZeta s h1
    have hpos : 0 < meromorphicOrderAt riemannZeta s := by
      apply (tendsto_zero_iff_meromorphicOrderAt_pos ha.meromorphicAt).mp
      rw [← hz]
      exact ha.continuousAt.continuousWithinAt
    have hfin : meromorphicOrderAt riemannZeta s ≠ ⊤ := by
      apply (meromorphicOrderAt_ne_top_iff_eventually_ne_zero ha.meromorphicAt).mpr
      have h := mem_codiscrete.mp (compl_mem_codiscrete_iff.mpr
        ⟨isClosed_riemannZetaZeros, isDiscrete_riemannZetaZeros⟩) s
      rw [compl_compl, disjoint_principal_right] at h
      exact h
    rw [signedTransform_order hs hz]
    lift meromorphicOrderAt riemannZeta s to ℤ using hfin with k hk
    exact_mod_cast neg_neg_of_pos (show 0 < k by exact_mod_cast hpos)

/-- A holomorphic germ agreeing on a punctured neighborhood excludes a zeta zero. -/
theorem zeta_ne_zero_of_signedTransform_extension {s : ℂ} (hs : 0 < s.re)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g s) (heq : signedTransform =ᶠ[𝓝[≠] s] g) :
    riemannZeta s ≠ 0 := by
  intro hz
  exact ((signedTransform_pole_iff hs).mpr hz).not_ge
    ((meromorphicAt_signedTransform hs).meromorphicOrderAt_nonneg_iff.mpr ⟨g, hg, heq⟩)

/-- Agreement with the convergent integral on its original half-plane. -/
theorem signedTransform_eq_mellin {s : ℂ} (hs : 1 < s.re) :
    signedTransform s = mellin (fun X : ℝ => (signedV X : ℂ)) (-s) := by
  rw [signedTransform_eq (fun h => by simp [h] at hs), mellin_signedV hs]

end
end Farey
