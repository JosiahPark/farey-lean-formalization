import Farey.Subpower
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The deduction in Corollary 4.4, conditional on Theorem 4.3

The zero set uses Mathlib's exclusions in `RiemannHypothesis`. The exponent
identity and its boundedness are inputs. No estimate for the sampled values
is assumed implicitly.
-/

namespace Farey
open Filter
noncomputable section

/-- Real parts of the nontrivial zeros in the statement of Mathlib's RH. -/
def zeroRealParts : Set ℝ :=
  {x | ∃ s : ℂ, riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 ∧ s.re = x}

/-- The completed functional equation reflects a zero to the right if its real
part is strictly less than one half. The gamma factor excludes the trivial zeros. -/
theorem reflect_zero_left {x : ℝ} (hx : x ∈ zeroRealParts) (hl : x < 1 / 2) :
    1 - x ∈ zeroRealParts := by
  obtain ⟨s, hz, hn, hs, rfl⟩ := hx
  have hs0 : s ≠ 0 := by
    intro he
    rw [he, riemannZeta_zero] at hz
    norm_num at hz
  have hg : Complex.Gammaℝ s ≠ 0 := by
    intro he
    obtain ⟨n, h⟩ := Complex.Gammaℝ_eq_zero_iff.mp he
    cases n with
    | zero => exact hs0 (by simpa using h)
    | succ n => exact hn ⟨n, by simpa only [Nat.cast_succ, neg_mul] using h⟩
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
  have hΛ := hz.resolve_right hg
  refine ⟨1 - s, ?_, ?_, ?_, by simp⟩
  · rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr (Ne.symm hs)),
      completedRiemannZeta_one_sub, hΛ, zero_div]
  · rintro ⟨n, hn'⟩
    have hr := congrArg Complex.re hn'
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact fun he => hs0 (by linear_combination -he)

/-- A bound on the rightmost zero suffices for both sides of the critical line. -/
theorem rh_iff_zero_upper_bound :
    RiemannHypothesis ↔ (1 / 2 : ℝ) ∈ upperBounds zeroRealParts := by
  constructor
  · intro h x hx
    obtain ⟨s, hz, hn, hs, rfl⟩ := hx
    exact (h s hz hn hs).le
  · intro h s hz hn hs
    have hx : s.re ∈ zeroRealParts := ⟨s, hz, hn, hs, rfl⟩
    refine le_antisymm (h hx) (le_of_not_gt fun hl => ?_)
    have hr : 1 - s.re ≤ 1 / 2 := h (reflect_zero_left hx hl)
    linarith

/-- The paper indexes samples from 1. Repeat the first scale at the unused
index 0 so that the denominator in D5 is positive at every natural number. -/
def sampleScale (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (a * ((max n 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))

theorem sampleScale_eq {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    sampleScale a n = Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  simp only [sampleScale, max_eq_left hn]

theorem one_lt_sampleScale {a : ℝ} (ha : 0 < a) (n : ℕ) :
    1 < sampleScale a n := by
  have hn : 0 < (max n 1 : ℕ) := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  exact Real.one_lt_exp_iff.mpr (mul_pos ha (Real.rpow_pos_of_pos (by exact_mod_cast hn) _))

theorem tendsto_sampleScale {a : ℝ} (ha : 0 < a) :
    Tendsto (sampleScale a) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop ha
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  exact (sampleScale_eq hn a).symm

/-- Apply D5 to the actual scale. D4 must still supply the last two hypotheses
for the paper's sequence `J n = J_K(Xₙ)`. -/
theorem rh_iff_subpower_of_exact_exponent (J : ℕ → ℝ) {a θ : ℝ} (ha : 0 < a)
    (hθ : IsLUB zeroRealParts θ)
    (hb : IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J (sampleScale a)))
    (hexact : limsup (negativePartExponent J (sampleScale a)) atTop = θ - 1 / 2) :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ≥ 1, -(C * (sampleScale a n) ^ ε) ≤ J n := by
  rw [← limsup_negativePartExponent_iff_subpower J (sampleScale a)
    (one_lt_sampleScale ha) (tendsto_sampleScale ha) hb, hexact, rh_iff_zero_upper_bound]
  constructor
  · intro h
    have hnonneg := le_limsup_of_frequently_le
      (Eventually.of_forall (negativePartExponent_nonneg J _ (one_lt_sampleScale ha))).frequently hb
    rw [hexact] at hnonneg
    exact le_antisymm (sub_nonpos.mpr (hθ.2 h)) hnonneg
  · intro h x hx
    have hle : x ≤ θ := hθ.1 hx
    linarith

theorem zeroRealParts_lub (hne : zeroRealParts.Nonempty) :
    IsLUB zeroRealParts (sSup zeroRealParts) := by
  refine isLUB_csSup hne ?_
  refine ⟨1, ?_⟩
  rintro _ ⟨s, hz, _, _, rfl⟩
  exact le_of_not_gt (fun h => riemannZeta_ne_zero_of_one_le_re h.le hz)

/-- Conditional Corollary 4.4 for Mathlib's RH. Eventual boundedness
and the exact exponent must still be supplied. For an empty zero set the
real supremum defaults to zero, contradicting the nonnegative limsup. -/
theorem rh_iff_sparse_of_exact_exponent
    (J : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hb : IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J (sampleScale a)))
    (hexp : limsup (negativePartExponent J (sampleScale a)) atTop =
      sSup zeroRealParts - 1 / 2) :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n ≥ 1, -(C * (sampleScale a n) ^ ε) ≤ J n := by
  have hne : zeroRealParts.Nonempty := by
    by_contra hempty
    have hn : ∀ᶠ n in atTop, 0 ≤ negativePartExponent J (sampleScale a) n :=
      Eventually.of_forall (negativePartExponent_nonneg J _ (one_lt_sampleScale ha))
    have hl := (le_liminf_of_le hb.isCobounded_ge hn).trans
      (liminf_le_limsup hb (isBoundedUnder_of_eventually_ge hn))
    rw [hexp, Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hl
    norm_num at hl
  exact rh_iff_subpower_of_exact_exponent J ha (zeroRealParts_lub hne) hb hexp

/-- Conditional on the sampled exponent formula, failure of RH forces
violations arbitrarily far out with one fixed positive exponent. -/
theorem frequent_violations_of_not_rh
    (J : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hb : IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J (sampleScale a)))
    (hexp : limsup (negativePartExponent J (sampleScale a)) atTop =
      sSup zeroRealParts - 1 / 2) (hoff : ¬ RiemannHypothesis) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N,
      J n < -(C * (sampleScale a n) ^ ε) := by
  by_contra h
  apply hoff
  apply (rh_iff_sparse_of_exact_exponent J a ha hb hexp).mpr
  intro ε hε
  by_contra hfail
  apply h
  refine ⟨ε, hε, ?_⟩
  intro C N
  by_contra htail
  apply hfail
  apply absorb_prefix J (fun n => (sampleScale a n) ^ ε)
    (fun n => Real.rpow_pos_of_pos (lt_trans zero_lt_one (one_lt_sampleScale ha n)) ε) N C
  intro n hn
  exact le_of_not_gt (fun hlt => htail ⟨n, hn, hlt⟩)

end
end Farey
