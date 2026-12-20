import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# The subpower lower-bound criterion

This standalone module proves the analytic D5 equivalence, without depending on
the construction of the sampled values. The primary statement uses convergence
to zero. A real-valued `Filter.limsup` version is supplied with the necessary
eventual upper-boundedness hypothesis: in a conditionally complete order, an
unbounded sequence can have the default real limsup value zero.
-/

open Filter

namespace Farey

/-- The nonnegative logarithmic growth exponent of the negative part. -/
noncomputable def negativePartExponent (J X : ℕ → ℝ) (n : ℕ) : ℝ :=
  Real.log (1 + max 0 (-J n)) / Real.log (X n)

theorem negativePartExponent_nonneg (J X : ℕ → ℝ)
    (hX : ∀ n, 1 < X n) (n : ℕ) : 0 ≤ negativePartExponent J X n := by
  exact div_nonneg (Real.log_nonneg (by linarith [le_max_left 0 (-J n)]))
    (Real.log_pos (hX n)).le

/-- A standalone finite-prefix absorption lemma; no information about the
specific sampling scheme is needed. -/
private theorem subpower_absorb_prefix (J W : ℕ → ℝ) (hw : ∀ n, 0 < W n)
    (N : ℕ) (C : ℝ) (tail : ∀ n ≥ N, -(C * W n) ≤ J n) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n ≥ 1, -(D * W n) ≤ J n := by
  induction N generalizing C with
  | zero =>
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    intro n _
    exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
      (le_max_left C 0) (hw n).le)) (tail n (Nat.zero_le n))
  | succ N ih =>
    let D := max C (-J N / W N)
    apply ih D
    intro n hn
    by_cases he : n = N
    · subst n
      have h : -J N ≤ D * W N := (div_le_iff₀ (hw N)).mp (le_max_right _ _)
      linarith
    · exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right
        (le_max_left C _) (hw n).le)) (tail n (by omega))

/-- Vanishing logarithmic growth implies every subpower lower bound, including
all indices `n ≥ 1` after absorption of the finite prefix. This direction does
not require `X` to tend to infinity. -/
theorem subpower_lower_bounds_of_tendsto (J X : ℕ → ℝ)
    (hX : ∀ n, 1 < X n)
    (h : Tendsto (negativePartExponent J X) atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ≥ 1, -(C * (X n) ^ ε) ≤ J n := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp h).2 ε hε)
  apply subpower_absorb_prefix J (fun n => (X n) ^ ε)
    (fun n => Real.rpow_pos_of_pos (by linarith [hX n]) ε) N 1
  intro n hn
  have hlog : Real.log (1 + max 0 (-J n)) ≤ ε * Real.log (X n) :=
    (div_le_iff₀ (Real.log_pos (hX n))).mp (hN n hn).le
  rw [← Real.log_rpow (by linarith [hX n] : 0 < X n) ε] at hlog
  have hb : 1 + max 0 (-J n) ≤ (X n) ^ ε :=
    (Real.log_le_log_iff (by positivity)
      (Real.rpow_pos_of_pos (by linarith [hX n]) ε)).mp hlog
  have := le_max_right 0 (-J n)
  linarith

/-- Every subpower lower bound implies vanishing logarithmic growth when the
sampling scale tends to infinity. Constants may depend on the exponent. -/
theorem tendsto_negativePartExponent_of_subpower (J X : ℕ → ℝ)
    (hX : ∀ n, 1 < X n) (hXtop : Tendsto X atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n ≥ 1, -(C * (X n) ^ ε) ≤ J n) :
    Tendsto (negativePartExponent J X) atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun n => lt_of_lt_of_le ha
      (negativePartExponent_nonneg J X hX n)
  · intro ε hε
    obtain ⟨C, hC, hbound⟩ := h (ε / 2) (by linarith)
    have hsmall : Tendsto (fun n => Real.log (1 + C) / Real.log (X n))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hXtop)
    filter_upwards [(tendsto_order.mp hsmall).2 (ε / 2) (by linarith),
      eventually_ge_atTop (1 : ℕ)] with n hn hn1
    have hpow : 1 ≤ (X n) ^ (ε / 2) :=
      Real.one_le_rpow (hX n).le (by linarith)
    have hneg : max 0 (-J n) ≤ C * (X n) ^ (ε / 2) := by
      apply max_le
      · positivity
      · linarith [hbound n hn1]
    have harg : 1 + max 0 (-J n) ≤ (1 + C) * (X n) ^ (ε / 2) := by
      nlinarith
    have hlog := Real.log_le_log (by positivity : 0 < 1 + max 0 (-J n)) harg
    rw [Real.log_mul (by linarith : 1 + C ≠ 0)
      (ne_of_gt (Real.rpow_pos_of_pos (by linarith [hX n]) (ε / 2))),
      Real.log_rpow (by linarith [hX n] : 0 < X n)] at hlog
    have hdiv : negativePartExponent J X n ≤
        Real.log (1 + C) / Real.log (X n) + ε / 2 := by
      unfold negativePartExponent
      apply (div_le_iff₀ (Real.log_pos (hX n))).mpr
      have hz : Real.log (X n) ≠ 0 := ne_of_gt (Real.log_pos (hX n))
      field_simp [hz]
      nlinarith
    linarith

/-- D5 in its convergence-to-zero formulation. This is equivalent to the
family of one-sided subpower bounds, with no extra boundedness assumption. -/
theorem tendsto_negativePartExponent_iff_subpower (J X : ℕ → ℝ)
    (hX : ∀ n, 1 < X n) (hXtop : Tendsto X atTop atTop) :
    Tendsto (negativePartExponent J X) atTop (nhds 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n ≥ 1, -(C * (X n) ^ ε) ≤ J n :=
  ⟨subpower_lower_bounds_of_tendsto J X hX,
    tendsto_negativePartExponent_of_subpower J X hX hXtop⟩

/-- For an eventually upper-bounded exponent, the ordinary real limsup
criterion is exactly the subpower lower-bound criterion. Nonnegativity supplies
the lower boundedness needed to turn vanishing limsup into convergence. -/
theorem limsup_negativePartExponent_iff_subpower (J X : ℕ → ℝ)
    (hX : ∀ n, 1 < X n) (hXtop : Tendsto X atTop atTop)
    (hb : IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J X)) :
    limsup (negativePartExponent J X) atTop = 0 ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n ≥ 1, -(C * (X n) ^ ε) ≤ J n := by
  rw [← tendsto_negativePartExponent_iff_subpower J X hX hXtop]
  constructor
  · intro hlim
    have hnonneg : ∀ᶠ n in atTop, 0 ≤ negativePartExponent J X n :=
      Eventually.of_forall (negativePartExponent_nonneg J X hX)
    exact tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le hb.isCobounded_ge hnonneg) hlim.le hb
      (isBoundedUnder_of_eventually_ge hnonneg)
  · exact fun ht => ht.limsup_eq

/-- A formulation without an external boundedness hypothesis: zero real
limsup *and* eventual upper boundedness are equivalent to all subpower bounds.
The conjunction avoids the default-value issue of real-valued `limsup`. -/
theorem bounded_limsup_negativePartExponent_iff_subpower (J X : ℕ → ℝ)
    (hX : ∀ n, 1 < X n) (hXtop : Tendsto X atTop atTop) :
    (IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J X) ∧
      limsup (negativePartExponent J X) atTop = 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n ≥ 1, -(C * (X n) ^ ε) ≤ J n := by
  constructor
  · rintro ⟨hb, hlim⟩
    exact (limsup_negativePartExponent_iff_subpower J X hX hXtop hb).mp hlim
  · intro h
    have ht := tendsto_negativePartExponent_of_subpower J X hX hXtop h
    exact ⟨ht.isBoundedUnder_le, ht.limsup_eq⟩

/-- For a nonempty reflection-invariant set of real parts with least upper
bound Θ, the boundary is 1/2 precisely when every point is on the line. -/
theorem reflected_boundary_iff (S : Set ℝ) (Θ : ℝ) (hne : S.Nonempty)
    (hsym : ∀ x ∈ S, 1 - x ∈ S) (hlub : IsLUB S Θ) :
    Θ - 1 / 2 = 0 ↔ ∀ x ∈ S, x = 1 / 2 := by
  constructor
  · intro h x hx
    have h₁ : x ≤ Θ := hlub.1 hx
    have h₂ : 1 - x ≤ Θ := hlub.1 (hsym x hx)
    linarith
  · intro h
    obtain ⟨x, hx⟩ := hne
    have hu : Θ ≤ 1 / 2 := hlub.2 (fun y hy => (h y hy).le)
    have hl : x ≤ Θ := hlub.1 hx
    linarith [h x hx]

/-- Conditional deduction for Corollary 4.4. The analytic identification
of the limsup (D4) and the zero-set facts are inputs. -/
theorem critical_line_iff_subpower_of_exact_exponent
    (S : Set ℝ) (Θ : ℝ) (hne : S.Nonempty)
    (hsym : ∀ x ∈ S, 1 - x ∈ S) (hlub : IsLUB S Θ)
    (J X : ℕ → ℝ) (hX : ∀ n, 1 < X n) (hXtop : Tendsto X atTop atTop)
    (hb : IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J X))
    (hexp : limsup (negativePartExponent J X) atTop = Θ - 1 / 2) :
    (∀ x ∈ S, x = 1 / 2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n ≥ 1, -(C * (X n) ^ ε) ≤ J n := by
  rw [← limsup_negativePartExponent_iff_subpower J X hX hXtop hb, hexp]
  exact (reflected_boundary_iff S Θ hne hsym hlub).symm

/-- An off-line point forces violations arbitrarily far out, for a single
positive exponent independent of the allowance and starting index. -/
theorem frequent_violations_of_off_line
    (S : Set ℝ) (Θ : ℝ) (hne : S.Nonempty)
    (hsym : ∀ x ∈ S, 1 - x ∈ S) (hlub : IsLUB S Θ)
    (J X : ℕ → ℝ) (hX : ∀ n, 1 < X n) (hXtop : Tendsto X atTop atTop)
    (hb : IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J X))
    (hexp : limsup (negativePartExponent J X) atTop = Θ - 1 / 2)
    (hoff : ∃ x ∈ S, x ≠ 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N, J n < -(C * (X n) ^ ε) := by
  obtain ⟨x, hx, hneX⟩ := hoff
  by_contra h
  apply hneX
  apply (critical_line_iff_subpower_of_exact_exponent S Θ hne hsym hlub
    J X hX hXtop hb hexp).mpr _ x hx
  intro ε hε
  by_contra hfail
  apply h
  refine ⟨ε, hε, ?_⟩
  intro C N
  by_contra htail
  apply hfail
  apply subpower_absorb_prefix J (fun n => (X n) ^ ε)
    (fun n => Real.rpow_pos_of_pos (lt_trans zero_lt_one (hX n)) ε) N C
  intro n hn
  exact le_of_not_gt (fun hlt => htail ⟨n, hn, hlt⟩)

/-- Duplicate the first sample at the unused index zero so its logarithm
is positive. All positive indices retain the paper's numbering. -/
noncomputable def sparseScale (a : ℝ) (n : ℕ) : ℝ :=
  Real.exp (a * ((max n 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ))

theorem sparseScale_eq (a : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    sparseScale a n = Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ)) := by
  simp only [sparseScale, max_eq_left hn]

theorem sparseScale_gt_one (a : ℝ) (ha : 0 < a) (n : ℕ) :
    1 < sparseScale a n := by
  have hn : 0 < max n 1 := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  unfold sparseScale
  apply Real.one_lt_exp_iff.mpr
  positivity

theorem sparseScale_tendsto (a : ℝ) (ha : 0 < a) :
    Tendsto (sparseScale a) atTop atTop := by
  have hm : Tendsto (fun n : ℕ => max n 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left n 1) tendsto_id
  have hc : Tendsto (fun n : ℕ => ((max n 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 3 by norm_num)).comp hc
  exact Real.tendsto_exp_atTop.comp (hp.const_mul_atTop ha)

/-- The sampling hypotheses of D5 are automatic for every positive a.
Only the analytic inputs to the exact exponent and the zero-set facts
remain as assumptions in this specialization. -/
theorem sparse_critical_line_iff
    (S : Set ℝ) (Θ : ℝ) (hne : S.Nonempty)
    (hsym : ∀ x ∈ S, 1 - x ∈ S) (hlub : IsLUB S Θ)
    (J : ℕ → ℝ) (a : ℝ) (ha : 0 < a)
    (hb : IsBoundedUnder (· ≤ ·) atTop (negativePartExponent J (sparseScale a)))
    (hexp : limsup (negativePartExponent J (sparseScale a)) atTop = Θ - 1 / 2) :
    (∀ x ∈ S, x = 1 / 2) ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n ≥ 1, -(C * Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ)) ^ ε) ≤ J n := by
  rw [critical_line_iff_subpower_of_exact_exponent S Θ hne hsym hlub J
    (sparseScale a) (sparseScale_gt_one a ha) (sparseScale_tendsto a ha) hb hexp]
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    refine ⟨C, hC, fun n hn => ?_⟩
    simpa only [sparseScale_eq a n hn] using hbound n hn
  · intro h ε hε
    obtain ⟨C, hC, hbound⟩ := h ε hε
    refine ⟨C, hC, fun n hn => ?_⟩
    rw [sparseScale_eq a n hn]
    exact hbound n hn

end Farey
