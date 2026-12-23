import Farey.InertPerron
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.DiscreteSubset

/-!
# E12 · Dirichlet GRH and the singularities of −L′/L

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6, proof of Theorem 6.1. After the character
expansion (6.6) the paper notes: "Every twisted character is nonprincipal since its component
modulo D is nonprincipal. Thus the only pole at 1 is of residue 1/φ(q), and GRH puts every other
pole in 0 < Re s < 1 on the critical line." This file proves that pole structure for every
Dirichlet L-function, with Mathlib's `DirichletCharacter.LFunction`, as input for the contour
shift of item E9.

* `DirichletGRH` is the generalized Riemann hypothesis for Dirichlet L-functions as a named
  hypothesis: every zero s of `DirichletCharacter.LFunction χ`, for every modulus N ≥ 1 and every
  character χ modulo N, with 0 < Re s < 1 has Re s = 1/2. Mathlib has no such statement. For an
  imprimitive χ the extra Euler factors vanish only on Re s = 0, so this is the usual GRH for
  primitive characters.
* `inertTwist_ne_one`: for an odd prime D ∤ q every twist ψχ_D (item E11) is nonprincipal. The
  proof evaluates ψχ_D at m ≡ 1 (mod q) with m a quadratic nonresidue modulo D (Chinese remainder
  theorem), where it equals −1. For D = 2 the hypothesis is needed: χ_2 is the principal
  character modulo 2. The paper's q = 18480 is even, so its primes D ∤ q are odd.
* `analyticAt_LFunction`: L(s, χ) is holomorphic at every s, except s = 1 for principal χ.
* `LFunction_ne_zero_of_grh`, `zero_re_eq_half_of_grh`: under `DirichletGRH`, L(s, χ) ≠ 0 for
  Re s > 1/2 (except at s = 1 for principal χ), by Mathlib's non-vanishing on Re s ≥ 1; every
  zero with Re s > 0 lies on Re s = 1/2.
* `analyticAt_neg_logDeriv_LFunction_of_grh`: under `DirichletGRH`, −L′/L(s, χ) is holomorphic at
  every s with Re s > 1/2, except at s = 1 for principal χ.
* The pole at s = 1 (principal χ modulo N): with L₁(s) = (s − 1)L(s, χ), Mathlib's entire
  function `DirichletCharacter.LFunctionTrivChar₁` with L₁(1) ≠ 0,
  `neg_logDeriv_LFunction_one_eq` gives −L′/L(s, χ) = 1/(s − 1) − L₁′/L₁(s) for s ≠ 1 with
  L(s, χ) ≠ 0, and `analyticAt_neg_logDeriv_LFunctionTrivChar₁` (unconditionally at s = 1 and
  wherever L(s, χ) ≠ 0) and `analyticAt_neg_logDeriv_LFunctionTrivChar₁_of_grh` (on Re s > 1/2
  under `DirichletGRH`) show that −L₁′/L₁ is holomorphic there. So −L′/L has a simple pole with
  residue 1 at s = 1, and the sum (6.6) has residue φ(q)⁻¹ there, since the twists are
  nonprincipal.
* The poles at the zeros: `logDeriv_eq_order_div_add` (for any f holomorphic at ρ and not
  identically zero near ρ, f′/f − m/(s − ρ) agrees near ρ with a function holomorphic at ρ, m the
  order of vanishing of f at ρ), `analyticOrderAt_LFunction_ne_top` (the order of L(s, χ) at
  every ρ, with ρ ≠ 1 for principal χ, is finite, since L(2, χ) ≠ 0 and L, respectively L₁, is
  entire), and `neg_logDeriv_LFunction_eq_residue_add`: −L′/L(s, χ) + m/(s − ρ) extends
  holomorphically to ρ, so the residue of −L′/L at a zero of order m is −m.
* `finite_zeros_LFunction`: a compact set contains only finitely many zeros s ≠ 1 of L(s, χ),
  so a rectangle of finite height meets only finitely many poles of −L′/L.

Everything except the statements that take `DirichletGRH` as a hypothesis is unconditional.

Not proved here: the growth of L(s, χ) in the strip (item E13), the local formula for L′/L and
the count of zeros near the critical line (item E14), the residue theorem for rectangles (item
E15) and the contour shift with the zero sum (6.8) (item E9). Nothing in the paper was contradicted
or weakened; the paper's remark that the twists are nonprincipal uses D ∤ q for its even q, and
for a general modulus q the prime D must also be odd.
-/

namespace Farey

open Complex Filter Topology

/-! ### Dirichlet GRH and nonprincipal twists -/

/-- E12. Dirichlet GRH as a named hypothesis: every zero s of a Dirichlet L-function (Mathlib's
`DirichletCharacter.LFunction`, every modulus N ≥ 1) with 0 < Re s < 1 has Re s = 1/2. -/
def DirichletGRH : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- E12. For an odd prime D ∤ q, every twist ψχ_D of a character ψ modulo q is nonprincipal. -/
theorem inertTwist_ne_one {q D : ℕ} [NeZero q] [Fact D.Prime] (hD : D ≠ 2) (hDq : ¬ D ∣ q)
    (ψ : DirichletCharacter ℂ q) : inertTwist D ψ ≠ 1 := by
  have hp : D.Prime := Fact.out
  have : NeZero D := ⟨hp.ne_zero⟩
  have hchar : ringChar (ZMod D) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hD
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one hchar
  have hco : q.Coprime D := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hDq)
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder hco 1 a.val
  have hkq : (k : ZMod q) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    exact hk1
  have hkD : (k : ZMod D) = a := by
    rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_natCast_iff]
    exact hk2
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [quadraticChar_zero] at ha
    norm_num at ha
  have hcopq : k.Coprime q := hk1.gcd_eq.trans (Nat.gcd_one_left q)
  have hcopD : k.Coprime D := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hdvd
    apply ha0
    rw [← hkD, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hunit : IsUnit (k : ZMod (q * D)) :=
    (ZMod.isUnit_iff_coprime k (q * D)).mpr (Nat.Coprime.mul_right hcopq hcopD)
  have h2 : inertChar D k = -1 := by
    have h3 : inertChar D k = ((quadraticChar (ZMod D) (k : ZMod D) : ℤ) : ℂ) := rfl
    rw [h3, hkD, ha]
    norm_num
  intro h
  have h1 := inertTwist_apply D ψ k
  rw [h, MulChar.one_apply hunit, hkq, MulChar.map_one, one_mul, h2] at h1
  norm_num at h1

/-! ### Holomorphy and non-vanishing -/

/-- E12. L(s, χ) is holomorphic at every s, except at s = 1 for the principal character. -/
theorem analyticAt_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h : χ ≠ 1 ∨ s ≠ 1) : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := by
  rcases h with h | h
  · exact (DirichletCharacter.differentiable_LFunction h).analyticAt s
  · refine DifferentiableOn.analyticAt (s := {z : ℂ | z ≠ 1}) (fun z hz => ?_)
      (isOpen_ne.mem_nhds h)
    exact (DirichletCharacter.differentiableAt_LFunction χ z (Or.inl hz)).differentiableWithinAt

/-- E12. Under Dirichlet GRH, L(s, χ) ≠ 0 for Re s > 1/2, except at s = 1 for principal χ. -/
theorem LFunction_ne_zero_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro h
  rcases le_or_gt 1 s.re with h1 | h1
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχs h1 h
  · have h2 : s.re = 1 / 2 := hGRH N χ s (by linarith) h1 h
    linarith

/-- E12. Under Dirichlet GRH, every zero ρ of L(s, χ) with Re ρ > 0 (and ρ ≠ 1 for principal χ)
lies on the critical line Re ρ = 1/2. -/
theorem zero_re_eq_half_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {ρ : ℂ} (hρ : 0 < ρ.re) (hχρ : χ ≠ 1 ∨ ρ ≠ 1)
    (hz : DirichletCharacter.LFunction χ ρ = 0) : ρ.re = 1 / 2 := by
  rcases le_or_gt 1 ρ.re with h1 | h1
  · exact absurd hz (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ hχρ h1)
  · exact hGRH N χ ρ hρ h1 hz

/-- E12. Under Dirichlet GRH, −L′/L(s, χ) is holomorphic at every s with Re s > 1/2, except at
s = 1 for principal χ. -/
theorem analyticAt_neg_logDeriv_LFunction_of_grh (hGRH : DirichletGRH) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 / 2 < s.re) (hχs : χ ≠ 1 ∨ s ≠ 1) :
    AnalyticAt ℂ (fun z => -(deriv (DirichletCharacter.LFunction χ) z /
      DirichletCharacter.LFunction χ z)) s := by
  have hA := analyticAt_LFunction χ hχs
  exact (hA.deriv.fun_div hA (LFunction_ne_zero_of_grh hGRH χ hs hχs)).fun_neg

/-! ### The pole at s = 1 -/

private lemma trivChar₁_eq (N : ℕ) [NeZero N] {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ N s =
      (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s :=
  Function.update_of_ne hs _ _

/-- E12. The pole at s = 1 for the principal character χ₀ modulo N: for s ≠ 1 with L(s, χ₀) ≠ 0,
−L′/L(s, χ₀) = 1/(s − 1) − L₁′/L₁(s), where L₁(s) = (s − 1)L(s, χ₀) is Mathlib's entire function
`DirichletCharacter.LFunctionTrivChar₁`. -/
theorem neg_logDeriv_LFunction_one_eq (N : ℕ) [NeZero N] {s : ℂ} (hs : s ≠ 1)
    (hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s ≠ 0) :
    -(deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) s /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s) =
      1 / (s - 1) - deriv (DirichletCharacter.LFunctionTrivChar₁ N) s /
        DirichletCharacter.LFunctionTrivChar₁ N s := by
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hd : deriv (DirichletCharacter.LFunctionTrivChar₁ N) s =
      (s - 1) * deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) s +
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s :=
    DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one N hs
  rw [hd, trivChar₁_eq N hs]
  field_simp
  ring

/-- E12. −L₁′/L₁ is holomorphic at s = 1 and at every s with L(s, χ₀) ≠ 0 (L₁(1) ≠ 0). -/
theorem analyticAt_neg_logDeriv_LFunctionTrivChar₁ (N : ℕ) [NeZero N] {s : ℂ}
    (hs : s = 1 ∨ DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s ≠ 0) :
    AnalyticAt ℂ (fun z => -(deriv (DirichletCharacter.LFunctionTrivChar₁ N) z /
      DirichletCharacter.LFunctionTrivChar₁ N z)) s := by
  have hA : AnalyticAt ℂ (DirichletCharacter.LFunctionTrivChar₁ N) s :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ N).analyticAt s
  have hne : DirichletCharacter.LFunctionTrivChar₁ N s ≠ 0 := by
    rcases eq_or_ne s 1 with h1 | h1
    · rw [h1]
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [trivChar₁_eq N h1]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (hs.resolve_left h1)
  exact (hA.deriv.fun_div hA hne).fun_neg

/-- E12. Under Dirichlet GRH, −L₁′/L₁ is holomorphic on Re s > 1/2, so −L′/L(s, χ₀) − 1/(s − 1)
extends holomorphically to the whole half-plane. -/
theorem analyticAt_neg_logDeriv_LFunctionTrivChar₁_of_grh (hGRH : DirichletGRH) (N : ℕ)
    [NeZero N] {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (fun z => -(deriv (DirichletCharacter.LFunctionTrivChar₁ N) z /
      DirichletCharacter.LFunctionTrivChar₁ N z)) s := by
  rcases eq_or_ne s 1 with h | h
  · exact analyticAt_neg_logDeriv_LFunctionTrivChar₁ N (Or.inl h)
  · exact analyticAt_neg_logDeriv_LFunctionTrivChar₁ N
      (Or.inr (LFunction_ne_zero_of_grh hGRH 1 hs (Or.inr h)))

/-! ### The poles at the zeros -/

private lemma logDeriv_pow_mul {h : ℂ → ℂ} {ρ s : ℂ} (m : ℕ) (hd : DifferentiableAt ℂ h s)
    (hs : h s ≠ 0) (hsρ : s ≠ ρ) :
    deriv (fun z => (z - ρ) ^ m * h z) s / ((s - ρ) ^ m * h s) =
      (m : ℂ) / (s - ρ) + deriv h s / h s := by
  have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  have hD : HasDerivAt (fun z => (z - ρ) ^ m * h z)
      ((m : ℂ) * (s - ρ) ^ (m - 1) * 1 * h s + (s - ρ) ^ m * deriv h s) s :=
    (((hasDerivAt_id' s).sub_const ρ).fun_pow m).fun_mul hd.hasDerivAt
  rw [hD.deriv]
  rcases m with _ | k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

/-- E12. Let f be holomorphic at ρ and not identically zero near ρ, with order of vanishing m at ρ.
Then f′/f − m/(s − ρ) agrees, for s ≠ ρ near ρ, with a function holomorphic at ρ. -/
theorem logDeriv_eq_order_div_add {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hord : analyticOrderAt f ρ ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
      deriv f s / f s = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) + g s := by
  obtain ⟨h, hh, hhρ, hfh⟩ := hf.analyticOrderAt_ne_top.mp hord
  refine ⟨fun s => deriv h s / h s, hh.deriv.fun_div hh hhρ, ?_⟩
  have hev : ∀ᶠ s in 𝓝 ρ, (AnalyticAt ℂ h s ∧ h s ≠ 0) ∧
      f =ᶠ[𝓝 s] fun z => (z - ρ) ^ analyticOrderNatAt f ρ • h z :=
    (hh.eventually_analyticAt.and (hh.continuousAt.eventually_ne hhρ)).and
      hfh.eventuallyEq_nhds
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev, self_mem_nhdsWithin]
    with s hs hsρ
  obtain ⟨⟨hs1, hs2⟩, hs3⟩ := hs
  have hsρ' : s ≠ ρ := hsρ
  simp only [smul_eq_mul] at hs3
  rw [hs3.deriv_eq, hs3.self_of_nhds]
  exact logDeriv_pow_mul _ hs1.differentiableAt hs2 hsρ'

/-- E12. The order of vanishing of L(s, χ) at every ρ (ρ ≠ 1 for principal χ) is finite: L(s, χ),
respectively L₁(s) = (s − 1)L(s, χ₀), is entire and not identically zero. -/
theorem analyticOrderAt_LFunction_ne_top {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {ρ : ℂ} (h : χ ≠ 1 ∨ ρ ≠ 1) :
    analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ := by
  intro htop
  by_cases hχ : χ = 1
  · subst hχ
    have hρ : ρ ≠ 1 := h.resolve_left (fun h' => h' rfl)
    have hev : ∀ᶠ z in 𝓝 ρ, DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) z = 0 :=
      analyticOrderAt_eq_top.mp htop
    have hev₁ : ∀ᶠ z in 𝓝 ρ, DirichletCharacter.LFunctionTrivChar₁ N z = 0 := by
      filter_upwards [hev, eventually_ne_nhds hρ] with z hz hz1
      rw [trivChar₁_eq N hz1, hz, mul_zero]
    have h0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero ρ
      (fun z => (DirichletCharacter.differentiable_LFunctionTrivChar₁ N).analyticAt z)).mp
      (analyticOrderAt_eq_top.mpr hev₁)
    have h1 := congrFun h0 1
    rw [Pi.zero_apply] at h1
    exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N h1
  · have h0 := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero ρ
      (fun z => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z)).mp htop
    have h2 := congrFun h0 2
    rw [Pi.zero_apply] at h2
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ)
      (by norm_num) h2

/-- E12. The residue of −L′/L at a zero: at every ρ (ρ ≠ 1 for principal χ), with m the order of
vanishing of L(s, χ) at ρ, −L′/L(s, χ) = −m/(s − ρ) + g(s) for s ≠ ρ near ρ, with g holomorphic
at ρ. -/
theorem neg_logDeriv_LFunction_eq_residue_add {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {ρ : ℂ} (h : χ ≠ 1 ∨ ρ ≠ 1) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g ρ ∧ ∀ᶠ s in 𝓝[≠] ρ,
      -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) =
        -(analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ) + g s := by
  obtain ⟨g, hg, hev⟩ := logDeriv_eq_order_div_add (analyticAt_LFunction χ h)
    (analyticOrderAt_LFunction_ne_top χ h)
  refine ⟨fun s => -g s, hg.fun_neg, ?_⟩
  filter_upwards [hev] with s hs
  simp only [hs]
  ring

/-- E12. A compact set K contains only finitely many zeros s ≠ 1 of L(s, χ). -/
theorem finite_zeros_LFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {K : Set ℂ}
    (hK : IsCompact K) :
    {s : ℂ | s ∈ K ∧ s ≠ 1 ∧ DirichletCharacter.LFunction χ s = 0}.Finite := by
  obtain ⟨E, hE, x, hx, hsub⟩ : ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∃ x, E x ≠ 0 ∧
      ∀ s, s ≠ 1 → DirichletCharacter.LFunction χ s = 0 → E s = 0 := by
    by_cases hχ : χ = 1
    · subst hχ
      exact ⟨DirichletCharacter.LFunctionTrivChar₁ N,
        DirichletCharacter.differentiable_LFunctionTrivChar₁ N, 1,
        DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero N,
        fun s hs hL => by rw [trivChar₁_eq N hs, hL, mul_zero]⟩
    · exact ⟨DirichletCharacter.LFunction χ, DirichletCharacter.differentiable_LFunction hχ, 2,
        DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by norm_num),
        fun s _ hL => hL⟩
  have hcod := AnalyticOnNhd.preimage_zero_mem_codiscrete
    (fun z _ => hE.analyticAt z : AnalyticOnNhd ℂ E Set.univ) hx
  obtain ⟨hopen, hdisc⟩ := mem_codiscrete'.mp hcod
  rw [Set.preimage_compl, compl_compl] at hdisc
  rw [Set.preimage_compl, isOpen_compl_iff] at hopen
  refine ((hK.inter_right hopen).finite (hdisc.mono Set.inter_subset_right)).subset ?_
  rintro s ⟨hsK, hs1, hsL⟩
  exact ⟨hsK, hsub s hs1 hsL⟩

end Farey
