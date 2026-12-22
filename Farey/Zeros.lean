import Farey.Exponent
import FareyVendor.FirstZero

/-!
# B13 · A nontrivial zero of ζ

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT]. The paper writes Θ = sup Re ρ over the nontrivial zeros ρ
(Section 1 and Theorem 4.3) and uses Θ ≥ 1/2. Both need at least one nontrivial zero. Lemma 4.2 in
the form `local_reciprocal_theta` (E2) and the upper exponent `smoothV_upper_exponent` (D17) take
`zeroRealParts.Nonempty` as a hypothesis; this file proves it.

The zero comes from `Kerr.FirstZero.exists_zero` of QuantQJ/kerr-zeta-lean (Apache-2.0, pinned in
`lakefile.toml`; two of its files are copied in `Vendor/`, see `Vendor/README.md`): ζ(1/2 + iγ) = 0
for some 14 ≤ γ < 15, from two kernel-checked disc evaluations of ζ at heights 13 and 15, the
polar form of Γℝ(1/2 + it) and the intermediate value theorem. It does not assume RH.

Proved here (unconditional):

* `exists_zeta_zero_critical`: ζ(1/2 + iγ) = 0 for some γ with 14 ≤ γ < 15.
* `half_mem_zeroRealParts`, `zeroRealParts_nonempty`: 1/2 is the real part of a nontrivial zero.
* `half_le_sSup_zeroRealParts`: Θ ≥ 1/2.
* `local_reciprocal_theta_unconditional`: Lemma 4.2 at Θ (E2) without the nonemptiness hypothesis.
* `smoothV_upper_exponent_unconditional`: for every σ > Θ, |V*(X)| ≤ C X^σ for X > 0 (D17)
  without the nonemptiness hypothesis.

Not proved here: anything about the location of the other zeros. Nothing in the paper was
contradicted or weakened.
-/

namespace Farey

open Complex

/-- B13. ζ has a zero 1/2 + iγ with 14 ≤ γ < 15 (kerr-zeta-lean, `Kerr.FirstZero.exists_zero`). -/
theorem exists_zeta_zero_critical :
    ∃ γ : ℝ, 14 ≤ γ ∧ γ < 15 ∧ riemannZeta (1 / 2 + γ * I) = 0 :=
  Kerr.FirstZero.exists_zero

/-- B13. 1/2 is the real part of a nontrivial zero. -/
theorem half_mem_zeroRealParts : (1 / 2 : ℝ) ∈ zeroRealParts := by
  obtain ⟨γ, -, -, hz⟩ := exists_zeta_zero_critical
  refine ⟨1 / 2 + γ * I, hz, ?_, ?_, by simp⟩
  · rintro ⟨n, hn⟩
    have hr := congrArg Complex.re hn
    simp at hr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro h
    have hr := congrArg Complex.re h
    norm_num at hr

/-- B13. The set of real parts of the nontrivial zeros is nonempty. -/
theorem zeroRealParts_nonempty : zeroRealParts.Nonempty :=
  ⟨_, half_mem_zeroRealParts⟩

/-- B13. Θ = sup of the real parts of the nontrivial zeros is at least 1/2. -/
theorem half_le_sSup_zeroRealParts : 1 / 2 ≤ sSup zeroRealParts :=
  (zeroRealParts_lub zeroRealParts_nonempty).1 half_mem_zeroRealParts

/-- B13. Lemma 4.2 at Θ, unconditionally: for L ≥ 1 and Θ + 1/L ≤ Re s ≤ 2,
|1/ζ(s)| ≤ (|Im s| + 5) exp(16P) (4L)^(9P) with P = log(20(|Im s| + 5)²). -/
theorem local_reciprocal_theta_unconditional {L : ℝ} {s : ℂ} (hL : 1 ≤ L)
    (hσ : sSup zeroRealParts + 1 / L ≤ s.re) (h2 : s.re ≤ 2) :
    ‖zetaReciprocal s‖ ≤ (|s.im| + 5) * Real.exp (16 * reciprocalP s.im) *
      (4 * L) ^ (9 * reciprocalP s.im) :=
  local_reciprocal_theta zeroRealParts_nonempty hL hσ h2

/-- B13. Theorem 4.3, upper bound for V*, unconditionally: for every σ > Θ there is C ≥ 0 with
|V*(X)| ≤ C X^σ for every X > 0. -/
theorem smoothV_upper_exponent_unconditional {σ : ℝ} (hσ : sSup zeroRealParts < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 0 < X → |smoothV X| ≤ C * X ^ σ :=
  smoothV_upper_exponent zeroRealParts_nonempty hσ

end Farey
