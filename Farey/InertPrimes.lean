import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# E6 · Character sums for the weighted inert-prime sum

Reference: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the
zeta-zero boundary*, arXiv:2612.25953v1 [math.NT], Section 6. For a modulus q and an odd prime D
not dividing q, equation (6.1) defines

  S_D(y) = ∑_{m ≤ y, m ≡ 1 (mod q)} Λ(m)(1 − χ_D(m))(1/m − 1/y),

with χ_D the Legendre symbol modulo D. (The paper takes q = 18480 and D ≡ 9239 (mod q).)

## Proved here (E6)

* `inertSum q D y`: S_D(y).
* `characterSum χ y`: P_χ(y) = ∑_{m ≤ y} Λ(m) χ(m)(1/m − 1/y) for a Dirichlet character χ.
* `legendreChar D`: χ_D as a complex Dirichlet character modulo D, and `inertTwist q D ψ`: ψχ_D as
  a Dirichlet character modulo qD, with `inertTwist_natCast`: its value at m is ψ(m)χ_D(m).
* `inertSum_eq_characterSum`: S_D(y) = φ(q)⁻¹ ∑_{ψ mod q} (P_ψ(y) − P_{ψχ_D}(y)), by the
  orthogonality of characters.

Not proved here: the Perron formula for P_χ, the estimates for L′/L under GRH and Theorem 6.1.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

namespace Farey

/-- E6. S_D(y) = ∑_{m ≤ y, m ≡ 1 (mod q)} Λ(m)(1 − χ_D(m))(1/m − 1/y), equation (6.1). -/
noncomputable def inertSum (q D : ℕ) [Fact D.Prime] (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, if (m : ZMod q) = 1 then
    Λ m * (1 - (legendreSym D m : ℝ)) * (1 / m - 1 / y) else 0

/-- E6. P_χ(y) = ∑_{m ≤ y} Λ(m) χ(m)(1/m − 1/y). -/
noncomputable def characterSum {N : ℕ} (χ : DirichletCharacter ℂ N) (y : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, (Λ m : ℂ) * χ m * ((1 / m - 1 / y : ℝ) : ℂ)

/-- E6. The Legendre symbol modulo D as a complex Dirichlet character. -/
noncomputable def legendreChar (D : ℕ) [Fact D.Prime] : DirichletCharacter ℂ D :=
  (quadraticChar (ZMod D)).ringHomComp (Int.castRingHom ℂ)

/-- E6. The value of `legendreChar D` at m is the Legendre symbol (m/D). -/
theorem legendreChar_natCast (D : ℕ) [Fact D.Prime] (m : ℕ) :
    legendreChar D (m : ZMod D) = ((legendreSym D m : ℤ) : ℂ) := by
  unfold legendreChar legendreSym
  rw [MulChar.ringHomComp_apply]
  simp

/-- E6. ψχ_D as a Dirichlet character modulo qD. -/
noncomputable def inertTwist (q D : ℕ) [Fact D.Prime] (ψ : DirichletCharacter ℂ q) :
    DirichletCharacter ℂ (q * D) :=
  DirichletCharacter.changeLevel (dvd_mul_right q D) ψ *
    DirichletCharacter.changeLevel (dvd_mul_left D q) (legendreChar D)

/-- E6. The value of ψχ_D at m is ψ(m)χ_D(m), also when m is not coprime to qD. -/
theorem inertTwist_natCast (q D : ℕ) [Fact D.Prime] (ψ : DirichletCharacter ℂ q) (m : ℕ) :
    inertTwist q D ψ (m : ZMod (q * D)) = ψ (m : ZMod q) * legendreChar D (m : ZMod D) := by
  by_cases h : m.Coprime (q * D)
  · have hZ : IsCoprime (m : ℤ) ((q * D : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ (dvd_mul_right q D) hZ
    have h2 := DirichletCharacter.changeLevel_eq_cast_of_dvd' (legendreChar D)
      (dvd_mul_left D q) hZ
    simp only [Int.cast_natCast] at h1 h2
    unfold inertTwist
    rw [MulChar.mul_apply, h1, h2]
  · have h0 : ¬ IsUnit (m : ZMod (q * D)) := fun hu => h ((ZMod.isUnit_iff_coprime _ _).mp hu)
    rw [MulChar.map_nonunit _ h0]
    by_cases hq : m.Coprime q
    · have hD : ¬ IsUnit (m : ZMod D) := fun hu =>
        h (hq.mul_right ((ZMod.isUnit_iff_coprime _ _).mp hu))
      rw [MulChar.map_nonunit (legendreChar D) hD, mul_zero]
    · have hq' : ¬ IsUnit (m : ZMod q) := fun hu => hq ((ZMod.isUnit_iff_coprime _ _).mp hu)
      rw [MulChar.map_nonunit ψ hq', zero_mul]

/-- E6. Orthogonality: S_D(y) = φ(q)⁻¹ ∑_{ψ mod q} (P_ψ(y) − P_{ψχ_D}(y)). -/
theorem inertSum_eq_characterSum (q D : ℕ) [NeZero q] [Fact D.Prime] (y : ℝ) :
    (inertSum q D y : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ q, (characterSum ψ y - characterSum (inertTwist q D ψ) y) := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))).ne'
  have h1 : ∀ ψ : DirichletCharacter ℂ q,
      characterSum ψ y - characterSum (inertTwist q D ψ) y =
        ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ψ (m : ZMod q) *
          ((Λ m : ℂ) * (1 - ((legendreSym D m : ℤ) : ℂ)) * ((1 / m - 1 / y : ℝ) : ℂ)) := by
    intro ψ
    unfold characterSum
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [inertTwist_natCast, legendreChar_natCast]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  unfold inertSum
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_mul, DirichletCharacter.sum_characters_eq ℂ (m : ZMod q)]
  by_cases hm : (m : ZMod q) = 1
  · simp only [hm, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ hφ, one_mul]
    push_cast
    ring
  · simp only [hm, if_false, zero_mul, mul_zero, Complex.ofReal_zero]

end Farey
