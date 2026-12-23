import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# E6 · Inert-prime sums and Gaussian smoothing (first step of Theorem 6.1)

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 6. With q = 18480, a prime D ≡ 9239 (mod q) and
the Legendre character χ_D modulo D, the paper defines

* (6.1) S_D(y) = ∑_{m ≤ y, m ≡ 1 (mod q)} Λ(m)(1 − χ_D(m))(m⁻¹ − y⁻¹),
* (6.2) R_D(y) = S_D(y) − log y/φ(q) − c_D with c_D = lim_{y → ∞} (S_D(y) − log y/φ(q)),
* (6.3) A_D(u) = (2π)^(−1/2) ∫₀^∞ e^v R_D(e^v) e^(−(v−u)²/2) dv,

and Theorem 6.1 proves, under Dirichlet GRH, R_D(y) = O(y^(−1/2)) for y ≥ 1, A_D(u) = O(e^(u/2))
for u ≥ 0 (6.4), the same with primes only, and the family average (6.5).

This file sets up these objects and proves the unconditional steps that turn the bound on R_D into
the bounds on A_D (the last paragraph of the proof of Theorem 6.1):

* Definitions: `inertCoeff q D m` = Λ(m)(1 − (m/D)) on m ≡ 1 (mod q) (the Jacobi symbol (m/D) is
  the Legendre symbol χ_D(m) for prime D) and `inertPrimeCoeff` (the same on primes only);
  `weightedSum a y` = ∑_{1 ≤ m ≤ y} a(m)(m⁻¹ − y⁻¹); `weightedConstant a κ`, the limit of
  `weightedSum a y − κ log y` (Mathlib's `limUnder`); `weightedRemainder`; `logGaussSmooth R u`,
  the Gaussian average (6.3); and `inertSum`, `inertConstant`, `inertRemainder`, `inertSmooth`
  for S_D, c_D, R_D, A_D with κ = 1/φ(q).
* `inertCoeff_nonneg`, `inertCoeff_le`: 0 ≤ a(m) ≤ 2Λ(m) (the coefficients are nonnegative, as the
  proof uses); `inertPrimeCoeff_eq`: the prime-only coefficients are the restriction to primes.
* `weightedSum_eq_zero_of_lt_one`: S(y) = 0 for y < 1.
* `tendsto_weightedSum_sub_log`, `weightedConstant_eq_of_bound`,
  `abs_weightedRemainder_le_of_bound`: if |S(y) − κ log y − c| ≤ C y^(−1/2) for y ≥ 1, the limit
  defining the constant exists and equals c, so the remainder has the same bound ("in particular
  the definition of c_D by a limit is valid").
* `abs_logGaussSmooth_le`, `abs_inertSmooth_le`: if |R(y)| ≤ C y^(−1/2) for y ≥ 1, then
  |A(u)| ≤ C e^(1/8) e^(u/2) for every real u, by extending the Gaussian integral of the majorant
  C e^(v/2) e^(−(v−u)²/2) to all real v.
* `abs_family_average_le`, `family_average_le_exp`: for a finite family of such remainders the
  average of the A_D is at most the mean of the constants times e^(1/8) e^(u/2); in particular
  (6.5) holds at u = a n^(2/3), with a constant independent of a and n.

Not proved here: the bound |R_D(y)| ≤ C y^(−1/2) itself (it needs Dirichlet GRH, the Dirichlet
series (6.6), the Perron identity (6.7) and the contour shift to (6.8); items E8 and E9), the
removal of higher prime powers (item E7) and the assembled Theorem 6.1 (item E5). Nothing in the
paper was contradicted or weakened.
-/

namespace Farey
noncomputable section

open MeasureTheory Filter
open scoped Topology ArithmeticFunction.vonMangoldt

/-- The coefficients of (6.1): Λ(m)(1 − (m/D)) when m ≡ 1 (mod q), and 0 otherwise. For a prime D
the Jacobi symbol (m/D) is the Legendre character χ_D(m). -/
def inertCoeff (q D m : ℕ) : ℝ :=
  if (m : ZMod q) = 1 then Λ m * (1 - (jacobiSym m D : ℝ)) else 0

/-- The prime-only coefficients: log p (1 − (p/D)) at primes p ≡ 1 (mod q), and 0 otherwise. -/
def inertPrimeCoeff (q D m : ℕ) : ℝ :=
  if m.Prime ∧ (m : ZMod q) = 1 then Real.log m * (1 - (jacobiSym m D : ℝ)) else 0

/-- The weighted sum ∑_{1 ≤ m ≤ y} a(m)(m⁻¹ − y⁻¹) of (6.1). -/
def weightedSum (a : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, a m * ((m : ℝ)⁻¹ - y⁻¹)

/-- The constant c = lim_{y → ∞} (∑_{m ≤ y} a(m)(m⁻¹ − y⁻¹) − κ log y), when the limit exists. -/
def weightedConstant (a : ℕ → ℝ) (κ : ℝ) : ℝ :=
  limUnder atTop (fun y : ℝ => weightedSum a y - κ * Real.log y)

/-- The remainder (6.2): R(y) = S(y) − κ log y − c. -/
def weightedRemainder (a : ℕ → ℝ) (κ y : ℝ) : ℝ :=
  weightedSum a y - κ * Real.log y - weightedConstant a κ

/-- The Gaussian average (6.3): A(u) = (2π)^(−1/2) ∫₀^∞ e^v R(e^v) e^(−(v−u)²/2) dv. -/
def logGaussSmooth (R : ℝ → ℝ) (u : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ *
    ∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) * Real.exp (-(v - u) ^ 2 / 2)

/-- S_D(y) of (6.1), for the modulus q and the character (·/D). -/
def inertSum (q D : ℕ) (y : ℝ) : ℝ := weightedSum (inertCoeff q D) y

/-- c_D = lim_{y → ∞} (S_D(y) − log y/φ(q)). -/
def inertConstant (q D : ℕ) : ℝ := weightedConstant (inertCoeff q D) (Nat.totient q : ℝ)⁻¹

/-- R_D(y) = S_D(y) − log y/φ(q) − c_D of (6.2). -/
def inertRemainder (q D : ℕ) (y : ℝ) : ℝ :=
  weightedRemainder (inertCoeff q D) (Nat.totient q : ℝ)⁻¹ y

/-- A_D(u) of (6.3). -/
def inertSmooth (q D : ℕ) (u : ℝ) : ℝ := logGaussSmooth (inertRemainder q D) u

/-! ### The coefficients -/

private lemma jacobi_le_one (m D : ℕ) : (jacobiSym m D : ℝ) ≤ 1 := by
  rcases jacobiSym.trichotomy m D with h | h | h <;> rw [h] <;> norm_num

private lemma neg_one_le_jacobi (m D : ℕ) : -1 ≤ (jacobiSym m D : ℝ) := by
  rcases jacobiSym.trichotomy m D with h | h | h <;> rw [h] <;> norm_num

/-- The coefficients of (6.1) are nonnegative. -/
theorem inertCoeff_nonneg (q D m : ℕ) : 0 ≤ inertCoeff q D m := by
  unfold inertCoeff
  by_cases hq : (m : ZMod q) = 1
  · rw [if_pos hq]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by linarith [jacobi_le_one m D])
  · simp [hq]

/-- The coefficients of (6.1) are at most 2Λ(m). -/
theorem inertCoeff_le (q D m : ℕ) : inertCoeff q D m ≤ 2 * Λ m := by
  have h0 : 0 ≤ Λ m := ArithmeticFunction.vonMangoldt_nonneg
  unfold inertCoeff
  by_cases hq : (m : ZMod q) = 1
  · rw [if_pos hq]
    have h1 := neg_one_le_jacobi m D
    nlinarith [mul_nonneg h0 (show (0 : ℝ) ≤ 1 + (jacobiSym m D : ℝ) by linarith)]
  · rw [if_neg hq]
    linarith

/-- The prime-only coefficients are the coefficients of (6.1) restricted to primes. -/
theorem inertPrimeCoeff_eq (q D m : ℕ) :
    inertPrimeCoeff q D m = if m.Prime then inertCoeff q D m else 0 := by
  by_cases hp : m.Prime
  · rw [if_pos hp, inertPrimeCoeff, inertCoeff, ArithmeticFunction.vonMangoldt_apply_prime hp]
    by_cases hq : (m : ZMod q) = 1
    · rw [if_pos ⟨hp, hq⟩, if_pos hq]
    · rw [if_neg (fun h => hq h.2), if_neg hq]
  · rw [if_neg hp, inertPrimeCoeff, if_neg (fun h => hp h.1)]

/-! ### The weighted sum and its constant -/

/-- S(y) = 0 for y < 1. -/
theorem weightedSum_eq_zero_of_lt_one (a : ℕ → ℝ) {y : ℝ} (hy : y < 1) :
    weightedSum a y = 0 := by
  rw [weightedSum, Nat.floor_eq_zero.2 hy, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one,
    Finset.sum_empty]

/-- A remainder bound C y^(−1/2) for y ≥ 1 forces S(y) − κ log y → c. -/
theorem tendsto_weightedSum_sub_log {a : ℕ → ℝ} {κ c C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y → |weightedSum a y - κ * Real.log y - c| ≤ C * y ^ (-(1 / 2 : ℝ))) :
    Tendsto (fun y : ℝ => weightedSum a y - κ * Real.log y) atTop (𝓝 c) := by
  have h0 : Tendsto (fun y : ℝ => C * y ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
    rwa [mul_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 1] with y hy
  rw [Real.norm_eq_abs]
  exact h y hy

/-- Under a remainder bound C y^(−1/2), the limit defining the constant is c. -/
theorem weightedConstant_eq_of_bound {a : ℕ → ℝ} {κ c C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y → |weightedSum a y - κ * Real.log y - c| ≤ C * y ^ (-(1 / 2 : ℝ))) :
    weightedConstant a κ = c :=
  (tendsto_weightedSum_sub_log h).limUnder_eq

/-- Under a remainder bound C y^(−1/2) with some constant c, the remainder (6.2), defined with the
limit, has the same bound. -/
theorem abs_weightedRemainder_le_of_bound {a : ℕ → ℝ} {κ c C : ℝ}
    (h : ∀ y : ℝ, 1 ≤ y → |weightedSum a y - κ * Real.log y - c| ≤ C * y ^ (-(1 / 2 : ℝ)))
    {y : ℝ} (hy : 1 ≤ y) :
    |weightedRemainder a κ y| ≤ C * y ^ (-(1 / 2 : ℝ)) := by
  rw [weightedRemainder, weightedConstant_eq_of_bound h]
  exact h y hy

/-! ### Gaussian smoothing -/

private lemma integral_exp_half_sq_shift (m : ℝ) :
    ∫ x : ℝ, Real.exp (-(1 / 2) * (x - m) ^ 2) = Real.sqrt (2 * Real.pi) := by
  rw [integral_sub_right_eq_self (fun x : ℝ => Real.exp (-(1 / 2) * x ^ 2)) m,
    integral_gaussian]
  congr 1
  ring

/-- The majorant of the integrand of A(u), after completing the square. -/
private lemma smooth_majorant_eq (C u v : ℝ) :
    Real.exp v * (C * Real.exp (v * -(1 / 2))) * Real.exp (-(v - u) ^ 2 / 2) =
      C * Real.exp (1 / 8) * Real.exp (u / 2) *
        Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) := by
  have e1 : Real.exp v * (C * Real.exp (v * -(1 / 2))) * Real.exp (-(v - u) ^ 2 / 2) =
      C * Real.exp (v + v * -(1 / 2) + -(v - u) ^ 2 / 2) := by
    rw [Real.exp_add, Real.exp_add]
    ring
  have e2 : C * Real.exp (1 / 8) * Real.exp (u / 2) *
      Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) =
      C * Real.exp (1 / 8 + u / 2 + -(1 / 2) * (v - (u + 1 / 2)) ^ 2) := by
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [e1, e2, show v + v * -(1 / 2) + -(v - u) ^ 2 / 2 =
    1 / 8 + u / 2 + -(1 / 2) * (v - (u + 1 / 2)) ^ 2 by ring]

/-- Gaussian smoothing: if |R(y)| ≤ C y^(−1/2) for y ≥ 1, then |A(u)| ≤ C e^(1/8) e^(u/2) for
every real u. -/
theorem abs_logGaussSmooth_le {R : ℝ → ℝ} {C : ℝ}
    (hR : ∀ y : ℝ, 1 ≤ y → |R y| ≤ C * y ^ (-(1 / 2 : ℝ))) (u : ℝ) :
    |logGaussSmooth R u| ≤ C * Real.exp (1 / 8) * Real.exp (u / 2) := by
  have hC : 0 ≤ C := by
    have h1 := (abs_nonneg _).trans (hR 1 le_rfl)
    rwa [Real.one_rpow, mul_one] at h1
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hs' : Real.sqrt (2 * Real.pi) ≠ 0 := hs.ne'
  have hgi : Integrable (fun v : ℝ => C * Real.exp (1 / 8) * Real.exp (u / 2) *
      Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right
      (u + 1 / 2)).const_mul _
  have hpt : ∀ v : ℝ, v ∈ Set.Ioi (0 : ℝ) →
      ‖Real.exp v * R (Real.exp v) * Real.exp (-(v - u) ^ 2 / 2)‖ ≤
        C * Real.exp (1 / 8) * Real.exp (u / 2) *
          Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) := by
    intro v hv
    have h1 : 1 ≤ Real.exp v := Real.one_le_exp (Set.mem_Ioi.1 hv).le
    have h2 := hR _ h1
    rw [← Real.exp_mul] at h2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos v),
      abs_of_pos (Real.exp_pos _), ← smooth_majorant_eq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Real.exp_pos v).le)
      (Real.exp_pos _).le
  have hint : ‖∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) *
      Real.exp (-(v - u) ^ 2 / 2)‖ ≤
      ∫ v in Set.Ioi (0 : ℝ), C * Real.exp (1 / 8) * Real.exp (u / 2) *
        Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) :=
    norm_integral_le_of_norm_le hgi.integrableOn
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt))
  have hle : ∫ v in Set.Ioi (0 : ℝ), C * Real.exp (1 / 8) * Real.exp (u / 2) *
      Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) ≤
      ∫ v : ℝ, C * Real.exp (1 / 8) * Real.exp (u / 2) *
        Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) :=
    setIntegral_le_integral hgi (Eventually.of_forall fun v => mul_nonneg
      (mul_nonneg (mul_nonneg hC (Real.exp_pos _).le) (Real.exp_pos _).le) (Real.exp_pos _).le)
  have hval : ∫ v : ℝ, C * Real.exp (1 / 8) * Real.exp (u / 2) *
      Real.exp (-(1 / 2) * (v - (u + 1 / 2)) ^ 2) =
      C * Real.exp (1 / 8) * Real.exp (u / 2) * Real.sqrt (2 * Real.pi) := by
    rw [integral_const_mul, integral_exp_half_sq_shift]
  have hbound : |∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) *
      Real.exp (-(v - u) ^ 2 / 2)| ≤
      C * Real.exp (1 / 8) * Real.exp (u / 2) * Real.sqrt (2 * Real.pi) := by
    rw [← Real.norm_eq_abs]
    exact hint.trans (hle.trans hval.le)
  rw [logGaussSmooth, abs_mul, abs_of_pos (inv_pos.2 hs)]
  calc (Real.sqrt (2 * Real.pi))⁻¹ * |∫ v in Set.Ioi (0 : ℝ), Real.exp v * R (Real.exp v) *
        Real.exp (-(v - u) ^ 2 / 2)|
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ *
          (C * Real.exp (1 / 8) * Real.exp (u / 2) * Real.sqrt (2 * Real.pi)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hs.le)
    _ = C * Real.exp (1 / 8) * Real.exp (u / 2) := by
        field_simp

/-- Gaussian smoothing for the inert sums: a bound |R_D(y)| ≤ C y^(−1/2) for y ≥ 1 gives
|A_D(u)| ≤ C e^(1/8) e^(u/2) for every real u (the second half of (6.4)). -/
theorem abs_inertSmooth_le {q D : ℕ} {C : ℝ}
    (hR : ∀ y : ℝ, 1 ≤ y → |inertRemainder q D y| ≤ C * y ^ (-(1 / 2 : ℝ))) (u : ℝ) :
    |inertSmooth q D u| ≤ C * Real.exp (1 / 8) * Real.exp (u / 2) :=
  abs_logGaussSmooth_le hR u

/-! ### Finite averages -/

/-- The average of A_D over a finite family is at most the mean of the constants times
e^(1/8) e^(u/2). -/
theorem abs_family_average_le {P : Finset ℕ} {R : ℕ → ℝ → ℝ} {C : ℕ → ℝ}
    (hR : ∀ D ∈ P, ∀ y : ℝ, 1 ≤ y → |R D y| ≤ C D * y ^ (-(1 / 2 : ℝ))) (u : ℝ) :
    |(P.card : ℝ)⁻¹ * ∑ D ∈ P, logGaussSmooth (R D) u| ≤
      ((P.card : ℝ)⁻¹ * ∑ D ∈ P, C D) * Real.exp (1 / 8) * Real.exp (u / 2) := by
  have hsum : |∑ D ∈ P, logGaussSmooth (R D) u| ≤
      (∑ D ∈ P, C D) * (Real.exp (1 / 8) * Real.exp (u / 2)) := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD => ?_)
    rw [← mul_assoc]
    exact abs_logGaussSmooth_le (hR D hD) u
  have hc : (0 : ℝ) ≤ (P.card : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  calc |(P.card : ℝ)⁻¹ * ∑ D ∈ P, logGaussSmooth (R D) u|
      = (P.card : ℝ)⁻¹ * |∑ D ∈ P, logGaussSmooth (R D) u| := by
        rw [abs_mul, abs_of_nonneg hc]
    _ ≤ (P.card : ℝ)⁻¹ * ((∑ D ∈ P, C D) * (Real.exp (1 / 8) * Real.exp (u / 2))) :=
        mul_le_mul_of_nonneg_left hsum hc
    _ = ((P.card : ℝ)⁻¹ * ∑ D ∈ P, C D) * Real.exp (1 / 8) * Real.exp (u / 2) := by
        ring

/-- (6.5) from (6.4): if each remainder in a finite family is O(y^(−1/2)) on y ≥ 1, then the
average of the A_D at u = a n^(2/3) is O(e^(a n^(2/3)/2)), uniformly in a and n. -/
theorem family_average_le_exp {P : Finset ℕ} {R : ℕ → ℝ → ℝ}
    (hR : ∀ D ∈ P, ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → |R D y| ≤ C * y ^ (-(1 / 2 : ℝ))) :
    ∃ K : ℝ, ∀ (a : ℝ) (n : ℕ),
      |(P.card : ℝ)⁻¹ * ∑ D ∈ P, logGaussSmooth (R D) (a * (n : ℝ) ^ (2 / 3 : ℝ))| ≤
        K * Real.exp (a * (n : ℝ) ^ (2 / 3 : ℝ) / 2) := by
  choose! C hC using hR
  exact ⟨((P.card : ℝ)⁻¹ * ∑ D ∈ P, C D) * Real.exp (1 / 8), fun a n =>
    abs_family_average_le hC _⟩

end

end Farey
