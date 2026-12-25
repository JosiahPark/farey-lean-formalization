import Farey.Mellin
import Farey.PowerSaving
import Farey.MeanSquare
import Mathlib.Analysis.PSeries

/-!
# E23, E24 · Transfer of a Mertens envelope to F, V, V* and J_K (Theorem 5.1, (5.1), (5.3), (5.4))

Source: J. Park, *Farey discrepancy, Gaussian smoothing, and sparse sampling of the zeta-zero
boundary*, arXiv:2612.25953v1 [math.NT], Section 5, Theorem 5.1 and the first paragraph of its
proof. Item E1 (Theorem 5.1) is split into E23 (this file: the transfer to F and V), E24 (the
transfer to V* and J_K under RH), E25 (the energy bound (5.2)), E26 (the two cited envelopes) and
the assembly E1. E24, E25 and E26 are proved below; E1 is assembled in `Farey/Bounds.lean`.

The envelope B is an arbitrary function that is nondecreasing on [1, ∞) with B(1) ≥ 0 (the paper
asks for a positive nondecreasing function), and the Mertens input is the hypothesis
|M(n)| ≤ C √n B(n) for every n ≥ 1. The paper takes it from Balazard–de Roton or from
Bui–Florea–Heycock under RH; here it is only a hypothesis, and RH is not used.
F(x) = ∑_{a ≤ x} M(x/a)/a is `fareyF ⌊x⌋₊`, M(x) is `mertens ⌊x⌋₊` and V is `signedV`.

## Proved here (E23)

With Z = ∑_{a ≥ 1} a^(−3/2) (`zetaThreeHalves`, the value ζ(3/2), which is not computed here):

* `zetaThreeHalves_nonneg`: Z ≥ 0;
* `const_nonneg_of_envelope`: the hypothesis forces C ≥ 0 (since M(1) = 1);
* `abs_fareyF_le_of_envelope`: |F(x)| ≤ Z C √x B(x) for every real x ≥ 1, from
  |F(x)| ≤ ∑_{a ≤ x} |M(x/a)|/a, √⌊x/a⌋ ≤ √x/√a and B(⌊x/a⌋) ≤ B(x);
* `mertens_add_fareyF_le_of_envelope`: (5.1) with explicit constant,
  |M(x)| + |F(x)| ≤ (1 + Z) C √x B(x) for x ≥ 1;
* `abs_signedV_le_of_envelope`: the V half of (5.3), |V(X)| ≤ Z C √X B(X) for X ≥ 1, by
  averaging the bound for F(X/t) over 1 ≤ t ≤ 2 (`signedV_eq_integral`, item B9).

## Proved here (E24)

Assume moreover the 1/4-Lipschitz profile B(x e^z) ≤ e^(z/4) B(x) for x ≥ 1 and z ≥ 0, and let
`transferMoment` be E[e^(Z/2 + Z₊/4)] for a standard Gaussian Z:

* `transferMoment_nonneg`: this moment is nonnegative (and finite: the weight is at most
  e^(3z/4) + e^(z/2));
* `abs_smoothV_le_of_envelope`: the V* half of (5.3), |V*(X)| ≤ C′ √X B(X) for X ≥ 1 with
  C′ = Z C E[e^(Z/2 + Z₊/4)], from |V(X e^z)| ≤ Z C √X B(X) e^(z/2 + z₊/4) (E23, and V = 0
  below 1) and Gaussian averaging;
* `abs_quadJ_le_of_envelope_of_rh`: (5.3) and (5.4) for J_K, under RH and with B(1) > 0: for
  every K ≥ 0 there is C_K with |J_K(X)| ≤ C_K B(X) whenever log X ≥ 1, from Theorem 3.1 under
  RH (H1, `reconstruction_of_rh`).

## Proved here (E25)

* `energy_le_sum_of_envelope`: E(n) ≤ Z²C² n⁻¹ ∑_{d≤n} B(n/d)²/d for n ≥ 1, from Lemma 2.1 in
  the form 12mE(n) + 1 = ∑_{d≤n} w(d) F(n/d)² (B3), w ≤ 1, E23 and n² ≤ 12m (F1);
* `energy_le_log_of_envelope`: hence E(n) ≤ Z²C² B(n)²(1 + log n)/n;
* `energy_le_of_envelope_profile`: (5.2). If B is positive and g(u) = log B(e^u) satisfies, for
  some c > 0, θ < 1, L₀ > 0 and every L ≥ L₀, g(L) > 0, g(L/2) ≤ θ g(L) and
  g(u) − g(v) ≥ c(u − v) g(L)/L for L/2 ≤ v ≤ u ≤ L, then E(n) ≤ A B(n)²(1 + L/g(L))/n for
  L = log n ≥ L₀. The sum over d ≤ √n is compared with ζ(1 + α) ≤ (1 + α)/α for
  α = 2c g(L)/L, and the rest is at most e^(2θ g(L))(1 + L).

## Proved here (E26)

Both cited envelopes have the profile g(u) = A √u (log u)^q (`envelopeProfile`): A = 1 and
q = 5/2 + η for B_η (`balazardEnvelope_eq`), A = C and q = −1/2 for B_C (`bfhEnvelope_eq`).
`envelopeOf_hypotheses` shows that for A > 0 there is U₀ such that, held constant below any
threshold U ≥ U₀, the envelope is positive and nondecreasing on [1, ∞), satisfies the
1/4-Lipschitz profile of E24, satisfies the hypotheses of E25 with θ = 19/25 and c = 2^(−|q|)/4,
and log B(x) = o(log x). The proof bounds g′(u) between A(log u)^q/(4√u) and A(log u)^q/√u once
log u ≥ 4|q|, uses (log u)^q/√u → 0 and (log(u/2)/log u)^q → 1, and applies the mean value
inequalities. `balazardEnvelope_hypotheses` and `bfhEnvelope_hypotheses` specialize it.

## Not proved here

The cited Mertens bounds themselves, which stay explicit hypotheses.
-/

namespace Farey
noncomputable section

open Finset

/-- E23. The constant Z = ∑_{a ≥ 1} a^(−3/2) of the proof of Theorem 5.1 (the term a = 0 is
zero in Lean). It equals ζ(3/2); that value is not used. -/
def zetaThreeHalves : ℝ := ∑' a : ℕ, 1 / (a : ℝ) ^ (3 / 2 : ℝ)

private lemma summable_three_halves : Summable (fun a : ℕ => 1 / (a : ℝ) ^ (3 / 2 : ℝ)) :=
  Real.summable_one_div_nat_rpow.mpr (by norm_num)

/-- E23. Z ≥ 0. -/
theorem zetaThreeHalves_nonneg : 0 ≤ zetaThreeHalves :=
  tsum_nonneg fun a => by positivity

private lemma sum_le_zetaThreeHalves (N : ℕ) :
    ∑ a ∈ Icc 1 N, 1 / (a : ℝ) ^ (3 / 2 : ℝ) ≤ zetaThreeHalves :=
  summable_three_halves.sum_le_tsum _ (fun a _ => by positivity)

private lemma rpow_three_halves {a : ℝ} (ha : 0 < a) : a ^ (3 / 2 : ℝ) = a * Real.sqrt a := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ha, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma mertens_one : mertens 1 = 1 := by simp [mertens]

private lemma fareyF_zero : fareyF 0 = 0 := by
  rw [fareyF, Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty]

private lemma envelope_nonneg {B : ℝ → ℝ} (hB : MonotoneOn B (Set.Ici 1)) (hB1 : 0 ≤ B 1)
    {x : ℝ} (hx : 1 ≤ x) : 0 ≤ B x :=
  hB1.trans (hB (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx)

/-- C √y B(y) ≤ C √x B(x) for 1 ≤ y ≤ x. -/
private lemma envelope_mono {B : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) {y x : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    C * Real.sqrt y * B y ≤ C * Real.sqrt x * B x := by
  have hBy := envelope_nonneg hB hB1 hy
  have hBxy : B y ≤ B x := hB (Set.mem_Ici.mpr hy) (Set.mem_Ici.mpr (hy.trans hyx)) hyx
  have hs : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
  have h := mul_le_mul hs hBxy hBy (Real.sqrt_nonneg x)
  calc C * Real.sqrt y * B y = C * (Real.sqrt y * B y) := by ring
    _ ≤ C * (Real.sqrt x * B x) := mul_le_mul_of_nonneg_left h hC
    _ = C * Real.sqrt x * B x := by ring

/-- E23. The hypothesis |M(n)| ≤ C √n B(n) with B(1) ≥ 0 forces C ≥ 0, since M(1) = 1. -/
theorem const_nonneg_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB1 : 0 ≤ B 1)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n) : 0 ≤ C := by
  have h := hM 1 le_rfl
  rw [mertens_one] at h
  norm_num at h
  rcases le_or_gt 0 C with hC | hC
  · exact hC
  · nlinarith [mul_nonneg (neg_nonneg.mpr hC.le) hB1]

/-- E23. Theorem 5.1, first step: if B is nondecreasing on [1, ∞) with B(1) ≥ 0 and
|M(n)| ≤ C √n B(n) for n ≥ 1, then |F(x)| ≤ Z C √x B(x) for every real x ≥ 1, where
F(x) = ∑_{a ≤ x} M(x/a)/a and Z = ∑_{a ≥ 1} a^(−3/2). -/
theorem abs_fareyF_le_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {x : ℝ} (hx : 1 ≤ x) :
    |fareyF ⌊x⌋₊| ≤ zetaThreeHalves * C * Real.sqrt x * B x := by
  have hC := const_nonneg_of_envelope hB1 hM
  have hx0 : 0 < x := by linarith
  have hBx := envelope_nonneg hB hB1 hx
  have hNx : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0.le
  have hK : 0 ≤ C * Real.sqrt x * B x := mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg x)) hBx
  unfold fareyF
  calc |∑ a ∈ Icc 1 ⌊x⌋₊, (mertens (⌊x⌋₊ / a) : ℝ) / a|
      ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, |(mertens (⌊x⌋₊ / a) : ℝ) / a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a ∈ Icc 1 ⌊x⌋₊, 1 / (a : ℝ) ^ (3 / 2 : ℝ) * (C * Real.sqrt x * B x) := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨ha1, haN⟩ := mem_Icc.mp ha
        have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
        have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
        have hq1 : 1 ≤ ⌊x⌋₊ / a := Nat.div_pos haN ha1
        have hq1' : (1 : ℝ) ≤ ((⌊x⌋₊ / a : ℕ) : ℝ) := by exact_mod_cast hq1
        have hqN : ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Nat.div_le_self ⌊x⌋₊ a)).trans hNx
        have hqa : ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ x / a := by
          rw [le_div_iff₀ ha0]
          have h : ((⌊x⌋₊ / a : ℕ) : ℝ) * a ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ a
          exact h.trans hNx
        have hBq := envelope_nonneg hB hB1 hq1'
        have hBqx : B ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ B x :=
          hB (Set.mem_Ici.mpr hq1') (Set.mem_Ici.mpr hx) hqN
        have hsq : Real.sqrt ((⌊x⌋₊ / a : ℕ) : ℝ) ≤ Real.sqrt x / Real.sqrt a := by
          rw [← Real.sqrt_div hx0.le]
          exact Real.sqrt_le_sqrt hqa
        rw [abs_div, abs_of_pos ha0, rpow_three_halves ha0, div_le_iff₀ ha0]
        calc |(mertens (⌊x⌋₊ / a) : ℝ)|
            ≤ C * Real.sqrt ((⌊x⌋₊ / a : ℕ) : ℝ) * B ((⌊x⌋₊ / a : ℕ) : ℝ) := hM _ hq1
          _ ≤ C * (Real.sqrt x / Real.sqrt a) * B x :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq hC) hBqx hBq
                (mul_nonneg hC (div_nonneg (Real.sqrt_nonneg x) hsa.le))
          _ = 1 / (a * Real.sqrt a) * (C * Real.sqrt x * B x) * a := by
              have hane : (a : ℝ) ≠ 0 := ha0.ne'
              have hsne : Real.sqrt a ≠ 0 := hsa.ne'
              field_simp
    _ = (∑ a ∈ Icc 1 ⌊x⌋₊, 1 / (a : ℝ) ^ (3 / 2 : ℝ)) * (C * Real.sqrt x * B x) := by
        rw [sum_mul]
    _ ≤ zetaThreeHalves * (C * Real.sqrt x * B x) :=
        mul_le_mul_of_nonneg_right (sum_le_zetaThreeHalves _) hK
    _ = zetaThreeHalves * C * Real.sqrt x * B x := by ring

/-- E23. Equation (5.1) of Theorem 5.1 with an explicit constant: under the hypotheses of
`abs_fareyF_le_of_envelope`, |M(x)| + |F(x)| ≤ (1 + Z) C √x B(x) for every real x ≥ 1. -/
theorem mertens_add_fareyF_le_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {x : ℝ} (hx : 1 ≤ x) :
    |(mertens ⌊x⌋₊ : ℝ)| + |fareyF ⌊x⌋₊| ≤ (1 + zetaThreeHalves) * C * Real.sqrt x * B x := by
  have hC := const_nonneg_of_envelope hB1 hM
  have hx0 : 0 < x := by linarith
  have hN1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hN1' : (1 : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hN1
  have hm := (hM _ hN1).trans (envelope_mono hC hB hB1 hN1' (Nat.floor_le hx0.le))
  have hf := abs_fareyF_le_of_envelope hB hB1 hM hx
  have he : (1 + zetaThreeHalves) * C * Real.sqrt x * B x =
      C * Real.sqrt x * B x + zetaThreeHalves * C * Real.sqrt x * B x := by ring
  rw [he]
  exact add_le_add hm hf

/-- E23. The V half of (5.3): under the hypotheses of `abs_fareyF_le_of_envelope`,
|V(X)| ≤ Z C √X B(X) for every X ≥ 1, by averaging F(X/t) over 1 ≤ t ≤ 2. -/
theorem abs_signedV_le_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {X : ℝ} (hX : 1 ≤ X) :
    |signedV X| ≤ zetaThreeHalves * C * Real.sqrt X * B X := by
  have hC := const_nonneg_of_envelope hB1 hM
  have hBX := envelope_nonneg hB hB1 hX
  have hK : 0 ≤ zetaThreeHalves * C * Real.sqrt X * B X :=
    mul_nonneg (mul_nonneg (mul_nonneg zetaThreeHalves_nonneg hC) (Real.sqrt_nonneg X)) hBX
  have h : ∀ t ∈ Set.uIoc (1 : ℝ) 2,
      ‖fareyF ⌊X / t⌋₊‖ ≤ zetaThreeHalves * C * Real.sqrt X * B X := by
    intro t ht
    rw [Set.uIoc_of_le one_le_two] at ht
    obtain ⟨ht1, -⟩ := ht
    rw [Real.norm_eq_abs]
    rcases lt_or_ge (X / t) 1 with hlt | hge
    · rw [Nat.floor_eq_zero.mpr hlt, fareyF_zero, abs_zero]
      exact hK
    · have hXt : X / t ≤ X := div_le_self (by linarith) ht1.le
      refine (abs_fareyF_le_of_envelope hB hB1 hM hge).trans ?_
      have hm := envelope_mono (mul_nonneg zetaThreeHalves_nonneg hC) hB hB1 hge hXt
      exact hm
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [signedV_eq_integral]
  calc |∫ t in (1 : ℝ)..2, fareyF ⌊X / t⌋₊| = ‖∫ t in (1 : ℝ)..2, fareyF ⌊X / t⌋₊‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ zetaThreeHalves * C * Real.sqrt X * B X * |(2 : ℝ) - 1| := hI
    _ = zetaThreeHalves * C * Real.sqrt X * B X := by norm_num


/-! ## E24 · Transfer to V* and J_K -/

section E24

open MeasureTheory ProbabilityTheory

/-- E24. The Gaussian moment E[e^(Z/2 + Z₊/4)] for a standard Gaussian Z, the factor in the
constant C′ = Z C E[e^(Z/2 + Z₊/4)] of the bound for V*. -/
def transferMoment : ℝ :=
  ∫ z, Real.exp (z / 2 + max z 0 / 4) ∂gaussianReal 0 1

private lemma measurable_transferWeight :
    Measurable fun z : ℝ => Real.exp (z / 2 + max z 0 / 4) :=
  Real.measurable_exp.comp
    ((measurable_id.div_const 2).add ((measurable_id.max measurable_const).div_const 4))

private lemma integrable_transferWeight :
    Integrable (fun z : ℝ => Real.exp (z / 2 + max z 0 / 4)) (gaussianReal 0 1) := by
  have hi : Integrable (fun z : ℝ => Real.exp ((3 / 4) * z) + Real.exp ((1 / 2) * z))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_gaussianReal (3 / 4)).add (integrable_exp_mul_gaussianReal (1 / 2))
  refine hi.mono' measurable_transferWeight.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  show ‖Real.exp (z / 2 + max z 0 / 4)‖ ≤ Real.exp ((3 / 4) * z) + Real.exp ((1 / 2) * z)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz]
    have : Real.exp (z / 2 + z / 4) = Real.exp ((3 / 4) * z) := by congr 1; ring
    rw [this]
    linarith [Real.exp_pos ((1 / 2) * z)]
  · rw [max_eq_right hz]
    have : Real.exp (z / 2 + 0 / 4) = Real.exp ((1 / 2) * z) := by congr 1; ring
    rw [this]
    linarith [Real.exp_pos ((3 / 4) * z)]

/-- E24. The moment E[e^(Z/2 + Z₊/4)] is nonnegative. -/
theorem transferMoment_nonneg : 0 ≤ transferMoment :=
  integral_nonneg fun z => (Real.exp_pos _).le

/-- √(X e^z) = √X e^(z/2). -/
private lemma sqrt_mul_exp {X : ℝ} (hX : 0 ≤ X) (z : ℝ) :
    Real.sqrt (X * Real.exp z) = Real.sqrt X * Real.exp (z / 2) := by
  have h : Real.exp z = Real.exp (z / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [Real.sqrt_mul hX, h, Real.sqrt_sq (Real.exp_pos _).le]

/-- E24. The V* half of (5.3). Let B be nondecreasing on [1, ∞) with B(1) ≥ 0, with the
1/4-Lipschitz profile B(x e^z) ≤ e^(z/4) B(x) for x ≥ 1 and z ≥ 0, and |M(n)| ≤ C √n B(n) for
n ≥ 1. Then |V*(X)| ≤ C′ √X B(X) for X ≥ 1 with C′ = Z C E[e^(Z/2 + Z₊/4)]: by E23,
|V(X e^z)| ≤ Z C √X B(X) e^(z/2 + z₊/4), and V vanishes below 1. -/
theorem abs_smoothV_le_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    (hprof : ∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 ≤ z → B (x * Real.exp z) ≤ Real.exp (z / 4) * B x)
    {X : ℝ} (hX : 1 ≤ X) :
    |smoothV X| ≤ zetaThreeHalves * C * transferMoment * Real.sqrt X * B X := by
  have hX0 : 0 < X := by linarith
  have hC := const_nonneg_of_envelope hB1 hM
  have hZC : 0 ≤ zetaThreeHalves * C := mul_nonneg zetaThreeHalves_nonneg hC
  have hBX := envelope_nonneg hB hB1 hX
  have hK : 0 ≤ zetaThreeHalves * C * Real.sqrt X * B X :=
    mul_nonneg (mul_nonneg hZC (Real.sqrt_nonneg X)) hBX
  have hm : Measurable (fun z => signedV (X * Real.exp z)) :=
    measurable_signedV.comp (measurable_const.mul Real.measurable_exp)
  have hi : Integrable (fun z => zetaThreeHalves * C * Real.sqrt X * B X *
      Real.exp (z / 2 + max z 0 / 4)) (gaussianReal 0 1) :=
    integrable_transferWeight.const_mul _
  have h (z : ℝ) : ‖signedV (X * Real.exp z)‖ ≤
      zetaThreeHalves * C * Real.sqrt X * B X * Real.exp (z / 2 + max z 0 / 4) := by
    rw [Real.norm_eq_abs]
    rcases lt_or_ge (X * Real.exp z) 1 with hz | hz
    · rw [signedV_eq_zero hz, abs_zero]
      exact mul_nonneg hK (Real.exp_pos _).le
    have hV := abs_signedV_le_of_envelope hB hB1 hM hz
    have hBz : B (X * Real.exp z) ≤ Real.exp (max z 0 / 4) * B X := by
      rcases le_total 0 z with hz0 | hz0
      · rw [max_eq_left hz0]
        exact hprof X hX z hz0
      · rw [max_eq_right hz0, zero_div, Real.exp_zero, one_mul]
        have hle : X * Real.exp z ≤ X :=
          mul_le_of_le_one_right hX0.le ((Real.exp_le_exp.mpr hz0).trans_eq Real.exp_zero)
        exact hB (Set.mem_Ici.mpr hz) (Set.mem_Ici.mpr hX) hle
    refine hV.trans ?_
    rw [sqrt_mul_exp hX0.le, Real.exp_add]
    have hs : 0 ≤ zetaThreeHalves * C * (Real.sqrt X * Real.exp (z / 2)) :=
      mul_nonneg hZC (mul_nonneg (Real.sqrt_nonneg X) (Real.exp_pos _).le)
    calc zetaThreeHalves * C * (Real.sqrt X * Real.exp (z / 2)) * B (X * Real.exp z)
        ≤ zetaThreeHalves * C * (Real.sqrt X * Real.exp (z / 2)) *
            (Real.exp (max z 0 / 4) * B X) := mul_le_mul_of_nonneg_left hBz hs
      _ = zetaThreeHalves * C * Real.sqrt X * B X *
            (Real.exp (z / 2) * Real.exp (max z 0 / 4)) := by ring
  rw [smoothV, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ h)).trans (le_of_eq ?_)
  rw [integral_const_mul, transferMoment]
  ring

/-- E24. The J_K half of (5.3) and (5.4). Under RH and the hypotheses of
`abs_smoothV_le_of_envelope` with B(1) > 0, for every K ≥ 0 there is C_K with
|J_K(X)| ≤ C_K B(X) whenever log X ≥ 1, from Theorem 3.1 under RH (H1,
`reconstruction_of_rh`). -/
theorem abs_quadJ_le_of_envelope_of_rh (hrh : RiemannHypothesis) {B : ℝ → ℝ} {C : ℝ}
    (hB : MonotoneOn B (Set.Ici 1)) (hB1 : 0 < B 1)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    (hprof : ∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 ≤ z → B (x * Real.exp z) ≤ Real.exp (z / 4) * B x)
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ CK : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X)| ≤ CK * B X := by
  obtain ⟨C0, h0⟩ := reconstruction_of_rh hrh hK
  refine ⟨zetaThreeHalves * C * transferMoment + |C0| / B 1, fun X hX hL => ?_⟩
  have hX1 : 1 ≤ X := by
    by_contra hc
    have := Real.log_neg hX (not_le.mp hc)
    linarith
  have hs : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX
  have hBX : B 1 ≤ B X := hB (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hX1) hX1
  -- the reconstruction error is at most |C0| ≤ (|C0| / B 1) B(X)
  have hr := h0 X hX hL
  have he : Real.exp (-(K * Real.log (Real.log X))) ≤ 1 := by
    have hll : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hL
    calc Real.exp (-(K * Real.log (Real.log X))) ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 := Real.exp_zero
  have hsl : 1 ≤ Real.sqrt (Real.log X) := by
    have h := Real.sqrt_le_sqrt hL
    rwa [Real.sqrt_one] at h
  have hq0 : 0 ≤ Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) :=
    div_nonneg (Real.exp_pos _).le (by linarith)
  have hq1 : Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) ≤ 1 :=
    (div_le_one (by linarith)).mpr (he.trans hsl)
  have herr : C0 * Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) ≤
      |C0| / B 1 * B X := by
    rw [mul_div_assoc]
    calc C0 * (Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X))
        ≤ |C0| * (Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C0) hq0
      _ ≤ |C0| * 1 := mul_le_mul_of_nonneg_left hq1 (abs_nonneg C0)
      _ = |C0| / B 1 * B 1 := by rw [mul_one, div_mul_cancel₀ _ hB1.ne']
      _ ≤ |C0| / B 1 * B X :=
          mul_le_mul_of_nonneg_left hBX (div_nonneg (abs_nonneg C0) hB1.le)
  -- the smoothed term
  have hV := abs_smoothV_le_of_envelope hB hB1.le hM hprof hX1
  have hw : |smoothV X / Real.sqrt X| ≤ zetaThreeHalves * C * transferMoment * B X := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc |smoothV X| ≤ zetaThreeHalves * C * transferMoment * Real.sqrt X * B X := hV
      _ = zetaThreeHalves * C * transferMoment * B X * Real.sqrt X := by ring
  rw [add_mul, abs_le]
  constructor <;>
    linarith [le_abs_self (quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X),
      neg_abs_le (quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X),
      le_abs_self (smoothV X / Real.sqrt X), neg_abs_le (smoothV X / Real.sqrt X)]

end E24


/-! ## E25 · Energy transfer, (5.2) -/

section E25

/-- ∑_{1 ≤ d ≤ n} d^(−σ) ≤ σ/(σ − 1) for σ > 1, from ζ(σ) ≤ σ/(σ − 1). -/
private lemma sum_one_div_rpow_le {σ : ℝ} (hσ : 1 < σ) (n : ℕ) :
    ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ^ σ ≤ σ / (σ - 1) := by
  have hσ' : 1 < ((σ : ℂ)).re := by rwa [Complex.ofReal_re]
  have hζ : riemannZeta (σ : ℂ) = ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hσ', Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow (x := (k : ℝ) + 1) (by positivity)]
    simp
  have hz := norm_zeta_le_of_one_lt_re hσ'
  rw [hζ, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun k => by positivity),
    Complex.ofReal_re] at hz
  have hs : Summable fun d : ℕ => 1 / (d : ℝ) ^ σ := Real.summable_one_div_nat_rpow.mpr hσ
  have h1 : ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ^ σ ≤ ∑' d : ℕ, 1 / (d : ℝ) ^ σ :=
    hs.sum_le_tsum _ (fun d _ => by positivity)
  have h2 : ∑' d : ℕ, 1 / (d : ℝ) ^ σ = ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ σ := by
    rw [hs.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith), div_zero, zero_add]
    exact tsum_congr fun k => by first | rfl | (push_cast; ring) | simp
  linarith

/-- E25. Lemma 2.1 (B3) with w ≤ 1, E23 and m ≥ n²/12 (F1): for n ≥ 1,
E(n) ≤ Z²C² n⁻¹ ∑_{d≤n} B(n/d)²/d. -/
theorem energy_le_sum_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {n : ℕ} (hn : 1 ≤ n) :
    energy (positiveNodes n).card (node n) ≤
      zetaThreeHalves ^ 2 * C ^ 2 / n * ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d := by
  obtain ⟨h12, hG⟩ := lemma_2_1 n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ d ∈ Icc 1 n, weight d * fareyF (n / d) ^ 2 ≤
      zetaThreeHalves ^ 2 * C ^ 2 * n * (B ((n : ℝ) / d) ^ 2 / d) := by
    intro d hd
    obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hx1 : 1 ≤ (n : ℝ) / d := by
      rw [le_div_iff₀ hd0, one_mul]; exact_mod_cast hdn
    have hF := abs_fareyF_le_of_envelope hB hB1 hM hx1
    have hfl : ⌊(n : ℝ) / d⌋₊ = n / d := by
      rw [Nat.floor_eq_iff (by positivity)]
      refine ⟨Nat.cast_div_le, ?_⟩
      have h1 : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = n := by
        exact_mod_cast Nat.div_add_mod n d
      have h2 : ((n % d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt n (by omega)
      rw [div_lt_iff₀ hd0]
      linarith
    rw [hfl] at hF
    have hF2 : fareyF (n / d) ^ 2 ≤
        (zetaThreeHalves * C * Real.sqrt ((n : ℝ) / d) * B ((n : ℝ) / d)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hF 2
    have hsq : (zetaThreeHalves * C * Real.sqrt ((n : ℝ) / d) * B ((n : ℝ) / d)) ^ 2 =
        zetaThreeHalves ^ 2 * C ^ 2 * n * (B ((n : ℝ) / d) ^ 2 / d) := by
      rw [show (zetaThreeHalves * C * Real.sqrt ((n : ℝ) / d) * B ((n : ℝ) / d)) ^ 2 =
          zetaThreeHalves ^ 2 * C ^ 2 * Real.sqrt ((n : ℝ) / d) ^ 2 * B ((n : ℝ) / d) ^ 2 by ring,
        Real.sq_sqrt (by positivity)]
      ring
    calc weight d * fareyF (n / d) ^ 2 ≤ 1 * fareyF (n / d) ^ 2 :=
          mul_le_mul_of_nonneg_right (weight_le_one d) (sq_nonneg _)
      _ ≤ _ := by rw [one_mul, ← hsq]; exact hF2
  have hsum : gcdForm n ≤
      zetaThreeHalves ^ 2 * C ^ 2 * n * ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d := by
    rw [hG, mul_sum]; exact sum_le_sum hterm
  have hcard : (n : ℝ) ^ 2 ≤ 12 * ((positiveNodes n).card : ℝ) := by
    exact_mod_cast (node_card_bounds n).1
  have hE0 := energy_nonneg (positiveNodes n).card (node n)
  have hprod := mul_le_mul_of_nonneg_right hcard hE0
  have key : (n : ℝ) * (energy (positiveNodes n).card (node n) * n) ≤
      (n : ℝ) * (zetaThreeHalves ^ 2 * C ^ 2 *
        ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d) := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
  exact le_of_mul_le_mul_left key hn0

/-- E25. With B(n/d) ≤ B(n) and ∑_{d≤n} 1/d ≤ 1 + log n:
E(n) ≤ Z²C² B(n)²(1 + log n)/n for n ≥ 1. -/
theorem energy_le_log_of_envelope {B : ℝ → ℝ} {C : ℝ} (hB : MonotoneOn B (Set.Ici 1))
    (hB1 : 0 ≤ B 1) (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    {n : ℕ} (hn : 1 ≤ n) :
    energy (positiveNodes n).card (node n) ≤
      zetaThreeHalves ^ 2 * C ^ 2 * B n ^ 2 * (1 + Real.log n) / n := by
  have h := energy_le_sum_of_envelope hB hB1 hM hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hH : ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log n := by
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
  have hS : ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤ B n ^ 2 * (1 + Real.log n) := by
    calc ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤ ∑ d ∈ Icc 1 n, B n ^ 2 * (d : ℝ)⁻¹ := by
          refine sum_le_sum fun d hd => ?_
          obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
          have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
          have hx1 : 1 ≤ (n : ℝ) / d := by
            rw [le_div_iff₀ hd0, one_mul]; exact_mod_cast hdn
          have hxn : (n : ℝ) / d ≤ n := div_le_self hn0.le (by exact_mod_cast hd1)
          have hBx := envelope_nonneg hB hB1 hx1
          have hBle : B ((n : ℝ) / d) ≤ B n :=
            hB (Set.mem_Ici.mpr hx1) (Set.mem_Ici.mpr (hx1.trans hxn)) hxn
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hBx hBle 2) (by positivity)
      _ = B n ^ 2 * ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ := by rw [mul_sum]
      _ ≤ B n ^ 2 * (1 + Real.log n) := mul_le_mul_of_nonneg_left hH (sq_nonneg _)
  have hZC : 0 ≤ zetaThreeHalves ^ 2 * C ^ 2 / n := by positivity
  refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hS hZC) ?_)
  ring

set_option maxHeartbeats 800000 in
/-- E25. Theorem 5.1, (5.2), for a general envelope. Let B be positive and nondecreasing on
[1, ∞) with |M(n)| ≤ C √n B(n), and let g(u) = log B(e^u). Suppose that for some c > 0, θ < 1
and L₀ > 0, every L ≥ L₀ has g(L) > 0, g(L/2) ≤ θ g(L), and
g(u) − g(v) ≥ c(u − v) g(L)/L for L/2 ≤ v ≤ u ≤ L. Then there is A with
E(n) ≤ A B(n)² (1 + L/g(L))/n for L = log n ≥ L₀.

Proof: B(n/d)² ≤ B(n)² d^(−α) with α = 2c g(L)/L when log d ≤ L/2, and B(n/d)² ≤ e^(2θ g(L))
otherwise; ∑ d^(−1−α) ≤ 1 + 1/α (ζ(1 + α) ≤ (1 + α)/α) and ∑ 1/d ≤ 1 + L, and
(1 + L) e^(−2(1−θ) g(L)) ≤ (1 + 1/(2(1 − θ)))(1 + L/g(L)). -/
theorem energy_le_of_envelope_profile {B : ℝ → ℝ} {C c θ L₀ : ℝ}
    (hB : MonotoneOn B (Set.Ici 1)) (hBpos : ∀ x : ℝ, 1 ≤ x → 0 < B x)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * Real.sqrt n * B n)
    (hc : 0 < c) (hθ : θ < 1) (hL₀ : 0 < L₀)
    (hg : ∀ L : ℝ, L₀ ≤ L → 0 < Real.log (B (Real.exp L)) ∧
      Real.log (B (Real.exp (L / 2))) ≤ θ * Real.log (B (Real.exp L)) ∧
      ∀ u v : ℝ, L / 2 ≤ v → v ≤ u → u ≤ L →
        c * (u - v) * Real.log (B (Real.exp L)) / L ≤
          Real.log (B (Real.exp u)) - Real.log (B (Real.exp v))) :
    ∃ A : ℝ, ∀ n : ℕ, 1 ≤ n → L₀ ≤ Real.log n →
      energy (positiveNodes n).card (node n) ≤
        A * B n ^ 2 * (1 + Real.log n / Real.log (B n)) / n := by
  refine ⟨zetaThreeHalves ^ 2 * C ^ 2 * ((1 + 1 / (2 * c)) + (1 + 1 / (2 * (1 - θ)))),
    fun n hn hL => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB1 : 0 ≤ B 1 := (hBpos 1 le_rfl).le
  have h := energy_le_sum_of_envelope hB hB1 hM hn
  have hH : ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log n := by
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    simpa only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using h
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log n := ⟨_, rfl⟩
  rw [← hLdef] at hL hH ⊢
  have hLpos : 0 < L := by linarith
  have hexpL : Real.exp L = n := by rw [hLdef, Real.exp_log hn0]
  obtain ⟨hG0, hhalf, hprof⟩ := hg L hL
  rw [hexpL] at hG0 hhalf hprof
  obtain ⟨G, hGdef⟩ : ∃ G, G = Real.log (B n) := ⟨_, rfl⟩
  rw [← hGdef] at hG0 hhalf hprof ⊢
  have hBn : B n = Real.exp G := by rw [hGdef, Real.exp_log (hBpos n hn1)]
  obtain ⟨α, hαdef⟩ : ∃ α, α = 2 * c * G / L := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hαdef]; exact div_pos (mul_pos (mul_pos two_pos hc) hG0) hLpos
  -- each term of the sum
  have hterm : ∀ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤
      B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) + Real.exp (2 * θ * G) * (d : ℝ)⁻¹ := by
    intro d hd
    obtain ⟨hd1, hdn⟩ := mem_Icc.mp hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
    have hx1 : 1 ≤ (n : ℝ) / d := by
      rw [le_div_iff₀ hd0, one_mul]; exact_mod_cast hdn
    have hx0 : 0 < (n : ℝ) / d := by positivity
    have hBx : 0 < B ((n : ℝ) / d) := hBpos _ hx1
    obtain ⟨u, hudef⟩ : ∃ u, u = Real.log ((n : ℝ) / d) := ⟨_, rfl⟩
    have hexpu : Real.exp u = (n : ℝ) / d := by rw [hudef, Real.exp_log hx0]
    have hu : u = L - Real.log d := by rw [hudef, Real.log_div hn0.ne' hd0.ne', hLdef]
    have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
    have huL : u ≤ L := by linarith
    have hT1 : 0 ≤ B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) := by positivity
    have hT2 : 0 ≤ Real.exp (2 * θ * G) * (d : ℝ)⁻¹ := by positivity
    rcases le_or_gt (L / 2) u with hu2 | hu2
    · have hp := hprof L u hu2 huL le_rfl
      rw [hexpL, ← hGdef, hexpu] at hp
      have e1 : B ((n : ℝ) / d) ^ 2 / d =
          Real.exp (2 * Real.log (B ((n : ℝ) / d)) - Real.log d) := by
        rw [Real.exp_sub, Real.exp_log hd0, two_mul, Real.exp_add, Real.exp_log hBx, sq]
      have e2 : B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) =
          Real.exp (2 * G - (1 + α) * Real.log d) := by
        rw [Real.exp_sub, two_mul, Real.exp_add, ← hBn, Real.rpow_def_of_pos hd0,
          mul_comm (Real.log d), sq]
        ring
      have hαl : α * Real.log d = 2 * (c * (L - u) * G / L) := by
        rw [hαdef, show L - u = Real.log d by linarith]
        ring
      have hle : B ((n : ℝ) / d) ^ 2 / d ≤ B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) := by
        rw [e1, e2]
        exact Real.exp_le_exp.mpr (by linarith [hp, hαl])
      linarith
    · have hxle : (n : ℝ) / d ≤ Real.exp (L / 2) := by
        rw [← hexpu]; exact Real.exp_le_exp.mpr hu2.le
      have he1 : 1 ≤ Real.exp (L / 2) := Real.one_le_exp (by linarith)
      have hBle : B ((n : ℝ) / d) ≤ B (Real.exp (L / 2)) :=
        hB (Set.mem_Ici.mpr hx1) (Set.mem_Ici.mpr he1) hxle
      have hBh : B (Real.exp (L / 2)) ≤ Real.exp (θ * G) := by
        have hpos := hBpos _ he1
        rw [← Real.exp_log hpos]
        exact Real.exp_le_exp.mpr hhalf
      have hsq : B ((n : ℝ) / d) ^ 2 ≤ Real.exp (2 * θ * G) := by
        calc B ((n : ℝ) / d) ^ 2 ≤ Real.exp (θ * G) ^ 2 :=
              pow_le_pow_left₀ hBx.le (hBle.trans hBh) 2
          _ = Real.exp (2 * θ * G) := by rw [sq, ← Real.exp_add]; congr 1; ring
      have hle : B ((n : ℝ) / d) ^ 2 / d ≤ Real.exp (2 * θ * G) * (d : ℝ)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hsq (by positivity)
      linarith
  -- the two sums
  have hz := sum_one_div_rpow_le (σ := 1 + α) (by linarith) n
  rw [show 1 + α - 1 = α by ring, add_div, div_self hα0.ne'] at hz
  have hinv : 1 / α = 1 / (2 * c) * (L / G) := by rw [hαdef, one_div_div]; ring
  have hP0 : 0 ≤ L / G := div_nonneg hLpos.le hG0.le
  have hq0 : 0 ≤ 1 / (2 * c) := by positivity
  have hS : ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤
      B n ^ 2 * (1 + 1 / (2 * c) * (L / G)) + Real.exp (2 * θ * G) * (1 + L) := by
    calc ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d
        ≤ ∑ d ∈ Icc 1 n, (B n ^ 2 * (1 / (d : ℝ) ^ (1 + α)) +
            Real.exp (2 * θ * G) * (d : ℝ)⁻¹) := sum_le_sum hterm
      _ = B n ^ 2 * ∑ d ∈ Icc 1 n, 1 / (d : ℝ) ^ (1 + α) +
            Real.exp (2 * θ * G) * ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ := by
          rw [sum_add_distrib, mul_sum, mul_sum]
      _ ≤ B n ^ 2 * (1 + 1 / (2 * c) * (L / G)) + Real.exp (2 * θ * G) * (1 + L) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hH (Real.exp_pos _).le)
  -- the second sum against B(n)²(1 + L/G)
  obtain ⟨a, hadef⟩ : ∃ a, a = 2 * (1 - θ) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; linarith
  have hBn2 : B n ^ 2 = Real.exp (2 * θ * G) * Real.exp (a * G) := by
    rw [hBn, sq, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hadef]; ring
  have hea : 1 + a * G ≤ Real.exp (a * G) := by linarith [Real.add_one_le_exp (a * G)]
  have hGP : G * (L / G) = L := by rw [mul_comm, div_mul_cancel₀ L hG0.ne']
  have ha1 : 1 / a * (a * G) = G := by rw [← mul_assoc, one_div_mul_cancel ha.ne', one_mul]
  have h1 : 1 + L ≤ (1 + G) * (1 + L / G) := by linarith [hGP, hP0, hG0]
  have hia : 0 ≤ 1 / a := by positivity
  have h2 : 1 + G ≤ (1 + 1 / a) * Real.exp (a * G) := by
    have := mul_le_mul_of_nonneg_left hea (by linarith : (0 : ℝ) ≤ 1 + 1 / a)
    linarith [this, ha1, mul_nonneg ha.le hG0.le, hia]
  have h3 : Real.exp (2 * θ * G) * (1 + L) ≤ (1 + 1 / a) * B n ^ 2 * (1 + L / G) := by
    calc Real.exp (2 * θ * G) * (1 + L)
        ≤ Real.exp (2 * θ * G) * ((1 + G) * (1 + L / G)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (2 * θ * G) * ((1 + 1 / a) * Real.exp (a * G) * (1 + L / G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by linarith))
            (Real.exp_pos _).le
      _ = (1 + 1 / a) * B n ^ 2 * (1 + L / G) := by rw [hBn2]; ring
  have h4 : B n ^ 2 * (1 + 1 / (2 * c) * (L / G)) ≤
      (1 + 1 / (2 * c)) * B n ^ 2 * (1 + L / G) := by
    have hq : 1 + 1 / (2 * c) * (L / G) ≤ (1 + 1 / (2 * c)) * (1 + L / G) := by
      linarith [hP0, hq0]
    calc B n ^ 2 * (1 + 1 / (2 * c) * (L / G)) ≤ B n ^ 2 * ((1 + 1 / (2 * c)) * (1 + L / G)) :=
          mul_le_mul_of_nonneg_left hq (sq_nonneg _)
      _ = (1 + 1 / (2 * c)) * B n ^ 2 * (1 + L / G) := by ring
  have hSfin : ∑ d ∈ Icc 1 n, B ((n : ℝ) / d) ^ 2 / d ≤
      ((1 + 1 / (2 * c)) + (1 + 1 / (2 * (1 - θ)))) * B n ^ 2 * (1 + L / G) := by
    rw [← hadef]
    linarith [hS, h3, h4]
  have hZC : 0 ≤ zetaThreeHalves ^ 2 * C ^ 2 / n := by positivity
  refine h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left hSfin hZC) ?_)
  ring

end E25


/-! ## E26 · The cited envelopes -/

section E26

open Filter Topology

/-- E26. The profile g(u) = A √u (log u)^q. With A = 1 and q = 5/2 + η it is log B_η(e^u); with
A = C and q = −1/2 it is log B_C(e^u) = C √(u / log u). -/
def envelopeProfile (A q u : ℝ) : ℝ := A * (Real.sqrt u * Real.log u ^ q)

/-- E26. The envelope exp(g(max(log x, U))): exp(g(log x)) for log x ≥ U, held constant below. -/
def envelopeOf (A q U x : ℝ) : ℝ := Real.exp (envelopeProfile A q (max (Real.log x) U))

/-- E26. B_η(x) = exp((log x)^(1/2) (log log x)^(5/2+η)) (Balazard–de Roton), held constant below
log x = U. -/
def balazardEnvelope (η U x : ℝ) : ℝ :=
  Real.exp (Real.sqrt (max (Real.log x) U) * Real.log (max (Real.log x) U) ^ (5 / 2 + η))

/-- E26. B_C(x) = exp(C √(log x / log log x)) (Bui–Florea–Heycock), held constant below
log x = U. -/
def bfhEnvelope (C U x : ℝ) : ℝ :=
  Real.exp (C * Real.sqrt (max (Real.log x) U / Real.log (max (Real.log x) U)))

/-- E26. B_η is the envelope of the profile with A = 1 and q = 5/2 + η. -/
theorem balazardEnvelope_eq (η U x : ℝ) :
    balazardEnvelope η U x = envelopeOf 1 (5 / 2 + η) U x := by
  unfold balazardEnvelope envelopeOf envelopeProfile
  rw [one_mul]

/-- E26. For U > 1, B_C is the envelope of the profile with A = C and q = −1/2. -/
theorem bfhEnvelope_eq (C : ℝ) {U : ℝ} (hU : 1 < U) (x : ℝ) :
    bfhEnvelope C U x = envelopeOf C (-(1 / 2)) U x := by
  have hm : 1 < max (Real.log x) U := lt_of_lt_of_le hU (le_max_right _ _)
  unfold bfhEnvelope envelopeOf envelopeProfile
  rw [Real.rpow_neg (Real.log_pos hm).le, ← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith),
    div_eq_mul_inv]

private lemma hasDerivAt_envelopeProfile (A q : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (envelopeProfile A q)
      (A * (1 / (2 * Real.sqrt u) * Real.log u ^ q +
        Real.sqrt u * (u⁻¹ * q * Real.log u ^ (q - 1)))) u := by
  have hu0 : u ≠ 0 := (by linarith : (0 : ℝ) < u).ne'
  have hl : Real.log u ≠ 0 := (Real.log_pos hu).ne'
  have h1 := Real.hasDerivAt_sqrt hu0
  have h2 := (Real.hasDerivAt_log hu0).rpow_const (p := q) (Or.inl hl)
  exact (h1.mul h2).const_mul A

/-- g′(u) lies between A (log u)^q/(4√u) and A (log u)^q/√u once log u ≥ 4|q|. -/
private lemma deriv_envelopeProfile_bounds {A q u : ℝ} (hA : 0 < A) (hu : 1 < u)
    (hq : 4 * |q| ≤ Real.log u) :
    A * (Real.log u ^ q / Real.sqrt u) / 4 ≤ deriv (envelopeProfile A q) u ∧
      deriv (envelopeProfile A q) u ≤ A * (Real.log u ^ q / Real.sqrt u) := by
  rw [(hasDerivAt_envelopeProfile A q hu).deriv]
  have hℓ : 0 < Real.log u := Real.log_pos hu
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hsne : Real.sqrt u ≠ 0 := hs.ne'
  have hℓne : Real.log u ≠ 0 := hℓ.ne'
  have hP : 0 < Real.log u ^ q := Real.rpow_pos_of_pos hℓ q
  have hsub : Real.log u ^ (q - 1) = Real.log u ^ q / Real.log u := Real.rpow_sub_one hℓne q
  have hu' : u⁻¹ = 1 / (Real.sqrt u * Real.sqrt u) := by
    rw [Real.mul_self_sqrt (by linarith), one_div]
  have key : A * (1 / (2 * Real.sqrt u) * Real.log u ^ q +
      Real.sqrt u * (u⁻¹ * q * Real.log u ^ (q - 1))) =
      A * (Real.log u ^ q / Real.sqrt u) * (1 / 2 + q / Real.log u) := by
    rw [hu', hsub]
    field_simp
  rw [key]
  have hql : q / Real.log u ≤ 1 / 4 := by
    rw [div_le_iff₀ hℓ]; linarith [le_abs_self q]
  have hqg : -(1 / 4) ≤ q / Real.log u := by
    rw [le_div_iff₀ hℓ]; linarith [neg_abs_le q]
  have hX : 0 < A * (Real.log u ^ q / Real.sqrt u) := mul_pos hA (div_pos hP hs)
  constructor <;> nlinarith

/-- E26. The profile hypotheses of E24 and E25 for the envelope of g(u) = A √u (log u)^q, A > 0,
held constant below a large enough threshold U: it is positive and nondecreasing on [1, ∞),
B(x e^z) ≤ e^(z/4) B(x) for x ≥ 1 and z ≥ 0 (g′ ≤ 1/4 on [U, ∞)), g = log B(e^·) satisfies
g(L) > 0, g(L/2) ≤ θ g(L) and g(u) − g(v) ≥ c(u − v) g(L)/L on L/2 ≤ v ≤ u ≤ L for L ≥ L₀
(here θ = 19/25, from g(L/2)/g(L) → 2^(−1/2), and c = 2^(−|q|)/4 from g′ ≥ g/(4u)), and
log B(x) = o(log x). -/
theorem envelopeOf_hypotheses {A q : ℝ} (hA : 0 < A) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      (∀ x : ℝ, 0 < envelopeOf A q U x) ∧
      MonotoneOn (envelopeOf A q U) (Set.Ici 1) ∧
      (∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 ≤ z →
        envelopeOf A q U (x * Real.exp z) ≤ Real.exp (z / 4) * envelopeOf A q U x) ∧
      (∃ c θ L₀ : ℝ, 0 < c ∧ θ < 1 ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        0 < Real.log (envelopeOf A q U (Real.exp L)) ∧
        Real.log (envelopeOf A q U (Real.exp (L / 2))) ≤
          θ * Real.log (envelopeOf A q U (Real.exp L)) ∧
        ∀ u v : ℝ, L / 2 ≤ v → v ≤ u → u ≤ L →
          c * (u - v) * Real.log (envelopeOf A q U (Real.exp L)) / L ≤
            Real.log (envelopeOf A q U (Real.exp u)) -
              Real.log (envelopeOf A q U (Real.exp v))) ∧
      Tendsto (fun x => Real.log (envelopeOf A q U x) / Real.log x) atTop (𝓝 0) := by
  -- (log u)^q / √u → 0
  have hlim : Tendsto (fun u : ℝ => Real.log u ^ q / Real.sqrt u) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop q (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    rw [Real.sqrt_eq_rpow]
  -- (log(u/2)/log u)^q → 1
  have hratio : Tendsto (fun u : ℝ => (Real.log (u / 2) / Real.log u) ^ q) atTop (𝓝 1) := by
    have h0 : Tendsto (fun u : ℝ => Real.log 2 / Real.log u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h1 : Tendsto (fun u : ℝ => 1 - Real.log 2 / Real.log u) atTop (𝓝 1) := by
      simpa using h0.const_sub 1
    have h2 : Tendsto (fun u : ℝ => Real.log (u / 2) / Real.log u) atTop (𝓝 1) := by
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with u hu
      have hl : 0 < Real.log u := Real.log_pos (by linarith)
      rw [Real.log_div (by linarith) (by norm_num), sub_div, div_self hl.ne']
    simpa using h2.rpow_const (p := q) (Or.inl one_ne_zero)
  have hev : ∀ᶠ u : ℝ in atTop, A * (Real.log u ^ q / Real.sqrt u) ≤ 1 / 4 ∧
      4 * |q| ≤ Real.log u ∧ 2 ≤ Real.log u ∧
      (Real.log (u / 2) / Real.log u) ^ q ≤ 21 / 20 := by
    have e1 : ∀ᶠ u : ℝ in atTop, A * (Real.log u ^ q / Real.sqrt u) ≤ 1 / 4 := by
      have h := hlim.const_mul A
      rw [mul_zero] at h
      exact h.eventually (ge_mem_nhds (by norm_num))
    have e2 : ∀ᶠ u : ℝ in atTop, 4 * |q| ≤ Real.log u :=
      Real.tendsto_log_atTop.eventually_ge_atTop _
    have e3 : ∀ᶠ u : ℝ in atTop, 2 ≤ Real.log u := Real.tendsto_log_atTop.eventually_ge_atTop _
    have e4 : ∀ᶠ u : ℝ in atTop, (Real.log (u / 2) / Real.log u) ^ q ≤ 21 / 20 :=
      hratio.eventually (ge_mem_nhds (by norm_num))
    exact e1.and (e2.and (e3.and e4))
  obtain ⟨U1, hU1⟩ := eventually_atTop.mp hev
  refine ⟨max U1 2, lt_of_lt_of_le two_pos (le_max_right _ _), fun U hU => ?_⟩
  have hUU1 : U1 ≤ U := (le_max_left _ _).trans hU
  have hU2 : 2 ≤ U := (le_max_right _ _).trans hU
  have hfacts := fun u (hu : U ≤ u) => hU1 u (hUU1.trans hu)
  -- derivative on [U, ∞)
  have hdiff : ∀ u, U ≤ u → HasDerivAt (envelopeProfile A q) (deriv (envelopeProfile A q) u) u :=
    fun u hu => (hasDerivAt_envelopeProfile A q (by linarith)).differentiableAt.hasDerivAt
  have hd : ∀ u, U ≤ u → A * (Real.log u ^ q / Real.sqrt u) / 4 ≤ deriv (envelopeProfile A q) u ∧
      deriv (envelopeProfile A q) u ≤ 1 / 4 := by
    intro u hu
    obtain ⟨h1, h2, -, -⟩ := hfacts u hu
    obtain ⟨d1, d2⟩ := deriv_envelopeProfile_bounds hA (by linarith) h2
    exact ⟨d1, d2.trans h1⟩
  have hd0 : ∀ u, U ≤ u → 0 ≤ deriv (envelopeProfile A q) u := by
    intro u hu
    have hl : 0 < Real.log u := Real.log_pos (by linarith)
    have hX : 0 ≤ A * (Real.log u ^ q / Real.sqrt u) / 4 :=
      div_nonneg (mul_nonneg hA.le (div_nonneg (Real.rpow_pos_of_pos hl q).le
        (Real.sqrt_nonneg u))) (by norm_num)
    exact hX.trans (hd u hu).1
  have hcont : ∀ D : Set ℝ, D ⊆ Set.Ici U → ContinuousOn (envelopeProfile A q) D :=
    fun D hD u hu => (hdiff u (hD hu)).continuousAt.continuousWithinAt
  have hdiffOn : ∀ D : Set ℝ, D ⊆ Set.Ici U → DifferentiableOn ℝ (envelopeProfile A q) D :=
    fun D hD u hu => (hdiff u (hD hu)).differentiableAt.differentiableWithinAt
  have hintI : interior (Set.Ici U) ⊆ Set.Ici U := interior_subset
  have hlip : ∀ a b : ℝ, U ≤ a → a ≤ b →
      envelopeProfile A q b - envelopeProfile A q a ≤ 1 / 4 * (b - a) :=
    fun a b ha hab => (convex_Ici U).image_sub_le_mul_sub_of_deriv_le (hcont _ subset_rfl)
      (hdiffOn _ hintI) (fun x hx => (hd x (hintI hx)).2) a ha b (ha.trans hab) hab
  have hmono : ∀ a b : ℝ, U ≤ a → a ≤ b → envelopeProfile A q a ≤ envelopeProfile A q b := by
    intro a b ha hab
    have h := (convex_Ici U).mul_sub_le_image_sub_of_le_deriv (hcont _ subset_rfl)
      (hdiffOn _ hintI) (fun x hx => hd0 x (hintI hx)) a ha b (ha.trans hab) hab
    linarith
  have hlogB : ∀ t, U ≤ t →
      Real.log (envelopeOf A q U (Real.exp t)) = envelopeProfile A q t := by
    intro t ht
    unfold envelopeOf
    rw [Real.log_exp, Real.log_exp, max_eq_left ht]
  refine ⟨fun x => Real.exp_pos _, ?_, ?_, ?_, ?_⟩
  · -- monotone
    intro x hx y hy hxy
    unfold envelopeOf
    exact Real.exp_le_exp.mpr (hmono _ _ (le_max_right _ _)
      (max_le_max (Real.log_le_log (lt_of_lt_of_le one_pos (Set.mem_Ici.mp hx)) hxy) le_rfl))
  · -- the 1/4-Lipschitz profile of E24
    intro x hx z hz
    have hx0 : 0 < x := lt_of_lt_of_le one_pos hx
    unfold envelopeOf
    rw [Real.log_mul hx0.ne' (Real.exp_pos z).ne', Real.log_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hab : max (Real.log x) U ≤ max (Real.log x + z) U :=
      max_le_max (by linarith) le_rfl
    have hba : max (Real.log x + z) U ≤ max (Real.log x) U + z :=
      max_le (by linarith [le_max_left (Real.log x) U]) (by linarith [le_max_right (Real.log x) U])
    have h := hlip _ _ (le_max_right _ _) hab
    linarith
  · -- the profile hypotheses of E25
    have hκ : 0 < (1 / 2 : ℝ) ^ |q| := Real.rpow_pos_of_pos (by norm_num) _
    have hκ1 : (1 / 2 : ℝ) ^ |q| ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (abs_nonneg q)
    have hs2 : (1.4 : ℝ) ≤ Real.sqrt 2 := by
      rw [show (1.4 : ℝ) = Real.sqrt (1.4 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    refine ⟨(1 / 2 : ℝ) ^ |q| / 4, 19 / 25, 2 * U, by positivity, by norm_num, by linarith,
      fun L hL => ?_⟩
    have hLU : U ≤ L := by linarith
    have hL2U : U ≤ L / 2 := by linarith
    obtain ⟨-, -, hlogL, hρ⟩ := hfacts L hLU
    have hL1 : 1 < L := by linarith
    have hℓ : 0 < Real.log L := by linarith
    have hsL : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
    have hPL : 0 < Real.log L ^ q := Real.rpow_pos_of_pos hℓ q
    have hgL : envelopeProfile A q L = A * (Real.sqrt L * Real.log L ^ q) := rfl
    have hgpos : 0 < envelopeProfile A q L := by rw [hgL]; positivity
    rw [hlogB L hLU]
    refine ⟨hgpos, ?_, ?_⟩
    · -- g(L/2) ≤ θ g(L)
      rw [hlogB (L / 2) hL2U]
      have hℓ2 : 0 < Real.log (L / 2) := Real.log_pos (by linarith)
      have hρ0 : 0 ≤ (Real.log (L / 2) / Real.log L) ^ q :=
        Real.rpow_nonneg (div_nonneg hℓ2.le hℓ.le) q
      have hsplit : Real.log (L / 2) ^ q = (Real.log (L / 2) / Real.log L) ^ q * Real.log L ^ q := by
        rw [Real.div_rpow hℓ2.le hℓ.le, div_mul_cancel₀ _ hPL.ne']
      have hsq : Real.sqrt (L / 2) = Real.sqrt L / Real.sqrt 2 := Real.sqrt_div (by linarith) 2
      have hs2pos : 0 < Real.sqrt 2 := by linarith
      have hfac : (Real.log (L / 2) / Real.log L) ^ q / Real.sqrt 2 ≤ 19 / 25 := by
        rw [div_le_iff₀ hs2pos]; nlinarith
      have heq : envelopeProfile A q (L / 2) = envelopeProfile A q L *
          ((Real.log (L / 2) / Real.log L) ^ q / Real.sqrt 2) := by
        unfold envelopeProfile
        rw [hsplit, hsq]
        field_simp
      rw [heq]
      calc envelopeProfile A q L * ((Real.log (L / 2) / Real.log L) ^ q / Real.sqrt 2)
          ≤ envelopeProfile A q L * (19 / 25) := mul_le_mul_of_nonneg_left hfac hgpos.le
        _ = 19 / 25 * envelopeProfile A q L := by ring
    · -- g(u) − g(v) ≥ c(u − v)g(L)/L on [L/2, L]
      intro u v hv hvu huL
      rw [hlogB u (hL2U.trans (hv.trans hvu)), hlogB v (hL2U.trans hv)]
      have hsub : Set.Icc (L / 2) L ⊆ Set.Ici U := fun x hx => hL2U.trans hx.1
      have hlow : ∀ x ∈ interior (Set.Icc (L / 2) L),
          (1 / 2 : ℝ) ^ |q| / 4 * envelopeProfile A q L / L ≤ deriv (envelopeProfile A q) x := by
        intro x hx
        rw [interior_Icc] at hx
        obtain ⟨hx1, hx2⟩ := hx
        have hxU : U ≤ x := hL2U.trans hx1.le
        have hx1' : 1 < x := by linarith
        have hℓx : 0 < Real.log x := Real.log_pos hx1'
        have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
        have hsxL : Real.sqrt x ≤ Real.sqrt L := Real.sqrt_le_sqrt hx2.le
        have hlxL : Real.log x ≤ Real.log L := Real.log_le_log (by linarith) hx2.le
        -- (log x)^q ≥ (1/2)^|q| (log L)^q
        have hpow : (1 / 2 : ℝ) ^ |q| * Real.log L ^ q ≤ Real.log x ^ q := by
          rcases le_total 0 q with hq | hq
          · rw [abs_of_nonneg hq, ← Real.mul_rpow (by norm_num) hℓ.le]
            refine Real.rpow_le_rpow (by positivity) ?_ hq
            have h2 : Real.log (L / 2) ≤ Real.log x := Real.log_le_log (by linarith) hx1.le
            rw [Real.log_div (by linarith) (by norm_num)] at h2
            have hlog2 : Real.log 2 < 1 := by
              have := Real.log_two_lt_d9; linarith
            linarith
          · have h1 : Real.log L ^ q ≤ Real.log x ^ q :=
              Real.rpow_le_rpow_of_nonpos hℓx hlxL hq
            nlinarith
        have hderiv := (hd x hxU).1
        have hgLL : envelopeProfile A q L / L = A * (Real.log L ^ q / Real.sqrt L) := by
          rw [hgL]
          calc A * (Real.sqrt L * Real.log L ^ q) / L
              = A * (Real.sqrt L * Real.log L ^ q) / (Real.sqrt L * Real.sqrt L) := by
                rw [Real.mul_self_sqrt (by linarith)]
            _ = A * (Real.log L ^ q / Real.sqrt L) := by
                rw [mul_div_assoc, mul_div_mul_left _ _ hsL.ne']
        have hstep : A * (Real.log L ^ q / Real.sqrt L) * (1 / 2) ^ |q| ≤
            A * (Real.log x ^ q / Real.sqrt x) := by
          have h1 : (1 / 2 : ℝ) ^ |q| * Real.log L ^ q / Real.sqrt L ≤ Real.log x ^ q / Real.sqrt L :=
            div_le_div_of_nonneg_right hpow hsL.le
          have h2 : Real.log x ^ q / Real.sqrt L ≤ Real.log x ^ q / Real.sqrt x :=
            div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hℓx q).le hsx hsxL
          calc A * (Real.log L ^ q / Real.sqrt L) * (1 / 2) ^ |q|
              = A * ((1 / 2 : ℝ) ^ |q| * Real.log L ^ q / Real.sqrt L) := by ring
            _ ≤ A * (Real.log x ^ q / Real.sqrt x) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) hA.le
        calc (1 / 2 : ℝ) ^ |q| / 4 * envelopeProfile A q L / L
            = A * (Real.log L ^ q / Real.sqrt L) * (1 / 2) ^ |q| / 4 := by
              rw [mul_div_assoc, hgLL]; ring
          _ ≤ A * (Real.log x ^ q / Real.sqrt x) / 4 := by linarith
          _ ≤ deriv (envelopeProfile A q) x := hderiv
      have h := (convex_Icc (L / 2) L).mul_sub_le_image_sub_of_le_deriv (hcont _ hsub)
        (hdiffOn _ (interior_subset.trans hsub)) hlow v ⟨hv, hvu.trans huL⟩ u
        ⟨hv.trans hvu, huL⟩ hvu
      calc (1 / 2 : ℝ) ^ |q| / 4 * (u - v) * envelopeProfile A q L / L
          = (1 / 2 : ℝ) ^ |q| / 4 * envelopeProfile A q L / L * (u - v) := by ring
        _ ≤ _ := h
  · -- log B(x) = o(log x)
    have h := (hlim.const_mul A).comp Real.tendsto_log_atTop
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop U] with x hx
    have ht : 0 < Real.log x := by linarith
    have hs : Real.sqrt (Real.log x) ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    simp only [Function.comp]
    unfold envelopeOf envelopeProfile
    rw [Real.log_exp, max_eq_left hx]
    calc A * (Real.log (Real.log x) ^ q / Real.sqrt (Real.log x))
        = A * (Real.sqrt (Real.log x) * Real.log (Real.log x) ^ q) /
            (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) := by
          rw [mul_div_assoc, mul_div_mul_left _ _ hs]
      _ = A * (Real.sqrt (Real.log x) * Real.log (Real.log x) ^ q) / Real.log x := by
          rw [Real.mul_self_sqrt ht.le]

/-- E26. B_η (Balazard–de Roton) satisfies the hypotheses of E24 and E25 and log B_η = o(log x),
for every threshold above some U₀. -/
theorem balazardEnvelope_hypotheses (η : ℝ) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      (∀ x : ℝ, 0 < balazardEnvelope η U x) ∧
      MonotoneOn (balazardEnvelope η U) (Set.Ici 1) ∧
      (∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 ≤ z →
        balazardEnvelope η U (x * Real.exp z) ≤ Real.exp (z / 4) * balazardEnvelope η U x) ∧
      (∃ c θ L₀ : ℝ, 0 < c ∧ θ < 1 ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        0 < Real.log (balazardEnvelope η U (Real.exp L)) ∧
        Real.log (balazardEnvelope η U (Real.exp (L / 2))) ≤
          θ * Real.log (balazardEnvelope η U (Real.exp L)) ∧
        ∀ u v : ℝ, L / 2 ≤ v → v ≤ u → u ≤ L →
          c * (u - v) * Real.log (balazardEnvelope η U (Real.exp L)) / L ≤
            Real.log (balazardEnvelope η U (Real.exp u)) -
              Real.log (balazardEnvelope η U (Real.exp v))) ∧
      Tendsto (fun x => Real.log (balazardEnvelope η U x) / Real.log x) atTop (𝓝 0) := by
  obtain ⟨U₀, hU₀, h⟩ := envelopeOf_hypotheses (A := 1) (q := 5 / 2 + η) one_pos
  refine ⟨U₀, hU₀, fun U hU => ?_⟩
  have hfun : balazardEnvelope η U = envelopeOf 1 (5 / 2 + η) U :=
    funext (balazardEnvelope_eq η U)
  rw [hfun]
  exact h U hU

/-- E26. B_C (Bui–Florea–Heycock), C > 0, satisfies the hypotheses of E24 and E25 and
log B_C = o(log x), for every threshold above some U₀. -/
theorem bfhEnvelope_hypotheses {C : ℝ} (hC : 0 < C) :
    ∃ U₀ : ℝ, 0 < U₀ ∧ ∀ U : ℝ, U₀ ≤ U →
      (∀ x : ℝ, 0 < bfhEnvelope C U x) ∧
      MonotoneOn (bfhEnvelope C U) (Set.Ici 1) ∧
      (∀ x : ℝ, 1 ≤ x → ∀ z : ℝ, 0 ≤ z →
        bfhEnvelope C U (x * Real.exp z) ≤ Real.exp (z / 4) * bfhEnvelope C U x) ∧
      (∃ c θ L₀ : ℝ, 0 < c ∧ θ < 1 ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
        0 < Real.log (bfhEnvelope C U (Real.exp L)) ∧
        Real.log (bfhEnvelope C U (Real.exp (L / 2))) ≤
          θ * Real.log (bfhEnvelope C U (Real.exp L)) ∧
        ∀ u v : ℝ, L / 2 ≤ v → v ≤ u → u ≤ L →
          c * (u - v) * Real.log (bfhEnvelope C U (Real.exp L)) / L ≤
            Real.log (bfhEnvelope C U (Real.exp u)) -
              Real.log (bfhEnvelope C U (Real.exp v))) ∧
      Tendsto (fun x => Real.log (bfhEnvelope C U x) / Real.log x) atTop (𝓝 0) := by
  obtain ⟨U₀, hU₀, h⟩ := envelopeOf_hypotheses (A := C) (q := -(1 / 2)) hC
  refine ⟨max U₀ 2, lt_of_lt_of_le two_pos (le_max_right _ _), fun U hU => ?_⟩
  have hU1 : 1 < U := by linarith [le_max_right U₀ 2]
  have hfun : bfhEnvelope C U = envelopeOf C (-(1 / 2)) U := funext (bfhEnvelope_eq C hU1)
  rw [hfun]
  exact h U ((le_max_left _ _).trans hU)

end E26

end
end Farey
