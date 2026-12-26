import Farey.ExponentialSums

/-!
# H6 · Power saving on dyadic blocks

Item H6 of the roadmap: for every ε > 0 there are δ > 0 and C with
|∑_{N<n≤R} n^(−it)| ≤ C N^(1−δ) for |t| ≥ 3, integers |t|^ε ≤ N ≤ |t| and N < R ≤ 2N.

## Proved here

* `phaseSum_sq_le` (one step of van der Corput, from H4): with S(g, L) = ∑_{n<L} e(g(n)) and
  1 ≤ H ≤ L, |S(g, L)|² ≤ 2L²/H + (4L/H) ∑_{1≤h<H} |S(Δ_h g, L − h)|.
* `exists_iterated_vdc`: j steps. If every j-fold difference Δ_{h₁}⋯Δ_{h_j} g with 1 ≤ hᵢ < H has
  |S| ≤ W on every length L′ ≤ L, and (j + 1)H ≤ L, then
  |S(g, L)|^(2^j) ≤ c_j (L^(2^j)/H + L^(2^j − 1) W).
* `iterDiffR_bounds`: for a chain of derivatives F₀, F₁, … on (0, ∞), if F_m lies in [lo, hi] on
  [x, x + h₁ + ⋯ + h_m], then Δ_{h₁}⋯Δ_{h_m} F₀(x) lies in [h₁⋯h_m lo, h₁⋯h_m hi]
  (the mean value theorem, m times).
-/

namespace Farey
noncomputable section

open Finset Real

/-! ## Phase sums and differences -/

/-- S(g, L) = ∑_{n<L} e(g(n)) with e(x) = exp(2πix). -/
def phaseSum (g : ℕ → ℝ) (L : ℕ) : ℂ :=
  ∑ n ∈ range L, Complex.exp (↑(2 * π * g n) * Complex.I)

/-- Δ_h g(n) = g(n + h) − g(n). -/
def diffSeq (h : ℕ) (g : ℕ → ℝ) (n : ℕ) : ℝ := g (n + h) - g n

/-- Δ_{h₁}⋯Δ_{h_j} g, applying Δ_{h₁} first. -/
def iterDiff : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], g => g
  | h :: hs, g => iterDiff hs (diffSeq h g)

theorem norm_phaseSum_le (g : ℕ → ℝ) (L : ℕ) : ‖phaseSum g L‖ ≤ L := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [Complex.norm_exp_ofReal_mul_I, sum_const, card_range, nsmul_eq_mul, mul_one]

private lemma exp_mul_conj_exp (x y : ℝ) :
    Complex.exp (↑(2 * π * x) * Complex.I) * (starRingEnd ℂ) (Complex.exp (↑(2 * π * y) * Complex.I)) =
      Complex.exp (↑(2 * π * (x - y)) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- One step of van der Corput's inequality for phase sums. -/
theorem phaseSum_sq_le (g : ℕ → ℝ) {L H : ℕ} (hH : 1 ≤ H) (hHL : H ≤ L) :
    ‖phaseSum g L‖ ^ 2 ≤
      2 * (L : ℝ) ^ 2 / H + 4 * L / H * ∑ h ∈ Ico 1 H, ‖phaseSum (diffSeq h g) (L - h)‖ := by
  have hv := van_der_corput (fun n => Complex.exp (↑(2 * π * g n) * Complex.I)) L H
  have hc : ∀ h : ℕ, ∑ n ∈ range (L - h), Complex.exp (↑(2 * π * g (n + h)) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp (↑(2 * π * g n) * Complex.I)) =
      phaseSum (diffSeq h g) (L - h) := fun h =>
    Finset.sum_congr rfl fun n _ => by rw [exp_mul_conj_exp]; rfl
  simp only [Complex.norm_exp_ofReal_mul_I, one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one, hc] at hv
  have e0 : phaseSum g L = ∑ n ∈ range L, Complex.exp (↑(2 * π * g n) * Complex.I) := rfl
  rw [← e0] at hv
  set X := ‖phaseSum g L‖ ^ 2 with hX
  set Sg := ∑ h ∈ Ico 1 H, ‖phaseSum (diffSeq h g) (L - h)‖ with hSg
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hHL' : (H : ℝ) ≤ L := by exact_mod_cast hHL
  have hSum : ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * ‖phaseSum (diffSeq h g) (L - h)‖ ≤ H * Sg := by
    rw [hSg, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : (1 : ℝ) ≤ h := by exact_mod_cast (Finset.mem_Ico.mp hh).1
    linarith
  have hSum0 : 0 ≤ ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * ‖phaseSum (diffSeq h g) (L - h)‖ := by
    refine Finset.sum_nonneg fun h hh => mul_nonneg ?_ (norm_nonneg _)
    have : (h : ℝ) < H := by exact_mod_cast (Finset.mem_Ico.mp hh).2
    linarith
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : (H : ℝ) ^ 2 * X ≤ 2 * L * (H * L + 2 * (H * Sg)) := by
    have hHL0 : (0 : ℝ) ≤ H * L := by positivity
    refine hv.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity))
  have h3 : (H : ℝ) * X ≤ 2 * L ^ 2 + 4 * L * Sg := by
    have h4 : (H : ℝ) * (H * X) ≤ H * (2 * L ^ 2 + 4 * L * Sg) := by nlinarith
    exact le_of_mul_le_mul_left h4 hH0
  have e1 : 2 * (L : ℝ) ^ 2 / H + 4 * L / H * Sg = (2 * L ^ 2 + 4 * L * Sg) / H := by
    rw [div_mul_eq_mul_div, ← add_div]
  rw [e1, le_div_iff₀ hH0]
  linarith

private lemma add_pow_le_two_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with h | h
  · calc (a + b) ^ p ≤ (2 * b) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      _ = 2 ^ p * b ^ p := mul_pow _ _ _
      _ ≤ _ := by
          have := pow_nonneg ha p
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]
  · calc (a + b) ^ p ≤ (2 * a) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      _ = 2 ^ p * a ^ p := mul_pow _ _ _
      _ ≤ _ := by
          have := pow_nonneg hb p
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p]

/-- (∑_{h∈s} xₕ)^p ≤ |s|^(p−1) ∑ xₕ^p for xₕ ≥ 0 and p ≥ 1. -/
private lemma sum_pow_le_card_pow {s : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ h ∈ s, 0 ≤ x h) (p : ℕ) :
    (∑ h ∈ s, x h) ^ (p + 1) ≤ (s.card : ℝ) ^ p * ∑ h ∈ s, x h ^ (p + 1) := by
  rcases Nat.eq_zero_or_pos s.card with hc | hc
  · rw [Finset.card_eq_zero.mp hc]
    simp
  · have hc0 : (0 : ℝ) < s.card := by exact_mod_cast hc
    have key : (∑ h ∈ s, x h) ^ (p + 1) / (s.card : ℝ) ^ p ≤ ∑ h ∈ s, x h ^ (p + 1) := by
      first
        | exact pow_sum_div_card_le_sum_pow hx p
        | exact pow_sum_div_card_le_sum_pow p hx
        | exact Finset.pow_sum_div_card_le_sum_pow hx p
        | exact Real.pow_sum_div_card_le_sum_pow p hx
    rwa [div_le_iff₀ (pow_pos hc0 p), mul_comm] at key

/-- j steps of van der Corput's inequality. -/
theorem exists_iterated_vdc (j : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (g : ℕ → ℝ) (L H : ℕ) (W : ℝ),
    1 ≤ H → (j + 1) * H ≤ L → 0 ≤ W →
    (∀ hs : List ℕ, hs.length = j → (∀ h ∈ hs, 1 ≤ h ∧ h < H) →
      ∀ L' ≤ L, ‖phaseSum (iterDiff hs g) L'‖ ≤ W) →
    ‖phaseSum g L‖ ^ (2 ^ j) ≤ c * ((L : ℝ) ^ (2 ^ j) / H + (L : ℝ) ^ (2 ^ j - 1) * W) := by
  induction j with
  | zero =>
    refine ⟨1, one_pos, fun g L H W hH _ hW hyp => ?_⟩
    have h := hyp [] rfl (by simp) L le_rfl
    simp only [pow_zero, pow_one, Nat.sub_self, one_mul]
    have : (0 : ℝ) ≤ L / H := by positivity
    exact h.trans (by linarith)
  | succ j ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    set p : ℕ := 2 ^ j with hp
    have hp1 : 1 ≤ p := Nat.one_le_two_pow
    refine ⟨2 ^ p * (2 ^ p + 4 ^ p * c), by positivity, fun g L H W hH hHL hW hyp => ?_⟩
    have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
    have hHL1 : H ≤ L := le_trans (Nat.le_mul_of_pos_left H (by omega)) hHL
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (lt_of_lt_of_le hH hHL1)
    set u : ℝ := 1 / H with hu
    have hu0 : 0 < u := by positivity
    have hu1 : u ≤ 1 := by rw [hu, div_le_one hH0]; exact_mod_cast hH
    have huH : u * H = 1 := by rw [hu]; field_simp
    -- the step for each shift
    obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ, x = fun h => ‖phaseSum (diffSeq h g) (L - h)‖ :=
      ⟨_, rfl⟩
    have hx0 : ∀ h ∈ Ico 1 H, 0 ≤ x h := fun _ _ => by rw [hxdef]; exact norm_nonneg _
    have hxp : ∀ h ∈ Ico 1 H, x h ^ p ≤ c * ((L : ℝ) ^ p * u + (L : ℝ) ^ (p - 1) * W) := by
      intro h hh
      rw [hxdef]
      have hh1 := (Finset.mem_Ico.mp hh).1
      have hh2 := (Finset.mem_Ico.mp hh).2
      have hlen : (j + 1) * H ≤ L - h := by
        apply Nat.le_sub_of_add_le
        calc (j + 1) * H + h ≤ (j + 1) * H + H := Nat.add_le_add_left hh2.le _
          _ = (j + 1 + 1) * H := by ring
          _ ≤ L := hHL
      have hyp' : ∀ hs : List ℕ, hs.length = j → (∀ k ∈ hs, 1 ≤ k ∧ k < H) →
          ∀ L' ≤ L - h, ‖phaseSum (iterDiff hs (diffSeq h g)) L'‖ ≤ W := by
        intro hs hlen' hks L' hL'
        exact hyp (h :: hs) (by simp [hlen']) (by
          intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact ⟨hh1, hh2⟩
          · exact hks k hk) L' (le_trans hL' (Nat.sub_le _ _))
      have h1 := hc (diffSeq h g) (L - h) H W hH hlen hW hyp'
      have hLh : ((L - h : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le _ _
      have hLh0 : (0 : ℝ) ≤ ((L - h : ℕ) : ℝ) := Nat.cast_nonneg _
      calc ‖phaseSum (diffSeq h g) (L - h)‖ ^ p ≤ c * (((L - h : ℕ) : ℝ) ^ p / H + ((L - h : ℕ) : ℝ) ^ (p - 1) * W) := h1
        _ ≤ c * ((L : ℝ) ^ p * u + (L : ℝ) ^ (p - 1) * W) := by
          refine mul_le_mul_of_nonneg_left ?_ hc0.le
          rw [div_eq_mul_one_div, ← hu]
          have := pow_le_pow_left₀ hLh0 hLh p
          have := pow_le_pow_left₀ hLh0 hLh (p - 1)
          nlinarith
    -- one step
    have hstep0 := phaseSum_sq_le g hH hHL1
    have hstep : ‖phaseSum g L‖ ^ 2 ≤
        2 * (L : ℝ) ^ 2 / H + 4 * L / H * ∑ h ∈ Ico 1 H, x h := by
      rw [hxdef]
      exact hstep0
    obtain ⟨Sg, hSg⟩ : ∃ s : ℝ, s = ∑ h ∈ Ico 1 H, x h := ⟨_, rfl⟩
    rw [← hSg] at hstep
    have hSg0 : 0 ≤ Sg := by rw [hSg]; exact Finset.sum_nonneg hx0
    have hstep' : ‖phaseSum g L‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 * u + 4 * L * u * Sg := by
      have e : 2 * (L : ℝ) ^ 2 / H + 4 * L / H * Sg = 2 * (L : ℝ) ^ 2 * u + 4 * L * u * Sg := by
        rw [hu]
        ring
      rw [← e]
      exact hstep
    -- the sum of p-th powers
    have hsum : Sg ^ p ≤ (H : ℝ) ^ (p - 1) *
        ((H : ℝ) * (c * ((L : ℝ) ^ p * u + (L : ℝ) ^ (p - 1) * W))) := by
      have hcard : ((Ico 1 H).card : ℝ) ≤ H := by
        rw [Nat.card_Ico]
        exact_mod_cast Nat.sub_le _ _
      have hpm := sum_pow_le_card_pow hx0 (p - 1)
      rw [Nat.sub_add_cancel hp1] at hpm
      have hs2 : ∑ h ∈ Ico 1 H, x h ^ p ≤
          ((Ico 1 H).card : ℝ) * (c * ((L : ℝ) ^ p * u + (L : ℝ) ^ (p - 1) * W)) := by
        have := Finset.sum_le_sum hxp
        rwa [Finset.sum_const, nsmul_eq_mul] at this
      have hB0 : 0 ≤ c * ((L : ℝ) ^ p * u + (L : ℝ) ^ (p - 1) * W) := by positivity
      rw [hSg]
      calc (∑ h ∈ Ico 1 H, x h) ^ p ≤ ((Ico 1 H).card : ℝ) ^ (p - 1) * ∑ h ∈ Ico 1 H, x h ^ p := hpm
        _ ≤ (H : ℝ) ^ (p - 1) * ((H : ℝ) * (c * ((L : ℝ) ^ p * u + (L : ℝ) ^ (p - 1) * W))) := by
          refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) ?_
            (Finset.sum_nonneg fun h hh => pow_nonneg (hx0 h hh) _) (by positivity)
          exact hs2.trans (mul_le_mul_of_nonneg_right hcard hB0)
    -- combine
    have hX0 : 0 ≤ ‖phaseSum g L‖ ^ 2 := sq_nonneg _
    have hpow : ‖phaseSum g L‖ ^ (2 ^ (j + 1)) = (‖phaseSum g L‖ ^ 2) ^ p := by
      rw [← pow_mul]
      congr 1
      rw [hp, pow_succ, mul_comm]
    have ha0 : 0 ≤ 2 * (L : ℝ) ^ 2 * u := by positivity
    have hb0 : 0 ≤ 4 * (L : ℝ) * u * Sg := by positivity
    have h1 : (‖phaseSum g L‖ ^ 2) ^ p ≤ (2 * (L : ℝ) ^ 2 * u + 4 * L * u * Sg) ^ p :=
      pow_le_pow_left₀ hX0 hstep' p
    have h2 := add_pow_le_two_pow ha0 hb0 p
    -- a^p ≤ 2^p L^(2p) u
    have hup : u ^ p ≤ u := by
      calc u ^ p ≤ u ^ 1 := pow_le_pow_of_le_one hu0.le hu1 hp1
        _ = u := pow_one u
    have ha : (2 * (L : ℝ) ^ 2 * u) ^ p ≤ 2 ^ p * (L : ℝ) ^ (2 ^ (j + 1)) * u := by
      rw [mul_pow, mul_pow, ← pow_mul, show 2 * p = 2 ^ (j + 1) by rw [hp, pow_succ, mul_comm]]
      exact mul_le_mul_of_nonneg_left hup (by positivity)
    -- b^p ≤ 4^p c (L^(2p) u + L^(2p−1) W)
    have huHp : u ^ p * (H : ℝ) ^ (p - 1) * H = 1 := by
      calc u ^ p * (H : ℝ) ^ (p - 1) * H = u ^ p * (H : ℝ) ^ (p - 1 + 1) := by rw [pow_succ]; ring
        _ = (u * H) ^ p := by rw [Nat.sub_add_cancel hp1, mul_pow]
        _ = 1 := by rw [huH, one_pow]
    have hb : (4 * (L : ℝ) * u * Sg) ^ p ≤
        4 ^ p * c * ((L : ℝ) ^ (2 ^ (j + 1)) * u + (L : ℝ) ^ (2 ^ (j + 1) - 1) * W) := by
      have e2 : (4 * (L : ℝ) * u * Sg) ^ p = 4 ^ p * (L : ℝ) ^ p * u ^ p * Sg ^ p := by
        rw [mul_pow, mul_pow, mul_pow]
      rw [e2]
      have hq : 2 ^ (j + 1) = p + p := by rw [hp, pow_succ]; ring
      have hq1 : 2 ^ (j + 1) - 1 = p + (p - 1) := by rw [hq]; omega
      rw [hq1, hq, pow_add, pow_add]
      have hcoef : 0 ≤ 4 ^ p * (L : ℝ) ^ p * u ^ p := by positivity
      calc 4 ^ p * (L : ℝ) ^ p * u ^ p * Sg ^ p
          ≤ 4 ^ p * (L : ℝ) ^ p * u ^ p * ((H : ℝ) ^ (p - 1) *
              ((H : ℝ) * (c * ((L : ℝ) ^ p * u + (L : ℝ) ^ (p - 1) * W)))) :=
            mul_le_mul_of_nonneg_left hsum hcoef
        _ = 4 ^ p * c * ((L : ℝ) ^ p * (L : ℝ) ^ p * u + (L : ℝ) ^ p * (L : ℝ) ^ (p - 1) * W) *
              (u ^ p * (H : ℝ) ^ (p - 1) * H) := by ring
        _ = _ := by rw [huHp]; ring
    rw [hpow]
    have e3 : (L : ℝ) ^ (2 ^ (j + 1)) / H = (L : ℝ) ^ (2 ^ (j + 1)) * u := by
      rw [hu, mul_one_div]
    rw [e3]
    have hLW : 0 ≤ (L : ℝ) ^ (2 ^ (j + 1) - 1) * W := by positivity
    have hLu : 0 ≤ (L : ℝ) ^ (2 ^ (j + 1)) * u := by positivity
    have h4p : (2 : ℝ) ^ p ≤ 4 ^ p * c + 2 ^ p := by
      have : 0 ≤ (4 : ℝ) ^ p * c := by positivity
      linarith
    calc (‖phaseSum g L‖ ^ 2) ^ p
        ≤ 2 ^ p * ((2 * (L : ℝ) ^ 2 * u) ^ p + (4 * L * u * Sg) ^ p) := h1.trans h2
      _ ≤ 2 ^ p * (2 ^ p * (L : ℝ) ^ (2 ^ (j + 1)) * u +
            4 ^ p * c * ((L : ℝ) ^ (2 ^ (j + 1)) * u + (L : ℝ) ^ (2 ^ (j + 1) - 1) * W)) :=
          mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)
      _ ≤ 2 ^ p * (2 ^ p + 4 ^ p * c) *
            ((L : ℝ) ^ (2 ^ (j + 1)) * u + (L : ℝ) ^ (2 ^ (j + 1) - 1) * W) := by
          have h2p : (0 : ℝ) ≤ 2 ^ p := by positivity
          nlinarith [mul_nonneg h2p hLW, mul_nonneg (mul_nonneg h2p h2p) hLW]

/-! ## Differences of a real function -/

/-- Δ_{h₁}⋯Δ_{h_j} φ for φ : ℝ → ℝ and natural shifts. -/
def iterDiffR : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], φ => φ
  | h :: hs, φ => iterDiffR hs (fun x => φ (x + h) - φ x)

theorem iterDiff_comp (hs : List ℕ) (φ : ℝ → ℝ) (a : ℝ) (n : ℕ) :
    iterDiff hs (fun m => φ (a + m)) n = iterDiffR hs φ (a + n) := by
  induction hs generalizing φ with
  | nil => rfl
  | cons h hs ih =>
    have e : diffSeq h (fun m : ℕ => φ (a + m)) =
        fun m : ℕ => (fun x => φ (x + h) - φ x) (a + m) := by
      funext m
      simp only [diffSeq, Nat.cast_add, add_assoc]
    show iterDiff hs (diffSeq h fun m : ℕ => φ (a + m)) n =
      iterDiffR hs (fun x => φ (x + h) - φ x) (a + n)
    rw [e]
    exact ih (fun x => φ (x + h) - φ x)

theorem iterDiff_diffSeq (hs : List ℕ) (h : ℕ) (g : ℕ → ℝ) :
    iterDiff hs (diffSeq h g) = diffSeq h (iterDiff hs g) := by
  induction hs generalizing g with
  | nil => rfl
  | cons k hs ih =>
    show iterDiff hs (diffSeq k (diffSeq h g)) = diffSeq h (iterDiff hs (diffSeq k g))
    have e : diffSeq k (diffSeq h g) = diffSeq h (diffSeq k g) := by
      funext n
      simp only [diffSeq]
      ring_nf
    rw [e, ih]

/-- The second difference of a j-fold difference is a (j + 2)-fold difference. -/
theorem second_diff_iterDiff (hs : List ℕ) (g : ℕ → ℝ) (n : ℕ) :
    iterDiff hs g (n + 2) - 2 * iterDiff hs g (n + 1) + iterDiff hs g n =
      iterDiff (1 :: 1 :: hs) g n := by
  show _ = iterDiff hs (diffSeq 1 (diffSeq 1 g)) n
  rw [iterDiff_diffSeq, iterDiff_diffSeq]
  simp only [diffSeq]
  ring_nf

/-- A chain of derivatives on (0, ∞): F_{k+1} is the derivative of F_k. -/
def DerivChain (F : ℕ → ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℝ, 0 < x → HasDerivAt (F k) (F (k + 1) x) x

private lemma sub_bounds_of_deriv {f f' : ℝ → ℝ} {y h lo hi : ℝ} (hy : 0 < y) (hh : 0 ≤ h)
    (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc y (y + h), lo ≤ f' x ∧ f' x ≤ hi) :
    h * lo ≤ f (y + h) - f y ∧ f (y + h) - f y ≤ h * hi := by
  rcases hh.eq_or_lt with h0 | hpos
  · subst h0
    simp
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : y < y + h)
      (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
      (fun x hx => hd x (by linarith [hx.1]))
    rw [show y + h - y = h by ring, eq_div_iff hpos.ne'] at hcd
    obtain ⟨h1, h2⟩ := hb c ⟨hc.1.le, hc.2.le⟩
    constructor <;> nlinarith

/-- The mean value theorem m times: Δ_{h₁}⋯Δ_{h_m} F₀(x) ∈ [h₁⋯h_m lo, h₁⋯h_m hi] when
F_m ∈ [lo, hi] on [x, x + h₁ + ⋯ + h_m]. -/
theorem iterDiffR_bounds (hs : List ℕ) : ∀ (F : ℕ → ℝ → ℝ), DerivChain F →
    ∀ (x lo hi : ℝ), 0 < x →
    (∀ y ∈ Set.Icc x (x + (hs.sum : ℝ)), lo ≤ F hs.length y ∧ F hs.length y ≤ hi) →
    (hs.prod : ℝ) * lo ≤ iterDiffR hs (F 0) x ∧ iterDiffR hs (F 0) x ≤ (hs.prod : ℝ) * hi := by
  induction hs with
  | nil =>
    intro F _ x lo hi _ hb
    have h := hb x ⟨le_rfl, by simp⟩
    simp only [List.prod_nil, Nat.cast_one, one_mul, List.length_nil] at h ⊢
    exact h
  | cons h hs ih =>
    intro F hF x lo hi hx hb
    simp only [List.sum_cons, List.length_cons, Nat.cast_add] at hb
    set G : ℕ → ℝ → ℝ := fun k y => F k (y + h) - F k y with hGdef
    have hG : DerivChain G := fun k y hy =>
      ((hF k (y + h) (by have := Nat.cast_nonneg (α := ℝ) h; linarith)).comp_add_const y h).sub
        (hF k y hy)
    have hb' : ∀ y ∈ Set.Icc x (x + (hs.sum : ℝ)),
        (h : ℝ) * lo ≤ G hs.length y ∧ G hs.length y ≤ h * hi := by
      intro y hy
      exact sub_bounds_of_deriv (f := F hs.length) (f' := F (hs.length + 1))
        (by linarith [hy.1]) (Nat.cast_nonneg h) (fun z hz => hF _ z hz)
        (fun z hz => hb z ⟨by linarith [hy.1, hz.1], by
          have := hy.2
          have := hz.2
          have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
          linarith⟩)
    obtain ⟨h1, h2⟩ := ih G hG x (h * lo) (h * hi) hx hb'
    show (((h :: hs).prod : ℕ) : ℝ) * lo ≤ iterDiffR hs (G 0) x ∧
      iterDiffR hs (G 0) x ≤ (((h :: hs).prod : ℕ) : ℝ) * hi
    simp only [List.prod_cons, Nat.cast_mul]
    constructor
    · calc (h : ℝ) * (hs.prod : ℝ) * lo = (hs.prod : ℝ) * (h * lo) := by ring
        _ ≤ _ := h1
    · calc iterDiffR hs (G 0) x ≤ (hs.prod : ℝ) * (h * hi) := h2
        _ = (h : ℝ) * (hs.prod : ℝ) * hi := by ring

/-! ## The phase of n^(−it) -/

/-- F₀(x) = −(t/2π) log x and F_{k+1}(x) = −(t/2π)(−1)^k k! x^(−(k+1)), the derivatives of F₀. -/
def logChain (t : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => -(t / (2 * π)) * Real.log x
  | k + 1 => fun x => -(t / (2 * π)) * ((-1) ^ k * (k.factorial : ℝ)) * (x ^ (k + 1))⁻¹

theorem logChain_derivChain (t : ℝ) : DerivChain (logChain t) := by
  intro k x hx
  have hx0 : x ≠ 0 := hx.ne'
  have hπ : π ≠ 0 := Real.pi_ne_zero
  cases k with
  | zero =>
    have h := (Real.hasDerivAt_log hx0).const_mul (-(t / (2 * π)))
    refine h.congr_deriv ?_
    show -(t / (2 * π)) * x⁻¹ =
      -(t / (2 * π)) * ((-1) ^ 0 * ((Nat.factorial 0 : ℕ) : ℝ)) * (x ^ (0 + 1))⁻¹
    simp
  | succ k =>
    have hp := (hasDerivAt_pow (k + 1) x).inv (pow_ne_zero (k + 1) hx0)
    have h := hp.const_mul (-(t / (2 * π)) * ((-1) ^ k * (k.factorial : ℝ)))
    refine h.congr_deriv ?_
    show -(t / (2 * π)) * ((-1) ^ k * (k.factorial : ℝ)) *
        (-(((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1)) / (x ^ (k + 1)) ^ 2) =
      -(t / (2 * π)) * ((-1) ^ (k + 1) * (((k + 1).factorial : ℕ) : ℝ)) * (x ^ (k + 1 + 1))⁻¹
    rw [Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- κ_j = −(t/2π)(−1)^(j+1)(j+1)!, so that F_{j+2}(x) = κ_j x^(−(j+2)). -/
def chainCoeff (t : ℝ) (j : ℕ) : ℝ := -(t / (2 * π)) * ((-1) ^ (j + 1) * ((j + 1).factorial : ℝ))

theorem logChain_succ_succ (t : ℝ) (j : ℕ) (x : ℝ) :
    logChain t (j + 2) x = chainCoeff t j * (x ^ (j + 2))⁻¹ := rfl

theorem abs_chainCoeff (t : ℝ) (j : ℕ) :
    |chainCoeff t j| = |t| / (2 * π) * ((j + 1).factorial : ℝ) := by
  simp only [chainCoeff, abs_mul, abs_neg, abs_pow, abs_one, one_pow, one_mul, abs_div,
    Nat.abs_cast, abs_two, abs_of_pos Real.pi_pos]

private lemma inv_pow_bounds {N y : ℝ} (hN : 0 < N) (hy1 : N ≤ y) (hy2 : y ≤ 3 * N) (m : ℕ) :
    ((3 * N) ^ m)⁻¹ ≤ (y ^ m)⁻¹ ∧ (y ^ m)⁻¹ ≤ (N ^ m)⁻¹ := by
  have hy : 0 < y := by linarith
  constructor
  · exact inv_anti₀ (pow_pos hy m) (pow_le_pow_left₀ hy.le hy2 m)
  · exact inv_anti₀ (pow_pos hN m) (pow_le_pow_left₀ hN.le hy1 m)

/-- The phase g(m) = −(t/2π) log(N + 1 + m) of n^(−it) at n = N + 1 + m. -/
def blockPhase (t : ℝ) (N : ℕ) (m : ℕ) : ℝ := logChain t 0 ((N : ℝ) + 1 + m)

/-- λ = h₁⋯h_j |κ_j| (3N)^(−(j+2)). -/
def blockLambda (t : ℝ) (N : ℕ) (hs : List ℕ) : ℝ :=
  (hs.prod : ℝ) * (|chainCoeff t hs.length| * (((3 * N : ℝ)) ^ (hs.length + 2))⁻¹)

/-- The second differences of a j-fold difference of the phase lie in [λ, 3^(j+2) λ], up to the
sign of κ_j. -/
theorem blockPhase_second_diff (t : ℝ) {N : ℕ} (hN : 1 ≤ N) (hs : List ℕ) {n : ℕ}
    (hn : n + hs.sum + 3 ≤ 2 * N) :
    let f := iterDiff hs (blockPhase t N)
    let D := f (n + 2) - 2 * f (n + 1) + f n
    (0 ≤ chainCoeff t hs.length →
      blockLambda t N hs ≤ D ∧ D ≤ 3 ^ (hs.length + 2) * blockLambda t N hs) ∧
    (chainCoeff t hs.length < 0 →
      blockLambda t N hs ≤ -D ∧ -D ≤ 3 ^ (hs.length + 2) * blockLambda t N hs) := by
  intro f D
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set j := hs.length with hj
  set κ := chainCoeff t j with hκ
  have hD : D = iterDiffR (1 :: 1 :: hs) (logChain t 0) (((N : ℝ) + 1) + n) := by
    show iterDiff hs (blockPhase t N) (n + 2) - 2 * iterDiff hs (blockPhase t N) (n + 1) +
      iterDiff hs (blockPhase t N) n = _
    rw [second_diff_iterDiff]
    exact iterDiff_comp (1 :: 1 :: hs) (logChain t 0) ((N : ℝ) + 1) n
  have hx : (0 : ℝ) < (N : ℝ) + 1 + n := by positivity
  have hsum : ((1 :: 1 :: hs).sum : ℝ) = 2 + hs.sum := by
    simp only [List.sum_cons, Nat.cast_add, Nat.cast_one]
    ring
  have hprod : ((1 :: 1 :: hs).prod : ℝ) = hs.prod := by simp
  have hlen : (1 :: 1 :: hs).length = j + 2 := by simp [hj]
  have hrange : ∀ y ∈ Set.Icc ((N : ℝ) + 1 + n) ((N : ℝ) + 1 + n + ((1 :: 1 :: hs).sum : ℝ)),
      (N : ℝ) ≤ y ∧ y ≤ 3 * N := by
    intro y hy
    rw [hsum] at hy
    have h1 : (n : ℝ) + hs.sum + 3 ≤ 2 * N := by exact_mod_cast hn
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor <;> linarith [hy.1, hy.2]
  have hval : ∀ y, logChain t (1 :: 1 :: hs).length y = κ * (y ^ (j + 2))⁻¹ := fun y => by
    rw [hlen]
    rfl
  have hN0' : (N : ℝ) ≠ 0 := hN0.ne'
  have h3 : (3 : ℝ) ^ (j + 2) * ((3 * N : ℝ) ^ (j + 2))⁻¹ = ((N : ℝ) ^ (j + 2))⁻¹ := by
    rw [mul_pow]
    field_simp
  have hP0 : (0 : ℝ) ≤ hs.prod := Nat.cast_nonneg _
  constructor
  · intro hκ0
    have hb := iterDiffR_bounds (1 :: 1 :: hs) (logChain t) (logChain_derivChain t)
      ((N : ℝ) + 1 + n) (κ * ((3 * N : ℝ) ^ (j + 2))⁻¹) (κ * ((N : ℝ) ^ (j + 2))⁻¹) hx
      (fun y hy => by
        rw [hval]
        obtain ⟨h1, h2⟩ := inv_pow_bounds hN0 (hrange y hy).1 (hrange y hy).2 (j + 2)
        exact ⟨mul_le_mul_of_nonneg_left h1 hκ0, mul_le_mul_of_nonneg_left h2 hκ0⟩)
    rw [hprod] at hb
    rw [hD, blockLambda, ← hj, ← hκ, abs_of_nonneg hκ0]
    refine ⟨hb.1, ?_⟩
    calc _ ≤ (hs.prod : ℝ) * (κ * ((N : ℝ) ^ (j + 2))⁻¹) := hb.2
      _ = 3 ^ (j + 2) * ((hs.prod : ℝ) * (κ * ((3 * N : ℝ) ^ (j + 2))⁻¹)) := by
        rw [← h3]
        ring
  · intro hκ0
    have hb := iterDiffR_bounds (1 :: 1 :: hs) (logChain t) (logChain_derivChain t)
      ((N : ℝ) + 1 + n) (κ * ((N : ℝ) ^ (j + 2))⁻¹) (κ * ((3 * N : ℝ) ^ (j + 2))⁻¹) hx
      (fun y hy => by
        rw [hval]
        obtain ⟨h1, h2⟩ := inv_pow_bounds hN0 (hrange y hy).1 (hrange y hy).2 (j + 2)
        exact ⟨mul_le_mul_of_nonpos_left h2 hκ0.le, mul_le_mul_of_nonpos_left h1 hκ0.le⟩)
    rw [hprod] at hb
    rw [hD, blockLambda, ← hj, ← hκ, abs_of_neg hκ0]
    constructor
    · have := hb.2
      nlinarith
    · have := hb.1
      calc -iterDiffR (1 :: 1 :: hs) (logChain t 0) ((N : ℝ) + 1 + n)
          ≤ -((hs.prod : ℝ) * (κ * ((N : ℝ) ^ (j + 2))⁻¹)) := by linarith
        _ = 3 ^ (j + 2) * ((hs.prod : ℝ) * (-κ * ((3 * N : ℝ) ^ (j + 2))⁻¹)) := by
          rw [← h3]
          ring

/-- H5 on a j-fold difference of the phase. -/
theorem norm_phaseSum_blockPhase_le (t : ℝ) {N L' : ℕ} (hN : 1 ≤ N) (hs : List ℕ)
    (hL : L' + hs.sum + 2 ≤ 2 * N) (hl0 : 0 < blockLambda t N hs)
    (hl1 : blockLambda t N hs ≤ 1) :
    ‖phaseSum (iterDiff hs (blockPhase t N)) L'‖ ≤
      10 * (3 ^ (hs.length + 2) * L' * blockLambda t N hs + 1) *
        (blockLambda t N hs ^ (-(1 / 2 : ℝ)) + 1) := by
  have hb : ∀ n < L', n + hs.sum + 3 ≤ 2 * N := fun n hn => by omega
  rcases le_or_gt 0 (chainCoeff t hs.length) with hκ | hκ
  · exact second_derivative_test hl0 hl1 fun n hn =>
      ((blockPhase_second_diff t hN hs (hb n hn)).1 hκ)
  · refine second_derivative_test_neg hl0 hl1 fun n hn => ?_
    have h := (blockPhase_second_diff t hN hs (hb n hn)).2 hκ
    simp only at h
    constructor <;> linarith [h.1, h.2]

/-! ## H6 -/

/-- H6: for every ε > 0 a power saving for ∑_{N<n≤R} n^(−it) on dyadic blocks with
|t|^ε ≤ N ≤ |t|. No uniformity in ε. -/
def DyadicSaving : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ C : ℝ, 0 < δ ∧ ∀ (t : ℝ) (N R : ℕ), 3 ≤ |t| → |t| ^ ε ≤ N →
    (N : ℝ) ≤ |t| → N < R → R ≤ 2 * N →
      ‖∑ n ∈ Ioc N R, (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ≤ C * (N : ℝ) ^ (1 - δ)

/-- ∑_{N<n≤R} n^(−it) is the phase sum of g(m) = −(t/2π) log(N + 1 + m) over m < R − N. -/
theorem sum_Ioc_cpow_eq_phaseSum (t : ℝ) (N R : ℕ) :
    ∑ n ∈ Ioc N R, (n : ℂ) ^ (-((t : ℂ) * Complex.I)) = phaseSum (blockPhase t N) (R - N) := by
  have hI : Ioc N R = Ico (N + 1) (R + 1) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range, show R + 1 - (N + 1) = R - N by omega]
  unfold phaseSum
  refine Finset.sum_congr rfl fun m _ => ?_
  have hn : ((N + 1 + m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn]
  have e : ((N + 1 + m : ℕ) : ℂ) = (((N : ℝ) + 1 + m : ℝ) : ℂ) := by
    first
      | (push_cast; ring)
      | push_cast
      | simp
  rw [e, ← Complex.ofReal_log (by positivity)]
  congr 1
  have hπ' : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [blockPhase, logChain]
  push_cast
  first
    | (field_simp; ring)
    | field_simp

private lemma q_pow_four (N : ℕ) : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = N := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  norm_num

/-- With q = N^(1/4) and N ≤ |t| ≤ N^J, some j ≤ J has q^(4j+2) ≤ |t| < q^(4j+6). -/
private lemma exists_block_index {N J : ℕ} (hN : 2 ≤ N) {t : ℝ} (htJ : |t| ≤ (N : ℝ) ^ J)
    (hNt : (N : ℝ) ≤ |t|) :
    ∃ j ≤ J, ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 * j + 2) ≤ |t| ∧
      |t| < ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 * j + 6) := by
  classical
  set q := (N : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq4 : q ^ 4 = N := q_pow_four N
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hq1 : 1 < q := Real.one_lt_rpow hN1 (by norm_num)
  have hP : ∃ j, |t| < q ^ (4 * j + 6) := by
    refine ⟨J, lt_of_le_of_lt htJ ?_⟩
    rw [pow_add, pow_mul, hq4]
    have h6 : 1 < q ^ 6 := one_lt_pow₀ hq1 (by norm_num)
    have hNJ : 0 < (N : ℝ) ^ J := by positivity
    nlinarith
  refine ⟨Nat.find hP, Nat.find_min' hP (by
      have : |t| < q ^ (4 * J + 6) := by
        rw [pow_add, pow_mul, hq4]
        have h6 : 1 < q ^ 6 := one_lt_pow₀ hq1 (by norm_num)
        have hNJ : 0 < (N : ℝ) ^ J := by positivity
        nlinarith
      exact this), ?_, Nat.find_spec hP⟩
  rcases h : Nat.find hP with _ | k
  · have h2 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq1.le (by norm_num)
    simp only [mul_zero, zero_add]
    linarith
  · have hk : ¬ |t| < q ^ (4 * k + 6) := Nat.find_min hP (by omega)
    push_neg at hk
    have e : 4 * (k + 1) + 2 = 4 * k + 6 := by ring
    rw [e]
    exact hk

/-- For x ≥ 1, ⌊x⌋ ≥ 1 and ⌊x⌋ ≥ x/2. -/
private lemma floor_bounds {x : ℝ} (hx : 1 ≤ x) : 1 ≤ ⌊x⌋₊ ∧ x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h2 := Nat.lt_floor_add_one x
  have h3 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  exact ⟨h1, by linarith⟩

/-- The bound for H5 on the block: with A/q⁶ ≤ λ ≤ A/q² and X ≥ 1,
10(αq⁴Xλ + 1)(λ^(−1/2) + 1) ≤ 10(α√A + αA + 1/√A + 1) X q³. -/
private lemma block_bound {q A α X l : ℝ} (hq : 1 ≤ q) (hA : 0 < A) (hα : 0 ≤ α) (hX : 1 ≤ X)
    (hl1 : A / q ^ 6 ≤ l) (hl2 : l ≤ A / q ^ 2) :
    10 * (α * q ^ 4 * (X * l) + 1) * (l ^ (-(1 / 2 : ℝ)) + 1) ≤
      10 * (α * Real.sqrt A + α * A + (Real.sqrt A)⁻¹ + 1) * X * q ^ 3 := by
  have hq0 : 0 < q := by linarith
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl1
  set s := Real.sqrt l with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hl0
  have hss : s * s = l := Real.mul_self_sqrt hl0.le
  have hrp : l ^ (-(1 / 2 : ℝ)) = s⁻¹ := by
    rw [Real.rpow_neg hl0.le, hs, Real.sqrt_eq_rpow]
  set a := Real.sqrt A with ha
  have ha0 : 0 < a := Real.sqrt_pos.mpr hA
  have haa : a * a = A := Real.mul_self_sqrt hA.le
  have hl2' : l * q ^ 2 ≤ A := by rwa [le_div_iff₀ (by positivity)] at hl2
  have hl1' : A ≤ l * q ^ 6 := by rwa [div_le_iff₀ (by positivity)] at hl1
  have hsq : s * q ≤ a := by
    have h2 : (s * q) ^ 2 ≤ a ^ 2 := by nlinarith
    nlinarith [mul_pos hs0 hq0]
  have hsq3 : a ≤ s * q ^ 3 := by
    have h2 : a ^ 2 ≤ (s * q ^ 3) ^ 2 := by nlinarith
    nlinarith [mul_pos hs0 (pow_pos hq0 3)]
  have hexp : 10 * (α * q ^ 4 * (X * l) + 1) * (l ^ (-(1 / 2 : ℝ)) + 1) =
      10 * (α * q ^ 4 * X * s + α * q ^ 4 * X * l + s⁻¹ + 1) := by
    have hs0' : s ≠ 0 := hs0.ne'
    rw [hrp, ← hss]
    first
      | (field_simp; ring)
      | field_simp
  rw [hexp]
  have hq3 : 1 ≤ q ^ 3 := one_le_pow₀ hq
  have hT1 : α * q ^ 4 * X * s ≤ α * a * X * q ^ 3 := by
    have e : α * q ^ 4 * X * s = α * X * q ^ 3 * (s * q) := by ring
    rw [e]
    have h0 : 0 ≤ α * X * q ^ 3 := by positivity
    calc α * X * q ^ 3 * (s * q) ≤ α * X * q ^ 3 * a := mul_le_mul_of_nonneg_left hsq h0
      _ = α * a * X * q ^ 3 := by ring
  have hT2 : α * q ^ 4 * X * l ≤ α * A * X * q ^ 3 := by
    have e : α * q ^ 4 * X * l = α * X * q ^ 2 * (l * q ^ 2) := by ring
    rw [e]
    have h0 : 0 ≤ α * X * q ^ 2 := by positivity
    have hq23 : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ hq (by norm_num)
    have h1 : 0 ≤ α * A * X := by positivity
    calc α * X * q ^ 2 * (l * q ^ 2) ≤ α * X * q ^ 2 * A := mul_le_mul_of_nonneg_left hl2' h0
      _ = α * A * X * q ^ 2 := by ring
      _ ≤ α * A * X * q ^ 3 := mul_le_mul_of_nonneg_left hq23 h1
  have hT3 : s⁻¹ ≤ a⁻¹ * X * q ^ 3 := by
    have e : s⁻¹ = q ^ 3 * (s * q ^ 3)⁻¹ := by
      have hs0' : s ≠ 0 := hs0.ne'
      have hq0' : q ≠ 0 := hq0.ne'
      first
        | (field_simp; ring)
        | field_simp
    rw [e]
    have h1 : (s * q ^ 3)⁻¹ ≤ a⁻¹ := inv_anti₀ ha0 hsq3
    have h2 : 0 ≤ a⁻¹ * q ^ 3 := by positivity
    calc q ^ 3 * (s * q ^ 3)⁻¹ ≤ q ^ 3 * a⁻¹ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = a⁻¹ * q ^ 3 * 1 := by ring
      _ ≤ a⁻¹ * q ^ 3 * X := mul_le_mul_of_nonneg_left hX h2
      _ = a⁻¹ * X * q ^ 3 := by ring
  have hT4 : (1 : ℝ) ≤ X * q ^ 3 := by nlinarith
  calc 10 * (α * q ^ 4 * X * s + α * q ^ 4 * X * l + s⁻¹ + 1)
      ≤ 10 * (α * a * X * q ^ 3 + α * A * X * q ^ 3 + a⁻¹ * X * q ^ 3 + X * q ^ 3) := by
        linarith
    _ = 10 * (α * a + α * A + a⁻¹ + 1) * X * q ^ 3 := by ring

/-- From x^p ≤ B M^p r to x ≤ (B + 1) M r^(1/p). -/
private lemma root_bound {x B M r : ℝ} {p : ℕ} (hp : 1 ≤ p) (hx : 0 ≤ x) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (h : x ^ p ≤ B * M ^ p * r) :
    x ≤ (B + 1) * M * r ^ (1 / p : ℝ) := by
  have hp0 : p ≠ 0 := by omega
  have h1 : x = (x ^ p) ^ (1 / p : ℝ) := by
    rw [one_div, Real.pow_rpow_inv_natCast hx hp0]
  have h2 : (x ^ p) ^ (1 / p : ℝ) ≤ (B * M ^ p * r) ^ (1 / p : ℝ) :=
    Real.rpow_le_rpow (by positivity) h (by positivity)
  have h3 : (B * M ^ p * r) ^ (1 / p : ℝ) = B ^ (1 / p : ℝ) * M * r ^ (1 / p : ℝ) := by
    rw [Real.mul_rpow (by positivity) hr, Real.mul_rpow hB (by positivity), one_div,
      Real.pow_rpow_inv_natCast hM hp0]
  have hp1 : (1 / p : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast hp
  have h4 : B ^ (1 / p : ℝ) ≤ B + 1 := by
    rcases le_total B 1 with hB1 | hB1
    · have := Real.rpow_le_one hB hB1 (by positivity : (0 : ℝ) ≤ 1 / p)
      linarith
    · have := Real.rpow_le_rpow_of_exponent_le hB1 hp1
      rw [Real.rpow_one] at this
      linarith
  have h5 : 0 ≤ M * r ^ (1 / p : ℝ) := by positivity
  calc x = (x ^ p) ^ (1 / p : ℝ) := h1
    _ ≤ (B * M ^ p * r) ^ (1 / p : ℝ) := h2
    _ = B ^ (1 / p : ℝ) * M * r ^ (1 / p : ℝ) := h3
    _ = B ^ (1 / p : ℝ) * (M * r ^ (1 / p : ℝ)) := by ring
    _ ≤ (B + 1) * (M * r ^ (1 / p : ℝ)) := mul_le_mul_of_nonneg_right h4 h5
    _ = (B + 1) * M * r ^ (1 / p : ℝ) := by ring

/-- Bounds for a list of shifts in [1, H). -/
private lemma list_shift_bounds (hs : List ℕ) (H : ℕ) (h : ∀ x ∈ hs, 1 ≤ x ∧ x < H) :
    1 ≤ hs.prod ∧ hs.prod ≤ H ^ hs.length ∧ hs.sum ≤ hs.length * H := by
  induction hs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun y hy => h y (by simp [hy])
    obtain ⟨hx1, hx2⟩ := h x (by simp)
    simp only [List.prod_cons, List.sum_cons, List.length_cons]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul hx2.le h2
    · rw [Nat.add_mul, one_mul, add_comm (xs.length * H)]
      generalize xs.length * H = m at h3 ⊢
      omega

/-- H6: the power saving on dyadic blocks. -/
set_option maxHeartbeats 1600000 in
theorem dyadicSaving : DyadicSaving := by
  intro ε hε
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ε⁻¹ ≤ J := ⟨⌈ε⁻¹⌉₊, Nat.le_ceil _⟩
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  set η : ℝ := 1 / (2 * J + 2) with hη
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη2 : η ≤ 1 / 2 := by
    rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hηj : ∀ j : ℕ, j ≤ J → η * j ≤ 1 / 2 := fun j hj => by
    have hj' : (j : ℝ) ≤ J := by exact_mod_cast hj
    rw [hη, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  choose c hc0 hc using exists_iterated_vdc
  set A : ℕ → ℝ := fun j => ((j + 1).factorial : ℝ) / (2 * π * 3 ^ (j + 2)) with hAdef
  have hA0 : ∀ j, 0 < A j := fun j => by
    show 0 < ((j + 1).factorial : ℝ) / (2 * π * 3 ^ (j + 2))
    positivity
  set K : ℕ → ℝ := fun j => 10 * (3 ^ (j + 2) * Real.sqrt (A j) + 3 ^ (j + 2) * A j +
    (Real.sqrt (A j))⁻¹ + 1) with hKdef
  have hK0 : ∀ j, 0 ≤ K j := fun j => by
    have h1 := hA0 j
    have h2 := Real.sqrt_nonneg (A j)
    have h3 : 0 ≤ (Real.sqrt (A j))⁻¹ := inv_nonneg.mpr h2
    have h4 : (0 : ℝ) ≤ 3 ^ (j + 2) := by positivity
    show 0 ≤ 10 * (3 ^ (j + 2) * Real.sqrt (A j) + 3 ^ (j + 2) * A j +
      (Real.sqrt (A j))⁻¹ + 1)
    have h5 := mul_nonneg h4 h2
    have h6 := mul_nonneg h4 h1.le
    linarith
  set Q : ℝ := J + 2 + ∑ j ∈ range (J + 1), A j with hQdef
  have hsumA : 0 ≤ ∑ j ∈ range (J + 1), A j := Finset.sum_nonneg fun j _ => (hA0 j).le
  have hQA : ∀ j ≤ J, A j ≤ Q := fun j hj => by
    have := Finset.single_le_sum (f := A) (fun i _ => (hA0 i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    linarith
  have hQJ : (J : ℝ) + 2 ≤ Q := by linarith
  set Cm : ℝ := ∑ j ∈ range (J + 1), (c j * (2 + K j) + 1) with hCmdef
  have hCm : ∀ j ≤ J, c j * (2 + K j) + 1 ≤ Cm := fun j hj =>
    Finset.single_le_sum (f := fun j => c j * (2 + K j) + 1)
      (fun i _ => add_nonneg (mul_nonneg (hc0 i).le (by linarith [hK0 i])) zero_le_one)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hCm0 : 0 ≤ Cm :=
    le_trans (add_nonneg (mul_nonneg (hc0 0).le (by linarith [hK0 0])) zero_le_one) (hCm 0 (by omega))
  set δ : ℝ := η / (4 * 2 ^ J) with hδdef
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hδη : δ ≤ η / 4 := by
    rw [hδdef]
    have : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
    exact div_le_div_of_nonneg_left hη0.le (by norm_num) (by nlinarith)
  set C : ℝ := Cm + (Q ^ 4) ^ δ + (J + 1) with hCdef
  have hQ0 : 0 ≤ Q := by linarith
  refine ⟨δ, C, hδ0, fun t N R ht htε hNt hNR hR2 => ?_⟩
  rw [sum_Ioc_cpow_eq_phaseSum]
  have hLN : R - N ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpow : (0 : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by positivity
  have hS0 := norm_phaseSum_le (blockPhase t N) (R - N)
  have hLNr : ((R - N : ℕ) : ℝ) ≤ N := by exact_mod_cast hLN
  set q : ℝ := (N : ℝ) ^ (1 / 4 : ℝ) with hq
  have hq4 : q ^ 4 = N := q_pow_four N
  have hq1 : 1 ≤ q := Real.one_le_rpow hNr (by norm_num)
  have hqN : ∀ x : ℝ, q ^ x = (N : ℝ) ^ (x / 4) := fun x => by
    rw [hq, ← Real.rpow_mul (by positivity)]
    ring_nf
  -- powers of N below N^(1−δ)
  have hpowN : ∀ e : ℝ, e ≤ 1 - δ → (N : ℝ) ^ e ≤ (N : ℝ) ^ (1 - δ) := fun e he =>
    Real.rpow_le_rpow_of_exponent_le hNr he
  by_cases hqQ : q < Q
  · -- small N
    have hNQ : (N : ℝ) ≤ Q ^ 4 := by
      rw [← hq4]
      exact pow_le_pow_left₀ (by linarith) hqQ.le 4
    have h1 : (N : ℝ) = (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) := by
      rw [← Real.rpow_add (by linarith)]
      simp
    have h2 : (N : ℝ) ^ δ ≤ (Q ^ 4) ^ δ := Real.rpow_le_rpow (by positivity) hNQ hδ0.le
    calc ‖phaseSum (blockPhase t N) (R - N)‖ ≤ N := hS0.trans hLNr
      _ = (N : ℝ) ^ δ * (N : ℝ) ^ (1 - δ) := h1
      _ ≤ (Q ^ 4) ^ δ * (N : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_right h2 hNpow
      _ ≤ C * (N : ℝ) ^ (1 - δ) := by
        refine mul_le_mul_of_nonneg_right ?_ hNpow
        rw [hCdef]
        linarith
  push_neg at hqQ
  have hq2 : (J : ℝ) + 2 ≤ q := le_trans hQJ hqQ
  have hN2 : 2 ≤ N := by
    have h16 : (16 : ℝ) ≤ N := by
      rw [← hq4]
      have h2q : (2 : ℝ) ≤ q := by linarith
      have h24 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2q 4
      norm_num at h24
      linarith
    exact_mod_cast (show (2 : ℝ) ≤ N by linarith)
  -- |t| ≤ N^J
  have htJ : |t| ≤ (N : ℝ) ^ J := by
    have h0 : 0 ≤ |t| := abs_nonneg t
    have h1 : (|t| ^ ε) ^ ε⁻¹ ≤ (N : ℝ) ^ ε⁻¹ :=
      Real.rpow_le_rpow (by positivity) htε (by positivity)
    rw [Real.rpow_rpow_inv h0 hε.ne'] at h1
    have h2 : (N : ℝ) ^ ε⁻¹ ≤ (N : ℝ) ^ (J : ℝ) := Real.rpow_le_rpow_of_exponent_le hNr hJ
    rw [Real.rpow_natCast] at h2
    linarith
  obtain ⟨j, hjJ, htlo, hthi⟩ := exists_block_index hN2 htJ hNt
  rw [← hq] at htlo hthi
  -- the shift range H = ⌊q^η⌋
  have hqη1 : 1 ≤ q ^ η := Real.one_le_rpow hq1 hη0.le
  obtain ⟨hH1, hH2⟩ := floor_bounds hqη1
  have hH3' : (⌊q ^ η⌋₊ : ℝ) ≤ q ^ η := Nat.floor_le (by positivity)
  obtain ⟨H, hHdef⟩ : ∃ H : ℕ, H = ⌊q ^ η⌋₊ := ⟨_, rfl⟩
  rw [← hHdef] at hH1 hH2 hH3'
  have hH3 : (H : ℝ) ≤ q ^ η := hH3'
  have hHq : (H : ℝ) ≤ q := hH3.trans (by
    calc q ^ η ≤ q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
      _ = q := Real.rpow_one q)
  set v := Real.sqrt q with hv
  have hv0 : 0 < v := Real.sqrt_pos.mpr (by linarith)
  have hvv : v * v = q := Real.mul_self_sqrt (by linarith)
  have hv1 : 1 ≤ v := by rw [hv]; exact Real.one_le_sqrt.mpr hq1
  have hvq : v ≤ q := by
    calc v = v * 1 := (mul_one v).symm
      _ ≤ v * v := mul_le_mul_of_nonneg_left hv1 hv0.le
      _ = q := hvv
  have hHj : (H : ℝ) ^ j ≤ v := by
    calc (H : ℝ) ^ j ≤ (q ^ η) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg _) hH3 j
      _ = q ^ (η * j) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      _ ≤ q ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (hηj j hjJ)
      _ = v := (Real.sqrt_eq_rpow q).symm
  have hH1r : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHj1 : (1 : ℝ) ≤ (H : ℝ) ^ j := one_le_pow₀ hH1r
  -- λ₀
  set l0 := |chainCoeff t j| * ((3 * N : ℝ) ^ (j + 2))⁻¹ with hl0
  have hqN8 : q ^ (4 * j + 8) = (N : ℝ) ^ (j + 2) := by
    rw [show 4 * j + 8 = 4 * (j + 2) by ring, pow_mul, hq4]
  have hl0eq : l0 = A j * |t| / q ^ (4 * j + 8) := by
    rw [hl0, abs_chainCoeff, mul_pow, hqN8]
    show _ = ((j + 1).factorial : ℝ) / (2 * π * 3 ^ (j + 2)) * |t| / (N : ℝ) ^ (j + 2)
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    first
      | (field_simp; ring)
      | field_simp
  have hq0 : 0 < q := by linarith
  have hl0lo : A j / q ^ 6 ≤ l0 := by
    rw [hl0eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : q ^ (4 * j + 8) = q ^ (4 * j + 2) * q ^ 6 := by rw [← pow_add]
    rw [e]
    have h6 : 0 < q ^ 6 := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htlo h6.le) (hA0 j).le
    linarith
  have hl0hi : l0 ≤ A j / q ^ 2 := by
    rw [hl0eq, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : q ^ (4 * j + 8) = q ^ (4 * j + 6) * q ^ 2 := by rw [← pow_add]
    rw [e]
    have h2 : 0 < q ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hthi.le h2.le) (hA0 j).le
    linarith
  have hl0pos : 0 < l0 := lt_of_lt_of_le (by have := hA0 j; positivity) hl0lo
  -- the uniform bound W on all j-fold differences
  set W := 10 * (3 ^ (j + 2) * (N : ℝ) * ((H : ℝ) ^ j * l0) + 1) * (l0 ^ (-(1 / 2 : ℝ)) + 1)
    with hWdef
  have hW0 : 0 ≤ W := by
    have h1 : 0 ≤ 3 ^ (j + 2) * (N : ℝ) * ((H : ℝ) ^ j * l0) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) hl0pos.le)
    have h2 : 0 ≤ l0 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hl0pos.le _
    rw [hWdef]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hWK : W ≤ K j * (H : ℝ) ^ j * q ^ 3 := by
    have h := block_bound (α := 3 ^ (j + 2)) (X := (H : ℝ) ^ j) hq1 (hA0 j) (by positivity)
      hHj1 hl0lo hl0hi
    rw [hq4] at h
    exact h
  have hWt : ∀ hs : List ℕ, hs.length = j → (∀ h ∈ hs, 1 ≤ h ∧ h < H) →
      ∀ L' ≤ R - N, ‖phaseSum (iterDiff hs (blockPhase t N)) L'‖ ≤ W := by
    intro hs hlen hhs L' hL'
    obtain ⟨hp1, hp2, hs2⟩ := list_shift_bounds hs H hhs
    rw [hlen] at hp2 hs2
    have hlam : blockLambda t N hs = (hs.prod : ℝ) * l0 := by
      rw [blockLambda, hlen, hl0]
    have hp1r : (1 : ℝ) ≤ hs.prod := by exact_mod_cast hp1
    have hp2r : (hs.prod : ℝ) ≤ (H : ℝ) ^ j := by
      rw [← Nat.cast_pow]
      exact Nat.cast_le.mpr hp2
    have hlamlo : l0 ≤ blockLambda t N hs := by
      rw [hlam]
      exact le_mul_of_one_le_left hl0pos.le hp1r
    have hlamhi : blockLambda t N hs ≤ (H : ℝ) ^ j * l0 := by
      rw [hlam]
      exact mul_le_mul_of_nonneg_right hp2r hl0pos.le
    have hlam0 : 0 < blockLambda t N hs := lt_of_lt_of_le hl0pos hlamlo
    have hlam1 : blockLambda t N hs ≤ 1 := by
      have hAq : A j ≤ q := (hQA j hjJ).trans hqQ
      calc blockLambda t N hs ≤ (H : ℝ) ^ j * l0 := hlamhi
        _ ≤ q * (A j / q ^ 2) := mul_le_mul (hHj.trans hvq) hl0hi hl0pos.le (by linarith)
        _ = A j / q := by
          have hq0' : q ≠ 0 := hq0.ne'
          first
            | (field_simp; ring)
            | field_simp
        _ ≤ 1 := by rw [div_le_one hq0]; exact hAq
    have hcond : L' + hs.sum + 2 ≤ 2 * N := by
      have h1 : ((j * H + 2 : ℕ) : ℝ) ≤ N := by
        push_cast
        have hjr : (j : ℝ) ≤ J := by exact_mod_cast hjJ
        have h3 : (j : ℝ) * H ≤ J * q := mul_le_mul hjr hHq (Nat.cast_nonneg _) hJ0
        have h4 : (J : ℝ) * q + 2 ≤ q ^ 4 := by
          have h5 : (J : ℝ) * q + 2 ≤ (J + 2) * q := by
            have e : (J + 2 : ℝ) * q = J * q + 2 * q := by ring
            rw [e]
            linarith
          have h6 : (J + 2 : ℝ) * q ≤ q * q := mul_le_mul_of_nonneg_right hq2 hq0.le
          have h7 : q * q ≤ q ^ 4 := by
            have h8 := pow_le_pow_right₀ hq1 (show 2 ≤ 4 by norm_num)
            calc q * q = q ^ 2 := (sq q).symm
              _ ≤ q ^ 4 := h8
          linarith
        rw [← hq4]
        linarith
      have h2 : j * H + 2 ≤ N := by exact_mod_cast h1
      have h3 : L' ≤ N := le_trans hL' hLN
      generalize j * H = m at hs2 h2
      omega
    have h5 := norm_phaseSum_blockPhase_le t hN1 hs hcond hlam0 hlam1
    rw [hlen] at h5
    refine h5.trans ?_
    have hrp : blockLambda t N hs ^ (-(1 / 2 : ℝ)) ≤ l0 ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hlam0.le, Real.rpow_neg hl0pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hl0pos.le hlamlo (by norm_num))
    have hL'r : (L' : ℝ) ≤ N := by
      have : L' ≤ N := le_trans hL' hLN
      exact_mod_cast this
    have hfirst : 3 ^ (j + 2) * (L' : ℝ) * blockLambda t N hs ≤
        3 ^ (j + 2) * (N : ℝ) * ((H : ℝ) ^ j * l0) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL'r (by positivity)) hlamhi hlam0.le (by positivity)
    have hb0 : 0 ≤ blockLambda t N hs ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hlam0.le _
    have ha0 : 0 ≤ 3 ^ (j + 2) * (L' : ℝ) * blockLambda t N hs :=
      mul_nonneg (by positivity) hlam0.le
    have hc0' : 0 ≤ l0 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hl0pos.le _
    calc 10 * (3 ^ (j + 2) * (L' : ℝ) * blockLambda t N hs + 1) *
          (blockLambda t N hs ^ (-(1 / 2 : ℝ)) + 1)
        ≤ 10 * (3 ^ (j + 2) * (N : ℝ) * ((H : ℝ) ^ j * l0) + 1) *
          (l0 ^ (-(1 / 2 : ℝ)) + 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
            (by linarith) (by linarith) (by linarith)
      _ = W := rfl
  -- short blocks
  by_cases hLH : (j + 1) * H ≤ R - N
  swap
  · push_neg at hLH
    have h1 : ((R - N : ℕ) : ℝ) ≤ (J + 1) * q ^ η := by
      have h2 : ((R - N : ℕ) : ℝ) ≤ ((j + 1) * H : ℕ) := by exact_mod_cast hLH.le
      push_cast at h2
      have hjr : (j : ℝ) + 1 ≤ J + 1 := by
        have : (j : ℝ) ≤ J := by exact_mod_cast hjJ
        linarith
      have h4 := mul_le_mul hjr hH3 (Nat.cast_nonneg _) (by linarith)
      linarith
    have h3 : q ^ η ≤ (N : ℝ) ^ (1 - δ) := by
      rw [hqN]
      apply hpowN
      linarith
    calc ‖phaseSum (blockPhase t N) (R - N)‖ ≤ ((R - N : ℕ) : ℝ) := hS0
      _ ≤ (J + 1) * q ^ η := h1
      _ ≤ (J + 1) * (N : ℝ) ^ (1 - δ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ C * (N : ℝ) ^ (1 - δ) := by
        refine mul_le_mul_of_nonneg_right ?_ hNpow
        rw [hCdef]
        have : (0 : ℝ) ≤ (Q ^ 4) ^ δ := by positivity
        linarith
  -- the iterated inequality
  have hit := hc j (blockPhase t N) (R - N) H W hH1 hLH hW0 hWt
  set p := 2 ^ j with hp
  have hp1 : 1 ≤ p := Nat.one_le_two_pow
  set L : ℝ := ((R - N : ℕ) : ℝ) with hLdef
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  set r : ℝ := q ^ (-η) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hHr : 1 / (H : ℝ) ≤ 2 * r := by
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < q ^ η / 2) hH2
    rw [one_div_div, div_eq_mul_inv] at h
    rw [hr, Real.rpow_neg hq0.le]
    exact h
  have hvr : 1 / v ≤ r := by
    rw [hr, one_div, hv, Real.sqrt_eq_rpow, ← Real.rpow_neg hq0.le]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hNp : (N : ℝ) ^ (p - 1) * q ^ 4 = (N : ℝ) ^ p := by
    rw [hq4, pow_sub_one_mul (by omega)]
  have hB : ‖phaseSum (blockPhase t N) (R - N)‖ ^ p ≤
      c j * (2 + K j) * (N : ℝ) ^ p * r := by
    have h1 : L ^ p / H ≤ (N : ℝ) ^ p * (2 * r) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (pow_le_pow_left₀ hL0 hLNr p) hHr (by positivity) (by positivity)
    have h2 : L ^ (p - 1) * W ≤ K j * (N : ℝ) ^ p * r := by
      calc L ^ (p - 1) * W ≤ (N : ℝ) ^ (p - 1) * (K j * v * q ^ 3) := by
            refine mul_le_mul (pow_le_pow_left₀ hL0 hLNr _) (hWK.trans ?_) hW0 (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hHj (hK0 j)) (by positivity)
        _ = K j * ((N : ℝ) ^ (p - 1) * q ^ 4) * (1 / v) := by
            have hv0' : v ≠ 0 := hv0.ne'
            rw [← hvv]
            first
              | (field_simp; ring)
              | field_simp
        _ = K j * (N : ℝ) ^ p * (1 / v) := by rw [hNp]
        _ ≤ K j * (N : ℝ) ^ p * r :=
            mul_le_mul_of_nonneg_left hvr (by have := hK0 j; positivity)
    calc ‖phaseSum (blockPhase t N) (R - N)‖ ^ p ≤ c j * (L ^ p / H + L ^ (p - 1) * W) := hit
      _ ≤ c j * ((N : ℝ) ^ p * (2 * r) + K j * (N : ℝ) ^ p * r) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hc0 j).le
      _ = c j * (2 + K j) * (N : ℝ) ^ p * r := by ring
  have hroot := root_bound hp1 (norm_nonneg _) (mul_nonneg (hc0 j).le (by linarith [hK0 j]))
    (by positivity : (0 : ℝ) ≤ N) hr0.le hB
  -- r^(1/p) = N^(−η/(4p))
  have hrp : (N : ℝ) * r ^ (1 / p : ℝ) ≤ (N : ℝ) ^ (1 - δ) := by
    have hN0 : (0 : ℝ) < N := by linarith
    have e : (N : ℝ) * r ^ (1 / p : ℝ) = (N : ℝ) ^ (1 - η / (4 * p)) := by
      rw [hr, ← Real.rpow_mul hq0.le, hqN, Real.rpow_sub hN0, Real.rpow_one]
      rw [show -η * (1 / (p : ℝ)) / 4 = -(η / (4 * p)) by ring, Real.rpow_neg hN0.le,
        div_eq_mul_inv]
    rw [e]
    apply hpowN
    have hp2 : (p : ℝ) ≤ 2 ^ J := by
      rw [hp]
      push_cast
      exact pow_le_pow_right₀ (by norm_num) hjJ
    have : δ ≤ η / (4 * p) := by
      rw [hδdef]
      exact div_le_div_of_nonneg_left hη0.le (by positivity) (by linarith)
    linarith
  calc ‖phaseSum (blockPhase t N) (R - N)‖
      ≤ (c j * (2 + K j) + 1) * (N : ℝ) * r ^ (1 / p : ℝ) := hroot
    _ = (c j * (2 + K j) + 1) * ((N : ℝ) * r ^ (1 / p : ℝ)) := by ring
    _ ≤ (c j * (2 + K j) + 1) * (N : ℝ) ^ (1 - δ) :=
        mul_le_mul_of_nonneg_left hrp
          (add_nonneg (mul_nonneg (hc0 j).le (by linarith [hK0 j])) zero_le_one)
    _ ≤ C * (N : ℝ) ^ (1 - δ) := by
        refine mul_le_mul_of_nonneg_right ?_ hNpow
        have := hCm j hjJ
        have : (0 : ℝ) ≤ (Q ^ 4) ^ δ := by positivity
        rw [hCdef]
        linarith

end
end Farey
