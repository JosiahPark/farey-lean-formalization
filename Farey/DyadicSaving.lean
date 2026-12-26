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
  set Σ' := ∑ h ∈ Ico 1 H, ‖phaseSum (diffSeq h g) (L - h)‖ with hΣ'
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hHL' : (H : ℝ) ≤ L := by exact_mod_cast hHL
  have hΣ : ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * ‖phaseSum (diffSeq h g) (L - h)‖ ≤ H * Σ' := by
    rw [hΣ', Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have : (1 : ℝ) ≤ h := by exact_mod_cast (Finset.mem_Ico.mp hh).1
    linarith
  have hΣ0 : 0 ≤ ∑ h ∈ Ico 1 H, ((H : ℝ) - h) * ‖phaseSum (diffSeq h g) (L - h)‖ := by
    refine Finset.sum_nonneg fun h hh => mul_nonneg ?_ (norm_nonneg _)
    have : (h : ℝ) < H := by exact_mod_cast (Finset.mem_Ico.mp hh).2
    linarith
  have hΣ'0 : 0 ≤ Σ' := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h2 : (H : ℝ) ^ 2 * X ≤ 2 * L * (H * L + 2 * (H * Σ')) := by
    have hHL0 : (0 : ℝ) ≤ H * L := by positivity
    refine hv.trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity))
  have h3 : (H : ℝ) * X ≤ 2 * L ^ 2 + 4 * L * Σ' := by
    have h4 : (H : ℝ) * (H * X) ≤ H * (2 * L ^ 2 + 4 * L * Σ') := by nlinarith
    exact le_of_mul_le_mul_left h4 hH0
  have e1 : 2 * (L : ℝ) ^ 2 / H + 4 * L / H * Σ' = (2 * L ^ 2 + 4 * L * Σ') / H := by
    rw [div_mul_eq_mul_div, div_add_div_same]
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
    obtain ⟨Σ', hΣ'⟩ : ∃ s : ℝ, s = ∑ h ∈ Ico 1 H, x h := ⟨_, rfl⟩
    rw [← hΣ'] at hstep
    have hΣ'0 : 0 ≤ Σ' := by rw [hΣ']; exact Finset.sum_nonneg hx0
    have hstep' : ‖phaseSum g L‖ ^ 2 ≤ 2 * (L : ℝ) ^ 2 * u + 4 * L * u * Σ' := by
      have e : 2 * (L : ℝ) ^ 2 / H + 4 * L / H * Σ' = 2 * (L : ℝ) ^ 2 * u + 4 * L * u * Σ' := by
        rw [hu]
        ring
      rw [← e]
      exact hstep
    -- the sum of p-th powers
    have hsum : Σ' ^ p ≤ (H : ℝ) ^ (p - 1) *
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
      rw [hΣ']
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
    have hb0 : 0 ≤ 4 * (L : ℝ) * u * Σ' := by positivity
    have h1 : (‖phaseSum g L‖ ^ 2) ^ p ≤ (2 * (L : ℝ) ^ 2 * u + 4 * L * u * Σ') ^ p :=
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
    have hb : (4 * (L : ℝ) * u * Σ') ^ p ≤
        4 ^ p * c * ((L : ℝ) ^ (2 ^ (j + 1)) * u + (L : ℝ) ^ (2 ^ (j + 1) - 1) * W) := by
      have e2 : (4 * (L : ℝ) * u * Σ') ^ p = 4 ^ p * (L : ℝ) ^ p * u ^ p * Σ' ^ p := by
        rw [mul_pow, mul_pow, mul_pow]
      rw [e2]
      have hq : 2 ^ (j + 1) = p + p := by rw [hp, pow_succ]; ring
      have hq1 : 2 ^ (j + 1) - 1 = p + (p - 1) := by rw [hq]; omega
      rw [hq1, hq, pow_add, pow_add]
      have hcoef : 0 ≤ 4 ^ p * (L : ℝ) ^ p * u ^ p := by positivity
      calc 4 ^ p * (L : ℝ) ^ p * u ^ p * Σ' ^ p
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
        ≤ 2 ^ p * ((2 * (L : ℝ) ^ 2 * u) ^ p + (4 * L * u * Σ') ^ p) := h1.trans h2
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
    exact ih _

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

end
end Farey
