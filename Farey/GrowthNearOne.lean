import Farey.DyadicSaving
import Farey.WideRegion

/-!
# H7 and H8 · Growth of ζ near Re s = 1 and unconditional Mertens decay

* `abel_bound`: summation by parts. If w is nonnegative and nonincreasing on 0, …, L − 1 and every
  partial sum |∑_{i<k} a(i)| (k ≤ L) is at most B, then |∑_{i<L} w(i) a(i)| ≤ w(0) B.
* `norm_block_le`: on a block N < n ≤ R ≤ 2N with |t|^ε ≤ N ≤ |t|, H6 and summation by parts give
  |∑ n^(−σ−it)| ≤ C N^(1−σ−δ).
* `smallGrowthNearOne` (H7): `SmallGrowthNearOne` holds. By C35 it is enough to bound
  ∑_{n≤|t|} n^(−s); the terms n ≤ |t|^(ε/2) contribute at most |t|^(εθ/2)(1 + log|t|), and each
  of the O(log|t|) dyadic blocks above that is O(1) when θ ≤ δ.
* `mertensDecay` (H8): `MertensDecay` holds unconditionally, from H7 and
  `mertensDecay_of_wideRegion` (H2, H3).
-/

namespace Farey
noncomputable section

open Finset Real

/-- Summation by parts: |∑_{i<L} w(i) a(i)| ≤ w(0) B for w ≥ 0 nonincreasing and partial sums of
a bounded by B. -/
theorem abel_bound (w : ℕ → ℝ) (a : ℕ → ℂ) (L : ℕ) (hw : ∀ i, 0 ≤ w i)
    (hmono : ∀ i, w (i + 1) ≤ w i) {B : ℝ}
    (hB : ∀ k ≤ L, ‖∑ i ∈ range k, a i‖ ≤ B) :
    ‖∑ i ∈ range L, (w i : ℂ) * a i‖ ≤ w 0 * B := by
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 (Nat.zero_le _))
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    simp only [range_zero, sum_empty, norm_zero]
    exact mul_nonneg (hw 0) hB0
  have hparts := Finset.sum_range_by_parts (fun i => w i) a L
  have hsmul : ∀ i, (w i : ℝ) • a i = (w i : ℂ) * a i := fun i => Complex.real_smul
  simp only [hsmul] at hparts
  rw [hparts]
  set A : ℕ → ℂ := fun k => ∑ i ∈ range k, a i with hA
  have hAk : ∀ k ≤ L, ‖A k‖ ≤ B := hB
  have h1 : ‖w (L - 1) • A L‖ ≤ w (L - 1) * B := by
    rw [norm_smul, Real.norm_of_nonneg (hw _)]
    exact mul_le_mul_of_nonneg_left (hAk L le_rfl) (hw _)
  have h2 : ‖∑ i ∈ range (L - 1), (w (i + 1) - w i) • A (i + 1)‖ ≤
      ∑ i ∈ range (L - 1), (w i - w (i + 1)) * B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith [hmono i])]
    have hi' : i + 1 ≤ L := by
      have := Finset.mem_range.mp hi
      omega
    have := hAk (i + 1) hi'
    have hd : 0 ≤ w i - w (i + 1) := by linarith [hmono i]
    calc -(w (i + 1) - w i) * ‖A (i + 1)‖ = (w i - w (i + 1)) * ‖A (i + 1)‖ := by ring
      _ ≤ (w i - w (i + 1)) * B := mul_le_mul_of_nonneg_left this hd
  have htel : ∑ i ∈ range (L - 1), (w i - w (i + 1)) = w 0 - w (L - 1) := by
    rw [Finset.sum_range_sub']
  rw [← Finset.sum_mul, htel] at h2
  calc ‖w (L - 1) • A L - ∑ i ∈ range (L - 1), (w (i + 1) - w i) • A (i + 1)‖
      ≤ ‖w (L - 1) • A L‖ + ‖∑ i ∈ range (L - 1), (w (i + 1) - w i) • A (i + 1)‖ :=
        norm_sub_le _ _
    _ ≤ w (L - 1) * B + (w 0 - w (L - 1)) * B := add_le_add h1 h2
    _ = w 0 * B := by ring

/-- ∑_{N<n≤R} f(n) = ∑_{m<R−N} f(N + 1 + m). -/
theorem sum_Ioc_eq_sum_range_shift (f : ℕ → ℂ) (N R : ℕ) :
    ∑ n ∈ Ioc N R, f n = ∑ m ∈ range (R - N), f (N + 1 + m) := by
  have hI : Ioc N R = Ico (N + 1) (R + 1) := by
    ext x
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sum_range, show R + 1 - (N + 1) = R - N by omega]

private lemma rpow_neg_anti {x y σ : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hσ : 0 ≤ σ) :
    y ^ (-σ) ≤ x ^ (-σ) := by
  rw [Real.rpow_neg (by linarith), Real.rpow_neg hx.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx σ) (Real.rpow_le_rpow hx.le hxy hσ)

/-- n^(−σ−it) = n^(−σ) n^(−it) for n ≥ 1. -/
private lemma natCast_cpow_split {n : ℕ} (hn : 0 < n) (σ t : ℝ) :
    (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [neg_add, Complex.cpow_add _ _ hn0, Complex.ofReal_cpow (Nat.cast_nonneg n)]
  push_cast
  rfl

/-- A block N < n ≤ R ≤ 2N with |t|^ε ≤ N ≤ |t|: H6 and summation by parts give
|∑ n^(−σ−it)| ≤ N^(−σ) · C N^(1−δ). -/
theorem norm_block_le {ε δ C : ℝ}
    (hH6 : ∀ (t : ℝ) (N R : ℕ), 3 ≤ |t| → |t| ^ ε ≤ N → (N : ℝ) ≤ |t| → N < R → R ≤ 2 * N →
      ‖∑ n ∈ Ioc N R, (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ≤ C * (N : ℝ) ^ (1 - δ))
    {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 3 ≤ |t|) {N R : ℕ} (hN1 : 1 ≤ N) (hNε : |t| ^ ε ≤ N)
    (hNt : (N : ℝ) ≤ |t|) (hNR : N ≤ R) (hR : R ≤ 2 * N) :
    ‖∑ n ∈ Ioc N R, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (N : ℝ) ^ (-σ) * (max C 0 * (N : ℝ) ^ (1 - δ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  rw [sum_Ioc_eq_sum_range_shift]
  set w : ℕ → ℝ := fun m => (((N + 1 + m : ℕ) : ℝ)) ^ (-σ) with hw
  set a : ℕ → ℂ := fun m => ((N + 1 + m : ℕ) : ℂ) ^ (-((t : ℂ) * Complex.I)) with ha
  have hsplit : ∀ m ∈ range (R - N),
      ((N + 1 + m : ℕ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) = (w m : ℂ) * a m :=
    fun m _ => natCast_cpow_split (by omega) σ t
  rw [Finset.sum_congr rfl hsplit]
  have hw0 : ∀ m, 0 ≤ w m := fun m => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hwm : ∀ m, w (m + 1) ≤ w m := fun m => by
    simp only [hw]
    exact rpow_neg_anti (by positivity) (by push_cast; linarith) hσ
  have hB : ∀ k ≤ R - N, ‖∑ m ∈ range k, a m‖ ≤ max C 0 * (N : ℝ) ^ (1 - δ) := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simp only [range_zero, sum_empty, norm_zero]
      positivity
    have e : ∑ m ∈ range k, a m =
        ∑ n ∈ Ioc N (N + k), (n : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
      rw [sum_Ioc_eq_sum_range_shift, show N + k - N = k by omega]
    rw [e]
    refine (hH6 t N (N + k) ht hNε hNt (by omega) (by omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine (abel_bound w a (R - N) hw0 hwm hB).trans ?_
  have hw00 : w 0 ≤ (N : ℝ) ^ (-σ) := by
    simp only [hw]
    exact rpow_neg_anti hN0 (by push_cast; linarith) hσ
  exact mul_le_mul_of_nonneg_right hw00 (by positivity)

/-- The terms n ≤ M: |∑_{1≤n≤M} n^(−σ−it)| ≤ M^θ (1 + log M) for σ ≥ 1 − θ, 0 < θ ≤ 1. -/
theorem norm_short_sum_le {θ σ t : ℝ} (hθ : 0 < θ) (hσ : 1 - θ ≤ σ) (M : ℕ) :
    ‖∑ n ∈ Icc 1 M, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (M : ℝ) ^ θ * (1 + Real.log M) := by
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Icc 1 M, ‖(n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      (M : ℝ) ^ θ * (n : ℝ)⁻¹ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    have hre : (-((σ : ℂ) + (t : ℂ) * Complex.I)).re = -σ := by simp
    rw [hre]
    calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (θ - 1) :=
          Real.rpow_le_rpow_of_exponent_le hn1r (by linarith)
      _ = (n : ℝ) ^ θ / n := Real.rpow_sub_one hn0.ne' θ
      _ ≤ (M : ℝ) ^ θ / n := by
          refine div_le_div_of_nonneg_right ?_ hn0.le
          exact Real.rpow_le_rpow hn0.le (by exact_mod_cast hnM) hθ.le
      _ = (M : ℝ) ^ θ * (n : ℝ)⁻¹ := div_eq_mul_inv _ _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hh := harmonic_le_one_add_log M
  rw [harmonic_eq_sum_Icc] at hh
  push_cast at hh
  exact hh

/-- H7: `SmallGrowthNearOne`. For every ε > 0 there are θ in (0, 1/2] and C ≥ 1 with
|ζ(σ + it)| ≤ C |t|^(εθ) for σ ≥ 1 − θ and |t| ≥ 3. -/
theorem smallGrowthNearOne : SmallGrowthNearOne := by
  intro ε hε
  obtain ⟨δ, C6, hδ, hC6⟩ := dyadicSaving (ε / 2) (by positivity)
  set θ : ℝ := min δ (1 / 2) with hθdef
  have hθ0 : 0 < θ := lt_min hδ (by norm_num)
  have hθ2 : θ ≤ 1 / 2 := min_le_right _ _
  have hθδ : θ ≤ δ := min_le_left _ _
  set B : ℝ := max C6 0 with hBdef
  have hB0 : 0 ≤ B := le_max_right _ _
  set D : ℝ := 2 / (ε * θ) with hDdef
  have hD0 : 0 ≤ D := by positivity
  set C : ℝ := 16 * π + 5 + 2 + 4 * D + (2 * D + 1) * B with hCdef
  have hπ : 0 < π := Real.pi_pos
  refine ⟨θ, C, hθ0, hθ2, ?_, fun σ t hσ ht => ?_⟩
  · have : 0 ≤ (2 * D + 1) * B := by positivity
    linarith
  have hσ0 : 0 ≤ σ := by linarith
  have ht0 : 0 < |t| := by linarith
  have ht1 : 1 ≤ |t| := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  -- C35
  have h35 := norm_zeta_sub_short_sum_le (s := s) (by rw [hsre]; linarith)
    (by rw [hsim]; exact ht)
  rw [hsim] at h35
  set T := ⌊|t|⌋₊ with hT
  have hT1 : 1 ≤ T := Nat.le_floor (by exact_mod_cast ht1)
  have hTt : (T : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
  -- x = |t|^(εθ/2)
  set x : ℝ := |t| ^ (ε * θ / 2) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow ht1 (by positivity)
  have hxx : x * x = |t| ^ (ε * θ) := by
    rw [hx, ← Real.rpow_add ht0]
    ring_nf
  have hlog : Real.log |t| ≤ D * x := by
    have h := Real.log_le_rpow_div (abs_nonneg t) (by positivity : 0 < ε * θ / 2)
    rw [hDdef, hx]
    calc Real.log |t| ≤ |t| ^ (ε * θ / 2) / (ε * θ / 2) := h
      _ = 2 / (ε * θ) * |t| ^ (ε * θ / 2) := by field_simp
  have hlog0 : 0 ≤ Real.log |t| := Real.log_nonneg ht1
  have hlog2 : Real.log 2 ≤ Real.log |t| := Real.log_le_log (by norm_num) (by linarith)
  -- the short range n ≤ N₀ with N₀ = ⌈|t|^(ε/2)⌉
  set N₀ : ℕ := ⌈|t| ^ (ε / 2)⌉₊ with hN₀
  have hte : 1 ≤ |t| ^ (ε / 2) := Real.one_le_rpow ht1 (by positivity)
  have hN₀1 : 1 ≤ N₀ := Nat.one_le_iff_ne_zero.mpr (by
    rw [hN₀]
    exact (Nat.ceil_pos.mpr (by linarith)).ne')
  have hN₀ε : |t| ^ (ε / 2) ≤ N₀ := Nat.le_ceil _
  have hN₀le : (N₀ : ℝ) ≤ 2 * |t| ^ (ε / 2) := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ |t| ^ (ε / 2))
    linarith
  -- the short sum up to M ≤ N₀
  have hshort : ∀ M : ℕ, M ≤ N₀ → M ≤ T →
      ‖∑ n ∈ Icc 1 M, (n : ℂ) ^ (-s)‖ ≤ 2 * x * (1 + 2 * Real.log |t|) := by
    intro M hM hMT
    rcases Nat.eq_zero_or_pos M with h0 | hMpos
    · subst h0
      simp only [Finset.Icc_eq_empty_of_lt (show (1 : ℕ) > 0 by norm_num), sum_empty, norm_zero]
      have : 0 ≤ 1 + 2 * Real.log |t| := by linarith
      positivity
    have h := norm_short_sum_le (t := t) hθ0 hσ M
    refine h.trans ?_
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
    have hMN : (M : ℝ) ≤ 2 * |t| ^ (ε / 2) := le_trans (by exact_mod_cast hM) hN₀le
    have hMθ : (M : ℝ) ^ θ ≤ 2 * x := by
      calc (M : ℝ) ^ θ ≤ (2 * |t| ^ (ε / 2)) ^ θ := Real.rpow_le_rpow (by linarith) hMN hθ0.le
        _ = 2 ^ θ * |t| ^ (ε * θ / 2) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (abs_nonneg t)]
            ring_nf
        _ ≤ 2 * x := by
            rw [hx]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (2 : ℝ) ^ θ ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 2 := Real.rpow_one 2
    have hlogM : Real.log M ≤ 2 * Real.log |t| := by
      have h1 : Real.log M ≤ Real.log |t| :=
        Real.log_le_log (by linarith) (le_trans (by exact_mod_cast hMT) hTt)
      linarith
    have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
    calc (M : ℝ) ^ θ * (1 + Real.log M) ≤ (2 * x) * (1 + 2 * Real.log |t|) :=
          mul_le_mul hMθ (by linarith) (by linarith) (by linarith)
      _ = 2 * x * (1 + 2 * Real.log |t|) := by ring
  -- the sum over 1 ≤ n ≤ T
  have hsum : ‖∑ n ∈ Icc 1 T, (n : ℂ) ^ (-s)‖ ≤
      2 * x * (1 + 2 * Real.log |t|) + (2 * Real.log |t| + 1) * B := by
    have hlogB : 0 ≤ (2 * Real.log |t| + 1) * B := by positivity
    by_cases hNT : T ≤ N₀
    · exact (hshort T hNT le_rfl).trans (by linarith)
    push_neg at hNT
    have hIcc : ∀ n : ℕ, ∑ m ∈ Icc 1 n, (m : ℂ) ^ (-s) = ∑ m ∈ Ioc 0 n, (m : ℂ) ^ (-s) :=
      fun n => by
        first
          | (congr 1; done)
          | (congr 1; ext m; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega)
    have hsplit : ∑ n ∈ Icc 1 T, (n : ℂ) ^ (-s) =
        ∑ n ∈ Icc 1 N₀, (n : ℂ) ^ (-s) + ∑ n ∈ Ioc N₀ T, (n : ℂ) ^ (-s) := by
      rw [hIcc, hIcc, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hNT.le]
    -- each dyadic block contributes at most B
    have hblock : ∀ a b : ℕ, N₀ ≤ a → a ≤ b → b ≤ 2 * a → b ≤ T →
        ‖∑ n ∈ Ioc a b, (n : ℂ) ^ (-s)‖ ≤ B := by
      intro a b ha hab hb2 hbT
      have ha1 : 1 ≤ a := le_trans hN₀1 ha
      have ha0 : (1 : ℝ) ≤ a := by exact_mod_cast ha1
      have h := norm_block_le hC6 hσ0 ht ha1
        (le_trans hN₀ε (by exact_mod_cast ha))
        (le_trans (by exact_mod_cast (le_trans hab hbT)) hTt) hab hb2
      refine h.trans ?_
      have hexp : (a : ℝ) ^ (-σ) * (B * (a : ℝ) ^ (1 - δ)) = B * (a : ℝ) ^ (1 - δ - σ) := by
        rw [show (1 - δ - σ) = (-σ) + (1 - δ) by ring, Real.rpow_add (by linarith)]
        ring
      rw [hexp]
      have h1 : (a : ℝ) ^ (1 - δ - σ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos ha0 (by linarith)
      calc B * (a : ℝ) ^ (1 - δ - σ) ≤ B * 1 := mul_le_mul_of_nonneg_left h1 hB0
        _ = B := mul_one B
    have hdy : ∀ k : ℕ, ‖∑ n ∈ Ioc N₀ (min (N₀ * 2 ^ k) T), (n : ℂ) ^ (-s)‖ ≤ k * B := by
      intro k
      induction k with
      | zero =>
        have : min (N₀ * 2 ^ 0) T = N₀ := by rw [pow_zero, mul_one]; exact min_eq_left hNT.le
        rw [this, Finset.Ioc_self, sum_empty, norm_zero]
        simp
      | succ k ih =>
        have hP : N₀ * 2 ^ (k + 1) = 2 * (N₀ * 2 ^ k) := by ring
        rw [hP]
        have hNk : N₀ ≤ N₀ * 2 ^ k := Nat.le_mul_of_pos_right _ (by positivity)
        set P := N₀ * 2 ^ k with hPdef
        have h1 : N₀ ≤ min P T := le_min hNk hNT.le
        have h2 : min P T ≤ min (2 * P) T := by omega
        rw [← Finset.sum_Ioc_consecutive _ h1 h2]
        have hb := hblock (min P T) (min (2 * P) T) h1 h2 (by omega) (min_le_right _ _)
        calc ‖∑ n ∈ Ioc N₀ (min P T), (n : ℂ) ^ (-s) + ∑ n ∈ Ioc (min P T) (min (2 * P) T),
              (n : ℂ) ^ (-s)‖
            ≤ ‖∑ n ∈ Ioc N₀ (min P T), (n : ℂ) ^ (-s)‖ +
              ‖∑ n ∈ Ioc (min P T) (min (2 * P) T), (n : ℂ) ^ (-s)‖ := norm_add_le _ _
          _ ≤ k * B + B := add_le_add ih hb
          _ = ((k + 1 : ℕ) : ℝ) * B := by push_cast; ring
    -- K = ⌊log₂ T⌋ + 1 blocks reach T
    set K := Nat.log 2 T + 1 with hK
    have hKT : T < 2 ^ K := Nat.lt_pow_succ_log_self (by norm_num) T
    have hmin : min (N₀ * 2 ^ K) T = T := by
      apply min_eq_right
      calc T ≤ 2 ^ K := hKT.le
        _ ≤ N₀ * 2 ^ K := Nat.le_mul_of_pos_left _ (by omega)
    have hdyK := hdy K
    rw [hmin] at hdyK
    have hKlog : (K : ℝ) ≤ 2 * Real.log |t| + 1 := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 T) ≤ T := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h1 : (Nat.log 2 T : ℝ) * Real.log 2 ≤ Real.log |t| := by
        have := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at this
        exact this.trans (Real.log_le_log (by exact_mod_cast hT1) hTt)
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have h2 : (Nat.log 2 T : ℝ) ≤ 2 * Real.log |t| := by
        have h0 : (0 : ℝ) ≤ Nat.log 2 T := Nat.cast_nonneg _
        nlinarith
      rw [hK]
      push_cast
      linarith
    rw [hsplit]
    calc ‖∑ n ∈ Icc 1 N₀, (n : ℂ) ^ (-s) + ∑ n ∈ Ioc N₀ T, (n : ℂ) ^ (-s)‖
        ≤ ‖∑ n ∈ Icc 1 N₀, (n : ℂ) ^ (-s)‖ + ‖∑ n ∈ Ioc N₀ T, (n : ℂ) ^ (-s)‖ :=
          norm_add_le _ _
      _ ≤ 2 * x * (1 + 2 * Real.log |t|) + K * B :=
          add_le_add (hshort N₀ le_rfl hNT.le) hdyK
      _ ≤ 2 * x * (1 + 2 * Real.log |t|) + (2 * Real.log |t| + 1) * B := by
          have := mul_le_mul_of_nonneg_right hKlog hB0
          linarith
  -- the final count
  have hz : ‖riemannZeta s‖ ≤ 16 * π + 5 + (2 * x * (1 + 2 * Real.log |t|) +
      (2 * Real.log |t| + 1) * B) := by
    have e : riemannZeta s = (riemannZeta s - ∑ n ∈ Icc 1 T, (n : ℂ) ^ (-s)) +
        ∑ n ∈ Icc 1 T, (n : ℂ) ^ (-s) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add h35 hsum)
  have hx0 : 0 ≤ x := by linarith
  have hxx1 : x ≤ x * x := by nlinarith
  have h1xx : 1 ≤ x * x := by nlinarith
  have hxl : x * Real.log |t| ≤ D * (x * x) := by
    calc x * Real.log |t| ≤ x * (D * x) := mul_le_mul_of_nonneg_left hlog hx0
      _ = D * (x * x) := by ring
  have hlB : Real.log |t| * B ≤ D * (x * x) * B := by
    calc Real.log |t| * B ≤ (D * x) * B := mul_le_mul_of_nonneg_right hlog hB0
      _ ≤ (D * (x * x)) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxx1 hD0) hB0
  have hc1 : 16 * π + 5 ≤ (16 * π + 5) * (x * x) := by
    have := mul_le_mul_of_nonneg_left h1xx (by positivity : (0 : ℝ) ≤ 16 * π + 5)
    linarith
  have hB1 : B ≤ B * (x * x) := by
    have := mul_le_mul_of_nonneg_left h1xx hB0
    linarith
  rw [← hxx, hCdef]
  nlinarith

/-- H8: `MertensDecay` holds unconditionally: |M(n)| ≤ C n exp(−B √log n) for every B > 0. -/
theorem mertensDecay : MertensDecay :=
  mertensDecay_of_wideRegion (wideZeroFreeRegion_of_growth smallGrowthNearOne)

/-- C3, Theorem 3.1: for every K ≥ 0 there is C with
|J_K(X) + V*(X)/√X| ≤ C (log X)^(−K−1/2) for log X ≥ 1, where J_K(X) = J_{H,T}(X) at the cutoffs
(3.4). Unconditional, through H8 and C17. -/
theorem theorem_3_1 {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ X : ℝ, 0 < X → 1 ≤ Real.log X →
      |quadJ X (cutoffH K X) (cutoffT K X) + smoothV X / Real.sqrt X| ≤
        C * Real.log X ^ (-K - 1 / 2) := by
  obtain ⟨C, hC⟩ := reconstruction_of_mertensDecay mertensDecay hK
  refine ⟨C, fun X hX hL => ?_⟩
  have hL0 : 0 < Real.log X := by linarith
  have e : Real.exp (-(K * Real.log (Real.log X))) / Real.sqrt (Real.log X) =
      Real.log X ^ (-K - 1 / 2) := by
    rw [Real.rpow_sub hL0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hL0 (-K)]
    congr 2
    ring
  have h := hC X hX hL
  rw [mul_div_assoc, e] at h
  exact h

end
end Farey
