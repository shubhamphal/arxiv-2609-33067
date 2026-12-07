module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace Arxiv260933067

/-- Recursive generator sequence `X_0 = 1`, `X_{n + 1} = 2 X_n + u_n`. -/
def generatorSeq (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 * generatorSeq u n + u n

/-- Nonempty finite subset-sums of `generatorSeq u`. -/
def subsetSumSet (u : ℕ → ℕ) : Set ℕ :=
  {m : ℕ | ∃ S : Finset ℕ, S.Nonempty ∧ ∑ n ∈ S, generatorSeq u n = m}

/-- Arithmetic progression of length `l` and step `d >= 1` in `subsetSumSet u` within `[1, N]`. -/
def IsAPInSubsetSum (u : ℕ → ℕ) (N ℓ : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧
    ∀ k : ℕ, k < ℓ → a + k * d ∈ subsetSumSet u ∧ a + k * d ≤ N

/-- Maximum AP length `L_u(N)` in `subsetSumSet u` within `[1, N]`. -/
noncomputable def maxAPLength (u : ℕ → ℕ) (N : ℕ) : ℕ :=
  sSup {ℓ : ℕ | IsAPInSubsetSum u N ℓ}

/-- Binary sequence predicate `u n in {0, 1}`. -/
def IsBinarySeq (u : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, u n = 0 ∨ u n = 1

/-- Disjoint `r`-block digit-sum switch producing a `2^r`-term AP. -/
def IsDisjointBlockSwitch (u : ℕ → ℕ) (r K : ℕ) (A B : Finset ℕ) : Prop :=
  Disjoint A B ∧
    1 ≤ A.card + B.card ∧
    (∀ x ∈ A ∪ B, x + r ≤ K) ∧
    (∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, x ≠ y → x + r ≤ y ∨ y + r ≤ x) ∧
    ∀ j : ℕ, j + 1 < r → ∑ x ∈ A, u (x + j) = ∑ y ∈ B, u (y + j)

/-- Number of distinct length-`m` contiguous factors of `u`. -/
noncomputable def factorComplexity (u : ℕ → ℕ) (m : ℕ) : ℕ :=
  Set.ncard (Set.range (fun n : ℕ => fun j : Fin m => u (n + j.1)))

/-- Sturmian binary word `floor((n + 2) theta) - floor((n + 1) theta)` of slope `theta`. -/
noncomputable def sturmianSeq (θ : ℝ) (n : ℕ) : ℕ :=
  Int.natAbs (Int.floor (((n + 2 : ℕ) : ℝ) * θ) - Int.floor (((n + 1 : ℕ) : ℝ) * θ))

/-- Independent identically distributed `Bernoulli(p)` sequence. -/
def IsIIDBernoulliSeq {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (p : ℝ) (u : ℕ → Ω → ℕ) : Prop :=
  (∀ n : ℕ, Measurable (u n)) ∧
    ProbabilityTheory.iIndepFun u μ ∧
    ∀ n : ℕ,
      μ {ω : Ω | u n ω = 0} = ENNReal.ofReal (1 - p) ∧
        μ {ω : Ω | u n ω = 1} = ENNReal.ofReal p

/-- Independent inhomogeneous `Bernoulli(p n)` sequence. -/
def IsIndepBernoulliSeq {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (p : ℕ → ℝ) (u : ℕ → Ω → ℕ) : Prop :=
  (∀ n : ℕ, Measurable (u n)) ∧
    ProbabilityTheory.iIndepFun u μ ∧
    ∀ n : ℕ,
      0 ≤ p n ∧ p n ≤ 1 ∧
        μ {ω : Ω | u n ω = 0} = ENNReal.ofReal (1 - p n) ∧
          μ {ω : Ω | u n ω = 1} = ENNReal.ofReal (p n)

/-- Fair product coin-flip measure on `Nat -> Bool`. -/
noncomputable def fairCoinMeasure : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ =>
    ((1 : ENNReal) / 2) • MeasureTheory.Measure.dirac false +
      ((1 : ENNReal) / 2) • MeasureTheory.Measure.dirac true)

/-- Coordinate `n` on `Nat -> Bool` valued in `{0, 1}`. -/
def canonicalFairBit (n : ℕ) (ω : ℕ → Bool) : ℕ :=
  if ω n then 1 else 0

section Deterministic
open Finset Filter Real
private theorem w_e1 : exp 1 ≤ 256 / 81 := by
  have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (show (3 / 4 : ℝ) ≤ exp (-1 / 4) by linarith [add_one_le_exp (-1 / 4 : ℝ)]) 4) (exp_nonneg 1)
  rw [← exp_nat_mul, show (4 : ℕ) * (-1 / 4 : ℝ) = -1 by norm_num, exp_neg,
    inv_mul_cancel₀ (exp_pos 1).ne'] at h; linarith
private theorem w_l2 : (1 / 2 : ℝ) < log 2 := (log_exp _).symm.trans_lt (log_lt_log (exp_pos _)
  (lt_of_pow_lt_pow_left₀ 2 zero_le_two (by rw [← exp_nat_mul]; norm_num; linarith [w_e1])))
private theorem w_l2p : (0 : ℝ) < log 2 := log_pos one_lt_two
private theorem w_2r (r : ℕ) : exp ((r : ℝ) * log 2) = (2 : ℝ) ^ r := by
  rw [mul_comm, exp_mul, exp_log zero_lt_two, rpow_natCast]
private theorem w0 (u : ℕ → ℕ) : ∀ n, 1 ≤ generatorSeq u n
  | 0 => le_rfl
  | n + 1 => by have := w0 u n; simp only [generatorSeq]; omega
private theorem w2 {u : ℕ → ℕ} (hu : IsBinarySeq u) : ∀ n, generatorSeq u n ≤ 2 ^ (n + 1) - 1
  | 0 => le_rfl
  | n + 1 => by
    have := w2 hu n; have : u n ≤ 1 := by rcases hu n with h | h <;> omega
    have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow; simp only [generatorSeq, Nat.pow_succ]; omega
private theorem w3 (u : ℕ → ℕ) :
    ∀ n, generatorSeq u n = ∑ i ∈ range n, generatorSeq u i + 1 + ∑ i ∈ range n, u i
  | 0 => by simp [generatorSeq]
  | n + 1 => by have := w3 u n; simp only [sum_range_succ, generatorSeq]; omega
private theorem w5 (u : ℕ → ℕ) {S : Finset ℕ} {n : ℕ} (hS : ∀ i ∈ S, i < n) :
    ∑ i ∈ S, generatorSeq u i < generatorSeq u n := by
  have := sum_le_sum_of_subset (f := generatorSeq u) (fun i hi => mem_range.mpr (hS i hi))
  have := w3 u n; omega
private theorem w6 (u : ℕ → ℕ) : Function.Injective (fun S : Finset ℕ => ∑ i ∈ S, generatorSeq u i)
  := by
  intro S T hST; by_contra hne
  have hs : (symmDiff S T).Nonempty := nonempty_iff_ne_empty.mpr (mt symmDiff_eq_bot.mp hne)
  set m := (symmDiff S T).max' hs
  have h1 := sum_union (f := generatorSeq u) (disjoint_sdiff_inter S T)
  have h2 := sum_union (f := generatorSeq u) (disjoint_sdiff_inter T S)
  rw [sdiff_union_inter] at h1 h2; rw [inter_comm T S] at h2
  have hd : ∑ i ∈ S \ T, generatorSeq u i = ∑ i ∈ T \ S, generatorSeq u i := by
    change ∑ i ∈ S, generatorSeq u i = ∑ i ∈ T, generatorSeq u i at hST; omega
  have hmx : ∀ i ∈ symmDiff S T, i ≤ m := fun i hi => le_max' _ i hi
  rcases mem_symmDiff.mp (max'_mem _ hs) with hm | hm
  · exact (lt_of_lt_of_le (w5 u fun i hi => lt_of_le_of_ne
      (hmx i (mem_symmDiff.mpr (Or.inr (mem_sdiff.mp hi)))) fun e => (mem_sdiff.mp (e ▸ hi)).2 hm.1)
      (hd ▸ single_le_sum (f := generatorSeq u) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr
        hm))).false
  · exact (lt_of_lt_of_le (w5 u fun i hi => lt_of_le_of_ne
      (hmx i (mem_symmDiff.mpr (Or.inl (mem_sdiff.mp hi)))) fun e => (mem_sdiff.mp (e ▸ hi)).2 hm.1)
      (hd.symm ▸ single_le_sum (f := generatorSeq u) (fun _ _ => Nat.zero_le _)
        (mem_sdiff.mpr hm))).false
private theorem w7 {u : ℕ → ℕ} {n : ℕ} (hz : ∀ i < n, u i = 0) : generatorSeq u n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [generatorSeq, ih fun i hi => hz i (by omega), hz k (by omega), Nat.pow_succ]; ring
private theorem w8 (m : ℕ) : ∃ S : Finset ℕ, (∀ i ∈ S, 2 ^ i ≤ m) ∧ ∑ i ∈ S, 2 ^ i = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · exact ⟨∅, by simp, by simp [hm]⟩
    · set k := Nat.log 2 m
      have hle : 2 ^ k ≤ m := Nat.pow_log_le_self 2 hm
      have hlt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two m; rw [Nat.pow_succ] at hlt
      rcases ih (m - 2 ^ k) (by omega) with ⟨T, hT, hTs⟩
      have hni : k ∉ T := fun h => by have := hT k h; omega
      refine ⟨insert k T, fun i hi => (mem_insert.mp hi).elim (fun e => e ▸ hle)
        fun h => (hT i h).trans (Nat.sub_le _ _), by rw [sum_insert hni, hTs]; omega⟩
private theorem w9 {u : ℕ → ℕ} {N ℓ : ℕ} (h : IsAPInSubsetSum u N ℓ) : ℓ ≤ N := by
  by_cases h0 : ℓ = 0; · omega
  rcases h with ⟨a, d, ha, hd, hk⟩
  have := (hk (ℓ - 1) (by omega)).2; have := Nat.le_mul_of_pos_right (ℓ - 1) hd; omega
private theorem wb (u : ℕ → ℕ) (N : ℕ) : IsAPInSubsetSum u N 0 :=
  ⟨1, 1, le_rfl, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
private theorem wc {u : ℕ → ℕ} {N ℓ : ℕ} (h : IsAPInSubsetSum u N ℓ) : ℓ ≤ maxAPLength u N :=
  le_csSup ⟨N, fun _ => w9⟩ h
private theorem wd (u : ℕ → ℕ) (N : ℕ) : maxAPLength u N ≤ N := csSup_le ⟨0, wb u N⟩ fun _ => w9
private theorem we (u : ℕ → ℕ) {M N : ℕ} (h : M ≤ N) : maxAPLength u M ≤ maxAPLength u N :=
  csSup_le ⟨0, wb u M⟩ fun _ ⟨a, d, ha, hd, hk⟩ =>
    wc ⟨a, d, ha, hd, fun k hl => ⟨(hk k hl).1, (hk k hl).2.trans h⟩⟩
private theorem wg (u : ℕ → ℕ) {N : ℕ} (hN : 1 ≤ N) : 1 ≤ maxAPLength u N :=
  wc ⟨1, 1, le_rfl, le_rfl, fun k hk => by
    obtain rfl : k = 0 := by omega
    exact ⟨⟨{0}, singleton_nonempty 0, by simp [generatorSeq]⟩, hN⟩⟩
private theorem wh {u : ℕ → ℕ} {m r : ℕ} (hr : 1 ≤ r) (hz : ∀ j < r - 1, u (m + j) = 0) :
    IsAPInSubsetSum u ((2 ^ r - 1) * generatorSeq u m) (2 ^ r - 1) := by
  have hg : ∀ j < r, generatorSeq u (m + j) = 2 ^ j * generatorSeq u m := fun j hj => by
    induction j with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, generatorSeq, ih (by omega), hz t (by omega), Nat.pow_succ]; ring
  refine ⟨generatorSeq u m, generatorSeq u m, w0 u m, w0 u m, fun k hk => ?_⟩
  rcases w8 (k + 1) with ⟨T, hT, hTs⟩
  have hne : T.Nonempty := nonempty_iff_ne_empty.mpr fun e => by simp [e] at hTs
  have he : generatorSeq u m + k * generatorSeq u m = (k + 1) * generatorSeq u m := by ring
  refine ⟨⟨T.image (m + ·), hne.image _, ?_⟩, he ▸ Nat.mul_le_mul_right _ (by omega)⟩
  rw [sum_image fun _ _ _ _ h => Nat.add_left_cancel h, he, ← hTs, sum_mul]
  exact sum_congr rfl fun j hj => hg j (by
    by_contra h; have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show r ≤ j by omega)
    have := hT j hj; omega)

/-- For binary `u`, `subsetSumSet u` equals `{m | 1 <= m}` iff `u = 0`. -/
theorem subsetSumSet_eq_pos_iff {u : ℕ → ℕ} (hu : IsBinarySeq u) :
    subsetSumSet u = {m : ℕ | 1 ≤ m} ↔ ∀ n : ℕ, u n = 0 := by
  refine ⟨fun heq => ?_, fun hz => Set.ext fun m => ⟨fun ⟨S, ⟨i, hi⟩, e⟩ => e ▸ (w0 u i).trans
    (single_le_sum (fun _ _ => Nat.zero_le _) hi), fun hm => ?_⟩⟩
  · by_contra hnot
    have hex : ∃ n, u n ≠ 0 := by
      by_contra h; exact hnot fun n => by by_contra hn; exact h ⟨n, hn⟩
    set n₀ := Nat.find hex
    have h1 : u n₀ = 1 := (hu n₀).resolve_left (Nat.find_spec hex)
    have h0 : ∀ i < n₀, u i = 0 := fun i hi => by
      by_contra h; exact Nat.not_lt.mpr (Nat.find_min' hex h) hi
    have hx1 : generatorSeq u (n₀ + 1) = 2 ^ (n₀ + 1) + 1 := by
      simp only [generatorSeq, w7 h0, h1, Nat.pow_succ]; ring
    have hm : 2 ^ (n₀ + 1) ∈ subsetSumSet u := by rw [heq]; exact Nat.one_le_two_pow
    rcases hm with ⟨S, _, hSs⟩
    by_cases hb : ∃ i ∈ S, n₀ + 1 ≤ i
    · rcases hb with ⟨i, hiS, hle⟩
      have hmo : generatorSeq u (n₀ + 1) ≤ generatorSeq u i := by
        exact Nat.le_induction le_rfl (fun k _ ih => ih.trans
          (by simp only [generatorSeq]; omega)) i hle
      have := single_le_sum (f := generatorSeq u) (fun _ _ => Nat.zero_le _) hiS; omega
    · have hle := sum_le_sum_of_subset (f := generatorSeq u) (t := range (n₀ + 1)) fun i hi =>
        mem_range.mpr (by by_contra h; exact hb ⟨i, hi, by omega⟩)
      have hg := w3 u (n₀ + 1)
      have hus : ∑ j ∈ range (n₀ + 1), u j = 1 := by
        rw [sum_range_succ, sum_eq_zero fun j hj => h0 j (mem_range.mp hj), zero_add, h1]
      have hp : 1 ≤ 2 ^ (n₀ + 1) := Nat.one_le_two_pow; omega
  · rcases w8 m with ⟨S, _, hSs⟩
    have hm' : 1 ≤ m := hm
    refine ⟨S, nonempty_iff_ne_empty.mpr fun e => by simp [e] at hSs; omega, ?_⟩
    rwa [sum_congr rfl fun i _ => w7 (u := u) fun j _ => hz j]

/-- For binary `u`, `maxAPLength u N = N` for all `N >= 1` iff `u = 0`. -/
theorem maxAPLength_eq_self_iff {u : ℕ → ℕ} (hu : IsBinarySeq u) :
    (∀ N : ℕ, 1 ≤ N → maxAPLength u N = N) ↔ ∀ n : ℕ, u n = 0 := by
  rw [← subsetSumSet_eq_pos_iff hu]
  refine ⟨fun hall => Set.ext fun m =>
    ⟨fun ⟨S, ⟨i, hi⟩, e⟩ => e ▸ (w0 u i).trans (single_le_sum (fun _ _ => Nat.zero_le _) hi),
     fun hm => ?_⟩, fun heq N _ => le_antisymm (wd u N)
      (wc ⟨1, 1, le_rfl, le_rfl, fun k hk => ⟨heq.symm ▸ (show 1 ≤ 1 + k * 1 by omega), by omega⟩⟩)⟩
  have hm' : 1 ≤ m := hm
  have hmem : IsAPInSubsetSum u m m := by
    by_contra hn
    have h1 : maxAPLength u m ≤ m - 1 := csSup_le ⟨0, wb u m⟩ fun ℓ hℓ => by
      have := w9 hℓ; have : ℓ ≠ m := fun e => hn (e ▸ hℓ); omega
    have h2 := hall m hm'; omega
  rcases hmem with ⟨a, d, ha, hd, hk⟩
  have hl := hk (m - 1) (by omega); have := Nat.le_mul_of_pos_right (m - 1) hd
  exact (show a + (m - 1) * d = m by omega) ▸ hl.1
private theorem wi : ∀ r m, m < 2 ^ r → ∑ j ∈ range r, (if m.testBit j then 2 ^ j else 0) = m
  | 0, m, hm => by simp [show m = 0 by simpa using hm]
  | r + 1, m, hm => by
    rw [sum_range_succ]
    by_cases ht : m < 2 ^ r
    · simp [wi r m ht, Nat.testBit_lt_two_pow ht]
    · rw [Nat.pow_succ] at hm
      set s := m - 2 ^ r
      have hs : s < 2 ^ r := by omega
      have htr : m.testBit r = true := by
        rw [show m = s + 2 ^ r by omega, Nat.testBit, Nat.shiftRight_eq_div_pow,
          Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hs]; rfl
      have htl : ∀ j ∈ range r, m.testBit j = s.testBit j := fun j hj => by
        have hjl := mem_range.mp hj
        have hdv : m / 2 ^ j = s / 2 ^ j + 2 ^ (r - j) := by
          rw [show m = s + 2 ^ (r - j) * 2 ^ j by
            rw [← Nat.pow_add, Nat.sub_add_cancel hjl.le]; omega,
            Nat.add_mul_div_right _ _ (by positivity)]
        rcases dvd_pow_self 2 (Nat.sub_ne_zero_of_lt hjl) with ⟨t, h2⟩
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod,
          hdv, h2, Nat.add_mul_mod_self_left]
      rw [htr, sum_congr rfl fun j hj => by rw [htl j hj], wi r s hs]; simp; omega
private theorem wj {u : ℕ → ℕ} (hu : IsBinarySeq u) {r K : ℕ} (hr : 1 ≤ r) {P Q : Finset ℕ} (hsw :
    IsDisjointBlockSwitch u r K P Q) (hlt : ∑ y ∈ Q, generatorSeq u y < ∑ x ∈ P, generatorSeq u x) :
    (Q.Nonempty → IsAPInSubsetSum u (2 ^ (K + 1)) (2 ^ r)) ∧ IsAPInSubsetSum u (2 ^ (K + 2)) (2 ^ r)
    := by
  rcases hsw with ⟨_, _, hbd, hsep, hdig⟩
  let SP j := ∑ x ∈ P, generatorSeq u (x + j)
  let SQ j := ∑ y ∈ Q, generatorSeq u (y + j)
  set D := SP 0 - SQ 0
  have hSP0 : SP 0 = ∑ x ∈ P, generatorSeq u x := by simp [SP]
  have hSQ0 : SQ 0 = ∑ y ∈ Q, generatorSeq u y := by simp [SQ]
  have hSP : ∀ j < r, SP j = SQ j + 2 ^ j * D := fun j hj => by
    induction j with
    | zero => simp [D]; omega
    | succ t ih =>
      have h1 : ∀ S : Finset ℕ, ∑ x ∈ S, generatorSeq u (x + (t + 1)) =
          2 * ∑ x ∈ S, generatorSeq u (x + t) + ∑ x ∈ S, u (x + t) := fun S => by
        have hs : ∀ x, generatorSeq u (x + (t + 1)) = 2 * generatorSeq u (x + t) + u (x + t) :=
          fun x => by rw [← Nat.add_assoc, generatorSeq]
        simp only [hs, sum_add_distrib, ← mul_sum]
      have ht : ∑ x ∈ P, generatorSeq u (x + t) = SQ t + 2 ^ t * D := ih (by omega)
      have hQ : SQ (t + 1) = 2 * SQ t + ∑ x ∈ Q, u (x + t) := h1 Q
      change ∑ x ∈ P, generatorSeq u (x + (t + 1)) = _
      rw [h1 P, ht, hdig t hj, hQ, Nat.pow_succ]; ring
  let bS (m j : ℕ) := (if m.testBit j then P else Q).image (· + j)
  have hmemU : ∀ {m j : ℕ} {x}, x ∈ (if m.testBit j then P else Q) → x ∈ P ∪ Q := fun hx => by
    split_ifs at hx with h; exacts [mem_union_left Q hx, mem_union_right P hx]
  have hblt : ∀ m j, j < r → ∀ z ∈ bS m j, z < K := fun m j hj z hz => by
    rcases mem_image.mp hz with ⟨x, hx, rfl⟩; have := hbd x (hmemU hx); omega
  have hbdis : ∀ m, Set.PairwiseDisjoint (↑(range r) : Set ℕ) (bS m) :=
    fun m j₁ h₁ j₂ h₂ hne => disjoint_left.mpr fun z hz₁ hz₂ => by
      have := mem_range.mp h₁; have := mem_range.mp h₂
      rcases mem_image.mp hz₁ with ⟨x₁, hx₁, rfl⟩; rcases mem_image.mp hz₂ with ⟨x₂, hx₂, he⟩
      rcases hsep x₁ (hmemU hx₁) x₂ (hmemU hx₂) (fun e => hne (by omega)) with h | h <;> omega
  have hbsum : ∀ m < 2 ^ r, ∑ z ∈ (range r).biUnion (bS m), generatorSeq u z =
      ∑ j ∈ range r, SQ j + m * D := fun m hm => by
    rw [sum_biUnion (hbdis m), sum_congr rfl (g := fun j =>
      SQ j + (if m.testBit j then 2 ^ j else 0) * D) fun j hj => ?_,
      sum_add_distrib, ← sum_mul, wi r m hm]
    simp only [bS, sum_image fun _ _ _ _ h => Nat.add_right_cancel h]
    split_ifs; exacts [hSP j (mem_range.mp hj), by simp [SQ]]
  have hKb := w2 hu K
  have hltK : ∀ m, ∑ z ∈ (range r).biUnion (bS m), generatorSeq u z < generatorSeq u K :=
    fun m => w5 u fun z hz => by
      rcases mem_biUnion.mp hz with ⟨j, hj, hzj⟩; exact hblt m j (mem_range.mp hj) z hzj
  refine ⟨fun ⟨y₀, hy₀⟩ => ⟨∑ j ∈ range r, SQ j, D, (w0 u (y₀ + 0)).trans
    ((single_le_sum (fun _ _ => Nat.zero_le _) hy₀).trans
      (single_le_sum (f := SQ) (fun _ _ => Nat.zero_le _) (mem_range.mpr hr))), by omega,
    fun m hm => ?_⟩,
    ⟨generatorSeq u K + ∑ j ∈ range r, SQ j, D, (w0 u K).trans (Nat.le_add_right _ _), by omega,
    fun m hm => ?_⟩⟩
  · have hne : ((range r).biUnion (bS m)).Nonempty := by
      by_cases h : m.testBit 0
      · have ⟨x₀, hx₀⟩ : P.Nonempty := nonempty_iff_ne_empty.mpr fun e => by simp [e] at hlt
        exact ⟨x₀, mem_biUnion.mpr ⟨0, mem_range.mpr hr, mem_image.mpr ⟨x₀, by simp [h, hx₀], rfl⟩⟩⟩
      · exact ⟨y₀, mem_biUnion.mpr ⟨0, mem_range.mpr hr, mem_image.mpr ⟨y₀, by simp [h, hy₀], rfl⟩⟩⟩
    exact ⟨⟨_, hne, hbsum m hm⟩, by have := hltK m; have := hbsum m hm; omega⟩
  · set U := (range r).biUnion (bS m)
    have hni : K ∉ U := fun h => by
      rcases mem_biUnion.mp h with ⟨j, hj, hzj⟩; exact lt_irrefl K (hblt m j (mem_range.mp hj) K
        hzj)
    have hs : ∑ z ∈ insert K U, generatorSeq u z = generatorSeq u K + ∑ j ∈ range r, SQ j + m * D :=
      by
      rw [sum_insert hni, hbsum m hm, Nat.add_assoc]
    have := hltK m; have := hbsum m hm; have : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by ring
    exact ⟨⟨insert K U, insert_nonempty K U, hs⟩, by omega⟩

/-- Disjoint `r`-block switch yields `2^r <= maxAPLength u` at `2^(K + 1)` and `2^(K + 2)`. -/
theorem disjointBlockSwitch_maxAPLength {u : ℕ → ℕ} (hu : IsBinarySeq u) {r K : ℕ}
    (hr : 1 ≤ r) {A B : Finset ℕ} (hsw : IsDisjointBlockSwitch u r K A B) :
    (A.Nonempty ∧ B.Nonempty → 2 ^ r ≤ maxAPLength u (2 ^ (K + 1))) ∧
      2 ^ r ≤ maxAPLength u (2 ^ (K + 2)) := by
  have hne : ∑ x ∈ A, generatorSeq u x ≠ ∑ y ∈ B, generatorSeq u y := fun h => by
    obtain rfl := w6 u h; have := hsw.2.1; simp [disjoint_self.mp hsw.1] at this
  rcases lt_or_gt_of_ne hne with h | h
  · rcases hsw with ⟨hd, hc, hb, hs, hg⟩
    have hr' := wj hu hr ⟨hd.symm, by omega, fun x hx => hb x (union_comm B A ▸ hx),
      fun x hx y hy => hs x (union_comm B A ▸ hx) y (union_comm B A ▸ hy),
      fun j hj => (hg j hj).symm⟩ h
    exact ⟨fun hn => wc (hr'.1 hn.1), wc hr'.2⟩
  · have hr' := wj hu hr hsw h; exact ⟨fun hn => wc (hr'.1 hn.2), wc hr'.2⟩
private theorem wl {u : ℕ → ℕ} (hu : IsBinarySeq u) {r K x y : ℕ}
    (hr : 1 ≤ r) (hxy : x + r ≤ y) (hyK : y + r ≤ K)
    (heq : ∀ j, j + 1 < r → u (x + j) = u (y + j)) :
    2 ^ r ≤ maxAPLength u (2 ^ (K + 1)) :=
  (disjointBlockSwitch_maxAPLength hu hr (A := {x}) (B := {y})
    ⟨disjoint_singleton.mpr (by omega), by simp,
     fun z hz => by rcases mem_union.mp hz with h | h <;> simp at h <;> omega,
     fun z₁ h₁ z₂ h₂ _ => by
       rcases mem_union.mp h₁ with h₁ | h₁ <;> rcases mem_union.mp h₂ with h₂ | h₂ <;>
         simp at h₁ h₂ <;> omega,
     fun j hj => by simp [heq j hj]⟩).1 ⟨singleton_nonempty x, singleton_nonempty y⟩

/-- For `u = 1`, `maxAPLength u N >= sqrt N / (2 sqrt 2)` for all `N >= 1`. -/
theorem allOnes_maxAPLength_lower {u : ℕ → ℕ} (hu : ∀ n : ℕ, u n = 1) (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (N : ℝ) / (2 * Real.sqrt 2) ≤ (maxAPLength u N : ℝ) := by
  by_cases hs : N < 8
  · refine ((div_le_one (by positivity)).mpr (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)).trans
      (by exact_mod_cast wg u hN)
    rw [mul_pow, sq_sqrt zero_le_two]; norm_num; exact_mod_cast (by omega : N ≤ 8)
  · set m := Nat.log 2 N; set r := (m - 1) / 2
    have hm3 : 3 ≤ m := Nat.le_log_of_pow_le one_lt_two (by omega)
    have hap : 2 ^ r ≤ maxAPLength u N := (wl (fun n => Or.inr (hu n)) (by omega)
      (x := 0) (y := r) (K := 2 * r) (by omega) (by omega) fun _ _ => by simp [hu]).trans
      (we u ((Nat.pow_le_pow_right zero_lt_two (by omega)).trans
        (Nat.pow_log_le_self 2 (by omega))))
    refine (le_trans (b := (2 : ℝ) ^ r) ((div_le_iff₀ (by positivity)).mpr
      (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)) (by exact_mod_cast hap))
    have hNl : (N : ℝ) ≤ (2 : ℝ) ^ (2 * r + 3) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le.trans
        (Nat.pow_le_pow_right zero_lt_two (by omega))
    exact hNl.trans (le_of_eq (by
      rw [mul_comm, mul_pow, mul_pow, sq_sqrt zero_le_two, ← pow_mul, pow_add]; ring))

/-- Every eventually periodic binary `u` achieves `c sqrt N <= maxAPLength u N`. -/
theorem eventuallyPeriodic_maxAPLength_lower {u : ℕ → ℕ} (hu : IsBinarySeq u) {n₀ q : ℕ}
    (hq : 1 ≤ q) (hper : ∀ n : ℕ, n₀ ≤ n → u (n + q) = u n) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → c * Real.sqrt (N : ℝ) ≤ (maxAPLength u N : ℝ) := by
  have hpm : ∀ k n, n₀ ≤ n → u (n + k * q) = u n := fun k => by
    induction k with
    | zero => simp
    | succ t ih => intro n hn; rw [show n + (t + 1) * q = n + t * q + q by ring,
        hper _ (by omega), ih n hn]
  set M₀ := n₀ + 2 * q + 1
  refine ⟨((2 : ℝ) ^ M₀)⁻¹, by positivity, fun N hN => ?_⟩
  by_cases hs : N < 2 ^ M₀
  · refine ((inv_mul_le_iff₀ (by positivity)).mpr (by
      rw [mul_one]; exact sqrt_le_iff.mpr ⟨by positivity,
        ((by exact_mod_cast hs.le : (N : ℝ) ≤ 2 ^ M₀)).trans
          (le_self_pow₀ (one_le_pow₀ one_le_two) (by norm_num))⟩)).trans
      (by exact_mod_cast wg u hN)
  · set m := Nat.log 2 N; set k := (m - n₀ - 1) / (2 * q); set r := k * q
    have hmg : M₀ ≤ m := Nat.le_log_of_pow_le one_lt_two (by omega)
    have hk1 : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hdk := Nat.div_mul_le_self (m - n₀ - 1) (2 * q)
    have hlk := Nat.lt_mul_div_succ (m - n₀ - 1) (show 0 < 2 * q by omega)
    have hap : 2 ^ r ≤ maxAPLength u N := (wl hu (hq.trans (Nat.le_mul_of_pos_left q hk1))
      (x := n₀) (y := n₀ + r) (K := n₀ + 2 * r) (by omega) (by omega) fun j _ => by
        rw [show n₀ + r + j = n₀ + j + k * q by dsimp [r]; ring, hpm k _ (by omega)]).trans
      (we u ((Nat.pow_le_pow_right zero_lt_two (by
        have hrw : 2 * r = k * (2 * q) := by dsimp only [r]; ring
        have hdk' : k * (2 * q) ≤ m - n₀ - 1 := hdk; omega)).trans
        (Nat.pow_log_le_self 2 (by omega))))
    refine le_trans (b := (2 : ℝ) ^ r) ((inv_mul_le_iff₀ (by positivity)).mpr
      (sqrt_le_iff.mpr ⟨by positivity, ?_⟩)) (by exact_mod_cast hap)
    have hml : m + 1 ≤ 2 * r + 2 * M₀ := by
      have hrw : 2 * q * (k + 1) = 2 * r + 2 * q := by dsimp only [r]; ring
      have hlk' : m - n₀ - 1 < 2 * q * (k + 1) := hlk; omega
    have hNl : (N : ℝ) ≤ (2 : ℝ) ^ (2 * r + 2 * M₀) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le.trans
        (Nat.pow_le_pow_right zero_lt_two hml)
    exact hNl.trans (le_of_eq (by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring))
private theorem wm {u : ℕ → ℕ} (hu : IsBinarySeq u) {r t : ℕ} (hr : 2 ≤ r) (ht : factorComplexity u
    (r - 1) < t) : 2 ^ r ≤ maxAPLength u (2 ^ (t * r + 1)) := by
  have hfin : (Set.range fun n (j : Fin (r - 1)) => u (n + j.1)).Finite :=
    (Set.Finite.pi fun _ => (Set.finite_singleton 1).insert 0).subset fun _ ⟨n, e⟩ j _ => by
      subst e; rcases hu (n + j.1) with h | h <;> simp [h]
  let f : Fin t → Fin (r - 1) → ℕ := fun i j => u (i.1 * r + j.1)
  have hni : ¬ Function.Injective f := fun hi => by
    have hle : (Set.range f).ncard ≤ factorComplexity u (r - 1) :=
      Set.ncard_le_ncard (fun _ ⟨i, e⟩ => ⟨i.1 * r, e⟩) hfin
    rw [Set.ncard_range_of_injective hi, Nat.card_fin] at hle; omega
  have ⟨i₁, i₂, h12, hfe⟩ : ∃ i₁ i₂ : Fin t, i₁.1 < i₂.1 ∧ f i₁ = f i₂ := by
    by_contra h; refine hni fun a b e => Fin.ext (by
      by_contra hn; rcases lt_or_gt_of_ne hn with hl | hl
      exacts [h ⟨a, b, hl, e⟩, h ⟨b, a, hl, e.symm⟩])
  exact wl hu (by omega) (by linarith [Nat.mul_le_mul_right r (show i₁.1 + 1 ≤ i₂.1 by omega)])
    (by linarith [Nat.mul_le_mul_right r (show i₂.1 + 1 ≤ t by omega)])
    fun j hj => congr_fun hfe ⟨j, by omega⟩
private theorem w_step {K : ℕ → ℕ} {R N : ℕ} (hN : 2 ^ K R ≤ N) (hex : ∃ r, R ≤ r ∧ N < 2 ^ K (r +
  1)) :
    ∃ r, R ≤ r ∧ 2 ^ K r ≤ N ∧ N < 2 ^ K (r + 1) ∧ 1 ≤ N ∧ log (N : ℝ) ≤ (K (r + 1) : ℝ) * log 2 :=
      by
  set r := Nat.find hex; rcases Nat.find_spec hex with ⟨hr, hlt⟩
  have hge : 2 ^ K r ≤ N := by
    by_cases h : r = R; · exact h ▸ hN
    have hp := Nat.find_min hex (show r - 1 < r by omega)
    rw [show r - 1 + 1 = r by omega] at hp; exact le_of_not_gt fun hl => hp ⟨by omega, hl⟩
  have h1 : 1 ≤ N := Nat.one_le_two_pow.trans hge
  exact ⟨r, hr, hge, hlt, h1, (log_le_log (by exact_mod_cast h1)
    (by exact_mod_cast hlt.le)).trans_eq (log_pow 2 _)⟩

/-- Complexity `alpha r` yields `exp(c sqrt(log N)) <= maxAPLength` for `c < sqrt(log 2/alpha)`. -/
theorem linearFactorComplexity_maxAPLength_lower {u : ℕ → ℕ} (hu : IsBinarySeq u) {α : ℝ}
    (hα : 0 < α) (hcomp : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → (factorComplexity u (r - 1) : ℝ) ≤ α * r)
    (c : ℝ) (hc0 : 0 < c) (hc : c < Real.sqrt (Real.log 2 / α)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * Real.sqrt (Real.log (N : ℝ))) ≤ (maxAPLength u N : ℝ) := by
  rcases hcomp with ⟨r₀, hr₀⟩
  have hgap : 0 < log 2 - c ^ 2 * α := sub_pos.mpr ((lt_div_iff₀ hα).mp (by
    have h := mul_self_lt_mul_self hc0.le hc
    rwa [← sq, ← sq, sq_sqrt (div_pos w_l2p hα).le] at h))
  let K (r : ℕ) := (Nat.floor (α * (r : ℝ)) + 1) * r + 1
  set R := max (max r₀ 3) (Nat.ceil (c ^ 2 * (3 * α + 6) / (log 2 - c ^ 2 * α)) + 1)
  refine ⟨2 ^ K R, fun N hN => ?_⟩
  rcases w_step (K := K) hN ⟨max R N, le_max_left _ _, ((Nat.lt_succ_of_le (le_max_right R
    N)).trans_le
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_succ _))).trans
    Nat.lt_two_pow_self⟩ with ⟨r, hr, hge, _, h1, hlN⟩
  have hrm : max r₀ 3 ≤ r := (le_max_left _ _).trans hr
  have hr3 : 3 ≤ r := (le_max_right _ _).trans hrm
  have hap : 2 ^ r ≤ maxAPLength u N := (wm hu (by omega) (Nat.cast_lt (α := ℝ).mp
    ((hr₀ r ((le_max_left _ _).trans hrm)).trans_lt
      (by push_cast; exact Nat.lt_floor_add_one _)))).trans (we u hge)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hKl : (K (r + 1) : ℝ) ≤ α * (r : ℝ) ^ 2 + (3 * α + 6) * r := by
    have hf : (Nat.floor (α * ↑(r + 1)) : ℝ) ≤ α * (r + 1) := by
      simpa using Nat.floor_le (by positivity : 0 ≤ α * ((r + 1 : ℕ) : ℝ))
    have hm := mul_le_mul_of_nonneg_right (add_le_add_right hf 1) (by positivity : (0 : ℝ) ≤ r + 1)
    have : (K (r + 1) : ℝ) = (↑(Nat.floor (α * ↑(r + 1))) + 1) * (r + 1) + 1 := by simp [K]
    linarith [le_mul_of_one_le_right hα.le hr1, mul_nonneg hα.le (Nat.cast_nonneg r)]
  have hgr : c ^ 2 * (3 * α + 6) ≤ (log 2 - c ^ 2 * α) * r := by
    have : c ^ 2 * (3 * α + 6) / (log 2 - c ^ 2 * α) ≤ r := (Nat.le_ceil _).trans
      (Nat.cast_le.mpr (by have := (le_max_right _ _).trans hr; omega))
    linarith [(div_le_iff₀ hgap).mp this, mul_comm (r : ℝ) (log 2 - c ^ 2 * α)]
  have hcK : c ^ 2 * K (r + 1) ≤ (r : ℝ) ^ 2 * log 2 := by
    linarith [mul_le_mul_of_nonneg_left hKl (sq_nonneg c),
      mul_le_mul_of_nonneg_right hgr (Nat.cast_nonneg r)]
  refine ((exp_le_exp.mpr (le_of_sq_le_sq ?_ (by positivity))).trans_eq (w_2r r)).trans
    (by exact_mod_cast hap)
  rw [mul_pow, sq_sqrt (log_nonneg (by exact_mod_cast h1))]
  linarith [mul_le_mul_of_nonneg_left hlN (sq_nonneg c), mul_le_mul_of_nonneg_right hcK w_l2p.le]
private theorem wn {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (x : ℝ) :
    Int.floor (x + θ) - Int.floor x = 0 ∨ Int.floor (x + θ) - Int.floor x = 1 := by
  have := Int.floor_le x; have := Int.lt_floor_add_one x
  have : Int.floor x ≤ Int.floor (x + θ) := Int.le_floor.mpr (by linarith)
  have : Int.floor (x + θ) < Int.floor x + 2 := Int.floor_lt.mpr (by push_cast; linarith); omega
private theorem w_fneg {y : ℝ} (hy : Int.fract y ≠ 0) : Int.fract (-y) = 1 - Int.fract y := by
  have hp : 0 < Int.fract y := lt_of_le_of_ne (Int.fract_nonneg y) hy.symm
  have := Int.fract_lt_one y; have := Int.floor_add_fract y
  rw [show -y = ((-Int.floor y - 1 : ℤ) : ℝ) + (1 - Int.fract y) by push_cast; linarith,
    Int.fract_intCast_add, Int.fract_eq_iff]
  exact ⟨by linarith, by linarith, 0, by simp⟩
private theorem wo {α y : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hy : Int.fract (-y) ≠ 0) :
    Int.floor (α + y) = Int.floor y + (if Int.fract (-y) ≤ α then 1 else 0) := by
  have hfn := w_fneg (y := y) fun hz => hy (by
    rw [show y = (Int.floor y : ℝ) by linarith [Int.floor_add_fract y],
      ← Int.cast_neg, Int.fract_intCast])
  have := Int.fract_nonneg y; have := Int.fract_lt_one y; have := Int.floor_add_fract y
  split_ifs <;> refine Int.floor_eq_iff.mpr ?_ <;> push_cast <;> constructor <;> linarith
private theorem w_qne {θ : ℝ} (hi : Irrational θ) {p q : ℤ} (hq : q ≠ 0) :
    (q : ℝ) * θ ≠ (p : ℝ) := fun h =>
  hi ⟨(p : ℚ) / q, by push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hq)]; linarith⟩
private theorem wp {θ : ℝ} (hirr : Irrational θ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ n : ℕ, 1 ≤ n ∧ a < Int.fract ((n : ℝ) * θ) ∧ Int.fract ((n : ℝ) * θ) < b := by
  set M := Nat.ceil (2 / (b - a)) + 1
  have hMp : (0 : ℝ) < M := by positivity
  have hsl : 1 / (M : ℝ) < (b - a) / 2 := (div_lt_iff₀ hMp).mpr (by
    have : 2 / (b - a) < M := (Nat.le_ceil _).trans_lt (by simp [M])
    linarith [(div_lt_iff₀ (sub_pos.mpr hab)).mp this])
  let g (k : ℕ) := Nat.floor ((M : ℝ) * Int.fract (((k + 1 : ℕ) : ℝ) * θ))
  have hgl : ∀ k, g k < M := fun k => (Nat.floor_lt (mul_nonneg hMp.le (Int.fract_nonneg _))).mpr
    (mul_lt_of_lt_one_right hMp (Int.fract_lt_one _))
  let bn : Fin (M + 1) → Fin M := fun k => ⟨g k.1, hgl k.1⟩
  have ⟨i, j, hij, hbe⟩ : ∃ i j : Fin (M + 1), i.1 < j.1 ∧ g i.1 = g j.1 := by
    by_contra h
    refine Nat.not_lt.mpr (Fintype.card_le_of_injective bn fun x y e => Fin.ext (by
      by_contra hn; have ev := congr_arg Fin.val e
      rcases lt_or_gt_of_ne hn with hl | hl
      exacts [h ⟨x, y, hl, ev⟩, h ⟨y, x, hl, ev.symm⟩])) (by simp)
  set fi := Int.fract (((i.1 + 1 : ℕ) : ℝ) * θ); set fj := Int.fract (((j.1 + 1 : ℕ) : ℝ) * θ)
  set d := j.1 - i.1; set δ := fj - fi
  have hdl : |δ| < (b - a) / 2 := (abs_lt.mpr (by
    have h1 : (g i.1 : ℝ) ≤ M * fi := Nat.floor_le (mul_nonneg hMp.le (Int.fract_nonneg _))
    have h2 : (M : ℝ) * fi < g i.1 + 1 := Nat.lt_floor_add_one _
    have h3 : (g i.1 : ℝ) ≤ M * fj := hbe ▸ Nat.floor_le (mul_nonneg hMp.le (Int.fract_nonneg _))
    have h4 : (M : ℝ) * fj < g i.1 + 1 := hbe ▸ Nat.lt_floor_add_one _
    constructor <;> linarith [(lt_div_iff₀ hMp).mpr (show (fj - fi) * M < 1 by linarith),
      (lt_div_iff₀ hMp).mpr (show (fi - fj) * M < 1 by linarith)])).trans hsl
  set z₀ : ℤ := Int.floor (((j.1 + 1 : ℕ) : ℝ) * θ) - Int.floor (((i.1 + 1 : ℕ) : ℝ) * θ)
  have hbase : (d : ℝ) * θ = z₀ + δ := by
    rw [show (d : ℝ) = ((j.1 + 1 : ℕ) : ℝ) - ((i.1 + 1 : ℕ) : ℝ) by
      simp [d, Nat.cast_sub hij.le], sub_mul]
    simp only [z₀, δ, fj, fi, Int.cast_sub]
    linarith [Int.floor_add_fract (((j.1 + 1 : ℕ) : ℝ) * θ),
      Int.floor_add_fract (((i.1 + 1 : ℕ) : ℝ) * θ)]
  have hδ0 : δ ≠ 0 := fun h0 => w_qne hirr (p := z₀) (q := d) (by omega) (by push_cast; linarith)
  have hhit : ∀ {c η : ℝ}, 0 ≤ c → 0 < η → η < (b - a) / 2 →
      ∃ t : ℕ, 1 ≤ t ∧ c < t * η ∧ (t : ℝ) * η < c + (b - a) := fun {c η} hc hη hηl => by
    refine ⟨Nat.floor (c / η) + 1, Nat.succ_pos _, ?_, ?_⟩ <;> push_cast
    · exact (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one _)
    · linarith [(le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg hc hη.le)), add_mul (↑⌊c / η⌋₊) 1 η]
  rcases lt_or_gt_of_ne hδ0 with hn | hp
  · rcases hhit (c := 1 - b) (η := -δ) (by linarith) (by linarith)
      (by rwa [abs_of_neg hn] at hdl) with ⟨t, ht, h1, h2⟩
    refine ⟨t * d, Nat.mul_pos ht (by omega), ?_⟩
    have hf : Int.fract (((t * d : ℕ) : ℝ) * θ) = 1 - t * -δ := by
      rw [show ((t * d : ℕ) : ℝ) * θ = ((t * z₀ - 1 : ℤ) : ℝ) + (1 - t * -δ) by
        push_cast; linear_combination (t : ℝ) * hbase, Int.fract_intCast_add]
      exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, 0, by simp⟩
    exact ⟨by linarith, by linarith⟩
  · rcases hhit (c := a) (η := δ) ha hp (by rwa [abs_of_pos hp] at hdl) with ⟨t, ht, h1, h2⟩
    refine ⟨t * d, Nat.mul_pos ht (by omega), ?_⟩
    have hf : Int.fract (((t * d : ℕ) : ℝ) * θ) = t * δ := by
      rw [show ((t * d : ℕ) : ℝ) * θ = ((t * z₀ : ℤ) : ℝ) + t * δ by
        push_cast; linear_combination (t : ℝ) * hbase, Int.fract_intCast_add]
      exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, 0, by simp⟩
    exact ⟨by linarith, by linarith⟩
private theorem wq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (hirr : Irrational θ) (m : ℕ) :
    factorComplexity (sturmianSeq θ) m = m + 1 := by
  let γ (k : ℕ) := Int.fract (-((k : ℝ) * θ))
  let cnt (α : ℝ) := ((Icc 1 m).filter fun k => γ k ≤ α).card
  have hcl : ∀ α, cnt α ≤ m := fun α => by simpa [cnt] using card_filter_le (Icc 1 m) _
  have hγp : ∀ {k}, 1 ≤ k → 0 < γ k := fun {k} hk => lt_of_le_of_ne (Int.fract_nonneg _) fun hz =>
    w_qne hirr (p := -Int.floor (-((k : ℝ) * θ))) (q := k) (by omega)
      (by push_cast; linarith [Int.floor_add_fract (-((k : ℝ) * θ))])
  have hγi : ∀ {a b}, γ a = γ b → a = b := fun {a b} he => by
    by_contra hn
    exact w_qne hirr (p := Int.floor (-((b : ℝ) * θ)) - Int.floor (-((a : ℝ) * θ)))
      (q := (a : ℤ) - b) (by omega) (by
        push_cast; linarith [Int.floor_add_fract (-((a : ℝ) * θ)),
          Int.floor_add_fract (-((b : ℝ) * θ)), he])
  have hss : ∀ {α β k}, k ∈ Icc 1 m → α < β → β = γ k → cnt α < cnt β := fun {α β k} hk hlt he =>
    card_lt_card ((ssubset_iff_of_subset fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1,
    (mem_filter.mp hl).2.trans hlt.le⟩).mpr ⟨k, mem_filter.mpr ⟨hk, he.symm.le⟩, fun h => hlt.not_ge
    (he ▸ (mem_filter.mp h).2)⟩)
  have hth : ∀ α, ∀ k ∈ Icc 1 m, γ k ≤ α ↔ cnt (γ k) ≤ cnt α := fun α k hk => ⟨fun h => card_le_card
    fun l hl => mem_filter.mpr ⟨(mem_filter.mp hl).1, (mem_filter.mp hl).2.trans h⟩, fun hc =>
    le_of_not_gt fun h => hc.not_gt (hss hk h rfl)⟩
  let rk : ℝ → Fin (m + 1) := fun α => ⟨cnt α, Nat.lt_succ_of_le (hcl α)⟩
  let wd : Fin (m + 1) → Fin m → ℕ := fun t j =>
    (Int.floor (((j.1 + 1 : ℕ) : ℝ) * θ) - Int.floor ((j.1 : ℝ) * θ) +
      (if cnt (γ (j.1 + 1)) ≤ t.1 then 1 else 0) -
      (if 1 ≤ j.1 ∧ cnt (γ j.1) ≤ t.1 then 1 else 0)).natAbs
  have hse : ∀ n, (fun j : Fin m => sturmianSeq θ (n + j.1)) =
      wd (rk (Int.fract (((n + 1 : ℕ) : ℝ) * θ))) := fun n => funext fun j => by
    set α := Int.fract (((n + 1 : ℕ) : ℝ) * θ)
    have hfl : ∀ k, Int.floor (((n + 1 + k : ℕ) : ℝ) * θ) = Int.floor (((n + 1 : ℕ) : ℝ) * θ) +
        Int.floor ((k : ℝ) * θ) + (if 1 ≤ k ∧ γ k ≤ α then 1 else 0) := fun k => by
      rw [show ((n + 1 + k : ℕ) : ℝ) * θ =
        (Int.floor (((n + 1 : ℕ) : ℝ) * θ) : ℝ) + (α + (k : ℝ) * θ) by
          have := Int.floor_add_fract (((n + 1 : ℕ) : ℝ) * θ)
          have : ((n + 1 + k : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + (k : ℝ) * θ := by
            push_cast; ring
          dsimp only [α]; linarith, Int.floor_intCast_add]
      by_cases hk : k = 0
      · subst hk
        have hf0 : Int.floor α = 0 := Int.floor_eq_iff.mpr
          ⟨by simpa using Int.fract_nonneg _, by simpa using Int.fract_lt_one _⟩
        simp [hf0]
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
        have := wo (α := α) (Int.fract_nonneg _) (Int.fract_lt_one _) (hγp hk1).ne'
        simp only [hk1, true_and, γ]; omega
    simp only [sturmianSeq, wd, rk]
    rw [show n + j.1 + 2 = n + 1 + (j.1 + 1) by omega,
      show n + j.1 + 1 = n + 1 + j.1 by omega, hfl (j.1 + 1), hfl j.1]
    have hj1 : 1 ≤ j.1 + 1 := Nat.succ_pos j.1; simp only [hj1, true_and]; congr 1
    have h1' := hth α (j.1 + 1) (mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩)
    have h2 : (1 ≤ j.1 ∧ γ j.1 ≤ α) ↔ 1 ≤ j.1 ∧ cnt (γ j.1) ≤ cnt α :=
      and_congr_right fun hj => hth α j.1 (mem_Icc.mpr ⟨hj, by omega⟩)
    rw [ite_congr (propext h1') (fun _ => rfl) (fun _ => rfl),
      ite_congr (propext h2) (fun _ => rfl) (fun _ => rfl)]; ring
  have hcp : ∀ {k}, k ∈ Icc 1 m → 1 ≤ cnt (γ k) := fun {k} hk =>
    card_pos.mpr ⟨k, mem_filter.mpr ⟨hk, le_rfl⟩⟩
  have hbij : ∀ r, 1 ≤ r → r ≤ m → ∃ k ∈ Icc 1 m, cnt (γ k) = r := fun r hr1 hrm => by
    have hm : ∀ x : Fin m, x.1 + 1 ∈ Icc 1 m := fun x => mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩
    let f : Fin m → Fin m := fun x =>
      ⟨cnt (γ (x.1 + 1)) - 1, by have := hcp (hm x); have := hcl (γ (x.1 + 1)); omega⟩
    have hfi : Function.Injective f := fun x y e => Fin.ext (by
      have hfv := congr_arg Fin.val e; dsimp only [f] at hfv
      have := hcp (hm x); have := hcp (hm y)
      have hc : cnt (γ (x.1 + 1)) = cnt (γ (y.1 + 1)) := by omega
      have := hγi (le_antisymm ((hth _ _ (hm x)).mpr hc.le) ((hth _ _ (hm y)).mpr hc.ge)); omega)
    rcases Finite.surjective_of_injective hfi ⟨r - 1, by omega⟩ with ⟨x, hx⟩
    have hfv := congr_arg Fin.val hx; dsimp only [f] at hfv; have := hcp (hm x)
    exact ⟨x.1 + 1, hm x, by omega⟩
  have hsurj : ∀ t : Fin (m + 1), ∃ n, rk (Int.fract (((n + 1 : ℕ) : ℝ) * θ)) = t := fun t => by
    have ⟨a, b, ha, hab, hb, hok⟩ : ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ ∀ α, a < α → α < b → cnt α = t.1
      := by
      by_cases ht0 : t.1 = 0
      · by_cases hm0 : m = 0
        · exact ⟨0, 1, le_rfl, zero_lt_one, le_rfl, fun _ _ _ => by subst hm0; rw [ht0]; simp [cnt]⟩
        · rcases hbij 1 le_rfl (by omega) with ⟨k, hk, hck⟩
          refine ⟨0, γ k, le_rfl, hγp (mem_Icc.mp hk).1, (Int.fract_lt_one _).le, fun α _ hβ => ?_⟩
          rw [ht0]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun l hl hle => by
            have := hcp hl; have : γ k ≤ γ l := le_of_not_gt fun h => by
              have := hss hk h rfl; omega
            linarith)
      · have hcm : ∀ {x y}, x ≤ y → cnt x ≤ cnt y := fun h => card_le_card fun _ hs =>
          mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.trans h⟩
        rcases hbij t.1 (by omega) (by omega) with ⟨ka, _, hca⟩
        by_cases htm : t.1 = m
        · exact ⟨γ ka, 1, Int.fract_nonneg _, Int.fract_lt_one _, le_rfl, fun α hα _ => by
            have := hcm hα.le; have := hcl α; omega⟩
        · rcases hbij (t.1 + 1) (by omega) (by omega) with ⟨kb, hkb, hcb⟩
          exact ⟨γ ka, γ kb, Int.fract_nonneg _, lt_of_not_ge fun h => by have := hcm h; omega,
            (Int.fract_lt_one _).le, fun α hα hβ => by
              have := hcm hα.le; have := hss hkb hβ rfl; omega⟩
    rcases wp hirr ha hab hb with ⟨n, hn, h1, h2⟩
    exact ⟨n - 1, Fin.ext (by
      change cnt (Int.fract (((n - 1 + 1 : ℕ) : ℝ) * θ)) = t.1
      rw [show n - 1 + 1 = n by omega]; exact hok _ h1 h2)⟩
  have hrng : Set.range (fun n (j : Fin m) => sturmianSeq θ (n + j.1)) = Set.range wd :=
    Set.ext fun w => ⟨fun ⟨n, e⟩ => ⟨_, (hse n).symm.trans e⟩,
      fun ⟨t, e⟩ => let ⟨n, hn⟩ := hsurj t; ⟨n, (hse n).trans ((congr_arg wd hn).trans e)⟩⟩
  have hwv : ∀ (t : Fin (m + 1)) (j : Fin m), (wd t j : ℤ) =
      Int.floor (((j.1 + 1 : ℕ) : ℝ) * θ) - Int.floor ((j.1 : ℝ) * θ) +
        (if cnt (γ (j.1 + 1)) ≤ t.1 then 1 else 0) -
        (if 1 ≤ j.1 ∧ cnt (γ j.1) ≤ t.1 then 1 else 0) := fun t j => by
    refine Int.natAbs_of_nonneg (le_of_not_gt fun hneg => ?_)
    have hs : 0 ≤ Int.floor (((j.1 + 1 : ℕ) : ℝ) * θ) - Int.floor ((j.1 : ℝ) * θ) := by
      rw [show ((j.1 + 1 : ℕ) : ℝ) * θ = j.1 * θ + θ by push_cast; ring]
      rcases wn h0 h1 (j.1 * θ) with h | h <;> omega
    rcases hsurj t with ⟨n, hn⟩
    set α := Int.fract (((n + 1 : ℕ) : ℝ) * θ)
    have hct : cnt α = t.1 := congr_arg Fin.val hn
    by_cases ha : cnt (γ (j.1 + 1)) ≤ t.1; · split_ifs at hneg <;> omega
    by_cases hb : 1 ≤ j.1 ∧ cnt (γ j.1) ≤ t.1
    swap; · simp only [ha, hb, ↓reduceIte] at hneg; omega
    simp only [ha, hb.1, hb.2, and_self, ↓reduceIte] at hneg
    have hfe : Int.floor (((j.1 + 1 : ℕ) : ℝ) * θ) = Int.floor ((j.1 : ℝ) * θ) := by omega
    have h1a : γ j.1 ≤ α := (hth α j.1 (mem_Icc.mpr ⟨hb.1, by omega⟩)).mpr (hct.symm ▸ hb.2)
    have h2a : α < γ (j.1 + 1) := lt_of_not_ge fun h =>
      ha (hct ▸ (hth α (j.1 + 1) (mem_Icc.mpr ⟨Nat.succ_pos _, by omega⟩)).mp h)
    have hcv : ∀ {k : ℕ}, 1 ≤ k → γ k = 1 - Int.fract ((k : ℝ) * θ) := fun {k} hk =>
      w_fneg fun hz => w_qne hirr (p := Int.floor ((k : ℝ) * θ)) (q := k) (by omega)
        (by push_cast; linarith [Int.floor_add_fract ((k : ℝ) * θ)])
    have hlt : γ j.1 < γ (j.1 + 1) := h1a.trans_lt h2a
    rw [hcv hb.1, hcv (Nat.succ_pos _)] at hlt
    have hA := Int.floor_add_fract (((j.1 + 1 : ℕ) : ℝ) * θ); rw [hfe] at hA
    have hB := Int.floor_add_fract ((j.1 : ℝ) * θ)
    have hC : ((j.1 + 1 : ℕ) : ℝ) * θ = j.1 * θ + θ := by push_cast; ring
    linarith
  have hpf : ∀ (t : Fin (m + 1)) k, 1 ≤ k → k ≤ m →
      ∑ j ∈ univ.filter (fun j : Fin m => j.1 < k), (wd t j : ℤ) =
        Int.floor ((k : ℝ) * θ) + (if cnt (γ k) ≤ t.1 then 1 else 0) := fun t k hk hkm => by
    induction k with
    | zero => omega
    | succ s ih =>
      have hsp : univ.filter (fun j : Fin m => j.1 < s + 1) =
          insert ⟨s, by omega⟩ (univ.filter fun j : Fin m => j.1 < s) := by
        ext j; simp [Fin.ext_iff]; omega
      rw [hsp, sum_insert (by simp), hwv]
      by_cases hs : s = 0
      · subst hs; simp
      · rw [ih (by omega) (by omega)]; simp [show 1 ≤ s by omega]; ring
  have hwi : Function.Injective wd := by
    have hlt : ∀ {a b : Fin (m + 1)}, a.1 < b.1 → wd a ≠ wd b := fun {a b} hab e => by
      rcases hbij b.1 (by omega) (by omega) with ⟨k, hk, hck⟩
      have h1 := hpf a k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
      have h2 := hpf b k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
      rw [e, hck] at h1; rw [hck] at h2; simp [show ¬ b.1 ≤ a.1 by omega] at h1 h2; omega
    exact fun a b e => Fin.ext (by
      by_contra hn; rcases lt_or_gt_of_ne hn with h | h; exacts [hlt h e, hlt h e.symm])
  simp [factorComplexity, hrng, Set.ncard_range_of_injective hwi]

/-- Irrational Sturmian words are binary, aperiodic, complexity `m + 1`, and `c < sqrt(log 2)`. -/
theorem sturmianSeq_aperiodic_complexity_and_lower {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1)
    (hirr : Irrational θ) :
    IsBinarySeq (sturmianSeq θ) ∧
      (¬ ∃ n₀ q : ℕ, 1 ≤ q ∧ ∀ n : ℕ, n₀ ≤ n →
        sturmianSeq θ (n + q) = sturmianSeq θ n) ∧
      (∀ m : ℕ, factorComplexity (sturmianSeq θ) m = m + 1) ∧
      ∀ c : ℝ, 0 < c → c < Real.sqrt (Real.log 2) →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          Real.exp (c * Real.sqrt (Real.log (N : ℝ))) ≤
            (maxAPLength (sturmianSeq θ) N : ℝ) := by
  have hst : ∀ n, (sturmianSeq θ n : ℤ) =
      Int.floor (((n + 2 : ℕ) : ℝ) * θ) - Int.floor (((n + 1 : ℕ) : ℝ) * θ) ∧
      (sturmianSeq θ n = 0 ∨ sturmianSeq θ n = 1) := fun n => by
    have hr : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    rcases wn h0 h1 (((n + 1 : ℕ) : ℝ) * θ) with h | h
    · have hv : sturmianSeq θ n = 0 := by unfold sturmianSeq; rw [hr, h]; rfl
      exact ⟨by rw [hv, hr, h]; rfl, Or.inl hv⟩
    · have hv : sturmianSeq θ n = 1 := by unfold sturmianSeq; rw [hr, h]; rfl
      exact ⟨by rw [hv, hr, h]; rfl, Or.inr hv⟩
  refine ⟨fun n => (hst n).2, ?_, wq h0 h1 hirr, fun c hc0 hc =>
    linearFactorComplexity_maxAPLength_lower (fun n => (hst n).2) zero_lt_one
      ⟨1, fun r hr => by rw [wq h0 h1 hirr, one_mul]; exact_mod_cast (by omega : r - 1 + 1 ≤ r)⟩
      c hc0 (by simpa using hc)⟩
  rintro ⟨n₀, q, hq, hper⟩
  set S := ∑ i ∈ range q, sturmianSeq θ (n₀ + i)
  have htel : ∀ k, ∑ i ∈ range k, (sturmianSeq θ (n₀ + i) : ℤ) =
      Int.floor (((n₀ + k + 1 : ℕ) : ℝ) * θ) - Int.floor (((n₀ + 1 : ℕ) : ℝ) * θ) := fun k => by
    induction k with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, ih, (hst _).1, show n₀ + t + 2 = n₀ + (t + 1) + 1 by omega]; ring
  have hms : ∀ M, ∑ i ∈ range (M * q), sturmianSeq θ (n₀ + i) = M * S := fun M => by
    induction M with
    | zero => simp
    | succ T ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.succ_mul]; congr 1
      refine sum_congr rfl fun i _ => ?_; clear ih
      induction T with
      | zero => simp
      | succ U ihU =>
        rw [show n₀ + ((U + 1) * q + i) = n₀ + (U * q + i) + q by ring, hper _ (by omega), ihU]
  have hdp : 0 < |(q : ℝ) * θ - S| := abs_pos.mpr (sub_ne_zero.mpr
    (by simpa using w_qne hirr (p := S) (q := q) (by omega)))
  set M := Nat.ceil (2 / |(q : ℝ) * θ - S|) + 1
  have hz : (M : ℝ) * S = ↑(Int.floor (↑(n₀ + M * q + 1) * θ)) - ↑(Int.floor (↑(n₀ + 1) * θ)) := by
    have := htel (M * q); rw [show ∑ i ∈ range (M * q), (sturmianSeq θ (n₀ + i) : ℤ) = ↑(M * S) by
      exact_mod_cast hms M] at this
    exact_mod_cast this
  have hbd : (M : ℝ) * |(q : ℝ) * θ - S| < 2 := by
    rw [← abs_of_pos (by positivity : (0 : ℝ) < M), ← abs_mul, abs_lt]
    have := Int.floor_le (((n₀ + M * q + 1 : ℕ) : ℝ) * θ)
    have := Int.lt_floor_add_one (((n₀ + M * q + 1 : ℕ) : ℝ) * θ)
    have := Int.floor_le (((n₀ + 1 : ℕ) : ℝ) * θ)
    have := Int.lt_floor_add_one (((n₀ + 1 : ℕ) : ℝ) * θ)
    have : ((n₀ + M * q + 1 : ℕ) : ℝ) * θ - ↑(n₀ + 1) * θ = M * (q * θ) := by push_cast; ring
    constructor <;> linarith
  have : 2 / |(q : ℝ) * θ - S| < M := (Nat.le_ceil _).trans_lt (by simp [M])
  linarith [(div_lt_iff₀ hdp).mp this]

/-- Complexity `C r^beta` forces `exp(c (log N)^(1/(beta + 1))) <= maxAPLength u N`. -/
theorem polyFactorComplexity_maxAPLength_lower {u : ℕ → ℕ} (hu : IsBinarySeq u) {C β : ℝ}
    (hC : 0 < C) (hβ : 1 ≤ β)
    (hcomp : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      (factorComplexity u (r - 1) : ℝ) ≤ C * (r : ℝ) ^ β) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * (Real.log (N : ℝ)) ^ (1 / (β + 1))) ≤ (maxAPLength u N : ℝ) := by
  rcases hcomp with ⟨r₀, hr₀⟩
  have hβ1 : 0 < β + 1 := by linarith
  set A := (C + 2) * (2 : ℝ) ^ (β + 1) * log 2
  have hA : 0 < A := by have := w_l2p; positivity
  set c := log 2 / A ^ (1 / (β + 1))
  let K (r : ℕ) := (Nat.floor (C * (r : ℝ) ^ β) + 1) * r + 1
  refine ⟨c, div_pos w_l2p (by positivity), 2 ^ K (max r₀ 2), fun N hN => ?_⟩
  rcases w_step (K := K) hN ⟨max (max r₀ 2) N, le_max_left _ _,
    ((Nat.lt_succ_of_le (le_max_right _ N)).trans_le ((Nat.le_mul_of_pos_left _
      (Nat.succ_pos _)).trans (Nat.le_succ _))).trans Nat.lt_two_pow_self⟩
    with ⟨r, hr, hge, _, h1, hlN⟩
  have hr2 : 2 ≤ r := (le_max_right _ _).trans hr
  have hap : 2 ^ r ≤ maxAPLength u N := (wm hu hr2 (Nat.cast_lt (α := ℝ).mp
    ((hr₀ r ((le_max_left _ _).trans hr)).trans_lt
      (by push_cast; exact Nat.lt_floor_add_one _)))).trans (we u hge)
  have hr1 : (1 : ℝ) ≤ ↑(r + 1) := by exact_mod_cast (by omega : 1 ≤ r + 1)
  have hKl : (K (r + 1) : ℝ) ≤ (C + 2) * (2 * (r : ℝ)) ^ (β + 1) := by
    have hf := Nat.floor_le (by positivity : 0 ≤ C * ((r + 1 : ℕ) : ℝ) ^ β)
    have hp1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ β := one_le_rpow hr1 (by linarith)
    refine ((show (K (r + 1) : ℝ) ≤ (C + 2) * ((r + 1 : ℕ) : ℝ) ^ (β + 1) by
      have hK : (K (r + 1) : ℝ) =
        ((⌊C * ((r + 1 : ℕ) : ℝ) ^ β⌋₊ : ℝ) + 1) * ((r + 1 : ℕ) : ℝ) + 1 := by simp [K]
      rw [hK, rpow_add_one (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (show (⌊C * ((r + 1 : ℕ) : ℝ) ^ β⌋₊ : ℝ) + 1 ≤
        C * ((r + 1 : ℕ) : ℝ) ^ β + ((r + 1 : ℕ) : ℝ) ^ β by linarith)
        (by positivity : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ)),
        one_le_mul_of_one_le_of_one_le hp1 hr1])).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
        (by push_cast; exact_mod_cast (by omega : r + 1 ≤ 2 * r)) hβ1.le) (by positivity))
  have hlA : log (N : ℝ) ≤ A * (r : ℝ) ^ (β + 1) := hlN.trans
    ((mul_le_mul_of_nonneg_right hKl w_l2p.le).trans_eq (by
      rw [mul_rpow zero_le_two (Nat.cast_nonneg r)]; simp only [A]; ring))
  have hrp := rpow_le_rpow (log_nonneg (by exact_mod_cast h1)) hlA (by positivity : 0 ≤ 1 / (β + 1))
  rw [mul_rpow hA.le (by positivity), ← rpow_mul (Nat.cast_nonneg r),
    mul_one_div_cancel hβ1.ne', rpow_one] at hrp
  refine ((exp_le_exp.mpr ?_).trans_eq (w_2r r)).trans (by exact_mod_cast hap)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hrp w_l2p.le]

/-- Uniform `exp(c sqrt(log N / log(log N)))` AP lower bound for all binary `u`. -/
theorem universal_maxAPLength_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ u : ℕ → ℕ, IsBinarySeq u → ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) ≤
        (maxAPLength u N : ℝ) := by
  have hpig : ∀ u, IsBinarySeq u → ∀ r, 4 ≤ r →
      2 ^ r ≤ maxAPLength u (2 ^ (r * (4 * r * (Nat.log 2 r + 1)) + 2)) := fun u hu r hr => by
    set t := 4 * r * (Nat.log 2 r + 1)
    have hll : Nat.log 2 r + 1 ≤ r := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_log_le_self 2 (by omega))
    have ht1 : t + 1 ≤ r ^ 4 := by
      have : t ≤ 4 * r ^ 2 := by simpa [t, sq, mul_assoc] using Nat.mul_le_mul_left (4 * r) hll
      have : 16 ≤ r ^ 2 := by simpa [sq] using Nat.mul_le_mul hr hr
      have : 5 * r ^ 2 ≤ r ^ 4 := by
        linarith [Nat.mul_le_mul_right (r ^ 2) (show 5 ≤ r ^ 2 by omega),
          show r ^ 2 * r ^ 2 = r ^ 4 by ring]
      omega
    have hlt : (t + 1) ^ (r - 1) < 2 ^ t := calc
      (t + 1) ^ (r - 1) ≤ (r ^ 4) ^ r := (Nat.pow_le_pow_left ht1 _).trans
        (Nat.pow_le_pow_right (by positivity) (by omega))
      _ = r ^ (4 * r) := (Nat.pow_mul _ _ _).symm
      _ < (2 ^ (Nat.log 2 r + 1)) ^ (4 * r) :=
        Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self one_lt_two r) (by omega)
      _ = 2 ^ t := by rw [← Nat.pow_mul]; congr 1; ring
    let vec : Finset (Fin t) → Fin (r - 1) → Fin (t + 1) := fun I j =>
      ⟨∑ i ∈ I, u (i.1 * r + j.1), Nat.lt_succ_of_le ((sum_le_sum (g := fun _ => 1) fun i _ => by
        rcases hu (i.1 * r + j.1) with h | h <;> omega).trans (by simpa using card_le_univ I))⟩
    have ⟨I, J, hIJ, hve⟩ : ∃ I J, I ≠ J ∧ vec I = vec J := by
      by_contra h
      have := Fintype.card_le_of_injective vec fun a b e => by
        by_contra hn; exact h ⟨a, b, hn, e⟩
      simp at this; omega
    have hmi : Function.Injective (fun i : Fin t => i.1 * r) := fun a b h =>
      Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) h)
    set A := (I \ J).image fun i : Fin t => i.1 * r
    set B := (J \ I).image fun i : Fin t => i.1 * r
    refine (disjointBlockSwitch_maxAPLength hu (by omega) (A := A) (B := B)
      ⟨disjoint_left.mpr fun _ hA hB => ?_, ?_, fun x hx => ?_, fun x hx y hy hxy => ?_,
       fun j hj => ?_⟩).2
    · rcases mem_image.mp hA with ⟨i, hi, rfl⟩; rcases mem_image.mp hB with ⟨i', hi', e⟩
      obtain rfl := hmi e.symm; exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hi').1
    · by_contra hc; simp only [not_le, Nat.lt_one_iff, Nat.add_eq_zero_iff, card_eq_zero,
        image_eq_empty, sdiff_eq_empty_iff_subset, A, B] at hc; exact hIJ (hc.1.antisymm hc.2)
    · rw [← image_union] at hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
      simpa [Nat.add_mul, mul_comm t] using Nat.mul_le_mul_right r i.2
    · rw [← image_union] at hx hy
      rcases mem_image.mp hx with ⟨i, _, rfl⟩; rcases mem_image.mp hy with ⟨j, _, rfl⟩
      rcases lt_or_gt_of_ne (fun e : i.1 = j.1 => hxy (by rw [e])) with h | h
      · exact Or.inl (by simpa [Nat.add_mul] using Nat.mul_le_mul_right r h)
      · exact Or.inr (by simpa [Nat.add_mul] using Nat.mul_le_mul_right r h)
    · rw [sum_image fun _ _ _ _ h => hmi h, sum_image fun _ _ _ _ h => hmi h]
      have hs : ∑ i ∈ I, u (i.1 * r + j) = ∑ i ∈ J, u (i.1 * r + j) :=
        congr_arg Fin.val (congr_fun hve ⟨j, by omega⟩)
      have h1 := sum_union (f := fun i : Fin t => u (i.1 * r + j)) (disjoint_sdiff_inter I J)
      have h2 := sum_union (f := fun i : Fin t => u (i.1 * r + j)) (disjoint_sdiff_inter J I)
      rw [sdiff_union_inter] at h1 h2; rw [inter_comm J I] at h2; omega
  set K₀ : ℕ := 1024
  refine ⟨1 / 8, by norm_num, 2 ^ K₀, fun u hu N hN => ?_⟩
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.one_le_two_pow.trans hN
  have hl2u : log 2 < 1 := by linarith [log_lt_sub_one_of_pos zero_lt_two (by norm_num)]
  have hlN : (512 : ℝ) ≤ log N := by
    have h1 : (K₀ : ℝ) * log 2 ≤ log N :=
      (log_pow 2 K₀).symm.trans_le (log_le_log (pow_pos zero_lt_two K₀) (by exact_mod_cast hN))
    rw [show (K₀ : ℝ) = 1024 by norm_num [K₀]] at h1
    linarith [w_l2]
  have hll5 : (5 : ℝ) ≤ log (log N) := (log_exp 5).symm.trans_le (log_le_log (exp_pos 5) (by
    have : exp 5 = exp 1 ^ 5 := by rw [← exp_nat_mul]; norm_num
    linarith [pow_le_pow_left₀ (exp_nonneg 1) w_e1 5]))
  have hllp : 0 < log (log N) := by linarith
  set x := √(log N / log (log N))
  set r := max 4 (Nat.floor (x / 3))
  have hr4 : 4 ≤ r := le_max_left _ _
  have hKl : r * (4 * r * (Nat.log 2 r + 1)) + 2 ≤ Nat.log 2 N := by
    by_cases hc : Nat.floor (x / 3) ≤ 4
    · rw [show r = 4 from max_eq_left hc, show Nat.log 2 4 = 2 from Nat.log_pow one_lt_two 2]
      have : K₀ ≤ Nat.log 2 N := Nat.le_log_of_pow_le one_lt_two hN; omega
    · have hre : r = ⌊x / 3⌋₊ := max_eq_right (by omega)
      have hrl : (r : ℝ) ≤ x / 3 := hre ▸ Nat.floor_le (by positivity)
      have hx2 : x ^ 2 = log N / log (log N) := sq_sqrt (by positivity)
      have hrl2 : (r : ℝ) ^ 2 ≤ x ^ 2 / 9 := by
        linarith [pow_le_pow_left₀ (Nat.cast_nonneg r) hrl 2]
      have hlrl : ((Nat.log 2 r + 1 : ℕ) : ℝ) ≤ 3 / 2 * log (log N) := by
        have h1 : (Nat.log 2 r : ℝ) * log 2 ≤ log r := (log_pow 2 _).symm.trans_le
          (log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega)))
        have h2 : 2 * log r ≤ log (log N) :=
          (show 2 * log (r : ℝ) = log ((r : ℝ) ^ 2) by rw [log_pow]; norm_num).trans_le
          (log_le_log (pow_pos (Nat.cast_pos.mpr (by omega)) 2)
            (by linarith [div_le_self (by linarith : (0 : ℝ) ≤ log N) (by linarith : 1 ≤ log (log
              N))]))
        push_cast; linarith [mul_le_mul_of_nonneg_left w_l2.le (Nat.cast_nonneg (Nat.log 2 r))]
      have h1 : 4 * (r : ℝ) ^ 2 * ↑(Nat.log 2 r + 1) ≤ 2 / 3 * log N :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hrl2 (by norm_num)) hlrl (by positivity)
          (by positivity)).trans_eq (by
          rw [show 4 * (x ^ 2 / 9) * (3 / 2 * log (log N)) = 2 / 3 * (x ^ 2 * log (log N)) by ring,
            hx2, div_mul_cancel₀ _ hllp.ne'])
      have h2 : log N < log N / log 2 :=
        (lt_div_iff₀ w_l2p).mpr (mul_lt_of_lt_one_right (by linarith) hl2u)
      have h3 : log N / log 2 - 1 < Nat.log 2 N := by
        have := log_lt_log hNp (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two N :
          (N : ℝ) < 2 ^ (Nat.log 2 N + 1))
        rw [log_pow, Nat.cast_add, Nat.cast_one] at this; linarith [(div_lt_iff₀ w_l2p).mpr this]
      exact_mod_cast (show ((r * (4 * r * (Nat.log 2 r + 1)) + 2 : ℕ) : ℝ) < Nat.log 2 N by
        rw [show ((r * (4 * r * (Nat.log 2 r + 1)) + 2 : ℕ) : ℝ) =
          4 * (r : ℝ) ^ 2 * ↑(Nat.log 2 r + 1) + 2 by push_cast; ring]; linarith).le
  have hap : 2 ^ r ≤ maxAPLength u N := (hpig u hu r hr4).trans (we u ((Nat.pow_le_pow_right
    zero_lt_two hKl).trans (Nat.pow_log_le_self 2 (lt_of_lt_of_le (Nat.two_pow_pos K₀) hN).ne')))
  have hrx : x / 4 ≤ r := by
    by_cases h16 : x < 16
    · have : (4 : ℝ) ≤ r := by exact_mod_cast hr4
      linarith
    linarith [Nat.lt_floor_add_one (x / 3),
      (Nat.cast_le.mpr (le_max_right 4 ⌊x / 3⌋₊) : (⌊x / 3⌋₊ : ℝ) ≤ r)]
  refine ((exp_le_exp.mpr ?_).trans_eq (w_2r r)).trans (by exact_mod_cast hap)
  linarith [mul_le_mul hrx w_l2.le (by positivity) (Nat.cast_nonneg r)]

end Deterministic

section
open Finset MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Matrix Topology
private theorem qY (k : ℕ) [k.AtLeastTwo] : (0 : ℝ) < OfNat.ofNat k:=Nat.cast_pos.2 (pos_of_gt
 Nat.AtLeastTwo.prop)
private theorem qr (k : ℕ) [k.AtLeastTwo] : (0 : ℝ) ≤ OfNat.ofNat k:=(qY k).le
private theorem q30 {r : ℕ} (hr : 4 ≤ r) : (0 : ℝ) < r:=by exact_mod_cast(by omega:0<r)
private theorem qX {q : ℕ} (i : Fin q) : 2 * i.1 < 2 * q:=by omega
private theorem qU {q : ℕ} (i : Fin q) : 2 * i.1 + 1 < 2 * q:=by omega
private theorem qV {q : ℕ} (b : Fin (2 * q)) : b.1 / 2 < q:=by omega
private theorem qv {S n : ℕ} (a : Fin S) (j : Fin n) : a.1 + j.1 < S + n:=by omega
private theorem qD {x y n : ℕ} (h : y ≤ x ∧ x < y + n) : x - y < n:=by omega
private theorem q28 (k : ℕ) [k.AtLeastTwo] : (1 : ℝ) ≤ OfNat.ofNat k:=Nat.one_le_cast.2 (le_of_lt
 Nat.AtLeastTwo.prop)
private theorem q58 : (-1 : ℝ) ≤ (-1 / 8 : ℝ):=by norm_num
private theorem q5Z : (1 / 6 : ℝ) ≤ (1 / 2 : ℝ):=by norm_num
private theorem q1W (P : Prop) [Decidable P] : |if P then (1 : ℝ) else 0| ≤ 1:=by
    split_ifs<;>norm_num
private theorem q0M (P : Prop) [Decidable P] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if P then x else 0:=by
 split_ifs<;>linarith
private theorem q7m (P : Prop) [Decidable P] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ if P then (0 : ℝ) else x:=by
 split_ifs<;>linarith
private theorem q5h {r : ℕ} (hr : 4 ≤ r) : (1 : ℝ) ≤ r:=Nat.one_le_cast.2 (by omega)
private theorem q2 {x y d : ℝ} (h : x ≤ y) (hr : 0 ≤ d - (y - x)) : 0 ≤ d:=by linarith
private theorem qa : (0 : ℝ) ≤ 1:=zero_le_one
private theorem qe : (0 : ℝ) ≤ 2:=zero_le_two
private theorem qK : (0 : ℝ) < 1:=zero_lt_one
private theorem qx : (0 : ℝ) < 2:=zero_lt_two
private theorem q0 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b:=mul_nonneg ha hb
private theorem q9 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b:=div_nonneg ha hb
private theorem q0w {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b:=add_nonneg ha hb
private theorem q5 (a : ℝ) : 0 ≤ a ^ 2:=sq_nonneg a
private theorem qj {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ a ^ n:=pow_nonneg ha n
private theorem qo (a : ℝ) : 0 ≤ |a| :=abs_nonneg a
private theorem qH {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b:=div_pos ha hb
private theorem qQ {a : ℝ} (ha : 0 < a) : 0 < a ^ 2:=sq_pos_of_pos ha
private theorem q7 {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : a * b ≤ a * c:=mul_le_mul_of_nonneg_left h
 ha
private theorem ql {a b c : ℝ} (h : b ≤ c) (ha : 0 ≤ a) : b * a ≤ c * a:=mul_le_mul_of_nonneg_right
    h ha
private theorem qi {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) : a * c ≤ b *
    d:= mul_le_mul h1 h2 hc hb
private theorem q07 {a b c : ℝ} (h : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c:=div_le_div_of_nonneg_right
    h hc
private theorem q1U {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (h : c ≤ b) : a / b ≤ a / c:=
 div_le_div_of_nonneg_left ha hc h
private theorem q2E {x y : ℝ} (h : x ≤ y) : 0 ≤ y - x:=sub_nonneg.2 h
private theorem q2c {x y : ℝ} (h : x < y) : 0 < y - x:=sub_pos.2 h
private theorem q4 {d : ℝ} (h : d = 0) : 0 ≤ d:=h.ge
private theorem qk {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b:=mul_pos ha hb
private theorem q0P {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < a ^ n:=pow_pos ha n
private theorem qt {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n:=pow_le_pow_left₀ ha h
    n
private theorem q0N (a b : ℝ) : |a + b| ≤ |a| + |b| :=abs_add_le a b
private theorem q3y (a b : ℝ) : |a - b| ≤ |a| + |b| :=abs_sub a b
private theorem q0u {a : ℝ} (h : 0 ≤ a) : |a| = a:=abs_of_nonneg h
private theorem q0y {a : ℝ} (h : 0 < a) : |a| = a:=abs_of_pos h
private theorem qz (a b : ℝ) : |a * b| = |a| * |b| :=abs_mul a b
private theorem q1Z {a b : ℝ} (ha : 0 < a) (h : a ≤ b) : 1 / b ≤ 1 / a:=one_div_le_one_div_of_le ha
    h
private theorem q1w {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : b * a ≤ a:=mul_le_of_le_one_left ha hb
private theorem q34 {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : a * b ≤ a:=mul_le_of_le_one_right ha hb
private theorem q2z {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ b * a:=le_mul_of_one_le_left ha hb
private theorem q1S {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b:=le_mul_of_one_le_right ha hb
private theorem qO (n : ℕ) : (0 : ℝ) ≤ n:=Nat.cast_nonneg n
private theorem qM {n : ℕ} (h : 0 < n) : (0 : ℝ) < n:=Nat.cast_pos.2 h
private theorem q16 {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ b:=Nat.cast_le.2 h
private theorem q22 {a b c : ℝ} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b:=le_div_iff₀ hc
private theorem q0L {a b c : ℝ} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c:=div_le_iff₀ hc
private theorem q2L {a b : ℝ} (hb : 0 < b) : a / b ≤ 1 ↔ a ≤ b:=div_le_one hb
private theorem qL {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∑ i ∈ s, f
    i:= sum_nonneg h
private theorem q0g {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f
    i:= prod_nonneg h
private theorem qu {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i
    ≤ ∑ i ∈ s, g i:=sum_le_sum h
private theorem q2J {ι : Type*} (f : ι → ℝ) (s : Finset ι) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| :=
 abs_sum_le_sum_abs f s
private theorem q10 : (0 : ℝ) ≤ 3:=qr 3
private theorem qZ : (0 : ℝ) ≤ 4:=qr 4
private theorem q1o : (0 : ℝ) ≤ 6:=qr 6
private theorem q18 : (0 : ℝ) ≤ 8:=qr 8
private theorem q3F : (0 : ℝ) ≤ 12:=qr 12
private theorem q12 : (0 : ℝ) ≤ 16:=qr 16
private theorem q0v : (0 : ℝ) < 4:=qY 4
private theorem q1t : (0 : ℝ) < 8:=qY 8
private theorem q2i : (0 : ℝ) < 16:=qY 16
private theorem q2m (k : ℕ) : 2 * k / 2 = k:=by omega
private theorem q2n (k : ℕ) : (2 * k + 1) / 2 = k:=by omega
private theorem q09 (a b c : ℝ) : a * (b / c) = a * b / c:=(mul_div_assoc a b c).symm
private theorem q0n (a b c : ℝ) : a / b * c = a * c / b:=div_mul_eq_mul_div a b c
private theorem q2t (a b c : ℝ) : a / (b / c) = a * c / b:=div_div_eq_mul_div a b c
private theorem q0T (a b c : ℝ) : a / b / c = a / (b * c):=div_div a b c
private theorem q03 {a : ℝ} (ha : a ≠ 0) (k : ℕ) : a ^ k ≠ 0:=pow_ne_zero k ha
private theorem q3B {a b c : ℝ} (hb : b ≠ 0) : c = a / b ↔ c * b = a:=eq_div_iff hb
private theorem q5X {a : ℝ} (h : a = -a) : a = 0:=by linarith
private theorem q1 {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c:=h1.trans h2
private theorem qh {a b : ℝ} (h : a = b) : a ≤ b:=h.le
private theorem q2C {a b c : ℝ} (h1 : a ≤ b) (h2 : b = c) : a ≤ c:=h2▸h1
private theorem q5e {a b c : ℝ} (h1 : a = b) (h2 : b ≤ c) : a ≤ c:=h1▸h2
private theorem q0f {a b c d : ℝ} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d:=add_le_add h1 h2
private theorem q1K {a : ℝ} {n : ℕ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : a ^ n ≤ 1:=pow_le_one₀ h0 h1
private theorem q1H {a : ℝ} {n : ℕ} (h : 1 ≤ a) : 1 ≤ a ^ n:=one_le_pow₀ h
private theorem q3E {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1:=mul_le_one₀ ha
    hb0 hb1
private theorem q1D {a : ℝ} {n m : ℕ} (ha : 1 ≤ a) (h : n ≤ m) : a ^ n ≤ a ^ m:=pow_le_pow_right₀ ha
    h
private theorem q4r {a b c d : ℝ} (hb : 0 < b) (hd : 0 < d) : a / b ≤ c / d ↔ a * d ≤ c * b:=
 div_le_div_iff₀ hb hd
private theorem q3A {a b c d : ℝ} (hc : 0 ≤ c) (h1 : a ≤ c) (hd : 0 < d) (h2 : d ≤ b) : a / b ≤ c /
 d:=div_le_div₀ hc h1 hd h2
private theorem q64 {a b : ℝ} (h : a ≤ b) (hb : 0 ≤ b) : a / b ≤ 1:=div_le_one_of_le₀ h hb
private theorem q1R {a : ℝ} (h : 0 ≤ a) : 0 ≤ 1 / a:=one_div_nonneg.2 h
private theorem q60 {a : ℝ} (h : 0 < a) : 0 < 1 / a:=one_div_pos.2 h
private theorem q3Z {a : ℝ} (h : 0 ≤ a) : 0 ≤ a⁻¹:=inv_nonneg.2 h
private theorem q5f {a : ℝ} (h : a ≤ 0) : 0 ≤ -a:=neg_nonneg.2 h
private theorem q41 {a : ℝ} (h : 0 ≤ a) : -a ≤ 0:=neg_nonpos.2 h
private theorem q1m {a b : ℝ} (h : -b ≤ a ∧ a ≤ b) : |a| ≤ b:=abs_le.2 h
private theorem q2p {a b : ℝ} (h : |a| ≤ b) : -b ≤ a ∧ a ≤ b:=abs_le.1 h
private theorem q1L (a : ℝ) : 0 ≤ a ^ 4:=by positivity
private theorem q5c {a : ℝ} (h : 0 < a) : 0 < a / 2:=half_pos h
private theorem q2D (a : ℝ) {b : ℝ} (hb : b ≠ 0) : b * (a / b) = a:=mul_div_cancel₀ a hb
private theorem q2f (a : ℝ) {b : ℝ} (hb : b ≠ 0) : a / b * b = a:=div_mul_cancel₀ a hb
private theorem qg (a : ℝ) : 0 ≤ Real.exp a:=exp_nonneg a
private theorem q1T (a : ℝ) : 0 < Real.exp a:=exp_pos a
private theorem qS {a b : ℝ} (h : a ≤ b) : Real.exp a ≤ Real.exp b:=exp_le_exp.2 h
private theorem qA (a : ℝ) : 0 ≤ √a:=sqrt_nonneg a
private theorem q17 {a : ℝ} (h : 0 < a) : 0 < √a:=sqrt_pos.2 h
private theorem q1M {a b : ℝ} (h : a ≤ b) : √a ≤ √b:=sqrt_le_sqrt h
private theorem q13 {a : ℝ} (h : 0 ≤ a) (b : ℝ) : 0 ≤ a ^ b:=rpow_nonneg h b
private theorem q0Y {a : ℝ} (h : 0 < a) (b : ℝ) : 0 < a ^ b:=rpow_pos_of_pos h b
private theorem q4q (a b : ℝ) : a / (1 / b) = a * b:=by rw[q2t,div_one]
private theorem qP (a : ℝ) : |a| ^ 2 = a ^ 2:=sq_abs a
private theorem q1v (a : ℝ) : |-a| = |a| :=abs_neg a
private theorem q2A (a b : ℝ) : |a / b| = |a| / |b| :=abs_div a b
private theorem q2X {a : ℝ} (h : 0 ≤ a) : ‖a‖ = a:=norm_of_nonneg h
private theorem q2s {a b c : ℝ} (h1 : a ≤ b) (h2 : 0 ≤ c) : a ≤ b + c:=by linarith
private theorem q0X {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) : a < c:=h1.trans_le h2
private theorem q3g : (0 : ℝ) ≤ 18:=qr 18
private theorem q3G : (0 : ℝ) ≤ 24:=qr 24
private theorem q40 : (0 : ℝ) ≤ 48:=qr 48
private theorem q3w : (0 : ℝ) ≤ 160:=qr 160
private theorem q3x : (0 : ℝ) ≤ 256:=qr 256
private theorem q5g : (0 : ℝ) < 32:=qY 32
private theorem q3U : (0 : ℝ) < 160:=qY 160
private theorem q0Q (n : ℕ) (c : ℝ) : ∑ _i : Fin n, c = (n : ℝ) * c:=by simp
private theorem q4o (n : ℕ) : ∑ _i : Fin n, (1 : ℝ) = (n : ℝ):=by simp
private theorem q7r {S A B C x y z : ℝ} (hS : S = A * B * C) (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    :
 S * (x / A * (y / B) * (z / C)) = x * y * z:=by subst hS;field_simp
private theorem q0E {ι : Type*} [Countable ι] {a b : ℝ} : MeasurableSet (Set.univ.pi fun _ : ι =>
 Set.Icc a b):= .univ_pi fun _=>measurableSet_Icc
private theorem q1a {ι : Type*} {a b : ℝ} : IsCompact (Set.univ.pi fun _ : ι => Set.Icc a b):=
 isCompact_univ_pi fun _=>isCompact_Icc
private theorem q0r {X : Type*} [MeasurableSpace X] {c : ℝ} {f : X → ℝ} (hf : Measurable f) :
 MeasurableSet {x | c < f x}:=measurableSet_lt measurable_const hf
private theorem q0K {X : Type*} [MeasurableSpace X] {f g : X → ℝ} (hf : Measurable f) (hg :
    Measurable
 g) : MeasurableSet {x | f x ≤ g x}:=measurableSet_le hf hg
private theorem q04 {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) : Measurable
    (fun
 x => |f x|):=hf.norm
private theorem q3f {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f) : Measurable
    (fun
 x => Real.exp (f x)):=continuous_exp.measurable.comp hf
private theorem q1e {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) : Continuous
    (fun
 x => Real.exp (f x)):=continuous_exp.comp hf
private theorem q0m {ι X : Type*} [Fintype ι] [MeasurableSpace X] {f : ι → X → ℝ} (hf : ∀ i ∈
 (Finset.univ : Finset ι), Measurable (f i)) : Measurable (fun x => ∑ i : ι, f i x):=measurable_sum
 _ hf
private theorem qW {ι X : Type*} [Fintype ι] [TopologicalSpace X] {f : ι → X → ℝ} (hf : ∀ i ∈
 (Finset.univ : Finset ι), Continuous (f i)) : Continuous (fun x => ∑ i : ι, f i x):=
 continuous_finsetSum _ hf
private theorem q0b {X : Type*} [MeasurableSpace X] {c : ℝ} {f : X → ℝ} (hf : Measurable f) :
 Measurable (fun x => c * f x):=hf.const_mul c
private theorem q02 {X : Type*} [TopologicalSpace X] {c : ℝ} {f : X → ℝ} (hf : Continuous f) :
 Continuous (fun x => c * f x):=continuous_const.mul hf
private theorem qI {ι : Type*} (j : ι) : Measurable (fun x : ι → ℝ => x j):=measurable_pi_apply j
private theorem q0G {ι : Type*} (j : ι) : Continuous (fun x : ι → ℝ => x j):=continuous_apply j
private theorem q0I {X : Type*} [MeasurableSpace X] {μ : Measure X} (r : ℝ) (f : X → ℝ) : (∫ x, r *
    f
 x ∂μ) = r * ∫ x, f x ∂μ:=integral_const_mul r f
private theorem q2N {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (hf : Integrable f
 μ) (hg : Integrable g μ) : (∫ x, f x + g x ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ:=integral_add hf hg
private theorem q21 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (hf : Integrable f
 μ) (hg : Integrable g μ) (h : f ≤ g) : (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ:=integral_mono hf hg h
private theorem q23 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} {s : Set X} (hf :
 IntegrableOn f s μ) (hg : IntegrableOn g s μ) (hs : MeasurableSet s) (h : ∀ x ∈ s, f x ≤ g x) : (∫
 x in s, f x ∂μ) ≤ ∫ x in s, g x ∂μ:=setIntegral_mono_on hf hg hs h
private theorem q2O {ι X : Type*} [MeasurableSpace X] {μ : Measure X} (s : Finset ι) {f : ι → X → ℝ}
 (hf : ∀ i ∈ s, Integrable (f i) μ) : (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ:=
 integral_finsetSum s hf
private theorem q2h {ι X : Type*} [MeasurableSpace X] {μ : Measure X} (s : Finset ι) {f : ι → X → ℝ}
 (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x => ∑ i ∈ s, f i x) μ:=integrable_finsetSum s
 hf
private theorem q3D {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν :
    Measure
 Y} [SFinite μ] [SFinite ν] (f : X × Y → ℝ) (hf : Integrable f (μ.prod ν)) : (∫ z, f z ∂μ.prod ν) =
 ∫ x, ∫ y, f (x, y) ∂ν ∂μ:=integral_prod f hf
private theorem qF {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ x ∈ s, f x = g x) : ∑ x ∈ s, f x
    =
 ∑ x ∈ s, g x:=sum_congr rfl h
private theorem q29 {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ x ∈ s, f x = g x) : ∏ x ∈ s, f x
    =
 ∏ x ∈ s, g x:=prod_congr rfl h
private theorem q0O {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ) : a * ∑ i ∈ s, f i = ∑ i ∈ s, a *
    f
 i:=mul_sum s f a
private theorem q2B {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ) : (∑ i ∈ s, f i) * a = ∑ i ∈ s, f
    i
 * a:=sum_mul s f a
private theorem q2M {ι : Type*} {s : Finset ι} {f g : ι → ℝ} : (∑ x ∈ s, (f x + g x)) = (∑ x ∈ s, f
    x)
 + ∑ x ∈ s, g x:=sum_add_distrib
private theorem q2g {ι : Type*} (s : Finset ι) (f : ι → ℝ) (a : ℝ) : (∑ i ∈ s, f i) / a = ∑ i ∈ s, f
    i
 / a:=sum_div s f a
private theorem q37 {ι : Type*} {s : Finset ι} {f g : ι → ℝ} : (∏ x ∈ s, f x * g x) = (∏ x ∈ s, f x)
    *
 ∏ x ∈ s, g x:=prod_mul_distrib
private theorem q2WE {ι : Type*} {s : Finset ι} {f g : ι → ENNReal} (h : ∀ i ∈ s, f i ≤ g i) :
 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
 induction s using Finset.cons_induction with | empty => simp | cons a t _ ih =>
  rw [prod_cons, prod_cons]; exact mul_le_mul' (h a (by simp)) (ih fun _ m => h _ (by simp [m]))
private theorem q2W {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
 (h1 : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
 induction s using Finset.cons_induction with | empty => simp | cons a t _ ih =>
  have m : ∀ i ∈ t, 0 ≤ f i := fun _ h => h0 _ (mem_cons_of_mem h); rw [prod_cons, prod_cons]
  exact mul_le_mul (h1 a (by simp)) (ih m fun _ h => h1 _ (mem_cons_of_mem h)) (prod_nonneg m)
   ((h0 a (by simp)).trans (h1 a (by simp)))
private theorem q0h (a b : ℝ) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n:=mul_pow a b n
private theorem q1f (a b : ℝ) (n : ℕ) : (a / b) ^ n = a ^ n / b ^ n:=div_pow a b n
private theorem q5b {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a:=div_le_self ha hb
private theorem q1l {x y z : ℝ} (hx : 1 ≤ x) (hyz : y ≤ z) : x ^ y ≤ x ^ z:=
 rpow_le_rpow_of_exponent_le hx hyz
private theorem q0d {x : ℝ} (h : 0 ≤ x) : √x ^ 2 = x:=sq_sqrt h
private theorem q1E {x : ℝ} (h : 0 ≤ x) : √(x ^ 2) = x:=sqrt_sq h
private theorem q00 (x y : ℝ) : Real.exp (x + y) = Real.exp x * Real.exp y:=exp_add x y
private theorem q1s (a : ℝ) : a * 0 = 0:=mul_zero a
private theorem q3K (a : ℝ) : 0 * a = 0:=zero_mul a
private theorem q0V (a : ℝ) : a * 1 = a:=mul_one a
private theorem q1k (a : ℝ) : 1 * a = a:=one_mul a
private theorem q0j (a b c : ℝ) : a * b * c = a * (b * c):=mul_assoc a b c
private theorem q67 (a b c : ℝ) : a / b / c = a / (b * c):=div_div a b c
private theorem q4s {a : ℝ} (h : a ≠ 0) : a / a = 1:=div_self h
private theorem q31 (a : ℝ) (n : ℕ) : (1 / a) ^ n = 1 / a ^ n:=one_div_pow a n
private theorem q1b {ι : Type*} (s : Finset ι) (f : ι → ℝ) : Real.exp (∑ i ∈ s, f i) = ∏ i ∈ s,
 Real.exp (f i):=exp_sum s f
private theorem q3Y (x y : ℝ) : Real.exp (x * y) = Real.exp x ^ y:=exp_mul x y
private theorem q42 {x : ℝ} (hx : 0 < x) (y z : ℝ) : x ^ (y + z) = x ^ y * x ^ z:=rpow_add hx y z
private theorem q2j {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) : x ^ (y * z) = (x ^ y) ^ z:=rpow_mul hx y z
private theorem q44 {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ s, f i = 0) : ∑ i ∈ s, f i =
    0:=
 sum_eq_zero h
private theorem q2b {ι : Type*} {s : Finset ι} {f : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) {a : ι} (ha : a ∈
 s) : f a ≤ ∑ i ∈ s, f i:=single_le_sum hf ha
private theorem q20 {n : ℕ} {f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ} (hf : Continuous f) {s : Set ((Fin n
    →
 ℝ) × (Fin n → ℝ))} (hs : IsCompact s) : IntegrableOn f s:=hf.continuousOn.integrableOn_compact hs
private theorem q3d {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ} (h : f =ᵐ[μ] g) :
    (∫
 x, f x ∂μ) = ∫ x, g x ∂μ:=integral_congr_ae h
private theorem q33 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : 0 ≤ f) : 0 ≤ ∫
 x, f x ∂μ:=integral_nonneg hf
private theorem q5d {X : Type*} [MeasurableSpace X] {μ : Measure X} (r : ℝ) (f : X → ℝ) : (∫ x, f x
    *
 r ∂μ) = (∫ x, f x ∂μ) * r:=integral_mul_const r f
private theorem q43 {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} (hs : MeasurableSet
    s)
 {f g : X → ℝ} (h : Set.EqOn f g s) : (∫ x in s, f x ∂μ) = ∫ x in s, g x ∂μ:=setIntegral_congr_fun
 hs h
private theorem q3i {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X} (hs : MeasurableSet
    s)
 {f : X → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x) : 0 ≤ ∫ x in s, f x ∂μ:=setIntegral_nonneg hs hf
private theorem q45 {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {s t : Set X} (hfi :
 IntegrableOn f t μ) (hf : 0 ≤ᵐ[μ.restrict t] f) (hst : s ≤ᵐ[μ] t) : (∫ x in s, f x ∂μ) ≤ ∫ x in t,
 f x ∂μ:=setIntegral_mono_set hfi hf hst
private theorem q32 (a b : ℂ) : ‖a * b‖ = ‖a‖ * ‖b‖:=norm_mul a b
private theorem q3X (a : ℂ) (n : ℕ) : ‖a ^ n‖ = ‖a‖ ^ n:=norm_pow a n
private theorem q3c (a b : ℂ) : ‖a / b‖ = ‖a‖ / ‖b‖:=norm_div a b
private theorem q3z {ι : Type*} (s : Finset ι) (f : ι → ℂ) : ‖∏ i ∈ s, f i‖ = ∏ i ∈ s, ‖f i‖:=
 norm_prod s f
private theorem q2K {ι : Type*} (s : Finset ι) (f : ι → ℂ) : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖:=
 norm_sum_le s f
private theorem q1r (a b : ℂ) : ‖a + b‖ ≤ ‖a‖ + ‖b‖:=norm_add_le a b
private theorem q5a (a b : ℂ) : ‖a - b‖ ≤ ‖a‖ + ‖b‖:=norm_sub_le a b
private theorem q2P (a b c : ℝ) : a * b / c = a * (b / c):=mul_div_assoc a b c
private theorem q1I (a b : ℝ) : a / b = a * b⁻¹:=div_eq_mul_inv a b
private theorem q35 (a b c : ℝ) : a * (b + c) = a * b + a * c:=mul_add a b c
private theorem q4z (a b : ℝ) : -a * b = -(a * b):=neg_mul a b
private theorem q2a (a : ℝ) (m n : ℕ) : a ^ (m * n) = (a ^ m) ^ n:=pow_mul a m n
private theorem q1g (x : ℝ) (n : ℕ) : Real.exp (n * x) = Real.exp x ^ n:=exp_nat_mul x n
private theorem q1x (a : ℝ) : 1 / a = a⁻¹:=one_div a
private theorem q1d (a : ℝ) : a ^ 2 = a * a:=sq a
private theorem q4v (a b c : ℝ) : a * b / c = a / c * b:=mul_div_right_comm a b c
private theorem q2Q (a b c : ℝ) : a * (b * c) = b * (a * c):=mul_left_comm a b c
private theorem q4y (b a : ℝ) : (-a) / b = -(a / b):=neg_div b a
private theorem q3I {ι : Type*} {s : Finset ι} (f : ι → ℝ) : (∑ x ∈ s, -f x) = -∑ x ∈ s, f x:=
 sum_neg_distrib f
private theorem q4n {α ι : Type*} [MeasurableSpace α] [Countable ι] {P : ι → α → Prop} (h : ∀ i,
 MeasurableSet {x | P i x}) : MeasurableSet {x | ∃ i, P i x}:=by
 rw[Set.ofPred_exists];exact .iUnion h
private theorem q7u {X : Type*} [MeasurableSpace X] (p : X → Prop) [d : DecidablePred p] (hp :
 MeasurableSet {x | p x}) : Measurable (fun x => @ite ℝ (p x) (d x) 1 0):= .ite hp measurable_const
 measurable_const
private theorem q2H {n : ℕ} (j : Fin n) : Continuous (fun ts : (Fin n → ℝ) × (Fin n → ℝ) => ts.1
    j):=
 (q0G j).comp continuous_fst
private theorem q2T {n : ℕ} (k : Fin n) : Continuous (fun ts : (Fin n → ℝ) × (Fin n → ℝ) => ts.2
    k):=
 (q0G k).comp continuous_snd
private theorem q5M {n : ℕ} : Measurable (fun ts : (Fin n → ℝ) × (Fin n → ℝ) => (∑ j, ts.1 j ^ 2) +
    ∑
 k, ts.2 k ^ 2):=by fun_prop
private noncomputable abbrev z1I:=Complex.I
private abbrev z1K (S : ℕ):=Fin S×Fin S×Bool
private noncomputable def qE (x : ℝ) : ℝ := |x - π * (round (x / π) : ℝ)|
private theorem q3R (x : ℝ) : 0 ≤ qE x:=qo _
private theorem z1a (x : ℝ) (k : ℤ) : qE x ≤ |x - π * k| :=by
 have f (m:ℤ):|x-π*m|= π* |x/π-m| :=by nth_rw 1 [←q2D x pi_ne_zero];rw[←mul_sub,qz,q0y pi_pos]
 rw[qE,f,f];refine q7 ?_ pi_pos.le;by_cases e:k=round (x/π); · rw[e]
 linarith[abs_sub_round (x/π),abs_sub_le (round (x/π):ℝ) (x/π) k,abs_sub_comm (round (x/π):ℝ) (x/π),
  (by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Ne.symm e)):(1:ℝ)≤|(round (x/π):ℝ)-k|)]
private theorem q5T (x : ℝ) : qE (-x) = qE x:=by
 have f y:qE (-y)≤qE y:=(z1a _ (-round (y/π))).trans_eq (by
  rw[qE,←q1v (y-_)];congr 1;push_cast;
   ring);exact le_antisymm (f x) (by simpa using f (-x))
private theorem q5n (x : ℝ) (k : ℤ) : qE (x + (k : ℝ) * π) = qE x:=by
 have f y (m:ℤ):qE (y+m*π)≤qE y:=(z1a _ (round (y/π)+m)).trans_eq (by rw[qE];congr 1;push_cast;ring)
 exact le_antisymm (f x k) (by simpa[add_assoc]using f (x+k*π) (-k))
private theorem q6Y (x : ℝ) : qE (x + π) = qE x:=by simpa using q5n x 1
private theorem q4f (x y : ℝ) : qE (x + y) ≤ qE x + qE y:=by
 refine(z1a _ (round (x/π)+round (y/π))).trans ((q0N _ _).trans' (le_of_eq ?_));congr 1;push_cast;
  ring
private theorem q4W (x y : ℝ) : qE (x - y) ≤ qE x + qE y:=by
  simpa[sub_eq_add_neg,q5T]using q4f x (-y)
private theorem q3o {x : ℝ} (hx : |x| ≤ π / 2) : qE x = |x| :=by
 refine le_antisymm (by simpa using z1a x 0) ?_;by_cases h:round (x/π)=0; · simp[qE,h]
 have e:=abs_sub_abs_le_abs_sub (π*round (x/π)) x;rw[qz,q0y pi_pos,abs_sub_comm,←qE]at e
 linarith[q1S pi_pos.le (by exact_mod_cast Int.one_le_abs h:(1:ℝ)≤|(round (x/π):ℝ)|)]
private theorem q1y : Continuous qE:=(LipschitzWith.of_dist_le_mul (K:=1) fun x y=>by
 have f u v:qE u-qE v≤|u-v| :=by
  linarith[add_sub_cancel v u▸q4f v (u-v),(by simpa using z1a (u-v) 0:qE (u-v)≤_)]
 rw[NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,abs_le]
 exact⟨by linarith[f y x,abs_sub_comm x y],f x y⟩).continuous
private theorem q5m (x : ℝ) : 2 / π * qE x ≤ |Real.sin x| :=by
 have h:qE x≤π/2:=by
  rw[qE];nth_rw 1 [←q2D x pi_ne_zero];rw[←mul_sub,qz,q0y pi_pos];linarith[q7 (abs_sub_round (x/π))
   pi_pos.le]
 simpa[qE,mul_comm π,sin_sub_int_mul_pi]using mul_abs_le_abs_sin h
private theorem z1s (x : ℝ) : |sin x - x| ≤ |x| ^ 3 / 6:=by
 wlog h:0≤x
 · rw[←q1v,show -(sin x-x)=sin (-x) - -x by rw[sin_neg];ring,←q1v x]
   exact this (-x) (by linarith)
 rcases eq_or_lt_of_le h with rfl | h; · simp
 rw[q0u h.le,abs_le];exact⟨by linarith[sin_gt_sub_cube h],by linarith[sin_le h.le,qj h.le 3]⟩
private theorem q4F {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 - x ^ 4 / 3 ≤ Real.sin x ^ 2:=by
 have a:|x| -|x|^ 3/6≤|sin x| :=by
  linarith[abs_sub_abs_le_abs_sub x (sin x),abs_sub_comm (sin x) x,z1s x]
 have c:|x|^ 3≤|x| :=by simpa[pow_succ']using q7 (q1K (qo x) hx (n:=2)) (qo x)
 have b:=qt (by linarith[qo x]) a 2;rw[qP,sub_sq,qP]at b
 rw[show 2* |x| *(|x|^ 3/6)=(|x|^ 2)^2/3 by ring,qP]at b;linarith[q5 (|x|^ 3/6)]
private theorem q3T {M : Type*} [CommMonoid M] (q : ℕ) (g : Fin (2 * q) → M) : ∏ b : Fin (2 * q), g
    b
 = ∏ i : Fin q, (g (Fin.mk (2 * i.1) (qX i)) * g (Fin.mk (2 * i.1 + 1) (qU i))):=by
 let e:Fin (2*q)≃Fin q×Bool:=⟨fun b=>(⟨b.1/2,qV b⟩,b.1%2==0),fun p=>⟨2*p.1.1+if p.2 then 0 else 1,by
  cases p.2<;>dsimp<;>omega⟩,fun b=>Fin.ext (by dsimp;by_cases h:b.1%2=0<;>simp[h]<;>omega),fun⟨i,
  c⟩=>by cases c<;>exact Prod.ext (Fin.ext (by dsimp;omega)) (by simp)⟩
 rw[Fintype.prod_equiv e g (g∘e.symm) fun _=>by simp,Fintype.prod_prod_type]
 exact prod_congr rfl fun _ _=>Fintype.prod_bool _
private theorem q56 {M : Type*} [AddCommMonoid M] (q : ℕ) (g : Fin (2 * q) → M) : ∑ b : Fin (2 * q),
    g
 b = ∑ i : Fin q, (g (Fin.mk (2 * i.1) (qX i)) + g (Fin.mk (2 * i.1 + 1) (qU
 i))):=Multiplicative.ofAdd.injective
 (by simpa[ofAdd_sum]using q3T q fun b=>Multiplicative.ofAdd (g b))
private theorem z1m {u : ℝ} (h : 0 ≤ u) {f g : ℝ → ℝ} (z : f 0 = 0) (d : ∀ x ∈ Set.Icc 0 u,
    HasDerivAt
 f (g x) x ∧ 0 ≤ g x) : 0 ≤ f u:=z▸monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u) (fun x m=>
 (d x m).1.continuousAt.continuousWithinAt) (fun x m=>(d x (interior_subset m)).1.hasDerivWithinAt)
 (fun x m=>(d x (interior_subset m)).2) ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h
private theorem q5U : π < 3.15:=by
 by_contra h;set x:=π/6;have b:x≤2/3:=by dsimp[x];linarith[pi_le_four]
 linarith[sin_gt_sub_cube (by positivity:0<x),(sin_pi_div_six:sin x=1/2),(by
   norm_num:(1/2:ℝ)<0.525-0.525^3/6),show x-x^3/6=0.525-0.525^3/6+(x-0.525)*(1-(x^2+0.525*x+
   0.525^2)/6)by ring,
  q0 (by dsimp[x];linarith:0≤x-0.525) (by
   linarith[sq_le_sq' (by dsimp[x];linarith[pi_pos]) b,
    (by norm_num:(0.525:ℝ)^2<1)]:0≤1-(x^2+0.525*x+0.525^2)/6)]
private theorem q4H {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) : Real.exp (-u - u ^ 2) ≤ 1 - u:=by
 rw[←le_log_iff_exp_le (by linarith)]
 linarith[z1m hu0 (f:=fun t=>log (1-t)+t+t^2) (by simp) fun x h=>⟨(((((hasDerivAt_id' x).const_sub
  1).log (by linarith[h.2])).add (hasDerivAt_id' x)).add (hasDerivAt_pow 2 x)).congr_deriv (by
  have:1-x≠0:=by linarith[h.2]
  push_cast;field_simp;ring:_=x*(1-2*x)/(1-x)),
  q9 (q0 h.1 (by linarith[h.2])) (by linarith[h.2])⟩]
private theorem q6p {u η : ℝ} (hη : 0 < η) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 - η) : -Real.log (1 - u) ≤ u /
 η:=by
 linarith[z1m hu0 (f:=fun t=>t/η+log (1-t)) (by simp) fun x h=>⟨((hasDerivAt_id' x).div_const η).add
  (((hasDerivAt_id' x).const_sub 1).log (by linarith[h.2])),by
   simpa[neg_div,←sub_eq_add_neg]using q2E (q1Z hη (by linarith[h.2]))⟩]
private theorem q6h {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3:=by
 have h:=Complex.exp_bound hz (n:=3) (by omega)
 simp[sum_range_succ,Nat.factorial]at h;norm_num at h;linarith[qj (norm_nonneg z) 3]
private theorem q47 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.exp x - 1 ≤ 2 * x:=by
 have h:=exp_bound (x:=x) (by rwa [q0u hx0]) (n:=1) (by omega);simp[q0u hx0]at h;linarith[(q2p h).2]
private theorem q2k : Real.exp 1 ≤ 3:=by
 have h:=exp_bound abs_one.le (n:=3) (by omega)
 simp[sum_range_succ,Nat.factorial]at h;norm_num at h;linarith[(q2p h).2]
private theorem q4G {ι : Type*} (s : Finset ι) (z : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ ≤ 1 / 2) (hsum : ∑ i
    ∈
 s, ‖z i‖ ^ 3 ≤ 1) : ∃ E : ℂ, ∏ i ∈ s, (1 - z i) = Complex.exp (-(∑ i ∈ s, z i) - (∑ i ∈ s, z i ^ 2)
 / 2) * (1 + E) ∧ ‖E‖ ≤ 2 * ∑ i ∈ s, ‖z i‖ ^ 3:=by
 have b1 {u:ℂ} (h:‖u‖≤1/2):‖(1-u)*Complex.exp (u+u^2/2)-1‖≤‖u‖^3:=by
  set r:=‖u‖;set w:=u+u^2/2;set p:=∑m∈range 4,w^m/m.factorial;have r0:0≤r:=norm_nonneg u
  have hw:‖w‖≤5/4*r:=(q1r _ _).trans (by rw[q3c,q3X,Complex.norm_ofNat,sq];linarith[ql h r0])
  have e:=Complex.exp_bound (x:=w) (by linarith) (n:=4) (by omega);norm_num[Nat.factorial]at e
  have f {a:ℂ} {d:ℝ} (g:‖a‖≤d) (c:ℂ):‖c+u*a‖≤‖c‖+d/2:=(q1r _ _).trans (by
    rw[q32];linarith[qi h g (norm_nonneg a) (by norm_num)])
  rw[show(1-u)*Complex.exp w-1=(1-u)*(Complex.exp w-p)-u^3*(1/3+u*(7/24+u*(1/4+u*(5/48+u*
   (1/48)))))by
   simp[p,w,sum_range_succ,Nat.factorial];ring]
  refine(q5a _ _).trans ?_;rw[q32,q32,q3X];have t1:‖1-u‖≤3/2:=(q5a 1 u).trans (by norm_num;linarith)
  have t2:‖Complex.exp w-p‖≤r^3/6:=e.trans (by
   linarith[qj r0 3,qt (norm_nonneg w) hw 4,show(5/4*r)^4=625/256*(r^3*r)by ring,q7 h (qj r0 3)])
  have t3:‖(1/3:ℂ)+u*(7/24+u*(1/4+u*(5/48+u*(1/48))))‖≤3/4:=(f (f (f (f (by
   norm_num:‖(1/48:ℂ)‖≤
    1/48) _) _) _) _).trans (by norm_num)
  exact(q0f (qi t1 t2 (norm_nonneg _) (by norm_num)) (q7 t3 (qj r0 3))).trans (by linarith)
 let w i:=(1-z i)*Complex.exp (z i+z i^2/2)-1;have sb:=qu fun i h=>b1 (hz i h);refine⟨(∏i∈s,(1+w
  i))-1, ?_,le_trans ?_ ((q47 (qL fun i _=>norm_nonneg _) (sb.trans hsum)).trans (q7 sb qe))⟩
 · rw[add_sub_cancel,show -(∑i∈s,z i)-(∑i∈s,z i^2)/2=∑i∈s,-(z i+z i^2/2)by
     simp[sum_div,sum_add_distrib];ring,
    Complex.exp_sum,←prod_mul_distrib]
   exact prod_congr rfl fun _ _=>by simp[w,mul_left_comm (Complex.exp _),←Complex.exp_add]
 change ‖(s.1.map _).prod-1‖≤exp (s.1.map _).sum-1
 induction s.1 using Multiset.induction_on with
 | empty=>simp
 | cons a m ih=>
   simp only[Multiset.map_cons,Multiset.prod_cons,Multiset.sum_cons,q00]
   refine((q1r ((1+w a)*((m.map fun i=>1+w i).prod-1)) (w a)).trans' (le_of_eq (congr_arg norm (by
     ring)))).trans ?_
   rw[q32];linarith[qi (by simpa using q1r 1 (w a):_≤1+‖w a‖) ih (norm_nonneg _) (by positivity),ql
    (add_one_le_exp ‖w a‖) (qg (m.map fun i=>‖w i‖).sum)]
private noncomputable def qf (ρ u : ℝ) : ℂ := ((1 - ρ : ℝ) : ℂ) + (ρ : ℂ) * Complex.exp (2 *
 Complex.I * (u : ℂ))
private theorem q1Y (ρ : ℝ) : Continuous (qf ρ):=by unfold qf;fun_prop
private theorem q3v (ρ u : ℝ) : qf ρ (-u) = starRingEnd ℂ (qf ρ u):=by
 simp only[qf,Complex.ofReal_neg,mul_neg,map_add,Complex.conj_ofReal,map_mul,←Complex.exp_conj,
  Complex.conj_I,map_ofNat,neg_mul]
private theorem q51 (ρ u : ℝ) : Complex.normSq (qf ρ u) = 1 - 4 * ρ * (1 - ρ) * Real.sin u ^ 2:=by
 rw[qf,show 2*z1I*u=↑(2*u)*z1I by push_cast;ring,Complex.exp_mul_I,
  ←Complex.ofReal_cos,←Complex.ofReal_sin,
  show((1-ρ:ℝ):ℂ)+ρ*(cos (2*u)+sin (2*u)*z1I)=↑(1-ρ+ρ*cos (2*u))+↑(ρ*sin (2*u))*z1I by
    push_cast;ring,
  Complex.normSq_add_mul_I,cos_two_mul,sin_two_mul,mul_pow,mul_pow,cos_sq'];ring
private theorem q2F (ρ u : ℝ) : ‖qf ρ u‖ ^ 2 = 1 - 4 * ρ * (1 - ρ) * Real.sin u ^ 2:=by
 rw[←Complex.normSq_eq_norm_sq,q51]
private theorem q24 (ρ : ℝ) : 4 * ρ * (1 - ρ) ≤ 1:=by linarith[q5 (1-2*ρ)]
private theorem q4M {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (u : ℝ) : ‖qf ρ u‖ ≤ 1:=(abs_le_of_sq_le_sq'
    (by
 rw[q2F];linarith[q0 (q0 (q0 qZ h0) (q2E h1)) (q5 (sin u))]) qa).2
private theorem q6H (ρ u : ℝ) : ‖qf ρ u‖ ≤ Real.exp (-(2 * ρ * (1 - ρ) * Real.sin u ^
 2)):=(abs_le_of_sq_le_sq' (by
 rw[q2F,←q1g,Nat.cast_ofNat,show 2* -(2*ρ*(1-ρ)*sin u^2)= -(4*ρ*(1-ρ)*sin u^2)by ring]
 linarith[add_one_le_exp (-(4*ρ*(1-ρ)*sin u^2))]) (qg _)).2
private theorem q49 {ρ u : ℝ} (_h0 : 0 ≤ ρ) (_h1 : ρ ≤ 1) (hu : |u| ≤ 1 / 2) : qf ρ u ≠ 0:=by
 intro h;have e:=q2F ρ u;rw[h,norm_zero]at e
 linarith[qi (q24 ρ) ((sq_le_sq.2 abs_sin_le_abs).trans (by
   linarith[sq_le_sq' (by linarith[(q2p hu).1]) (q2p hu).2]:u^2≤1/4)) (q5 _) qa]
private noncomputable def qs (ρ u : ℝ) : ℂ := (Real.sin u : ℂ) * Complex.exp (Complex.I * (u : ℂ)) /
 qf ρ u
private theorem q48 (u : ℝ) : Complex.exp (2 * Complex.I * (u : ℂ)) - 1 = 2 * Complex.I * (Real.sin
    u
 : ℂ) * Complex.exp (Complex.I * (u : ℂ)):=by
 rw[show 2*z1I*u=↑u*z1I+↑u*z1I by ring,mul_comm z1I,
  Complex.exp_add,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]
 linear_combination(by exact_mod_cast cos_sq_add_sin_sq u:(cos u:ℂ)^2+sin u^2=1)-sin u^2*
  Complex.I_sq
private theorem q5S {ρ p u : ℝ} (hg : qf p u ≠ 0) : qf ρ u / qf p u = 1 + 2 * Complex.I * ((ρ - p :
    ℝ)
 : ℂ) * qs p u:=by
 rw[qs,div_eq_iff hg,show qf ρ u=qf p u+(ρ-p)*(Complex.exp (2*z1I*u)-1)by
  simp[qf];ring,q48];push_cast;field_simp
private theorem q78 {ρ u v : ℝ} (hu : qf ρ u ≠ 0) (hv : qf ρ v ≠ 0) : qf ρ (u + v) / (qf ρ u * qf ρ
    v)
 = 1 - ((4 * ρ * (1 - ρ) : ℝ) : ℂ) * qs ρ u * qs ρ v:=by
 have m:=mul_ne_zero hu hv
 rw[qs,qs,div_eq_iff m,sub_mul,one_mul,mul_assoc ((4*ρ*(1-ρ):ℝ):ℂ),div_mul_div_comm,←mul_div_assoc,
  div_mul_cancel₀ _ m,show qf ρ (u+v)=qf ρ u*qf ρ v+(ρ:ℂ)*(1-ρ)*(Complex.exp (2*z1I*u)-1)*
  (Complex.exp (2*z1I*v)-1)by simp[qf,mul_add,Complex.exp_add];ring,q48,q48,
  show((4*ρ*(1-ρ):ℝ):ℂ)=4*ρ*(1-ρ)by push_cast;ring]
 linear_combination 4*(ρ:ℂ)*(1-ρ)*sin u*sin v*Complex.exp (z1I*u)*Complex.exp (z1I*v)*Complex.I_sq
private theorem z1p (r u : ℝ) : (qs r u).re = sin u * cos u / (1 - 4 * r * (1 - r) * sin u ^ 2) ∧
    (qs
 r u).im = (1 - 2 * r) * sin u ^ 2 / (1 - 4 * r * (1 - r) * sin u ^ 2):=by
 set D:=1-4*r*(1-r)*sin u^2
 rw[qs,div_eq_mul_inv,Complex.inv_def,q51,show 1-4*r*(1-r)*sin u^2=D from rfl,←mul_assoc,←q3v,qf,
  mul_add,mul_left_comm _ (r:ℂ),mul_assoc (sin u:ℂ) _ (Complex.exp _),←Complex.exp_add,show z1I*u+2*
  z1I*(-u:ℝ)=z1I*(-u:ℝ)by push_cast;ring]
 simp_rw[mul_comm z1I,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,cos_neg,sin_neg]
 simp only[Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
  Complex.ofReal_im,Complex.I_re,Complex.I_im,div_eq_mul_inv];constructor<;>ring
private theorem q6X (ρ u : ℝ) : (qs ρ (-u)).re = -(qs ρ u).re:=by
 simp[(z1p ρ (-u)).1,(z1p ρ u).1,neg_div]
private theorem q6W (ρ u : ℝ) : (qs ρ (-u)).im = (qs ρ u).im:=by simp[(z1p ρ (-u)).2,(z1p ρ u).2]
private theorem q3n {ρ u : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hu : |u| ≤ 1 / 2) : |(qs ρ u).re - u| ≤ 3 *
 |u| ^ 3 ∧ |(qs ρ u).im - (1 - 2 * ρ) * u ^ 2| ≤ 2 * u ^ 4 ∧ |(qs ρ u).re| ≤ 2 * |u| ∧ |(qs ρ u).im|
 ≤ 2 * u ^ 2 ∧ ‖qs ρ u‖ ≤ 3 * |u| :=by
 set k:=4*ρ*(1-ρ);set D:=1-k*sin u^2;set x:=(qs ρ u).re;set y:=(qs ρ u).im;have k0:0≤k:=q0 (q0 qZ
  h0) (q2E h1);have u2:u^2≤1/4:=by linarith[sq_le_sq' (by linarith[(q2p hu).1]) (q2p hu).2]
 have s:k*sin u^2≤u^2:=(qi (q24 ρ) (sq_le_sq.2 abs_sin_le_abs) (q5 _) qa).trans_eq (q1k _)
 have d:0<D:=by linarith
 have m:|1-2*ρ|≤ 1:=q1m ⟨by linarith,by linarith⟩;have e:|u|^ 3=|u| *u^2:=by rw[←qP];ring
 have r:|x-u|≤ 3* |u|^ 3:=by
  rw[show x=_ from(z1p ρ u).1,show sin u*cos u/D-u=((sin (2*u)-2*u)/2+u*(k*sin u^2))/D by
   rw[sin_two_mul];field_simp;ring,q2A,q0y d,q0L d]
  have a:=z1s (2*u);rw[qz,q0y qx]at a;refine(q0N _ _).trans ?_;rw[q2A,q0y qx,qz,q0u (q0 k0 (q5 _))]
  linarith[e,q7 s (qo u),qj (qo u) 3,q7 (by linarith:3/4≤D) (by positivity:0≤3* |u|^ 3)]
 have i:|y-(1-2*ρ)*u^2|≤ 2*u^4:=by
  rw[show y=_ from(z1p ρ u).2,show(1-2*ρ)*sin u^2/D-(1-2*ρ)*u^2=(1-2*ρ)*(sin u^2-u^2+u^2*(k*sin
   u^2))/D by field_simp;ring,
   q2A,qz,q0y d,q0L d]
  refine(qi m ((q0N _ _).trans (q0f (q1m ⟨by linarith[q4F (hu.trans (by norm_num))],
   by linarith[q1L u,sq_le_sq.2 (abs_sin_le_abs (x:=u))]⟩:_≤u^4/3)
   (by rw[q0u (q0 (q5 u) (q0 k0 (q5 _)))];linarith[q7 s (q5 u)]:_≤u^4))) (qo _) qa).trans ?_
  linarith[q1L u,q7 (by linarith:3/4≤D) (q0 qe (q1L u))]
 have v:|x|≤ 2* |u| :=by linarith[e,sub_add_cancel x u▸q0N (x-u) u,ql u2 (qo u),qo u]
 have w:|y|≤ 2*u^2:=by
  have c:=sub_add_cancel y ((1-2*ρ)*u^2)▸q0N (y-(1-2*ρ)*u^2) _;rw[qz,q0u (q5 u)]at c;linarith[ql u2
   (q5 u),ql m (q5 u),q5 u]
 exact⟨r,i,v,w,(Complex.norm_le_abs_re_add_abs_im _).trans (by
   linarith[show u^2≤|u|/ 2 by rw[←qP,sq];linarith[ql hu (qo u)]])⟩
private noncomputable def q0i (p θ : ℝ) : ℝ := (1 - p) * Real.exp (-θ * p) + p * Real.exp (θ * (1 -
 p))
private noncomputable def qG (p θ : ℝ) : ℝ := p * Real.exp (θ * (1 - p)) / q0i p θ
private theorem z1g {p : ℝ} (a : 0 < p) (b : p < 1) (t : ℝ) : 0 < q0i p t:=add_pos (qk (q2c b) (q1T
 _)) (qk a (q1T _))
private theorem q2u {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) : 0 < qG p θ ∧ qG p θ < 1 ∧ (1 - p)
    *
 Real.exp (-θ * p) = q0i p θ * (1 - qG p θ) ∧ p * Real.exp (θ * (1 - p)) = q0i p θ * qG p θ:=by
 have m:=z1g hp0 hp1 θ;have e:p*exp (θ*(1-p))=q0i p θ*qG p θ:=(q2D _ m.ne').symm
 exact⟨qH (by positivity) m,(div_lt_one m).2 (by rw[q0i];linarith[qk (q2c hp1) (q1T (-θ*p))]),by
   rw[mul_sub,mul_one,←e,q0i];ring,e⟩
private theorem z1d {p : ℝ} (a : 0 < p) (b : p < 1) (t : ℝ) : HasDerivAt (fun s => log (q0i p s))
    (qG
 p t - p) t ∧ HasDerivAt (qG p) (qG p t * (1 - qG p t)) t:=by
 have m:=(z1g a b t).ne';obtain⟨_,_,u,v⟩:=q2u a b t
 have d:=((hasDerivAt_mul_const (1-p)).exp.const_mul p).congr_deriv (by
  ring:_=p*(1-p)*exp (t*
   (1-p)))
 have e:HasDerivAt (q0i p) (q0i p t*(qG p t-p)) t:=((((hasDerivAt_id' t).neg.mul_const
  p).exp.const_mul (1-p)).add d).congr_deriv (by linear_combination(1-p)*v-p*u)
 exact⟨(e.log m).congr_deriv (mul_div_cancel_left₀ _ m),(d.div e m).congr_deriv (by
   rw[div_eq_iff (q03 m 2)];linear_combination q0i p t*(1-qG p t)*v)⟩
private theorem z1b {f d : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (d s) s) (z : f 0 = 0) {c : ℝ} (k : ℕ) (b
    :
 ∀ s, |d s| ≤ |s| ^ k / c) (t : ℝ) :
 |f t|≤|t|^ (k+1)/(c*(k+1)):=by
 wlog h:0≤t generalizing f d t
 · simpa using this (f:=fun s=>f (-s)) (d:=fun s=> -d (-s)) (fun s=>((hf (-s)).comp s
    (hasDerivAt_neg s)).congr_deriv (by ring)) (by simpa) (fun s=>by simpa using b (-s)) (-t) (by
     linarith)
 have p (r:ℝ) (hr:|r|= 1):=z1m h (f:=fun s=>s^(k+1)/(c*(k+1))-r*f s) (by simp[z]) fun s m=>
  ⟨(((hasDerivAt_pow (k+1) s).div_const _).congr_deriv (by
    rw[Nat.add_sub_cancel,Nat.cast_succ,mul_comm _ (s^k),mul_div_mul_right _ _ (by
     positivity)])).sub
    ((hf s).const_mul r),by
    have:=q7 (b s) (qo r);rw[←qz,hr,q1k,q0u m.1]at this;linarith[le_abs_self (r*d s)]⟩
 rw[q0u h,abs_le];exact⟨by linarith[p (-1) (by norm_num)],by linarith[p 1 (by norm_num)]⟩
private theorem q3P {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (θ : ℝ) : |qG p θ - p - p * (1 - p) * θ| ≤ θ
    ^
 2 / 8 ∧ |Real.log (q0i p θ) - p * (1 - p) / 2 * θ ^ 2| ≤ |θ| ^ 3 / 24 ∧ |Real.log (q0i p (2 * θ) /
 q0i p θ ^ 2) - p * (1 - p) * θ ^ 2| ≤ |θ| ^ 3 ∧ |4 * qG p θ * (1 - qG p θ) - 4 * p * (1 - p) - 4 *
 (1 - 2 * p) * p * (1 - p) * θ| ≤ θ ^ 2:=by
 set k:=p*(1-p);have D:=z1d hp0 hp1;have z:qG p 0=p:=by simp[qG,q0i]
 have m (x:ℝ) (a:0<x) (b:x<1):|1-2*x|≤ 1:=q1m ⟨by linarith,by linarith⟩
 have g s:|qG p s*(1-qG p s)|≤ 1/4:=by
  obtain⟨a,b,_⟩:=q2u hp0 hp1 s;rw[q0u (q0 a.le (q2E b.le))];linarith[q24 (qG p s)]
 have v t:|qG p t*(1-qG p t)-k|≤|t|/ 4:=(z1b (fun s=>(((D s).2.mul ((D s).2.const_sub
  1)).congr_deriv (by ring:_=qG p s*(1-qG p s)*(1-2*qG p s))).sub_const _) (by simp[z,k]) (c:=4) 0
  (fun s=>by
  obtain⟨a,b,_⟩:=q2u hp0 hp1 s;rw[qz,pow_zero]
  linarith[qi (g s) (m _ a b) (qo _) (by norm_num)]) t).trans_eq (by norm_num)
 have w t:|qG p t-p-k*t|≤ t^2/8:=(z1b (fun s=>((D s).2.sub_const p).sub (((hasDerivAt_id'
  s).const_mul k).congr_deriv (q0V k))) (by simp[z]) 1 (fun s=>by simpa using v s) t).trans_eq (by
   norm_num[qP])
 have l t:|log (q0i p t)-k/2*t^2|≤|t|^ 3/24:=(z1b (fun s=>(D s).1.sub (((hasDerivAt_pow 2
  s).const_mul _).congr_deriv (by push_cast;ring:_=k*s))) (by simp[q0i]) 2 (fun s=>by
   simpa[qP]using w s) t).trans_eq (by norm_num);refine⟨w θ,l θ, ?_, ?_⟩
 · have a:=l (2*θ);rw[qz,q0y qx]at a
   rw[log_div (z1g hp0 hp1 _).ne' (qQ (z1g hp0 hp1 θ)).ne',log_pow,Nat.cast_ofNat]
   refine((q3y (log (q0i p (2*θ))-k/2*(2*θ)^2) (2*(log (q0i p θ)-k/2*θ^2))).trans' (le_of_eq
    (congr_arg abs (by ring)))).trans ?_;rw[qz,q0y qx];linarith[l θ,qj (qo θ) 3]
 · set u:=qG p θ-p
   have r:|u|≤|θ|/ 4:=(z1b (fun s=>(D s).2.sub_const p) (by simp[z]) (c:=4) 0 (fun s=>by
     simpa using g s) θ).trans_eq (by norm_num)
   refine((q3y (4*(1-2*p)*(u-k*θ)) (4*u^2)).trans' (le_of_eq (congr_arg abs (by
    dsimp[u,k];
     ring)))).trans ?_
   rw[qz,qz,q0y q0v,q0u (q0 qZ (q5 u))];linarith[qi (m p hp0 hp1) (w θ) (qo _) qa,q5 θ,show u^2≤
    θ^2/16 by simpa[qP,q1f,(by norm_num:(4:ℝ)^2=16)]using qt (qo u) r 2]
private noncomputable def qw (S n x : ℕ) : ℝ := (((Finset.univ.filter fun a : Fin S => a.1 ≤ x ∧ x <
 a.1 + n).card : ℕ) : ℝ) / (S : ℝ)
private noncomputable def q1j (S n j : ℕ) : ℝ := (∑ a : Fin S, qw S n (a.1 + j)) / (S : ℝ)
private noncomputable def q8 (S : ℕ) (d : ℤ) : ℝ := if d.natAbs < S then ((S - d.natAbs : ℕ) : ℝ) /
 ((S : ℝ) ^ 2) else 0
private noncomputable def q0t (S n : ℕ) : ℝ := ∑ x : Fin (S + n), qw S n x.1 ^ 2
private theorem q25 {S : ℕ} (hS : 0 < S) (n x : ℕ) : 0 ≤ qw S n x ∧ qw S n x ≤ 1:=⟨q9 (qO _) (qO _),
 (q2L (qM hS)).2 (by exact_mod_cast(card_filter_le _ _).trans (by simp))⟩
private theorem q4l {S : ℕ} (hS : 0 < S) (n j : ℕ) : 0 ≤ q1j S n j ∧ q1j S n j ≤ 1:=⟨q9 (qL fun _
    _=>
 (q25 hS n _).1) (qO S),(q2L (qM hS)).2 ((qu fun _ _=>(q25 hS n _).2).trans_eq (q4o S))⟩
private theorem q3r (S : ℕ) (d : ℤ) : (((Finset.univ.filter fun ab : Fin S × Fin S => (ab.2.1 : ℤ) -
 (ab.1.1 : ℤ) = d).card : ℕ) : ℝ) / ((S : ℝ) ^ 2) = q8 S d:=by
 wlog hd:0≤d generalizing d
 · rw[show q8 S d=q8 S (-d)by simp[q8],←this (-d) (by omega)];congr 2
   exact card_bij' (fun p _=>p.swap) (fun p _=>p.swap) (by simp;omega) (by simp;omega) (fun _ _=>
    rfl) fun _ _=>rfl
 rw[q8];split_ifs with h
 · rw[←card_range (S-d.natAbs)];congr 2
   exact card_bij' (fun p _=>p.1.1) (fun m g=>(⟨m,by simp at g;omega⟩,⟨m+d.natAbs,by
    simp at g;
     omega⟩)) (by simp;omega) (by simp;omega) (fun _ g=>Prod.ext rfl (Fin.ext (by
     simp at g;dsimp;omega))) fun _ _=>rfl
 · rw[card_eq_zero.2 (filter_eq_empty_iff.2 fun _ _ _=>by omega)];simp
private theorem q0a (S : ℕ) (d : ℤ) : 0 ≤ q8 S d:=by rw[q8];split_ifs<;>positivity
private theorem q2Z {S : ℕ} (hS : 0 < S) (d : ℤ) : q8 S d ≤ 1 / (S : ℝ):=by
 rw[q8];split_ifs;swap; · positivity
 rw[sq,q4r (by positivity) (qM hS),q1k];exact ql (q16 (Nat.sub_le _ _)) (qO S)
private theorem q2S {S : ℕ} (hS : 0 < S) : ∑ d ∈ Finset.Icc (-(S : ℤ) + 1) ((S : ℤ) - 1), q8 S d =
 1:=by
 simp_rw[←q3r,←q2g];rw[div_eq_one_iff_eq (q03 (qM hS).ne' 2)]
 have h:∑d∈Icc (-(S:ℤ)+1) (S-1),(univ.filter fun p:Fin S×Fin S=>(p.2.1:ℤ)-p.1.1=d).card=S^2:=by
  rw[←card_biUnion fun _ _ _ _ e=>disjoint_filter.2 fun _ _ a b=>e (a.symm.trans b),show(Icc
   (-(S:ℤ)+1) (S-1)).biUnion _=univ from eq_univ_iff_forall.2 fun⟨a,b⟩=>mem_biUnion.2 ⟨(b.1:ℤ)-a.1,
   mem_Icc.2 ⟨by omega,by omega⟩,by simp⟩];simp[sq]
 exact_mod_cast h
private theorem z1w {M : Type*} [CommMonoid M] {S n : ℕ} (a : Fin S) (g : Fin (S + n) → Fin n → M) :
 (∏ x, if h : a.1 ≤ x.1 ∧ x.1 < a.1 + n then g x ⟨x.1 - a.1, qD h⟩ else 1) = ∏ j, g ⟨a.1 + j.1, qv a
 j⟩ j:=by
 rw[←prod_subset (filter_subset (fun x:Fin (S+n)=>a.1≤x.1∧x.1<a.1+n) univ) fun _ _ h=>dif_neg fun
  m=>h (by simp[m])]
 exact(prod_bij' (fun j _=>⟨a.1+j.1,qv a j⟩) (fun x h=>⟨x.1-a.1,qD (mem_filter.1 h).2⟩) (fun _ _=>by
  simp) (fun _ _=>by simp) (fun _ _=>Fin.ext (by dsimp;omega)) (fun _ h=>Fin.ext (by
   simp at h;dsimp;omega)) fun _ _=>by
  rw[dif_pos (by dsimp;omega)];exact congr_arg _ (Fin.ext (by dsimp;omega))).symm
private theorem z1r {S n : ℕ} (a : Fin S) (g : Fin (S + n) → Fin n → ℝ) : (∑ x, if h : a.1 ≤ x.1 ∧
    x.1
 < a.1 + n then g x ⟨x.1 - a.1, qD h⟩ else 0) = ∑ j, g ⟨a.1 + j.1, qv a j⟩ j:=
 Multiplicative.ofAdd.injective (by
  simpa[ofAdd_sum,apply_dite Multiplicative.ofAdd] using
   z1w a fun x j=>Multiplicative.ofAdd (g x j))
private theorem q4c {S : ℕ} (_hS : 0 < S) (n : ℕ) : q0t S n = ∑ j : Fin n, q1j S n j.1 ∧ q0t S n = ∑
    j
 : Fin n, ∑ k : Fin n, q8 S ((j.1 : ℤ) - (k.1 : ℤ)):=by
 have r (a:Fin S) (g:Fin (S+n)→ℝ):∑x,(if a.1≤x.1∧x.1<a.1+n then g x else 0)=∑j:Fin n,g ⟨a.1+j.1,qv a
  j⟩:=z1r a fun x _=>g x;refine⟨?_, ?_⟩
 · simp only[q1j,←q2g,q0t];rw[sum_comm];simp_rw[←r _ fun x=>qw S n x.1];rw[sum_comm,q2g]
   exact qF fun _ _=>by simp[←sum_filter,qw];ring
 · simp_rw[←q3r,q0t,qw,q1f,←q2g];congr 1
   have c (a b:Fin S) (j:Fin n):(if b.1≤a.1+j.1∧a.1+j.1<b.1+n then(1:ℝ)else 0)=∑k:Fin n,
    if(b.1:ℤ)-a.1=j.1-k.1 then 1 else 0:=by
    split_ifs with h
    · exact((sum_eq_single ⟨a.1+j.1-b.1,qD h⟩ (fun _ _ e=>if_neg fun _=>e (Fin.ext (by
       dsimp;
        omega))) (by simp)).trans (if_pos (by dsimp;omega))).symm
    · exact(q44 fun _ _=>if_neg (by omega)).symm
   simp_rw[card_eq_sum_ones,Nat.cast_sum,Nat.cast_one,sum_filter,sq,sum_mul,mul_sum,ite_mul,one_mul,
    zero_mul];rw[sum_comm];simp_rw[sum_comm (s:=univ (α:=Fin (S+n))),r,c];rw[qF fun _ _=>sum_comm,
    sum_comm]
   exact qF fun j _=>(qF fun _ _=>sum_comm).trans (sum_comm.trans (qF fun k _=>by
    rw[←Fintype.sum_prod_type fun p:Fin S×Fin S=>if(p.2.1:ℤ)-p.1.1=j.1-k.1 then(1:ℝ)else 0,
     ←sum_filter]))
private theorem q4X {S : ℕ} (hS : 0 < S) (n : ℕ) : 0 ≤ q0t S n ∧ q0t S n ≤ (n : ℝ):=by
 rw[(q4c hS n).1];exact⟨qL fun _ _=>(q4l hS n _).1,(qu fun _ _=>(q4l hS n _).2).trans_eq (q4o n)⟩
private theorem q38 {b : ℝ} (hb : 0 < b) (k : ℕ) : Integrable fun x : ℝ => x ^ k * Real.exp (-b * x
    ^
 2):=by
 have p:IntegrableOn (fun x:ℝ=>x^k*exp (-b*x^2)) (Set.Ioi 0):=(integrable_rpow_mul_exp_neg_mul_sq hb
  (s:=k) (by linarith[qO k])).integrableOn.congr_fun (fun _ _=>by simp) measurableSet_Ioi
 have m:=((Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
  (Homeomorph.neg ℝ).measurableEmbedding).2 p
 rw[show Neg.neg ⁻¹' Set.Ioi (0:ℝ)=Set.Iio 0 by ext;simp]at m
 rw[←integrableOn_univ,←Set.Iio_union_Ici (a:=(0:ℝ)),integrableOn_union,
  integrableOn_Ici_iff_integrableOn_Ioi]
 exact⟨⟨(by fun_prop:Continuous _).aestronglyMeasurable.restrict,m.2.congr' (ae_of_all _ fun _=>by
   simp[abs_exp])⟩,p⟩
private theorem q4a {b : ℝ} (hb : 0 < b) : (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = 1 / (2 * b) *
 √(π / b) ∧ (∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2)) = 3 / (4 * b ^ 2) * √(π / b) ∧ (∫ x : ℝ, x ^ 6
 * Real.exp (-b * x ^ 2)) = 15 / (8 * b ^ 3) * √(π / b):=by
 have:=(q17 pi_pos).ne';have:=hb.ne'
 have f (m:ℕ):∫x,x^(2*m)*exp (-b*x^2)=Gamma (m+1/2)/(√π*b^m)*√(π/b):=by
  let g x:=x^(2*m)*exp (-b*x^2)
  rw[←integral_add_compl measurableSet_Ioi (q38 hb (2*m)),Set.compl_Ioi,show ∫x in Set.Iic 0,g x=∫x
   in Set.Ioi 0,g x by
   simpa using(integral_comp_neg_Ioi 0 g).symm.trans (q43 measurableSet_Ioi fun _ _=>by
     dsimp[g];rw[neg_sq,Even.neg_pow ⟨m,by omega⟩]),
   ←two_mul,←q0I]
  refine(q43 measurableSet_Ioi fun x (h:0<x)=> ?_).trans (((integral_comp_rpow_Ioi_of_pos (g:=fun
   t=>t^((m:ℝ)+1/2-1)*exp (-(b*t))) qx).trans (integral_rpow_mul_exp_neg_mul_Ioi (by positivity)
   hb)).trans ?_)
  · have:=h.ne';dsimp[g,smul_eq_mul];rw[←q2j h.le,show(2:ℝ)-1=1 by ring,rpow_one,
     show(2:ℝ)*(m+1/2-1)=(2*m:ℕ)-1 by push_cast;ring,rpow_sub h,rpow_one,
     rpow_natCast,rpow_two,←neg_mul];field_simp
  · rw[q1x,inv_rpow hb.le,rpow_add hb,rpow_natCast,←sqrt_eq_rpow,sqrt_div pi_pos.le];field_simp
 have g1:=Gamma_add_one (s:=1/2) (by norm_num);have g2:=Gamma_add_one (s:=3/2) (by norm_num)
 have g3:=Gamma_add_one (s:=5/2) (by norm_num);rw[Gamma_one_half_eq]at g1;norm_num1 at g1 g2 g3
 exact⟨(f 1).trans (by norm_num1;rw[g1];field_simp),(f 2).trans (by
   norm_num1;rw[g2,g1];field_simp;ring),(f 3).trans (by norm_num1;rw[g3,g2,g1];field_simp;ring)⟩
private theorem q50 {b : ℝ} (hb : 0 < b) (c : ℝ) : ∫ x : ℝ, Real.exp (-b * x ^ 2 + c * x) = Real.exp
 (c ^ 2 / (4 * b)) * √(π / b):=by
 simp_rw[show ∀ x,-b*x^2+c*x=c^2/(4*b)+ -b*(x-c/(2*b))^2 from fun _=>by field_simp;ring,q00]
 rw[q0I,integral_sub_right_eq_self fun u=>exp (-b*u^2),integral_gaussian]
private theorem q6E : ∫ x : ℝ, (1 / √(2 * π)) * Real.exp (-(x ^ 2 / 2)) = 1:=by
 rw[q0I,show(fun x:ℝ=>exp (-(x^2/2)))=fun x=>exp (-(1/2)*x^2)by
  ext;congr 1;ring,integral_gaussian,show π/(1/2)=2*π by ring,one_div_mul_cancel (by positivity)]
private theorem q5K {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) : (∫ x in {x : ℝ | u < |x|}, Real.exp (-b *
    x
 ^ 2)) ≤ 2 * Real.exp (-b * u ^ 2) * √(π / b):=by
 have g:=integrable_exp_neg_mul_sq hb;let f x:=exp (-b*x^2);have i:=(g.comp_sub_right u).const_mul
  (f u)
 have h:∫x in Set.Ioi u,f x≤f u*√(π/b):=(q23 g.integrableOn i.integrableOn measurableSet_Ioi fun x
  (m:u<x)=>by
  dsimp[f];rw[←q00];exact qS (by linarith[q0 (q0 hb.le hu) (q2E m.le)])).trans
  ((setIntegral_le_integral i (ae_of_all _ fun _=>by dsimp[f];positivity)).trans_eq (by
    rw[q0I,integral_sub_right_eq_self f,integral_gaussian]))
 have c:=integral_comp_neg_Iic (-u) f;rw[neg_neg]at c;simp only[f,neg_sq]at c
 rw[show {x | u< |x|}=Set.Ioi u∪Set.Iio (-u)by ext;simp[lt_abs,lt_neg],
  setIntegral_union (s:=Set.Ioi u) (t:=Set.Iio (-u)) (Set.disjoint_left.2 fun _ (a:u<_) (d:_< -u)=>
   by linarith) measurableSet_Iio g.integrableOn g.integrableOn,Measure.restrict_congr_set
   Iio_ae_eq_Iic]
 dsimp only[f]at h;linarith
private def q05 (c : Bool) : ℤ:=if c then 1 else 0
private def qB (c : Bool) : ℤ:=if c then 1 else -1
private noncomputable def q0z (q B : ℕ) (r : Fin B → ℝ) (v : Fin (2 * q) × Fin B → Bool):=∏z,if v z
 then r z.2 else 1-r z.2
private def q3b (q S n : ℕ) (a b : Fin q → Fin S) (o : Fin q → Bool) (v : Fin (2 * q) × Fin (S + n)
 → Bool):=∀ j,∑i,qB (o i)*(q05 (v (⟨2*i.1,qX i⟩,⟨(a i).1+j.1,qv _ j⟩))-q05 (v (⟨2*i.1+1,qU i⟩,⟨(b
 i).1+j.1,qv _ j⟩)))=0
private instance q7A (q S n : ℕ) (α β : Fin q → Fin S) (τ : Fin q → Bool) (v : Fin (2 * q) × Fin (S
 + n) → Bool) : Decidable (q3b q S n α β τ v) := Fintype.decidableForallFintype
private noncomputable def q15 (q S n : ℕ) (v : Fin (2 * q) × Fin (S + n) → Bool) : ℝ:=∑c : Fin q→z1K
 S,if q3b q S n (fun i=>(c i).1) (fun i=>(c i).2.1) (fun i=>(c i).2.2) v then 1 else 0
private noncomputable def q1Q (q S n : ℕ) (ρ : Fin (S + n) → ℝ) : ℝ := ∑ v : Fin (2 * q) × Fin (S +
 n) → Bool, q0z q (S + n) ρ v * q15 q S n v
private noncomputable def q2e (q S n : ℕ) (ρ : Fin (S + n) → ℝ) : ℝ := ∑ v : Fin (2 * q) × Fin (S +
 n) → Bool, q0z q (S + n) ρ v * (q15 q S n v) ^ 2
private theorem q6f {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {u : ℕ
    →
 Ω → ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu_meas : ∀ m : ℕ, Measurable (u m)) (hu_indep :
 iIndepFun u μ) (hu_dist : ∀ m : ℕ, μ {ω | u m ω = 0} = ENNReal.ofReal (1 - p) ∧ μ {ω | u m ω = 1} =
 ENNReal.ofReal p) (q S n : ℕ) (hB : 0 < S + n) (γ : ℝ) (hm1_pos : 0 < q1Q q S n (fun x => qG p (γ *
 qw S n x.1))) :
 let B := S + n
 let M1 := (∏ x : Fin B, q0i p (γ * qw S n x.1)) ^ (2 * q)
 let M2 := (∏ x : Fin B, q0i p (2 * (γ * qw S n x.1))) ^ (2 * q)
 let ρ1 : Fin B → ℝ := fun x => qG p (γ * qw S n x.1)
 let ρ2 : Fin B → ℝ := fun x => qG p (2 * (γ * qw S n x.1))
 μ {ω | ¬ ∃ (α β : Fin q → Fin S) (τ : Fin q → Bool), ∀ j : Fin n, ∑ i : Fin q, (if τ i then (1 : ℤ)
 else -1) * ((u (2 * i.1 * B + (α i).1 + j.1) ω : ℤ) - (u ((2 * i.1 + 1) * B + (β i).1 + j.1) ω :
 ℤ)) = 0} ≤ ENNReal.ofReal ((M2 / M1 ^ 2) * q2e q S n ρ2 / (q1Q q S n ρ1) ^ 2 - 1):=by
 intro B M1 M2 ρ1 ρ2;let _:=hB;let d (z:Fin (2*q)×Fin B):=z.1.1*B+z.2.1;let P:=q0z q B fun _=>p;let
  Q:=q15 q S n;let E z (c:Bool):Set Ω:={ω | u (d z) ω=if c then 1 else 0};let G:= ⋂ z,E z false∪E z
  true;have gc:μ Gᶜ=0:=by
  rw[Set.compl_iInter];refine measure_iUnion_null fun z=> ?_;have m c:MeasurableSet (E z c):=hu_meas
   _ (measurableSet_singleton _);refine(prob_compl_eq_zero_iff ((m _).union (m _))).2 ?_
  rw[measure_union (Set.disjoint_left.2 fun _ a b=>by simp[E]at a b;omega) (m _)]
  simp only[E,Bool.false_eq_true,↓reduceIte]
  rw[(hu_dist _).1,(hu_dist _).2,←ENNReal.ofReal_add (by linarith) hp0.le,sub_add_cancel,
   ENNReal.ofReal_one]
 have nn v:0≤P v:=q0g fun _ _=>by split_ifs<;>linarith
 refine((measure_mono (t:=Gᶜ∪ ⋃ v∈univ.filter (Q · =0),⋂ z,E z (v z)) fun ω hω=> ?_).trans
  (measure_union_le _ _)).trans (le_trans (b:= .ofReal (∑v with Q v=0,P v)) ?_
  (ENNReal.ofReal_le_ofReal ?_))
 · by_cases h:ω∈G;swap; · exact .inl h
   have b z:(u (d z) ω:ℤ)=q05 (u (d z) ω==1):=by
    rcases Set.mem_iInter.1 h z with e | e<;>simp[E]at e<;>simp[e,q05]
   exact .inr (Set.mem_iUnion₂.2 ⟨fun z=>u (d z) ω==1,mem_filter.2 ⟨mem_univ _,q44 fun c _=>if_neg
    fun g=>hω ⟨_,_,_,fun j=>by
    convert g j using 2 with i;simp only[qB,add_assoc]
    rw[b (⟨2*i.1,qX i⟩,⟨_,qv (c i).1 j⟩),b (⟨2*i.1+1,qU i⟩,⟨_,qv (c i).2.1 j⟩)]⟩⟩,
    Set.mem_iInter.2 fun z=>by rcases Set.mem_iInter.1 h z with e | e<;>simp[E]at e ⊢<;>simp[e]⟩)
 · rw[gc,zero_add,ENNReal.ofReal_sum_of_nonneg fun v _=>nn v]
   refine(measure_biUnion_finset_le _ _).trans_eq (sum_congr rfl fun v _=> ?_)
   dsimp only[P];rw[(hu_indep.precomp fun _ _ h=>finProdFinEquiv.injective (Fin.ext (by
     simpa[finProdFinEquiv,d,mul_comm,add_comm]using h))).meas_iInter (s:=fun z=>E z (v z)) fun _=>
     ⟨{_},measurableSet_singleton _,rfl⟩,q0z,ENNReal.ofReal_prod_of_nonneg fun _ _=>by
      split_ifs<;>linarith]
   exact prod_congr rfl fun z _=>by cases v z;exacts[(hu_dist _).1,(hu_dist _).2]
 let Y (v:Fin (2*q)×Fin B→Bool):=Q v*∏z,exp (γ*qw S n z.2.1*if v z then 1-p else -p);let g (k:ℕ)
  (x:Fin B):=(k:ℝ)*(γ*qw S n x.1)
 have ek k:∑v,P v*Y v^k=(∏x,q0i p (g k x))^(2*q)*∑v,q0z q B (fun x=>qG p (g k x)) v*Q v^k:=by
   rw[mul_sum];refine qF fun v _=> ?_;dsimp only[Y];rw[mul_pow,←mul_assoc,←mul_assoc,mul_right_comm
    (P v)]
   congr 1;dsimp only[P];rw[q0z,q0z,show(∏x,q0i p (g k x))^(2*q)=∏z:Fin (2*q)×Fin B,q0i p (g k
    z.2)by simp[Fintype.prod_prod_type],←prod_pow,←q37,←q37];exact q29 fun z _=>by
    obtain⟨_,_,a,b⟩:=q2u hp0 hp1 (g k z.2)
    cases v z;exacts[by
      simpa[g,←q1g,mul_assoc,mul_neg,neg_mul]using a,by simpa[g,←q1g,mul_assoc]using b]
 have:=(q0P (prod_pos fun _ _=>z1g hp0 hp1 _) _:0<M1).ne';have:=hm1_pos.ne'
 set Z:=M1*q1Q q S n ρ1
 rw[show M2/M1^2*q2e q S n ρ2/q1Q q S n ρ1^2-1=(M2*q2e q S n ρ2-Z^2)/Z^2 by
   rw[sub_div,q4s (by positivity)];dsimp[Z];field_simp,q22 (by positivity),sum_mul]
 refine((qu fun v h=>(by simp[Y,(mem_filter.1 h).2]:_≤P v*(Y v-Z)^2)).trans
  (sum_le_univ_sum_of_nonneg fun v=>q0 (nn v) (q5 _))).trans_eq ?_
 simp_rw[show ∀ v,P v*(Y v-Z)^2=P v*Y v^2-2*Z*(P v*Y v^1)+Z^2*P v from fun _=>by ring]
 rw[sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,ek 2,ek 1,show ∑v,P v=1 by
   simpa[P,q0z]using(Fintype.prod_sum fun(_:Fin (2*q)×Fin B) (c:Bool)=>if c then p else 1-p).symm]
 simp[Z,M1,M2,q1Q,q2e,ρ1,ρ2,Q,g];ring
private theorem q6y {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {q S n : ℕ} (hq : 0 < q) (hS : 0 < S) :
 let kp := 4 * p * (1 - p)
 let γ := (1 - 2 * p) / (kp * (q : ℝ))
 let M1 := (∏ x : Fin (S + n), q0i p (γ * qw S n x.1)) ^ (2 * q)
 let M2 := (∏ x : Fin (S + n), q0i p (2 * (γ * qw S n x.1))) ^ (2 * q)
 M2 / M1 ^ 2 ≤ Real.exp ((1 - 2 * p) ^ 2 * q0t S n / (2 * kp * (q : ℝ)) + 2 * ((S + n : ℕ) : ℝ) /
 (kp ^ 3 * (q : ℝ) ^ 2)):=by
 intro kp γ M1 M2;have hk:0<kp:=qk (qk q0v hp0) (q2c hp1);have r:=qM hq;have m t:0<(∏x:Fin (S+n),q0i
  p (t*qw S n x.1))^(2*q):=q0P (prod_pos fun _ _=>z1g hp0 hp1 _) _
 rw[←log_le_iff_le_exp (qH (by simpa[mul_assoc]using m (2*γ)) (qQ (m γ))),show M2/M1^2=(∏x:Fin (S+
  n),(q0i p (2*(γ*qw S n x.1))/q0i p (γ*qw S n x.1)^2))^(2*q)by
  simp[M1,M2,prod_div_distrib,prod_pow,q1f,←q2a,mul_comm (2*q)],
  log_pow,log_prod fun _ _=>(qH (z1g hp0 hp1 _) (qQ (z1g hp0 hp1 _))).ne',Nat.cast_mul,
   Nat.cast_ofNat]
 refine(q7 ((qu fun x _=>sub_le_iff_le_add'.1 (q2p (q3P hp0 hp1 _).2.2.1).2).trans (show _≤p*(1-p)*
  γ^2*q0t S n+(S+n:ℕ)* |γ|^ 3 from ?_)) (q0 qe r.le)).trans ?_
 · rw[q2M,q0t,←q0Q _ (|γ|^ 3)];exact q0f (le_of_eq (by rw[q0O];exact qF fun _ _=>by ring)) (qu fun x
    _=>by obtain⟨a,b⟩:=q25 hS n x.1;rw[qz,q0u a,q0h];exact q34 (qj (qo γ) 3) (q1K a b))
 have:=hk.ne';have:=r.ne';rw[q35];exact q0f (le_of_eq (by dsimp[γ,kp];field_simp;ring)) ((q7 (q7 (qt
  (qo γ) (by
    dsimp[γ];rw[q2A,q0y (qk hk r)];exact q07
     (q1m ⟨by linarith only[hp1],by linarith only[hp0]⟩) (by positivity):_≤1/(kp*q)) 3)
    (qO _)) (q0 qe r.le)).trans_eq (by rw[q31];field_simp))
private noncomputable def q6 (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n => Set.Icc (-(π
 / 2)) (π / 2)
private theorem q4E {n : ℕ} (f : Fin n → ℝ → ℂ) : ∫ t in q6 n, ∏ j : Fin n, f j (t j) = ∏ j : Fin n,
    ∫
 u in (-(π / 2))..(π / 2), f j u:=by
 rw[show(volume:Measure _).restrict (q6 n)=_ from Measure.restrict_pi_pi _ _,
  integral_fintype_prod_eq_prod];exact prod_congr rfl fun _ _=>by
  rw[intervalIntegral.integral_of_le (by linarith[pi_pos]),Measure.restrict_congr_set Ioc_ae_eq_Icc]
private theorem q46 {n : ℕ} (f : Fin n → ℝ → ℝ) : ∫ t in q6 n, ∏ j : Fin n, f j (t j) = ∏ j : Fin n,
    ∫
 u in (-(π / 2))..(π / 2), f j u:=by
 rw[show(volume:Measure _).restrict (q6 n)=_ from Measure.restrict_pi_pi _ _,
  integral_fintype_prod_eq_prod];exact q29 fun _ _=>by
  rw[intervalIntegral.integral_of_le (by linarith[pi_pos]),Measure.restrict_congr_set Ioc_ae_eq_Icc]
private noncomputable def z1y {S n : ℕ} (a : Fin S) (t : Fin n → ℝ) (x : Fin (S + n)):=if h : a.1≤
 x.1∧x.1<a.1+n then t ⟨x.1-a.1,qD h⟩else 0
private noncomputable def z1h {q S n : ℕ} (c : Fin q → z1K S) (t : Fin n → ℝ) (z : Fin (2 * q) × Fin
 (S + n)):=(fun p=>if z.1.1%2=0 then z1y p.1 ((qB p.2.2 : ℝ)•t) z.2 else z1y p.2.1 (-((qB p.2.2 :
 ℝ)•t)) z.2) (c ⟨z.1.1/2,qV z.1⟩)
private theorem z1t {q S n : ℕ} (c : Fin q → z1K S) (t : Fin n → ℝ) (i : Fin q) (x) : z1h c t (⟨2 *
 i.1, qX i⟩, x) = z1y (c i).1 ((qB (c i).2.2 : ℝ) • t) x ∧ z1h c t (⟨2 * i.1 + 1, qU i⟩, x) = z1y (c
 i).2.1 (-((qB (c i).2.2 : ℝ) • t)) x:=by
 have e k (h:k/2=i.1) (p):(⟨k/2,p⟩:Fin q)=i:=Fin.ext h;simp[z1h,e _ (by omega:(2*i.1+1)/2=i.1)]
private noncomputable def z1J {q S n : ℕ} (c : Fin q → z1K S) (v : Fin (2 * q) × Fin (S + n) → Bool)
 (t : Fin n → ℝ):=Complex.exp (2*z1I*∑z,(q05 (v z) : ℂ)*z1h c t z)
private theorem z1i {q S n : ℕ} (v : Fin (2 * q) × Fin (S + n) → Bool) : (q15 q S n v : ℂ) = 1 / (π
    :
 ℂ) ^ n * ∑ c, ∫ t in q6 n, z1J c v t:=by
 simp_rw[q15,Complex.ofReal_sum,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,
  mul_sum];refine sum_congr rfl fun c _=> ?_;let m (j:Fin n):ℤ:=∑i,qB (c i).2.2*(q05 (v (⟨2*i.1,qX
  i⟩,⟨(c i).1.1+j.1,qv _ j⟩))-q05 (v (⟨2*i.1+1,qU i⟩,⟨(c i).2.1.1+j.1,qv _ j⟩)))
 have u (a:Fin S) (p) (w:Fin n→ℝ):∑x,(q05 (v (p,x)):ℝ)*z1y a w x=∑j,q05 (v (p,⟨a.1+j.1,qv a j⟩))*w
  j:=by
  simpa[z1y,mul_dite]using z1r a fun x j=>(q05 (v (p,x)):ℝ)*w j
 have s t:z1J c v t=∏j,Complex.exp (2*z1I*m j*t j):=by
  have e:∑z,(q05 (v z):ℝ)*z1h c t z=∑j,m j*t j:=by
   rw[Fintype.sum_prod_type,q56 q];simp_rw[fun i x=>(z1t c t i x).1,fun i x=>(z1t c t i x).2,u,
    ←sum_add_distrib];rw[sum_comm];exact qF fun _ _=>by
    simp only[m,Pi.smul_def,Pi.neg_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_sub,sum_mul]
    exact qF fun _ _=>by ring
  have:=congr_arg ((↑):ℝ→ℂ) e;push_cast at this
  simp[z1J,this,mul_sum,mul_assoc,Complex.exp_sum]
 have f (k:ℤ):(1/π:ℂ)*(∫t in -(π/2)..π/2,Complex.exp (2*z1I*k*t))=if k=0 then 1 else 0:=by
  split_ifs with h; · simp[h,sub_neg_eq_add,add_halves,pi_ne_zero]
  set a:ℂ:=2*z1I*k
  rw[integral_exp_mul_complex (by simp[a,h]:a≠0),(Complex.exp_eq_exp_iff_exists_int.2 ⟨k,by
    simp[a];ring⟩:Complex.exp (a*↑(π/2))=Complex.exp (a*↑(-(π/2)))),sub_self,zero_div,mul_zero]
 rw[setIntegral_congr_fun (μ:=volume) (s:=q6 n) q0E fun t _=>s t,q4E fun j r=>Complex.exp (2*z1I*m
  j*r),show 1/(π:ℂ)^n=∏_:Fin n,(1/(π:ℂ))by simp,←prod_mul_distrib]
 simp_rw[f];split_ifs with h; · exact(prod_eq_one fun j _=>if_pos (h j)).symm
 symm;by_contra e;exact h fun j=>not_ne_iff.1 fun g=>e (prod_eq_zero (mem_univ j) (if_neg g))
private noncomputable def q0k (S n : ℕ) (ρ : Fin (S + n) → ℝ) (t s : Fin n → ℝ) (a ap : Fin S) : ℂ
 := (∏ j : Fin n, if ap.1 ≤ a.1 + j.1 ∧ a.1 + j.1 < ap.1 + n then 1 else qf (ρ (Fin.mk (a.1 + j.1)
 (qv a j))) (t j)) * (∏ k : Fin n, if a.1 ≤ ap.1 + k.1 ∧ ap.1 + k.1 < a.1 + n then 1 else qf (ρ
 (Fin.mk (ap.1 + k.1) (qv ap k))) (s k)) * (∏ j : Fin n, if h : ap.1 ≤ a.1 + j.1 ∧ a.1 + j.1 < ap.1
 + n then qf (ρ (Fin.mk (a.1 + j.1) (qv a j))) (t j + s (Fin.mk (a.1 + j.1 - ap.1) (qD h))) else 1)
private noncomputable def q0Z (S n : ℕ) (ρ : Fin (S + n) → ℝ) (t s : Fin n → ℝ) : ℂ := (∑ a : Fin S,
 ∑ ap : Fin S, q0k S n ρ t s a ap) / ((S : ℝ) ^ 2)
private noncomputable def q06 (q S n : ℕ) (ρ : Fin (S + n) → ℝ) (t s : Fin n → ℝ) : ℝ := ((‖q0Z S n
 ρ t s‖ ^ 2 + ‖q0Z S n ρ t (fun k => -s k)‖ ^ 2) / 2) ^ q
private theorem q4Y (q S n : ℕ) (ρ : Fin (S + n) → ℝ) (t s : Fin n → ℝ) : 0 ≤ q06 q S n ρ t s:=by
 unfold q06;positivity
private theorem z1k {S n : ℕ} (r : Fin (S + n) → ℝ) {Y : Type*} [TopologicalSpace Y] {f g : Y → Fin
    n
 → ℝ} (hf : Continuous f) (hg : Continuous g) (a b : Fin S) (u v : ℝ) : Continuous fun z => q0k S n
 r (u • f z) (v • g z) a b:=by
 have p (c d:Fin S) {h:Y→Fin n→ℝ} (w:Continuous h) (y:ℝ):Continuous fun z=> ∏j:Fin n,if d.1≤c.1+j.1∧
  c.1+j.1<d.1+n then 1 else qf (r ⟨c.1+j.1,qv c j⟩) (y*h z j):=continuous_finsetProd _ fun _ _=>by
   split_ifs;exacts[continuous_const,(q1Y _).comp (by fun_prop)]
 exact((p a b hf u).mul (p b a hg v)).mul (continuous_finsetProd _ fun _ _=>by
  split_ifs;exacts[(q1Y _).comp (by dsimp;fun_prop),continuous_const])
private theorem q3M (q S n : ℕ) (ρ : Fin (S + n) → ℝ) : Continuous (fun ts : (Fin n → ℝ) × (Fin n →
    ℝ)
 => q06 q S n ρ ts.1 ts.2):=by
 have m (r:ℝ):Continuous fun z:(Fin n→ℝ)×(Fin n→ℝ)=>q0Z S n ρ z.1 (r•z.2):=by
  simpa[q0Z]using(continuous_finsetSum _ fun a _=>continuous_finsetSum _ fun b _=>z1k ρ
   continuous_fst continuous_snd a b 1 r).div_const ((S:ℝ)^2:ℂ)
 have a:=m 1;have b:=m (-1);simp only[one_smul,neg_one_smul]at a b;exact(((a.norm.pow 2).add
  (b.norm.pow 2)).div_const 2).pow q
private theorem z1u {q S n m : ℕ} (hS : 0 < S) (r : Fin (S + n) → ℝ) {Y : Type*} [TopologicalSpace
    Y]
 [T2Space Y] [MeasureSpace Y] [OpensMeasurableSpace Y] [IsFiniteMeasureOnCompacts (volume : Measure
 Y)] {U : Set Y} (hU : IsCompact U) {f g : Y → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g) {x
 : ℝ} (hx : (x : ℂ) = 1 / (π : ℂ) ^ m * ∑ v, (q0z q (S + n) r v : ℂ) * ∑ p : (Fin q → z1K S) × _, ∫
 u in U, z1J p.1 v (f u) * z1J p.2 v (g u)) : x = (2 * (S : ℝ) ^ 2) ^ (2 * q) / π ^ m * ∫ u in U,
 q06 q S n r (f u) (g u):=by
 let K:=q0k S n r
 have e (c:Fin q→z1K S) (v:Fin (2*q)×Fin (S+n)→Bool):Continuous (z1J c v):=
  Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun _ _=>
  continuous_const.mul (by dsimp[z1h,z1y];split_ifs<;>fun_prop)))
 have w a b (t s:Fin n→ℝ):(∏z,qf (r z) (z1y a t z+z1y b s z))=K t s a b:=by
  dsimp only[K];rw[q0k,←z1w a fun z j=>if b.1≤z.1∧z.1<b.1+n then 1 else qf (r z) (t j),←z1w b fun z
   k=>if a.1≤z.1∧z.1<a.1+n then 1 else qf (r z) (s k),←z1w a fun z j=>if h:b.1≤z.1∧z.1<b.1+n then qf
   (r z) (t j+s ⟨z.1-b.1,qD h⟩)else 1,←prod_mul_distrib,←prod_mul_distrib]
  exact prod_congr rfl fun _ _=>by dsimp[z1y];split_ifs<;>simp[qf]
 let H (t s:Fin n→ℝ) (p:z1K S×z1K S):=K ((qB p.1.2.2:ℝ)•t) ((qB p.2.2.2:ℝ)•s) p.1.1 p.2.1*K (-(qB
  p.1.2.2:ℝ)•t) (-(qB p.2.2.2:ℝ)•s) p.1.2.1 p.2.2.1
 have l (t s:Fin n→ℝ):(∑c:Fin q→z1K S×z1K S,∏i,H t s (c i))=(((2*(S:ℝ)^2)^(2*q)*q06 q S n r t
  s:ℝ):ℂ):=by
  have j (u y:Fin n→ℝ) a b:K (-u) (-y) a b=starRingEnd ℂ (K u y a b):=by
   simp only[K,q0k,Pi.neg_apply,map_mul,map_prod,apply_ite (starRingEnd ℂ),apply_dite (starRingEnd
    ℂ),map_one,←neg_add,q3v]
  have M (u y:Fin n→ℝ):(∑a,∑b,∑c,∑d,K u y a c*K (-u) (-y) b d)=↑(‖∑a,∑c,K u y a c‖^2):=by
   rw[sum_congr rfl fun _ _=>sum_comm];simp_rw[←mul_sum,←sum_mul,j,←map_sum,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  have N (u y:Fin n→ℝ):‖∑a,∑b,K (-u) (-y) a b‖=‖∑a,∑b,K u y a b‖:=by
    simp_rw[j,←map_sum,RCLike.norm_conj]
  have D y:‖∑a,∑b,K t y a b‖^2=(S:ℝ)^4*‖q0Z S n r t y‖^2:=by
   rw[q0Z,q3c,q3X,Complex.norm_real,q2X (qO S),q1f,←q2a,q2D _ (q03 (qM hS).ne' 4)]
  rw[←Fintype.prod_sum fun(_:Fin q) p=>H t s p,prod_const,card_univ,Fintype.card_fin];simp only[H,
   neg_smul,z1K,Fintype.sum_prod_type];simp_rw[show ∀ G:Fin S→Fin S→Bool→ℂ,∑a,∑b,∑o,G a b o=∑o,∑a,
   ∑b,G a b o from fun _=>(sum_congr rfl fun _ _=>sum_comm).trans sum_comm,M]
  simp only[Fintype.sum_bool,qB,↓reduceIte,Bool.false_eq_true,Int.cast_one,Int.cast_neg,one_smul,
   neg_one_smul,N,show ‖∑a,∑b,K (-t) s a b‖=_ by simpa using N t (-s),D,←Complex.ofReal_add]
  rw[←Complex.ofReal_pow];congr 1;rw[q06,show(fun k=> -s k)= -s from rfl,pow_mul,←q0h];congr 1;ring
 have ic {F:Y→ℂ} (h:Continuous F):IntegrableOn F U:=h.continuousOn.integrableOn_compact hU
 have R:(x:ℂ)=1/(π:ℂ)^m*∫u in U,(((2*(S:ℝ)^2)^(2*q)*q06 q S n r (f u) (g u):ℝ):ℂ):=by
  rw[hx];congr 1;simp_rw[fun v=>(Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ (fun
   p:(Fin q→z1K S)×_=> ∫u in U,z1J p.1 v (f u)*z1J p.2 v (g u)) fun _=>rfl).symm,mul_sum,
   ←integral_const_mul];rw[sum_comm];simp_rw[←l];rw[integral_finsetSum _ fun c _=>ic
   (continuous_finsetProd _ fun i _=>(z1k r hf hg (c i).1.1 (c i).2.1 (qB (c i).1.2.2) (qB (c
   i).2.2.2)).mul (z1k r hf hg (c i).1.2.1 (c i).2.2.1 (-(qB (c i).1.2.2:ℝ)) (-(qB (c
   i).2.2.2:ℝ))))];refine sum_congr rfl fun c _=>(integral_finsetSum _ fun v _=>ic ?_).symm.trans
   (setIntegral_congr_fun hU.measurableSet fun u _=> ?_)
  · exact continuous_const.mul (((e _ v).comp hf).mul ((e _ v).comp hg))
  simp_rw[z1J,←Complex.exp_add,←mul_add,←sum_add_distrib,←mul_add,←Complex.ofReal_add,q0z,
   Complex.ofReal_prod,mul_sum,Complex.exp_sum,←prod_mul_distrib]
  refine(Fintype.prod_sum fun(z:Fin (2*q)×_) (o:Bool)=>(↑(if o then r z.2 else 1-r z.2):ℂ)*
   Complex.exp (2*z1I*((q05 o:ℂ)*↑(z1h (fun i=>(c i).1) (f u) z+z1h (fun i=>(c i).2) (g u)
   z)))).symm.trans ((prod_congr (g:=fun z=>qf (r z.2) (z1h (fun i=>(c i).1) (f u) z+z1h (fun i=>(c
   i).2) (g u) z)) rfl fun _ _=>by simp[q05,qf,add_comm]).trans ?_)
  rw[Fintype.prod_prod_type,q3T q];exact prod_congr rfl fun i _=>congr_arg₂ _ ((prod_congr rfl fun z
   _=>by rw[(z1t _ _ i z).1,(z1t _ _ i z).1]).trans (w _ _ _ _)) ((prod_congr rfl fun z _=>by
    rw[(z1t _ _ i z).2,(z1t _ _ i z).2,←neg_smul,←neg_smul]).trans (w _ _ _ _))
 have I:(∫u in U,(q06 q S n r (f u) (g u):ℂ))=↑(∫u in U,q06 q S n r (f u) (g u)):=integral_ofReal
 simp_rw[Complex.ofReal_mul]at R;rw[integral_const_mul,I]at R
 have:=congr_arg Complex.re R
 simp only[←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_div,←Complex.ofReal_mul,
  Complex.ofReal_re]at this;rw[this];ring
private theorem q6i (q S n : ℕ) (hS : 0 < S) (ρ : Fin (S + n) → ℝ) : q1Q q S n ρ = ((2 * (S : ℝ) ^
    2)
 ^ q / π ^ n) * ∫ t in q6 n, ‖(∑ a : Fin S, ∏ j : Fin n, qf (ρ (Fin.mk (a.1 + j.1) (qv a j))) (t j))
 / (S : ℝ)‖ ^ (2 * q):=by
 let M:ℝ:=(2*S^2)^q;refine mul_right_cancel₀ (by positivity:M≠0) ?_
 have h:=z1u (m:=n) hS ρ q1a (f:=fun u=>u) (g:=fun _=>0) continuous_id' continuous_const (x:=q1Q q S
  n ρ*M) (by
  have c:(Fintype.card (Fin q→z1K S):ℂ)=M:=by simp[M,z1K];ring
  rw[q1Q,Complex.ofReal_mul,Complex.ofReal_sum,sum_mul,mul_sum];refine sum_congr rfl fun v _=> ?_
  simp_rw[Complex.ofReal_mul,z1i,Fintype.sum_prod_type,show ∀ d:Fin q→z1K S,z1J d v (0:Fin n→ℝ)=1
   from fun _=>by simp[z1J,z1h,z1y],
   mul_one,sum_const,card_univ,nsmul_eq_mul,c,←mul_sum]
  rw[mul_left_comm (q0z _ _ _ v:ℂ),mul_assoc,mul_assoc,mul_comm _ (M:ℂ)];rfl)
 have z u:q06 q S n ρ u 0=‖(∑a,∏j,qf (ρ ⟨a.1+j.1,qv a j⟩) (u j))/(S:ℝ)‖^(2*q):=by
  have f0 x:qf x 0=1:=by simp[qf]
  have k a b:q0k S n ρ u 0 a b=∏j,qf (ρ ⟨a.1+j.1,qv a j⟩) (u j):=by
   simpa only[q0k,Pi.zero_apply,f0,ite_self,prod_const_one,mul_one,add_zero,←prod_mul_distrib]using
    prod_congr rfl fun _ _=>by split_ifs<;>simp
  rw[q06,show(fun j:Fin n=> -(0:Fin n→ℝ) j)=0 by ext;simp,add_self_div_two,←pow_mul,q0Z]
  simp_rw[k,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum];push_cast;rw[sq (S:ℂ),
   mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hS.ne')]
 simp_rw[z]at h;rw[h,show(2*(S:ℝ)^2)^(2*q)=M^2 by dsimp[M];rw[mul_comm 2 q,pow_mul]]
 change M^2/π^n*_=M/π^n*_*M;rw[sq,←div_mul_eq_mul_div,mul_right_comm];rfl
private theorem q6g (q S n : ℕ) (hS : 0 < S) (ρ : Fin (S + n) → ℝ) : q2e q S n ρ = ((2 * (S : ℝ) ^
    2)
 ^ (2 * q) / π ^ (2 * n)) * ∫ ts in q6 n ×ˢ q6 n, q06 q S n ρ ts.1 ts.2:=by
 refine z1u hS ρ (q1a.prod q1a) continuous_fst continuous_snd ?_
 have p v (c d:Fin q→z1K S):(∫t in q6 n,z1J c v t)*∫s in q6 n,z1J d v s=∫z in q6 n×ˢq6 n,z1J c v
  z.1*z1J d v z.2:=by
  symm;rw[show(volume:Measure ((Fin n→ℝ)×_)).restrict _=_ from(Measure.prod_restrict _ _).symm,
   integral_prod_mul]
 rw[q2e,Complex.ofReal_sum,show 1/(π:ℂ)^(2*n)=(1/(π:ℂ)^n)^2 by
  rw[mul_comm,pow_mul];simp,mul_sum]
 refine sum_congr rfl fun v _=> ?_;rw[Complex.ofReal_mul,Complex.ofReal_pow,z1i,mul_pow,
  mul_left_comm];congr 2;rw[sq,Fintype.sum_prod_type,sum_mul];simp_rw[mul_sum,p];rfl
private noncomputable def q11 (q : ℕ) (p : ℝ) : ℝ := (1 / π) * ∫ u in Set.Icc (-(π / 2)) (π / 2),
 ‖qf p u‖ ^ (2 * q)
private theorem q53 (q : ℕ) (p : ℝ) : π * q11 q p = ∫ u in Set.Icc (-(π / 2)) (π / 2), (1 - 4 * p *
    (1
 - p) * Real.sin u ^ 2) ^ q:=by
 rw[q11,←mul_assoc,mul_one_div_cancel pi_ne_zero,q1k]
 exact q43 measurableSet_Icc fun _ _=>by rw[q2a,q2F]
private theorem q3S {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {q : ℕ} (hq : 128 / (4 * p * (1 - p)) ^ 2 ≤
    (q
 : ℝ)) : √(π / ((q : ℝ) * (4 * p * (1 - p)))) * (1 - 1 / (q : ℝ)) ≤ π * q11 q p ∧ 1 / 2 * √(π / ((q
 : ℝ) * (4 * p * (1 - p)))) ≤ π * q11 q p ∧ 0 < q11 q p:=by
 set k:=4*p*(1-p);set b:=(q:ℝ)*k;let J:=Set.Icc (-(1/2:ℝ)) (1/2);let I:=Set.Icc (-(π/2)) (π/2);have
  hk:0<k:=qk (qk q0v hp0) (q2c hp1);have k1:=q24 p
 have bk:128≤b*k:=by
   have h:=ql hq (q5 k);rw[q2f _ (qQ hk).ne']at h;simpa only[b,sq,mul_assoc]using h
 have b0:0<b:=(mul_pos_iff_of_pos_right hk).1 (by linarith)
 have q1:(128:ℝ)≤q:=by linarith[q7 k1 b0.le,q34 (qO q) k1]
 have h1:√(π/b)*(1-1/q)≤π*q11 q p:=by
  rw[q53];have s:J⊆I:=Set.Icc_subset_Icc (by linarith[two_le_pi]) (by linarith[two_le_pi])
  have c:IntegrableOn (fun u=>(1-k*sin u^2)^q) I:=(by
   fun_prop:Continuous
    _).continuousOn.integrableOn_compact isCompact_Icc
  have g:=integrable_exp_neg_mul_sq b0;have g4:=(q38 b0 4).const_mul ((q:ℝ)*k^2)
  have i2:(∫u in J,exp (-b*u^2))-q*k^2*∫u in J,u^4*exp (-b*u^2)≤∫u in I,(1-k*sin u^2)^q:=by
   rw[←q0I,←integral_sub g.integrableOn g4.integrableOn]
   refine(q23 (g.sub g4).integrableOn (c.mono_set s) measurableSet_Icc fun u hu=> ?_).trans (q45 c
    (ae_of_all _ fun u=>qj (by linarith[qi k1 (sin_sq_le_one u) (q5 _) qa]) q) s.eventuallyLE)
   refine((q7 (by simpa only[sub_eq_neg_add]using add_one_le_exp (-((q:ℝ)*k^2*u^4))) (qg (-b*
    u^2))).trans' (le_of_eq (by dsimp;ring))).trans ?_
   rw[←q00,show -b*u^2+ -(q*k^2*u^4)=q*(-(k*u^2)-(k*u^2)^2)by dsimp[b];ring,q1g]
   have w:k*u^2≤1/2:=by linarith[qi k1 (sq_le_sq' hu.1 hu.2) (q5 u) qa]
   exact(qt (qg _) (q4H (by positivity) w) q).trans (qt (by linarith) (by
     linarith[q7 (sq_le_sq.2 (abs_sin_le_abs (x:=u))) hk.le]) q)
  have ha:=integral_add_compl (s:=J) measurableSet_Icc g
  rw[integral_gaussian,show Jᶜ={u | 1/2< |u|}by ext;simp[J,←not_le,abs_le]]at ha
  have h4:=(q7 ((setIntegral_le_integral (s:=J) (q38 b0 4) (ae_of_all _ fun _=>by
   positivity)).trans_eq (q4a b0).2.1) (q0 (qO q) (q5 k))).trans_eq (by
    dsimp[b];field_simp:_=3/(4*q)*√(π/b));have he:2*exp (-b/4)≤1/(4*q):=by
   rw[neg_div,exp_neg,←q1I,q4r (q1T _) (by linarith),q1k]
   refine le_trans (by
    linarith[q7 bk (qO q),show b*k*q=b^2 by dsimp[b];ring,
     q1S (q5 b) (q1H (n:=2) (by linarith[q7 k1 b0.le]:1≤b/128)),
    show b^2*(b/128)^2=4*(b/16)^4 by ring])
    ((qt (by positivity) ((by linarith:b/16≤_).trans (add_one_le_exp (b/16))) 4).trans_eq (by
      rw[←q1g];congr 1;push_cast;ring))
  have tk:∫u in {u | 1/2< |u|},exp (-b*u^2)≤2*exp (-b/4)*√(π/b):=by
   simpa[div_eq_mul_inv,(by norm_num:(2:ℝ)^2=4)]using q5K b0 (u:=1/2) (by norm_num)
  linarith[q7 he (qA (π/b)),show √(π/b)*(1-1/q)=√(π/b)-(1/(4*q)+3/(4*q))*√(π/b)by ring]
 have h2:1/2*√(π/b)≤π*q11 q p:=by linarith[q7 (q1Z qx (by linarith):1/(q:ℝ)≤1/2) (qA (π/b))]
 exact⟨h1,h2,(mul_pos_iff_of_pos_left pi_pos).1 ((by positivity:(0:ℝ)<_).trans_le h2)⟩
private theorem q6u {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {q : ℕ} (hq : 100000000000 / (4 * p * (1 -
    p))
 ^ 2 ≤ (q : ℝ)) :
 let kp := 4 * p * (1 - p)
 (∫ u in Set.Icc (-(π / 2)) (π / 2), Real.sin u ^ 2 * (1 - kp * Real.sin u ^ 2) ^ (q - 1)) / (π *
 q11 q p) ≤ 1 / (2 * (q : ℝ) * kp) + 20 / ((q : ℝ) ^ 2 * kp ^ 2):=by
 intro k;have hk:0<k:=qk (qk q0v hp0) (q2c hp1);have k1:=q24 p;have qk':10^11≤(q:ℝ)*k:=by
  have:=ql hq (q5 k);rw[q2f _ (qQ hk).ne']at this;linarith[q34 (q0 (qO q) hk.le) k1]
 have q1:(10^11:ℝ)≤q:=qk'.trans (q34 (qO q) k1);set b:=((q-1:ℕ):ℝ)*k
 have be:b=(q-1)*k:=by simp[b,Nat.cast_sub (by exact_mod_cast(by linarith:(1:ℝ)≤q):1≤q)]
 have hb:0<b:=by linarith
 let I:=Set.Icc (-(π/2)) (π/2);let G u:=u^2*exp (-b*u^2)+b*(u^6*exp (-b*u^2))
 have dm u (hu:u∈I):sin u^2*(1-k*sin u^2)^(q-1)≤G u+exp (-√b/4):=by
  have n1:0≤1-k*sin u^2:=by linarith[qi k1 (sin_sq_le_one u) (q5 _) qa]
  have pe:(1-k*sin u^2)^(q-1)≤exp (-b*sin u^2):=(qt n1 (by
    simpa[sub_eq_neg_add]using add_one_le_exp (-(k*sin u^2))) _).trans_eq (by
     rw[←q1g];congr 1;dsimp[b];ring);by_cases hc:b*u^4≤1
  · have u1:|u|≤ 1:=le_of_not_gt fun g=>by
     linarith[q7 (by rw[←q0u (q1L u),abs_pow];exact q1H g.le:1≤u^4) hb.le]
    exact q2s ((qi (sq_le_sq.2 abs_sin_le_abs) (pe.trans ((qS (by
     linarith[q7 (q4F u1) hb.le] :
      _≤ -b*u^2+b*u^4/3)).trans (by rw[q00];exact q7 (by
      linarith[q47 (x:=b*u^4/3) (by positivity) (by linarith),q0 hb.le (q1L u)]) (qg _) :
      _≤exp (-b*u^2)*(1+b*u^4)))) (qj n1 _) (q5 u)).trans_eq (by dsimp[G];ring)) (qg _)
  · refine le_add_of_nonneg_of_le (by dsimp[G];positivity) ((q1w (qj n1 _) (sin_sq_le_one u)).trans
     (pe.trans (qS ?_)))
    have s:|u|/ 2≤|sin u| :=(mul_abs_le_abs_sin (q1m hu)).trans' (by
      rw[div_mul_eq_mul_div,q4r qx pi_pos];linarith[ql pi_le_four (qo u)])
    linarith[q7 (by
     simpa[q1f,qP,(by norm_num:(2:ℝ)^2=4)]using qt (by positivity) s 2 :
      u^2/4≤sin u^2) hb.le,(sqrt_le_iff.2 ⟨by positivity,by linarith[q7 (not_le.1 hc).le hb.le]⟩:√b≤
      b*u^2)]
 have tl:π*exp (-√b/4)≤1/b^2*√(π/b):=by
  rw[neg_div,exp_neg,←q1I,sqrt_div pi_pos.le,one_div_mul_eq_div,div_div,q4r (q1T _) (by positivity)]
  have p2:π≤2*√π:=by
    simpa[←sq,q0d pi_pos.le]using ql (sqrt_le_iff.2 ⟨qe,pi_le_four.trans (by norm_num)⟩:√π≤2) (qA π)
  linarith[ql p2 (q0 (q5 b) (qA b)),q7 (le_trans (by
   linarith[show 28^7*(√b/28)^7=b^3*√b by
    rw[q1f,mul_div_cancel₀ _ (by positivity),show √b^7=(√b^2)^3*√b by ring,q0d hb.le],
    q0 (q0 (q5 b) (qA b)) (by linarith:0≤b-2*28^7)])
   ((qt (by positivity) ((by linarith:√b/28≤_).trans (add_one_le_exp (√b/28))) 7).trans_eq (by
     rw[←q1g];congr 1;push_cast;ring)):2*(b^2*√b)≤exp (√b/4)) (qA π)]
 have g2:=q38 hb 2;have g6:=(q38 hb 6).const_mul b;have g:Integrable G:=g2.add g6;have
  ci:IntegrableOn (fun _=>exp (-√b/4)) I:=integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)
 have nm:∫u in I,sin u^2*(1-k*sin u^2)^(q-1)≤(1/(2*b)+3/b^2)*√(π/b):=by
  refine(q23 ((by fun_prop:Continuous _).continuousOn.integrableOn_compact isCompact_Icc)
   (g.integrableOn.add ci) measurableSet_Icc dm).trans ?_;dsimp only[Pi.add_apply,I]
  rw[q2N g.integrableOn ci,setIntegral_const,Real.volume_real_Icc_of_le (by linarith[pi_pos]),
   sub_neg_eq_add,add_halves,smul_eq_mul]
  refine(q0f ((setIntegral_le_integral g (ae_of_all _ fun _=>by dsimp[G];positivity)).trans_eq (by
    rw[q2N g2 g6,q0I,(q4a hb).1,(q4a hb).2.2];field_simp:_=(1/(2*b)+15/8/b^2)*√(π/b))) tl).trans ?_
  rw[add_mul,add_mul,←mul_one_div (3:ℝ),←mul_one_div (15/8:ℝ)];linarith[q7 (q9 qa (q5 b)) (qA
   (π/b))]
 set s:=1/(q:ℝ);set r:=1-s;have s0:0≤s:=q9 qa (by linarith)
 have s1:s≤1/10:=(q4r (by linarith) (by norm_num)).2 (by linarith);have rp:0<r:=by linarith
 have br:b=q*k*r:=by rw[be];dsimp[r,s];field_simp
 refine(q3A (by positivity) nm (by positivity) (q3S hp0 hp1 ((q07 (by norm_num) (q5 k)).trans
  hq)).1).trans ?_;rw[div_mul_eq_div_div,div_right_comm,mul_div_right_comm,mul_div_assoc]
 refine(q7 (by
  rw[←sqrt_div (by positivity),show π/b/(π/(q*k))=1/r by rw[br];field_simp];exact
   sqrt_le_iff.2 ⟨by
    positivity,by rw[q31];exact q1Z (qQ rp) (by simpa[sq]using q34 rp.le (by linarith))⟩ :
  _≤1/r) (by positivity)).trans ?_
 rw[br,show(1/(2*(q*k*r))+3/(q*k*r)^2)/r*(1/r)=1/(2*q*k)*(1/r^3)+3/(q^2*k^2)*(1/r^4)by field_simp]
 have t1:1/r^3≤1+8*s:=(q0L (q0P rp 3)).2 (by
  linarith[show(1+8*s)*r^3-1=s*(5-24*s)+(1+8*s)*s^2*(3-s)by dsimp[r];ring,
   q0 s0 (by linarith:0≤5-24*s),q0 (by positivity:0≤(1+8*s)*s^2) (by linarith:0≤3-s)])
 refine(q0f (q7 t1 (by positivity)) (q7 ((q0L (q0P rp 4)).2 (by
   linarith[qt (by norm_num) (by linarith:9/10≤r) 4]):1/r^4≤2) (by positivity))).trans ?_
 rw[mul_add,q0V,add_assoc];exact q0f le_rfl ((q07 (by linarith) (by positivity)).trans_eq' (by
   dsimp[s];field_simp;ring:(4*k+6)/_=_))
private abbrev z20 {q} (i : Fin q) : Fin (2*q) := ⟨2*i.1,qX i⟩
private abbrev z21 {q} (i : Fin q) : Fin (2*q) := ⟨2*i.1+1,qU i⟩
private abbrev z2h {q} (b : Fin (2 * q)) : Fin q := ⟨b.1 / 2, qV b⟩
private theorem z2e {q} (i : Fin q) : z2h (z20 i)=i∧z2h (z21 i)=i := ⟨Fin.ext (q2m _),Fin.ext (q2n
    _)⟩
private noncomputable abbrev z2I := Set.Icc (-(π/2)) (π/2)
private theorem z2i {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ -> E) :
 ∫ u in -(π/2)..π/2,f u=∫ u in z2I,f u :=by
 rw[intervalIntegral.integral_of_le (by linarith[pi_pos]),Measure.restrict_congr_set Ioc_ae_eq_Icc]
private theorem z2q {n E} [NormedAddCommGroup E] {f : (Fin n -> ℝ) -> E}
 (h : Continuous f) : IntegrableOn f (q6 n) := h.continuousOn.integrableOn_compact q1a
private theorem z2f {α} {p : α -> Prop} [DecidablePred p] {s : Finset α} {a} (h : a ∈ s.filter p) :
 p a := (mem_filter.1 h).2
private abbrev z2F := Fintype.card_fin
private abbrev z2R := rpow_natCast
private abbrev z2G {b} := integrable_exp_neg_mul_sq (b := b)
private theorem q6w {ι X} [MeasurableSpace X] (m : Measure X) (s : Finset ι) :
 ∀ f : ι -> X -> ENNReal,(∀ i∈s,AEMeasurable (f i) m) -> ∀ w : ι -> ℝ,(∀ i∈s,0 < w i) →
 ∑ i∈s,w i=1 -> ∫⁻ x,∏ i∈s,f i x^w i ∂m ≤ ∏ i∈s,(∫⁻ x,f i x ∂m)^w i :=by
 have R (t : Finset ι) (g : ι->ENNReal) {r : ℝ} (hr : 0≤r) :
   (∏ i∈t,g i)^r=∏ i∈t,g i^r:=t.cons_induction (by simp) fun _ _ _ ih=>by
  simp only[prod_cons,ENNReal.mul_rpow_of_nonneg _ _ hr,ih]
 refine s.cons_induction (by simp) fun a t ha ih f hf w hw hs=>?_
 rw[sum_cons] at hs;rcases t.eq_empty_or_nonempty with rfl|ht;· simp_all
 have a0:=hw a (mem_cons_self a t);have mf {i} (hi : i∈t) : i∈cons a t ha:=mem_cons.2 (.inr hi)
 have b : 0<1-w a:=by linarith[sum_pos (fun _ i=>hw _ (mf i)) ht]
 let u i:=w i/(1-w a);have E (g : ι->ENNReal) : (∏ i∈t,g i^u i)^(1-w a)=∏ i∈t,g i^w i:=by
  rw[R t _ b.le];exact prod_congr rfl fun _ _=>by rw[←ENNReal.rpow_mul,q2f _ b.ne']
 simp_rw[prod_cons,←E (f · _)];have h:=ENNReal.lintegral_mul_le_Lp_mul_Lq m
  (holderConjugate_iff.2 ⟨(one_lt_inv₀ a0).2 (by linarith),by simp⟩ :
   HolderConjugate (w a)⁻¹ (1-w a)⁻¹)
  ((hf a (mem_cons_self a t)).pow_const (w a))
  ((t.aemeasurable_fun_prod fun j i=>(hf j (mf i)).pow_const (u j)).pow_const (1-w a))
 simp only[←ENNReal.rpow_mul,mul_inv_cancel₀ a0.ne',mul_inv_cancel₀ b.ne',ENNReal.rpow_one,
  one_div,inv_inv] at h
 exact h.trans (mul_le_mul_of_nonneg_left ((ENNReal.rpow_le_rpow (ih f (fun _ i=>hf _ (mf i)) u
  (fun _ i=>qH (hw _ (mf i)) b) (by rw[←sum_div,div_eq_one_iff_eq b.ne'];linarith))
  b.le).trans_eq (E _)) bot_le)
private theorem z2g {ι X} [Fintype ι] [MeasurableSpace X] (m : Measure X) (f : ι -> X -> ℝ)
 (hf : ∀ i,Integrable (f i) m) (fn : ∀ i x,0 ≤ f i x) (w : ι -> ℝ) (hw : ∀ i,0 < w i)
 (hs : ∑ i,w i=1) (hp : Integrable (fun x=>∏ i,f i x^w i) m) {y : ℝ} (hy : 0 < y) :
 (∫ x,∏ i,f i x^w i ∂m)/y ≤ ∏ i,((∫ x,f i x ∂m)/y)^w i :=by
 have z {g} (i : Integrable g m) (h : ∀ x,0≤g x) : ∫⁻ x,.ofReal (g x) ∂m = .ofReal (∫ x,g x ∂m):=
  (ofReal_integral_eq_lintegral_ofReal i (.of_forall h)).symm
 have h:=q6w m univ (fun i x=>.ofReal (f i x))
  (fun i _=>(hf i).aestronglyMeasurable.aemeasurable.ennreal_ofReal) w (fun i _=>hw i) hs
 have n i : 0≤∫ x,f i x ∂m:=integral_nonneg (fn i)
 have P (g : ι->ℝ) (p : ∀ i,0≤g i) : ENNReal.ofReal (∏ i,g i^w i)=∏ i,.ofReal (g i)^w i:=
  (ENNReal.ofReal_prod_of_nonneg fun i _=>q13 (p i) _).trans
   (prod_congr rfl fun i _=>(ENNReal.ofReal_rpow_of_nonneg (p i) (hw i).le).symm)
 simp_rw[←P (f · _) (fn · _),z (hf _) (fn _),←P _ n] at h
 rw[z hp fun _=>q0g fun i _=>q13 (fn i _) _] at h
 refine (q07 ((ENNReal.ofReal_le_ofReal_iff (q0g fun i _=>q13 (n i) _)).1 h) hy.le).trans_eq ?_
 conv_lhs=>rw[show y=∏ i,y^w i by rw[←rpow_sum_of_pos hy,hs,rpow_one]]
 rw[←prod_div_distrib];exact q29 fun i _=>(div_rpow (n i) hy.le _).symm
private theorem q6m {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {q S n : ℕ}
 (hq : 100000000000 / (4 * p * (1 - p)) ^ 2 ≤ (q : ℝ)) (hS : 0 < S) :
 let kp := 4 * p * (1 - p)
 let γ := (1 - 2 * p) / (kp * (q : ℝ))
 let ρ1 : Fin (S + n) → ℝ := fun x => qG p (γ * qw S n x.1)
 0 < q11 q p ∧ (2 * (S : ℝ) ^ 2) ^ q * q11 q p ^ n *
 Real.exp (-((1 - 2 * p) ^ 2 * q0t S n / (2 * kp * (q : ℝ))) -
 32 * (n : ℝ) / ((q : ℝ) ^ 2 * kp ^ 3)) ≤ q1Q q S n ρ1 := by
 intro k g R;have kp : 0<k:=qk (qk q0v hp0) (by linarith);have k1 : k≤1:=q24 p
 have p1p:=(q3S hp0 hp1 ((q07 (by norm_num) (q5 k)).trans hq)).2.2;refine⟨p1p,?_⟩
 set Z:=π*q11 q p;have hZ : 0<Z:=qk pi_pos p1p;have Sp:=qM hS;have Zn:=q0P hZ n
 have qk2:=(div_le_iff₀ (qQ kp)).1 hq;have bg : 1e11≤(q : ℝ)*k:=by
  linarith[q7 k1 (q0 (qO q) kp.le)]
 have q2 : 2≤q:=by exact_mod_cast (show (2 : ℝ)≤q by linarith[q7 k1 (qO q)])
 have qp : (0 : ℝ)<q:=qM (by omega);have qr1 : (1 : ℝ)≤q:=Nat.one_le_cast.2 (by omega)
 let c u:=1-k*sin u^2;set b:=1-2*p;have bc : |b|≤1:=q1m ⟨by linarith,by linarith⟩
 have cn u : 0≤c u:=by linarith[qi k1 (sin_sq_le_one u) (q5 _) qa]
 set s:=(∫ u in z2I,sin u^2*c u^(q-1))/Z
 have sn : 0≤s:=q9 (q3i measurableSet_Icc fun u _=>q0 (q5 _) (qj (cn u) _)) hZ.le
 have sl : s≤1/(2*q*k)+20/(q^2*k^2):=q6u hp0 hp1 hq;have s1 : s≤1/(q*k):=by
  have:=(div_le_div_iff₀ (by positivity) (by positivity)).2
   (by linarith[q7 bg (q0 qp.le kp.le)] : 20*(2*(q : ℝ)*k)≤1*(q^2*k^2))
  linarith[show 1/((q : ℝ)*k)=2*(1/(2*q*k)) by field_simp]
 have V {w} (w0 : 0≤w) (w1 : w≤1) : exp (-(b^2/(2*q)*w*s)-2/(q^3*k^3))≤1-2*(qG p (g*w)-p)*b*s:=by
  set a:=b^2/(2*q)*w*s;set u:=2*(qG p (g*w)-p)*b*s
  set e:=1/((q : ℝ)^3*k^3);have e0 : 0≤e:=by positivity
  rw[show 2/((q : ℝ)^3*k^3)=2*e by ring];rcases lt_or_ge u 0 with hu|hu
  · exact (exp_le_one_iff.2 (by linarith[q0 (q0 (q9 (q5 b) (q0 qe qp.le)) w0) sn])).trans
     (by linarith)
  have gw : |g*w|≤1/(k*q):=by
   rw[qz,q2A,q0y (qk kp qp),q0u w0]
   simpa using qi (q07 bc (q0 kp.le qp.le)) w1 w0 (q1R (q0 kp.le qp.le))
  have ht : |qG p (g*w)-p-b/(4*q)*w|≤1/(8*q^2*k^2):=by
   have h:=(q3P hp0 hp1 (g*w)).1
   rw[show p*(1-p)*(g*w)=b/(4*q)*w by dsimp[g,b];rw[show p*(1-p)=k/4 by linarith];field_simp] at h
   refine h.trans ((q07 (qP _▸qt (qo _) gw 2) q18).trans_eq ?_);rw[q1f,one_pow,q0h,q67];ring
  have hd : u-a≤e/4:=(le_abs_self _).trans (by
   rw[show u-a=2*((qG p (g*w)-p-b/(4*q)*w)*b*s) by dsimp[u,a];ring,qz,qz,qz,q0y qx,q0u sn]
   exact (q7 (qi (qi ht bc (qo _) (by positivity)) s1 sn (by positivity)) qe).trans_eq
    (by dsimp[e];field_simp;ring))
  have a1 : a≤1/(2*q^2*k):=(qi (qi (q07 (qP b▸q1K (qo _) bc) (q0 qe qp.le)) w1 w0
   (by positivity)) s1 sn (by positivity)).trans_eq (by field_simp)
  have ub : u≤1/(q^2*k):=by
   have:=q1Z (by positivity)
    (by linarith[q7 (by linarith : (2 : ℝ)≤q*k^2) (q0 (q5 q) kp.le)] : 2*q^2*k≤q^3*k^3)
   linarith[show 1/((q : ℝ)^2*k)=2*(1/(2*q^2*k)) by field_simp]
  refine (qS ?_).trans (q4H hu (ub.trans (q1Z qx (by linarith[ql qr1 (q0 qp.le kp.le)]))))
  linarith[(qt hu ub 2).trans (q31 ((q : ℝ)^2*k) 2▸q1Z (by positivity)
   (by linarith[q7 (k1.trans qr1) (q0 (qj qp.le 3) (q5 k))] : (q : ℝ)^3*k^3≤(q^2*k)^2))]
 let K u:=(c u : ℂ)^(q-1)*starRingEnd ℂ (qf p u)
 have cs : Continuous c:=continuous_const.sub (q02 (continuous_sin.pow 2));have cK : Continuous K:=
  ((Complex.continuous_ofReal.comp cs).pow _).mul (continuous_star.comp (q1Y p))
 have Kn u : ‖K u‖=‖qf p u‖^(2*q-1):=by
  simp only[K,norm_mul,norm_pow,Complex.norm_real,q2X (cn u),RCLike.norm_conj]
  dsimp[c,k];rw[←q2F p u,←pow_mul,←pow_succ,show 2*(q-1)+1=2*q-1 by omega]
 have G r u : qf r u=(1-2*r*sin u^2 : ℝ)+(2*r*sin u*cos u : ℝ) * .I:=by
  rw[qf,show 2 * .I*(u : ℂ)=(2*u : ℝ) * .I by push_cast;ring,Complex.exp_mul_I,
   ←Complex.ofReal_cos,←Complex.ofReal_sin,cos_two_mul,cos_sq',sin_two_mul]
  push_cast;ring
 have D r : ∫ u in z2I,K u*qf r u=Z*(1-2*(r-p)*b*s : ℝ):=by
  have H u : (K u*qf r u).re=c u^q-2*(r-p)*b*(sin u^2*c u^(q-1))∧
    (K u*qf r u).im=2*(r-p)*(sin u*cos u*c u^(q-1)):=by
   simp only[K,←Complex.ofReal_pow,←q3v,G p (-u),G r u,sin_neg,cos_neg,neg_sq,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
   refine⟨?_,by ring⟩
   rw[show c u^q=c u^(q-1)*(1-k*sin u^2) by rw[←pow_succ,Nat.sub_add_cancel (by omega)]]
   dsimp[k,b];linear_combination c u^(q-1)*4*p*r*sin u^2*cos_sq_add_sin_sq u
  have hi : IntegrableOn _ z2I:=(cK.mul (q1Y r)).integrableOn_Icc
  refine Complex.ext ((integral_re hi).symm.trans ?_) ((integral_im hi).symm.trans ?_)
  · refine (q43 measurableSet_Icc fun u _=>(H u).1).trans ((integral_sub (cs.pow q).integrableOn_Icc
     (((continuous_sin.pow 2).mul (cs.pow _)).integrableOn_Icc.const_mul _)).trans ?_)
    rw[q0I,←Complex.ofReal_mul,Complex.ofReal_re,show ∫ u in z2I,(c^q) u=Z from (q53 q p).symm]
    linear_combination 2*(r-p)*b*mul_div_cancel₀ (∫ u in z2I,sin u^2*c u^(q-1)) hZ.ne'
  · refine (q43 measurableSet_Icc fun u _=>(H u).2).trans ?_
    rw[q0I,←z2i,←Complex.ofReal_mul,Complex.ofReal_im]
    have h:=intervalIntegral.integral_comp_neg (a:=-(π/2)) (b:=π/2) fun u=>sin u*cos u*c u^(q-1)
    simp only[c,sin_neg,cos_neg,neg_sq,neg_mul,neg_neg,intervalIntegral.integral_neg] at h
    rw[q5X h.symm,mul_zero]
 let M (t : Fin n->ℝ):=(∑ a : Fin S,∏ j : Fin n,qf (R ⟨a.1+j.1,qv a j⟩) (t j))/S
 have cM : Continuous M:=(continuous_finsetSum _ fun _ _=>
  continuous_finsetProd _ fun j _=>(q1Y _).comp (q0G j)).div_const _
 have ev : ((∫ t in q6 n,(∏ j,K (t j))*M t)/(Z : ℂ)^n).re=
   (∑ a : Fin S,∏ j : Fin n,(1-2*(R ⟨a.1+j.1,qv a j⟩-p)*b*s))/S:=by
  dsimp only[M];simp_rw[←mul_div_assoc,mul_sum,←prod_mul_distrib]
  rw[integral_div,integral_finsetSum univ fun a _=>z2q
   (f:=fun t=>∏ j,K (t j)*qf (R ⟨a.1+j.1,qv a j⟩) (t j))
   (continuous_finsetProd _ fun j _=>(cK.comp (q0G j)).mul ((q1Y _).comp (q0G j)))]
  simp_rw[fun a : Fin S=>q4E fun j u=>K u*qf (R ⟨a.1+j.1,qv a j⟩) u,z2i,D,prod_mul_distrib,
   prod_const,card_univ,z2F]
  rw[←mul_sum,div_right_comm,
   mul_div_cancel_left₀ _ (pow_ne_zero n (Complex.ofReal_ne_zero.2 hZ.ne'))];norm_cast
 let f (a : Fin S) := -(b^2/(2*q)*(∑ j : Fin n,qw S n (a.1+j.1))*s)-2*n/(q^3*k^3)
 have cv:=convexOn_exp.map_sum_le (t:=univ) (w:=fun _ : Fin S=>(S : ℝ)⁻¹) (p:=f)
  (fun _ _=>q3Z Sp.le) (by simp[Sp.ne']) fun _ _=>Set.mem_univ _
 simp only[smul_eq_mul,←mul_sum] at cv;rw[inv_mul_eq_div,inv_mul_eq_div] at cv
 have cq j : Continuous fun t : Fin n->ℝ=>‖qf p (t j)‖:=((q1Y p).comp (q0G j)).norm
 have ir:=z2q ((continuous_finsetProd univ fun j _=>(cq j).pow (2*q-1)).mul cM.norm)
 have cr : exp ((∑ a,f a)/S)≤(∫ t in q6 n,(∏ j,‖qf p (t j)‖^(2*q-1))*‖M t‖)/
   Z^n:=(cv.trans (q07 (qu (s:=univ) (g:=fun a : Fin S=>
   ∏ j : Fin n,(1-2*(R ⟨a.1+j.1,qv a j⟩-p)*b*s)) fun a _=>by
   have fa : f a=∑ j : Fin n,(-(b^2/(2*q)*qw S n (a.1+j.1)*s)-2/(q^3*k^3)):=by
    simp only[f,sum_sub_distrib,sum_neg_distrib,q0Q,←sum_mul,←mul_sum];ring
   rw[fa,q1b]
   exact q2W (fun _ _=>qg _) fun _ _=>V (q25 hS n _).1 (q25 hS n _).2) Sp.le)).trans (by
   rw[←ev,←Complex.ofReal_pow,Complex.div_ofReal_re]
   exact q07 ((Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans
    (q23 (z2q ((continuous_finsetProd _ fun j _=>cK.comp (q0G j)).mul cM).norm) ir q0E fun _ _=>by
     simp only[norm_mul,norm_prod,Kn,le_rfl]))) Zn.le)
 let r : ℝ:=(2*q : ℕ);have r0 : 0<r:=by positivity
 let wt (x : Bool) : ℝ:=if x then (2*q-1 : ℕ)/r else 1/r;have ws : ∑ x,wt x=1:=by
  simp only[Fintype.sum_bool,wt,↓reduceIte,Bool.false_eq_true,←add_div,
   Nat.cast_sub (by omega : 1≤2*q),Nat.cast_one,sub_add_cancel];exact div_self r0.ne'
 let B (x : Bool) (t : Fin n->ℝ):=(if x then ∏ j,‖qf p (t j)‖ else ‖M t‖)^(2*q)
 have pr t : ∏ x,B x t^wt x=(∏ j,‖qf p (t j)‖^(2*q-1))*‖M t‖:=by
  simp only[Fintype.prod_bool,B,wt,↓reduceIte,Bool.false_eq_true,←z2R _ (2*q)]
  rw[←q2j (q0g fun _ _=>norm_nonneg _),←q2j (norm_nonneg _),q2D _ r0.ne',q2D _ r0.ne',
   z2R,rpow_one,prod_pow]
 have hh:=z2g (volume.restrict (q6 n)) B
  (fun x=>z2q (by cases x<;>[exact cM.norm.pow _;
   exact (continuous_finset_prod Finset.univ fun j _=>cq j).pow (2*q)]))
  (fun x t=>qj (by cases x<;>[exact norm_nonneg _;exact Finset.prod_nonneg (s:=Finset.univ) fun j _=>norm_nonneg (qf p (t j))]) _) wt
  (fun x=>by cases x<;>[exact qH qK r0;exact qH (qM (by omega)) r0]) ws (by rwa[funext pr])
  Zn
 simp_rw[pr,Fintype.prod_bool] at hh;rw[show ∫ t in q6 n,B true t=Z^n by
  simp only[B,↓reduceIte,←prod_pow,q46 fun _ u=>‖qf p u‖^(2*q),z2i,prod_const,
   card_univ,z2F,Z,q11,←mul_assoc,mul_one_div_cancel pi_ne_zero,one_mul],div_self Zn.ne',one_rpow,
    one_mul] at hh
 have hp : exp (r*((∑ a,f a)/S))≤(∫ t in q6 n,‖M t‖^(2*q))/Z^n:=by
  change _≤((∫ t in q6 n,‖M t‖^(2*q))/Z^n)^(1/r) at hh;rw[q1g]
  exact (qt (qg _) (cr.trans hh) (2*q)).trans_eq ((z2R _ _).symm.trans
   ((rpow_mul (q9 (q3i q0E fun _ _=>qj (norm_nonneg _) _) Zn.le) _ _).symm.trans
    ((congr_arg _ (one_div_mul_cancel r0.ne')).trans (rpow_one _))))
 have av : r*((∑ a,f a)/S) = -(b^2*q0t S n*s)-4*n/(q^2*k^3):=by
  have : (∑ a : Fin S,∑ j : Fin n,qw S n (a.1+j.1))/S=q0t S n:=by
   rw[(q4c hS n).1,sum_comm,sum_div];rfl
  simp only[r,f,sum_sub_distrib,sum_neg_distrib,q0Q,←sum_mul,←mul_sum]
  rw[sub_div,mul_div_cancel_left₀ _ Sp.ne',←this];push_cast;field_simp;ring
 have p2 : exp (-(b^2*q0t S n/(2*k*q))-32*n/(q^2*k^3))*Z^n≤
   ∫ t in q6 n,‖M t‖^(2*q):=(le_div_iff₀ Zn).1 ((qS (by
  rw[av];have w:=q4X hS n;have d3:=qk (qQ qp) (q0P kp 3)
  have c2 : b^2*q0t S n≤n:=by simpa using qi (qP b▸q1K (qo _) bc) w.2 w.1 qa
  have h4 : b^2*q0t S n*(20/(q^2*k^2))≤20*(n/(q^2*k^3)):=by
   rw[show b^2*q0t S n*(20/((q : ℝ)^2*k^2))=20*(b^2*q0t S n*k)/(q^2*k^3) by field_simp,
    mul_div_assoc]
   exact q7 (q07 (by linarith[qi c2 k1 kp.le (qO n)]) d3.le) (qr 20)
  linarith[q7 sl (q0 (q5 b) w.1),q9 (qO n) d3.le,
   show b^2*q0t S n*(1/(2*q*k))=b^2*q0t S n/(2*k*q) by ring,
   mul_div_assoc (4 : ℝ) (n : ℝ) (q^2*k^3),mul_div_assoc (32 : ℝ) (n : ℝ) (q^2*k^3)])).trans hp)
 rw[q6i q S n hS R];exact (qh (by dsimp[Z];rw[q0h];field_simp;ring)).trans (q7 p2 (by positivity))
private def qc (n : ℕ) (t : Fin n → ℝ) (j : ℤ) : ℝ :=
 if h : 0 ≤ j ∧ j < (n : ℤ) then t (Fin.mk j.toNat (by omega)) else 0
private noncomputable def qR (n : ℕ) (t s : Fin n → ℝ) (σ : ℝ) (d : ℤ) : ℝ :=
 (∑ j : Fin n, qE (t j + σ * qc n s ((j.1 : ℤ) - d)) ^ 2) +
 (∑ k : Fin n, if 0 ≤ (k.1 : ℤ) + d ∧ (k.1 : ℤ) + d < (n : ℤ) then 0 else qE (s k) ^ 2)
private noncomputable def q0B (n) (h : ℕ) (t : Fin n -> ℝ) : ℝ :=
 ∑ j : Fin n,qE (t j-qc n t ((j.1 : ℤ)-h))^2
private theorem z2c (n z) : Continuous fun t : Fin n -> ℝ=>qc n t z :=by
 unfold qc;split_ifs;exacts[q0G _,continuous_const]
private theorem z2p (n h b) : Continuous fun t : Fin n -> ℝ=>exp (-b*q0B n h t) :=
 q1e (q02 (qW fun j _=>(q1y.comp ((q0G j).sub (z2c n _))).pow 2))
private theorem z2r (n u d) :
 Continuous fun x : (Fin n -> ℝ) × (Fin n -> ℝ)=>qR n x.1 x.2 u d :=
 (qW fun j _=>(q1y.comp (((q0G j).comp continuous_fst).add
  (q02 ((z2c n _).comp continuous_snd)))).pow 2).add (qW fun k _=>by
   split_ifs;exacts[continuous_const,(q1y.comp ((q0G k).comp continuous_snd)).pow 2])
private theorem q4d {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (x : ℝ) : qE (σ * x) = qE x := by
 rcases hσ with rfl|rfl<;>simp[q5T]
private theorem q4b {n} (t s : Fin n -> ℝ) {u : ℝ} (hu : u=1∨u = -1) (d : ℤ) (I : Finset ℤ) :
 ∑ z∈I,qE (qc n t z+u*qc n s (z-d))^2 ≤ qR n t s u d :=by
 let P (z : ℤ):=0≤z∧z<n;let A:=univ.image fun j : Fin n=>(j.1 : ℤ)
 let B:=(univ.filter fun k : Fin n=>¬P (k.1+d)).image fun k=>(k.1 : ℤ)+d;rw[←sum_filter_ne_zero]
 refine (sum_le_sum_of_subset_of_nonneg (t:=A∪B) (fun z hz=>?_)
  fun _ _ _=>q5 _).trans_eq ((sum_union (disjoint_left.2 fun _ a b=>by
   obtain⟨j,_,rfl⟩:=mem_image.1 a;obtain⟨k,hk,e⟩:=mem_image.1 b
   exact z2f hk (by dsimp[P];omega))).trans ?_)
 · by_cases p : P z
   · exact mem_union_left _ (mem_image.2 ⟨⟨z.toNat,by omega⟩,mem_univ _,by dsimp;omega⟩)
   · have q : P (z-d):=by
      by_contra q;refine z2f hz ?_;dsimp[P] at p q;simp only[qc,dif_neg p,dif_neg q,mul_zero,
       add_zero,qE];norm_num
     exact mem_union_right _ (mem_image.2 ⟨⟨(z-d).toNat,by omega⟩,
      mem_filter.2 ⟨mem_univ _,by dsimp[P] at *;omega⟩,by dsimp;omega⟩)
 · rw[qR,sum_image fun _ _ _ _ _=>Fin.ext (by omega),
    sum_image fun _ _ _ _ _=>Fin.ext (by omega),sum_filter]
   refine congr_arg₂ _ (qF fun j _=>by
    simp[qc,show 0≤(j.1 : ℤ)∧(j.1 : ℤ)<n by omega]) (qF fun k _=>?_)
   split_ifs with h;· rfl
   rw[qc,dif_neg h];simp[qc,show 0≤(k.1 : ℤ)∧(k.1 : ℤ)<n by omega,q4d hu]
private theorem q4J {S n : ℕ} {ρ : Fin (S + n) → ℝ} {kp : ℝ}
 (hρ : ∀ x, kp / 2 ≤ 4 * ρ x * (1 - ρ x)) (hkp : 0 ≤ kp) (t s : Fin n → ℝ) {σ : ℝ}
 (hσ : σ = 1 ∨ σ = -1) (a ap : Fin S) : ‖q0k S n ρ t (fun k => σ * s k) a ap‖ ≤
 Real.exp (-(kp / π ^ 2) * qR n t s σ ((ap.1 : ℤ) - (a.1 : ℤ))) := by
 have o x u : ‖qf (ρ x) u‖≤exp (-(kp/π^2)*qE u^2):=(q6H (ρ x) u).trans (qS (by
  have h:=qt (q0 (q9 qe pi_pos.le) (q3R u)) (q5m u) 2;rw[qP,q0h,q1f] at h
  have:=qi (show kp/4≤2 * ρ x*(1 - ρ x) by linarith[hρ x]) h (by positivity) (by linarith[hρ x])
  linarith[show kp/4*(2^2/π^2*qE u^2)=kp/π^2*qE u^2 by ring]))
 simp only[q0k,norm_mul,norm_prod,qR,mul_add,q00,mul_sum,q1b]
 rw[mul_right_comm,←prod_mul_distrib];set d:=(ap.1 : ℤ)-a.1
 refine qi (q2W (fun _ _=>q0 (norm_nonneg _) (norm_nonneg _)) fun j _=>?_)
  (q2W (fun _ _=>norm_nonneg _) fun k _=>?_) (q0g fun _ _=>norm_nonneg _)
  (q0g fun _ _=>qg _)
 · have i : ap.1≤a.1+j.1∧a.1+j.1<ap.1+n↔0≤(j.1 : ℤ)-d∧(j.1 : ℤ)-d<n:=by omega
   by_cases h : ap.1≤a.1+j.1∧a.1+j.1<ap.1+n
   · rw[if_pos h,dif_pos h,norm_one,one_mul,qc,dif_pos (i.1 h),
      show (⟨((j.1 : ℤ)-d).toNat,_⟩ : Fin n)=⟨a.1+j.1-ap.1,qD h⟩ from
       Fin.ext (by dsimp[d];omega)];exact o _ _
   · simp only[if_neg h,dif_neg h,norm_one,mul_one,qc,dif_neg (mt i.2 h),mul_zero,
      add_zero];exact o _ _
 · have i : a.1≤ap.1+k.1∧ap.1+k.1<a.1+n↔0≤(k.1 : ℤ)+d∧(k.1 : ℤ)+d<n:=by omega
   by_cases h : a.1≤ap.1+k.1∧ap.1+k.1<a.1+n
   · simp[h,i.1 h]
   rw[if_neg h,if_neg (mt i.2 h),←q4d hσ];exact o _ _
private theorem q5r {n} (t s : Fin n -> ℝ) {w : ℝ} (hw : w=1∨w = -1) {x y : ℤ} (ne : x≠y) :
 q0B n (x-y).natAbs t+q0B n (x-y).natAbs s ≤ 4*(qR n t s w x+qR n t s w y) :=by
 let f (z d : ℤ):=qE (qc n t z+w*qc n s (z-d))^2
 have B c d : ∑ j : Fin n,f (j.1+c) d≤qR n t s w d:=by
  rw[←sum_image (f:=(f · d)) fun _ _ _ _ _=>Fin.ext (by omega)];exact q4b t s hw d _
 have Q u v : qE (u-v)^2≤2*(qE u^2+qE v^2):=by linarith[qt (q3R _) (q4W u v) 2,q5 (qE u-qE v)]
 have Z {u : Fin n->ℝ} (j : Fin n) : qc n u j.1=u j:=by
  simp[qc,show 0≤(j.1 : ℤ)∧(j.1 : ℤ)<n by omega]
 have X {a b : ℤ} (ab : b<a) :
   q0B n (a-b).natAbs t+q0B n (a-b).natAbs s≤4*(qR n t s w a+qR n t s w b):=by
  set h:=(a-b).natAbs
  have L (u : Fin n->ℝ) (c1 d1 c2 d2 : ℤ) (e : ∀ j : Fin n,qE (u j-qc n u (j.1-h))=
    qE ((qc n t (j.1+c1)+w*qc n s (j.1+c1-d1))-(qc n t (j.1+c2)+w*qc n s (j.1+c2-d2)))) :
    q0B n h u≤2*(qR n t s w d1+qR n t s w d2):=((by rw[←q2M,q0O];exact qu fun j _=>e j▸Q _ _ :
    q0B n h u≤2*((∑ j : Fin n,f (j.1+c1) d1)+∑ j : Fin n,f (j.1+c2) d2))).trans
    (q7 (q0f (B c1 d1) (B c2 d2)) qe)
  linarith[L t 0 a (-h) b fun j=>congr_arg qE (by
    rw[add_zero,Z,show (j.1 : ℤ) + -h-b=j.1-a by omega,←sub_eq_add_neg];ring),
   L s b b (a-h) a fun k=>(q4d hw _).symm.trans (congr_arg qE (by
    rw[add_sub_cancel_right,Z,show (k.1 : ℤ)+(a-h)=k.1+b by omega,
     show (k.1 : ℤ)+b-a=k.1-h by omega];ring))]
 rcases lt_or_gt_of_ne ne with h|h
 · rw[show (x-y).natAbs=(y-x).natAbs by omega,add_comm (qR ..)];exact X h
 exact X h
private theorem q5k {n h} (hh : 0 < h) (t : Fin n -> ℝ) (g : ℝ -> ℝ) (g0 : ∀ x,0 ≤ g x)
 (ga : ∀ x y,g (x+y) ≤ g x+g y) : ∑ j,g (t j)^2 ≤ (((n+h-1)/h : ℕ) : ℝ)^2*
 ∑ j,g (t j-qc n t (j.1-h))^2 :=by
 set M:=(n+h-1)/h;let d j:=g (t j-qc n t (j.1-h))
 let F r:=univ.filter fun i : Fin n=>i.1 % h=r
 have hM r : ((F r).card : ℝ)≤M:=q16 ((card_le_card_of_injOn (fun j : Fin n=>j.1/h)
  (fun j _=>mem_range.2 (by
   rw[show M=(n-1+h)/h by dsimp[M];have:=j.2;congr 1;omega,
    Nat.add_div_right _ hh];exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
  fun i hi j hj (e : i.1/h=j.1/h)=>Fin.ext (by
   rw[←Nat.div_add_mod i.1 h,←Nat.div_add_mod j.1 h,e,z2f (mem_coe.1 hi),
    z2f (mem_coe.1 hj)])).trans_eq (card_range M))
 have T : ∀ m (j : Fin n),j.1=m->g (t j)≤∑ i∈(F (j.1 % h)).filter (·.1≤m),d i:=by
  intro m;refine Nat.strongRecOn m fun m ih j hm=>?_;subst hm
  have jm : j∈(F (j.1 % h)).filter (·.1≤j.1):=mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,rfl⟩,le_rfl⟩
  by_cases hj : j.1<h
  · exact (by dsimp[d];rw[qc,dif_neg (by omega),sub_zero] :
     g (t j)=d j).trans_le (q2b (f:=d) (fun _ _=>g0 _) jm)
  · have hr : (j.1-h) % h=j.1 % h:=by rw[←Nat.add_mod_right (j.1-h) h,Nat.sub_add_cancel (by omega)]
    have he : t j=t ⟨j.1-h,by omega⟩+(t j-qc n t (j.1-h)):=by
     rw[qc,dif_pos ⟨by omega,by omega⟩,show (⟨((j.1 : ℤ)-h).toNat,_⟩ : Fin n)=
      ⟨j.1-h,by omega⟩ from Fin.ext (by dsimp;omega)];ring
    refine (he▸ga _ _).trans ((add_le_add_left (ih (j.1-h) (by omega) ⟨_,_⟩ rfl) _).trans ?_)
    rw[add_comm,←sum_insert (f:=d) fun m=>by have:=z2f m;omega]
    exact sum_le_sum_of_subset_of_nonneg (insert_subset_iff.2 ⟨jm,fun i hi=>by
     obtain⟨a,b⟩:=mem_filter.1 hi;exact mem_filter.2 ⟨hr▸a,by omega⟩⟩) fun _ _ _=>g0 _
 have P j : g (t j)^2≤M*∑ i∈F (j.1 % h),d i^2:=(qt (g0 _) ((T j.1 j rfl).trans
   (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _=>g0 _)) 2).trans
   ((by simpa[mul_comm] using sum_mul_sq_le_sq_mul_sq (F (j.1 % h)) d 1 :
    _≤(F (j.1 % h)).card*∑ i∈F (j.1 % h),d i^2).trans
    (ql (hM _) (qL fun _ _=>q5 _)))
 have S (u : _->ℝ) : ∑ j,u j=∑ r∈range h,∑ j∈F r,u j:=
  (sum_fiberwise_of_maps_to (fun j _=>mem_range.2 (Nat.mod_lt j.1 hh)) u).symm
 rw[S,S fun j=>d j^2,mul_sum];refine qu fun r _=>(qu fun j i=>z2f i▸P j).trans ?_
 rw[sum_const,nsmul_eq_mul,←mul_assoc,sq];exact ql (ql (hM r) (qO M)) (qL fun _ _=>q5 _)
private theorem q5l {n h} (hh : 0 < h) {t : Fin n -> ℝ} (ht : t∈q6 n) :
 ∑ j,t j^2 ≤ (((n+h-1)/h : ℕ) : ℝ)^2*q0B n h t :=
 (qF fun j _=>by rw[q3o (q1m (ht j trivial)),qP]).trans_le (q5k hh t qE q3R q4f)
private theorem q6j {n h : ℕ} (hh : 0 < h) (t : Fin n → ℝ) :
 ∑ j : Fin n, t j ^ 2 ≤ (((n + h - 1) / h : ℕ) : ℝ) ^ 2 *
 ∑ j : Fin n, (t j - qc n t ((j.1 : ℤ) - (h : ℤ))) ^ 2 := by
 simpa only[qP] using q5k hh t abs qo q0N
private theorem q5C {b : ℝ} (hb : 0 < b) (c : ℝ) : ∫ u in z2I,exp (-b*qE (u+c)^2) ≤ √(π/b) :=by
 let g u:=exp (-b*qE u^2)
 have i x y : IntervalIntegrable g volume x y:=(q1e (q02 (q1y.pow 2))).intervalIntegrable x y
 have s : ∫ x in π/2..π/2+c,g x=∫ x in -(π/2)..-(π/2)+c,g x:=by
  simpa only[g,q6Y,show -(π/2)+π=π/2 by ring,add_right_comm _ c π] using
   (intervalIntegral.integral_comp_add_right g π (a:=-(π/2)) (b:=-(π/2)+c)).symm
 rw[←z2i,intervalIntegral.integral_comp_add_right g c,
  ←intervalIntegral.integral_add_adjacent_intervals (i _ (π/2)) (i _ _),s,add_comm,
  intervalIntegral.integral_add_adjacent_intervals (i _ _) (i _ _),z2i,
  q43 (g:=fun u=>exp (-b*u^2)) measurableSet_Icc fun u hu=>by
   dsimp[g];rw[q3o (q1m hu),qP],←integral_gaussian b]
 exact setIntegral_le_integral (z2G hb) (.of_forall fun _=>qg _)
private theorem q6s {n h} (hh : 0 < h) {b : ℝ} (hb : 0 < b) :
 ∫ t in q6 n,exp (-b*q0B n h t) ≤ √(π/b)^n :=by
 induction n with
 | zero=>simpa[q0B] using (q46 (n:=0) fun _ _=>1).le
 | succ m ih=>
  let e:=MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1)=>ℝ) (.last m)
  have pr : e ⁻¹' (z2I×ˢq6 m)=q6 (m+1):=by
   ext t;simp only[Set.mem_preimage,Set.mem_prod,q6,Set.mem_univ_pi,e,
    MeasurableEquiv.piFinSuccAbove_apply,Fin.insertNthEquiv_symm_apply,Fin.removeNth_last,
    Fin.init_def]
   exact⟨fun x j=>Fin.lastCases x.1 x.2 j,fun x=>⟨x _,fun i=>x i.castSucc⟩⟩
  have sp p : exp (-b*q0B (m+1) h (e.symm p))=
    exp (-b*q0B m h p.2)*exp (-b*qE (p.1 + -qc m p.2 (m-h))^2):=by
   have k i : e.symm p i.castSucc=p.2 i:=by simp[e,Fin.insertNthEquiv_last]
   have x (z : ℤ) (hz : z<m) : qc (m+1) (e.symm p) z=qc m p.2 z:=by
    by_cases z0 : 0≤z
    · simp only[qc,dif_pos (⟨z0,by omega⟩ : 0≤z∧z<↑(m+1)),
       dif_pos (⟨z0,hz⟩ : 0≤z∧z<m)];exact k ⟨z.toNat,by omega⟩
    · simp[qc,z0]
   rw[←q00,←mul_add,←sub_eq_add_neg];congr 2
   simp only[q0B,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last]
   exact congr_arg₂ _ (qF fun i _=>by rw[k,x _ (by omega)]) (by
    rw[show e.symm p (.last m)=p.1 by simp[e,Fin.insertNthEquiv_last],x _ (by omega)])
  have ch:=(volume_preserving_piFinSuccAbove (fun _ : Fin (m+1)=>ℝ)
   (.last m)).setIntegral_preimage_emb e.measurableEmbedding
   (fun p=>exp (-b*q0B (m+1) h (e.symm p))) (z2I×ˢq6 m)
  rw[pr] at ch;have hi : Integrable (fun p : ℝ×(Fin m->ℝ)=>
    exp (-b*q0B m h p.2)*exp (-b*qE (p.1 + -qc m p.2 (m-h))^2))
    ((volume.restrict z2I).prod (volume.restrict (q6 m))):=by
   rw[Measure.prod_restrict];exact (((z2p m h b).comp continuous_snd).mul
    (q1e (q02 ((q1y.comp (continuous_fst.add ((z2c m _).comp continuous_snd).neg)).pow
     2)))).continuousOn.integrableOn_compact (isCompact_Icc.prod q1a)
  refine ((q43 (g:=fun t=>exp (-b*q0B (m+1) h (e.symm (e t)))) q0E fun _ _=>by
   simp).trans ch).trans_le ?_
  simp_rw[sp];rw[show (volume : Measure (ℝ×_)).restrict _=_ from
   (Measure.prod_restrict _ _).symm,integral_prod_symm _ hi];simp_rw[q0I]
  refine (q23 (hi.integral_prod_right.congr (.of_forall fun _=>by dsimp only;exact q0I _ _))
   (z2q (f:=fun y=>exp (-b*q0B m h y)*√(π/b)) ((z2p m h b).mul continuous_const)) q0E
   fun _ _=>q7 (q5C hb _) (qg _)).trans ?_
  rw[integral_mul_const,pow_succ];exact ql ih (qA _)
private theorem q6q {n} {b : ℝ} (hb : 0 < b) (w : ℝ) (d : ℤ) :
 ∫ x in q6 n×ˢq6 n,exp (-b*qR n x.1 x.2 w d) ≤ π^n*√(π/b)^n :=by
 let f (x : (Fin n->ℝ)×(Fin n->ℝ)):=∏ j : Fin n,exp (-b*qE (x.1 j+w*qc n x.2 (j.1-d))^2)
 have cf : Continuous f:=continuous_finsetProd _ fun j _=>q1e (q02 ((q1y.comp
  (((q0G j).comp continuous_fst).add (q02 ((z2c n _).comp continuous_snd)))).pow 2))
 have hi : Integrable f ((volume.restrict (q6 n)).prod (volume.restrict (q6 n))):=by
  rw[Measure.prod_restrict];exact q20 cf (q1a.prod q1a)
 refine (q23 (q20 (q1e (q02 (z2r n w d))) (q1a.prod q1a)) (q20 cf (q1a.prod q1a))
  (q0E.prod q0E) fun x _=>?_).trans ?_
 · simp only[f,←q1b,←mul_sum,qR];exact qS (by
    linarith[q0 hb.le (qL (s:=univ) fun k _=>q7m (0≤(k.1 : ℤ)+d∧(k.1 : ℤ)+d<n) (q5 (qE (x.2 k))))])
 · refine (by rw[Measure.volume_eq_prod,←Measure.prod_restrict];exact integral_prod_symm f hi :
    _=∫ s in q6 n,∫ t in q6 n,f (t,s)).le.trans
    ((q23 (g:=fun _=>√(π/b)^n) hi.integral_prod_right
    (integrableOn_const q1a.measure_lt_top.ne) q0E fun s _=>?_).trans_eq
    (by simpa[sub_neg_eq_add,add_halves,mul_comm] using
     congr_arg (· * √(π/b)^n) (q46 (n:=n) fun _ _=>1)))
   dsimp[f];rw[q46 fun j u=>exp (-b*qE (u+w*qc n s (j.1-d))^2)]
   simpa only[z2i,prod_const,card_univ,z2F] using q2W (s:=(univ : Finset (Fin n)))
     (fun _ _=>q3i measurableSet_Icc fun _ _=>qg _) fun _ _=>q5C hb _
private theorem q5s {q} (d : Fin (2 * q) -> ℤ) : ∀ m (s : Finset (Fin (2 * q))), s.card = 2 * m →
 let e := (s.sup fun u=>(s.filter (d · = d u)).card)-m
 ∃ (P : List (Fin (2*q) × Fin (2*q))) (W : List (Fin (2*q))),P.length=m-e∧
 W.length=2*e∧(∀ p∈P,p.1∈s∧p.2∈s∧d p.1≠d p.2)∧(∀ g,
 ∑ b∈s,g b=(P.map fun p=>g p.1+g p.2).sum+(W.map (g : _ -> ℝ)).sum) :=by
 intro m;induction m with
 | zero=>intro s hs;rw[card_eq_zero.1 hs];exact⟨[],[],by simp⟩
 | succ m ih=>
  intro s hs e;let F x:=s.filter (d · = d x);let c x:=(F x).card
  have D {x y} (h : d x≠d y) : Disjoint (F x) (F y):=
   disjoint_filter.2 fun _ _ a b=>h (a.symm.trans b)
  have U {a b} (h : Disjoint a b) (x : a⊆s) (y : b⊆s) : a.card+b.card≤2*(m+1):=
   hs▸(card_union_of_disjoint h).symm.trans_le (card_le_card (union_subset x y))
  obtain⟨u,hu,hm⟩:=exists_max_image s c (card_pos.1 (by omega))
  have hL : s.sup c=c u:=le_antisymm (Finset.sup_le hm) (Finset.le_sup (f:=c) hu)
  have Lu : c u≤2*(m+1):=hs▸card_filter_le s _;by_cases ha : c u=2*(m+1)
  · have : e=m+1:=by dsimp[e];rw[hL,ha];omega
    exact⟨[],s.toList,by simp[this],by rw[length_toList,hs,this],by simp,by simp⟩
  obtain⟨v,hv,m2⟩:=exists_max_image (s.filter (d · ≠ d u)) c (card_pos.1 (by
   have h : (F u).card+(s.filter (d · ≠ d u)).card=_:=card_filter_add_card_filter_not _
   rw[hs] at h;change (F u).card≤_ at Lu;change (F u).card≠_ at ha;omega))
  obtain⟨vs,dv⟩:=mem_filter.1 hv;let t:=(s.erase u).erase v
  have sb : t⊆s:=(erase_subset _ _).trans (erase_subset _ _)
  have vm : v∈s.erase u:=mem_erase.2 ⟨fun h=>dv (h▸rfl),vs⟩
  have ht : t.card=2*m:=by rw[card_erase_of_mem vm,card_erase_of_mem hu,hs];omega
  let c' x:=(t.filter (d · = d x)).card
  have le x : c' x≤c x:=card_le_card (filter_subset_filter _ sb)
  have cu {x} (hx : d x=d u) : c' x=c u-1:=by
   dsimp[c',c];rw[show t.filter (d · = d x)=(F u).erase u by
    ext;simp only[t,F,hx,mem_filter,mem_erase]
    exact⟨fun h=>⟨h.1.2.1,h.1.2.2,h.2⟩,fun h=>⟨⟨fun r=>dv (r▸h.2.2),h.1,h.2.1⟩,h.2.2⟩⟩,
    card_erase_of_mem (s:=F u) (mem_filter.2 ⟨hu,rfl⟩)]
  have ub : t.sup c'≤max m (c u-1):=Finset.sup_le fun x hx=>by
   have:=le x;by_cases h1 : d x=d u;· rw[cu h1];omega
   by_cases h2 : m+1<c u
   · have:=U (D h1) (filter_subset _ s) (filter_subset _ s);change c x+c u≤_ at *;omega
   by_cases h3 : d x=d v
   · have : c' x≤c v-1:=(card_le_card (t:=(F v).erase v) fun w hw=>by
      simp only[t,F,mem_filter,mem_erase] at hw ⊢
      exact⟨hw.1.1,hw.1.2.2,hw.2.trans h3⟩).trans_eq
      (card_erase_of_mem (s:=F v) (mem_filter.2 ⟨vs,rfl⟩))
     have:=hm v vs;omega
   · have h:=U (disjoint_union_left.2 ⟨D h1,D dv⟩)
      (union_subset (filter_subset _ s) (filter_subset _ s)) (filter_subset _ s)
     rw[card_union_of_disjoint (D h3)] at h;change c x+c v+c u≤_ at h
     have:=m2 x (mem_filter.2 ⟨sb hx,h1⟩);have:=hm x (sb hx);omega
  have he : t.sup c'-m=e:=by
   dsimp[e];rw[hL];by_cases h2 : m+1<c u
   · obtain⟨w,hw⟩ : ((F u).erase u).Nonempty:=card_pos.1 (by
      rw[card_erase_of_mem (s:=F u) (mem_filter.2 ⟨hu,rfl⟩)];change 0<c u-1;omega)
     obtain⟨wu,ws,dw⟩:=by simpa only[F,mem_erase,mem_filter] using hw
     have:=cu dw▸Finset.le_sup (s:=t) (f:=c') (mem_erase.2 ⟨fun r=>dv (r▸dw),mem_erase.2 ⟨wu,ws⟩⟩)
     omega
   · omega
  obtain⟨P,W,Pc,Wc,hP,hg⟩:=ih t ht
  refine⟨(u,v) :: P,W,by rw[List.length_cons,Pc,he];dsimp[e];omega,he▸Wc,fun p hp=>?_,fun g=>by
    rw[List.map_cons,List.sum_cons,←add_sum_erase s g hu,←add_sum_erase _ g vm,hg g];ring⟩
  rcases List.mem_cons.1 hp with rfl|h
  · exact⟨hu,vs,dv.symm⟩
  exact⟨sb (hP p h).1,sb (hP p h).2.1,(hP p h).2.2⟩
private noncomputable def q08 : ℝ := 1 / (2 * (16 * (160 : ℝ) ^ 4 * Real.exp 8) ^ 8)
private theorem q5P : 0 < q08∧q08 < 1/8 := ⟨by unfold q08;positivity,by
  rw[q08,one_div_lt_one_div (by positivity) q1t]
  linarith[qt (qr 10) (by linarith[one_le_exp q18] : (10 : ℝ)≤16*160^4*exp 8) 8]⟩
private def qy (c : Bool) : ℝ := if c then 1 else -1
private theorem q3s (c : Bool) : qy c = 1 ∨ qy c = -1 := by cases c<;>simp[qy]
private def q0C (q h0 : ℕ) (d : Fin (2 * q) → ℤ) : ℕ := (Finset.univ.filter fun i : Fin q =>
 h0 ≤ (d (Fin.mk (2 * i.1) (qX i)) - d (Fin.mk (2 * i.1 + 1) (qU i))).natAbs).card
private noncomputable def qd (S : ℕ) : Finset ℤ := Finset.Icc (-(S : ℤ) + 1) ((S : ℤ) - 1)
private noncomputable def qT (q S : ℕ) : Finset (Fin (2 * q) → ℤ) :=
 Fintype.piFinset fun _ : Fin (2 * q) => Finset.Icc (-(S : ℤ) + 1) ((S : ℤ) - 1)
private theorem z2s {q} (w : Fin q -> Bool) (c : Bool) :
 (univ.filter fun b=>w (z2h b)=c).card=2*(univ.filter (w · = c)).card :=by
 simp only[card_filter,q56 q,mul_sum];refine sum_congr rfl fun i _=>?_
 change (if w (z2h (z20 i))=c then 1 else 0)+(if w (z2h (z21 i))=c then 1 else 0)=_
 rw[(z2e i).1,(z2e i).2];split_ifs<;>omega
private theorem z2z {q : ℕ} {n} {k Z : ℝ} (hq : 0 < q) (hk : 0 < k)
 (hZ : 1 / 2 * √(π / (q * k)) ≤ Z) : (Z ^ (2 * n))⁻¹ ≤ (4 * q * k / π) ^ n := by
 have qp:=qM hq;have d : 0<4*q*k:=qk (qk q0v qp) hk
 rw[q2a,←inv_pow,←inv_div π];refine qt (q3Z (q5 Z)) (inv_anti₀ (qH pi_pos d) ?_) n
 have:=qt (by positivity) hZ 2;rw[q0h,q0d (q9 pi_pos.le (q0 qp.le hk.le))] at this
 linarith[show (1/2 : ℝ)^2*(π/(q*k))=π/(4*q*k) by ring]
private theorem q6x {q S n : ℕ} (hS : 0 < S) (ρ : Fin (S + n) → ℝ) {kp : ℝ}
 (hρ : ∀ x, kp / 2 ≤ 4 * ρ x * (1 - ρ x)) (hkp : 0 ≤ kp) (t s : Fin n → ℝ) :
 q06 q S n ρ t s ≤ (1 / 2 : ℝ) ^ q * ∑ σ : Fin q → Bool, ∑ d ∈ qT q S,
 (∏ b : Fin (2 * q), q8 S (d b)) * Real.exp (-(kp / π ^ 2) * ∑ b : Fin (2 * q),
 qR n t s (qy (σ (Fin.mk (b.1 / 2) (qV b)))) (d b)) := by
 have M c : ‖q0Z S n ρ t (fun k=>qy c*s k)‖≤∑ d∈qd S,q8 S d*exp (-(kp/π^2)*qR n t s (qy c) d):=by
  have p:=qQ (qM hS);rw[q0Z,norm_div,←Complex.ofReal_pow,Complex.norm_real,q2X p.le,div_le_iff₀ p]
  refine (le_trans (by rw[Fintype.sum_prod_type];exact (q2K _ _).trans (qu fun _ _=>q2K _ _))
   (qu fun (x : Fin S×Fin S) _=>q4J hρ hkp t s (q3s c) x.1 x.2)).trans_eq ?_
  rw[←sum_fiberwise_of_maps_to (t:=qd S) (g:=fun x : Fin S×Fin S=>(x.2.1 : ℤ)-x.1.1)
   (fun _ _=>mem_Icc.2 ⟨by omega,by omega⟩),sum_mul]
  exact qF fun d _=>by rw[qF fun _ h=>by rw[z2f h],sum_const,nsmul_eq_mul,←q3r,div_mul_eq_mul_div,
   q2f _ p.ne']
 rw[q06,q1f,show (‖q0Z S n ρ t s‖^2+‖q0Z S n ρ t (fun k => -s k)‖^2)^q=
   ∑ w : Fin q->Bool,∏ i,‖q0Z S n ρ t (fun k=>qy (w i)*s k)‖^2 by
   rw[←Fintype.prod_sum fun (_ : Fin q) c=>‖q0Z S n ρ t fun k=>qy c*s k‖^2]
   simp[qy],div_eq_inv_mul,←one_div,q31]
 refine q7 (qu fun w _=>(?_ : _≤∏ b,∑ d∈qd S,
  q8 S d*exp (-(kp/π^2)*qR n t s (qy (w (z2h b))) d)).trans_eq ?_) (by positivity)
 · rw[q3T q];refine q2W (fun _ _=>q5 _) fun i _=>?_
   rw[(z2e i).1,(z2e i).2,←sq];exact qt (norm_nonneg _) (M _) 2
 · rw[prod_univ_sum];exact qF fun _ _=>by rw[prod_mul_distrib,←q1b,mul_sum]
private theorem q6t {q : ℕ} {n} (hq : 0 < q) {k Z : ℝ} (hk : 0 < k) (k1 : k ≤ 1)
 (hZ : 1 / 2 * √(π / (q * k)) ≤ Z) (hn : n ≤ 4 * q) (o : Fin q -> Bool) (d : Fin (2*q) -> ℤ) :
 let P c := univ.filter fun b=>o (z2h b)=c
 let E c := (P c).sup (fun u=>((P c).filter (d · = d u)).card)-(univ.filter (o · = c)).card
 (∫ x in q6 n×ˢq6 n,exp (-(k/π^2)*∑ b,qR n x.1 x.2 (qy (o (z2h b))) (d b)))/
 Z^(2*n) ≤ ((160 : ℝ)^4)^q*((256*(q : ℝ))^((n : ℝ)/(2*q)))^ (E true+E false) :=by
 intro P E;have qp:=qM hq;have Z2:=q0P (lt_of_lt_of_le (by positivity) hZ) (2*n)
 let Q c:=(univ.filter (o · = c)).card;have qpm : Q true+Q false=q:=by
  simpa[Q] using card_filter_add_card_filter_not (o · = true) (s:=univ)
 obtain⟨Ap,Bp,Apc,Bpc,hAp,gp⟩:=q5s d (Q true) (P true) (z2s o true)
 obtain⟨Am,Bm,Amc,Bmc,hAm,gm⟩:=q5s d (Q false) (P false) (z2s o false);have he c : E c≤Q c:=by
  have : (P c).sup (fun u=>((P c).filter (d · = d u)).card)≤2*Q c:=
   Finset.sup_le fun _ _=>z2s o c▸card_filter_le (P c) _
  dsimp[E,Q] at *;omega
 let A:=Ap ++ Am;let B:=Bp ++ Bm;set e:=E true+E false;have:=he true;have:=he false
 have Ac : A.length=q-e:=by
  simp only[A,List.length_append,Apc,Amc];change Q true-E true+(Q false-E false)=_;omega
 have Bc : B.length=2*e:=by
  simp only[B,List.length_append,Bpc,Bmc];change 2*E true+2*E false=_;omega
 set c:=k/π^2;have cp:=qH hk (qQ pi_pos);let g (x : _×_) b:=qR n x.1 x.2 (qy (o (z2h b))) (d b)
 let F : Fin A.length⊕Fin B.length->_->ℝ:=
  Sum.elim (fun i x => -q*c*(g x (A.get i).1+g x (A.get i).2)) fun i x => -(2*q)*c*g x (B.get i)
 let wt : Fin A.length⊕Fin B.length->ℝ:=Sum.elim (fun _=>1/(q : ℝ)) fun _=>1/(2*(q : ℝ))
 have ws : ∑ i,wt i=1:=by simp[wt,Ac,Bc,Nat.cast_sub (by omega : e≤q)];field_simp;ring
 have ls {α} (L : List α) (f : α->ℝ) : ∑ i : Fin L.length,f (L.get i)=(L.map f).sum:=by
  induction L with | nil=>simp | cons _ _ ih=>exact (Fin.sum_univ_succ _).trans (congr_arg _ ih)
 have pt x : -c*∑ b,g x b=∑ i,wt i*F i x:=by
  have ds : Disjoint (P true) (P false):=disjoint_filter.2 fun _ _ a b=>by simp[a] at b
  rw[Fintype.sum_sum_type,show (univ : Finset _)=P true∪P false by
   ext b;cases h : o (z2h b)<;>simp[P,h],sum_union ds,gp,gm]
  simp only[wt,F,Sum.elim_inl,Sum.elim_inr,←mul_sum];rw[ls A fun p=>g x p.1+g x p.2,ls B (g x)]
  simp only[A,B,List.map_append,List.sum_append];field_simp;ring
 have Fc i : Continuous fun x=>exp (F i x):=by
  cases i<;>[exact q1e (q02 ((z2r ..).add (z2r ..)));exact q1e (q02 (z2r ..))]
 let K:=q6 n×ˢq6 n;have cK : IsCompact K:=q1a.prod q1a;have mK : MeasurableSet K:=q0E.prod q0E
 have hh:=z2g (volume.restrict K) (fun i x=>exp (F i x)) (fun i=>q20 (Fc i) cK)
  (fun _ _=>qg _) wt (fun i=>by cases i<;>simp[wt,qp]) ws
  (by
   simp_rw[←q3Y,mul_comm (F _ _),←q1b,←pt]
   exact q20 (q1e (q02 (qW fun _ _=>z2r ..))) cK) Z2
 simp_rw[←q3Y,mul_comm (F _ _),←q1b,←pt] at hh;rw[Fintype.prod_sum_type] at hh
 have Zi:=z2z (n:=n) hq hk hZ
 have fn i : 0≤(∫ x in K,exp (F i x))/Z^(2*n):=q9 (q3i mK fun _ _=>qg _) Z2.le
 refine hh.trans (qi ((q2W (fun _ _=>q13 (fn _) _) fun i _=>rpow_le_rpow (fn _)
  (?_ : _≤(160 : ℝ)^n) (by simp[wt,qp.le])).trans ?_) ((q2W (fun _ _=>q13 (fn _) _)
   fun i _=>rpow_le_rpow (fn _) (?_ : _≤(256*(q : ℝ))^((n : ℝ)/2))
    (by simp[wt,qp.le])).trans_eq ?_) (q0g fun _ _=>q13 (fn _) _) (qj (q1L 160) q))
 · set p:=A.get i;have hs : o (z2h p.2)=o (z2h p.1)∧d p.1≠d p.2:=by
    rcases List.mem_append.1 (A.get_mem i) with h|h<;>
     [obtain⟨a,b,r⟩:=hAp _ h;obtain⟨a,b,r⟩:=hAm _ h]<;>exact⟨(z2f b).trans (z2f a).symm,r⟩
   set h0:=(d p.1-d p.2).natAbs;set b:=(q : ℝ)*c/4;have hb : 0<b:=by positivity
   let gb (t : Fin n->ℝ):=exp (-b*q0B n h0 t)
   have cg : Continuous fun x : (Fin n->ℝ) × _=>gb x.1*gb x.2:=
    ((z2p n h0 b).comp continuous_fst).mul ((z2p n h0 b).comp continuous_snd)
   have u:=q6s (n:=n) (h:=h0) (Int.natAbs_pos.2 (sub_ne_zero.2 hs.2)) hb
   have hi : ∫ x in K,exp (F (.inl i) x)≤(π/b)^n:=(q23 (q20 (Fc _) cK) (q20 cg cK) mK fun x _=>by
     change exp (-q*c*(g x p.1+g x p.2))≤_;rw[←q00];refine qS ?_;dsimp[g];rw[hs.1]
     have:=q7 (q5r x.1 x.2 (q3s (o (z2h p.1))) hs.2) hb.le
     rw[←mul_assoc,div_mul_cancel₀ _ q0v.ne'] at this;linarith).trans
    ((setIntegral_prod_mul gb gb (q6 n) (q6 n)).trans_le
     ((qi u u (q3i q0E fun _ _=>qg _) (qj (qA _) n)).trans_eq
     (by rw[←q0h,mul_self_sqrt (q9 pi_pos.le hb.le)])))
   rw[div_eq_mul_inv];refine (qi hi Zi (q3Z Z2.le) (qj (q9 pi_pos.le hb.le) n)).trans ?_
   rw[←q0h,show π/b*(4*q*k/π)=16*π^2 by dsimp[b,c];field_simp;ring]
   exact qt (q0 q12 (q5 π)) (by linarith[qt pi_pos.le q5U.le 2]) n
 · simp only[wt,Sum.elim_inl,prod_const,card_univ,z2F,Ac,←z2R 160,←rpow_mul q3w,mul_one_div]
   exact (qt (q13 q3w _) (q1l (z:=(4 : ℕ)) (q28 160)
    ((q0L qp).2 (by push_cast;exact_mod_cast hn))) _).trans
    (z2R (160 : ℝ) 4▸q1D (by norm_num) (Nat.sub_le q e))
 · set b:=2*(q : ℝ)*c;have hb:=qk (qk qx qp) cp;rw[div_eq_mul_inv]
   have h6 : ∫ x in K,exp (F (.inr i) x)≤π^n*√(π/b)^n:=by
    simpa only[F,Sum.elim_inr,g,b,mul_assoc,
     neg_mul] using q6q hb (qy (o (z2h (B.get i)))) (d (B.get i))
   refine (qi h6 Zi (q3Z Z2.le) (by positivity)).trans ?_;have u : π*√(π/b)*(4*q*k/π)≤√(256*q):=by
    rw[←q1E (by positivity : 0≤π*_*_)];refine q1M ?_
    rw[q0h,q0h,q0d (q9 pi_pos.le hb.le),show π^2*(π/b)*(4*q*k/π)^2=8*π^3*k*q by
      dsimp[b,c];field_simp;ring]
    exact ql (c:=256) ((q7 k1 (q0 q18 (qj pi_pos.le 3))).trans
     (by linarith[qt pi_pos.le q5U.le 3])) qp.le
   rw[←q0h,←q0h];exact (qt (by positivity) u n).trans_eq
    (by rw[sqrt_eq_rpow,←z2R,←q2j (q0 q3x qp.le)];congr 1;ring)
 · simp only[wt,Sum.elim_inr,prod_const,card_univ,z2F,Bc]
   rw[←q2j (q0 q3x qp.le),q2a,←z2R _ 2,Nat.cast_ofNat,←q2j (q0 q3x qp.le),
    mul_right_comm ((n : ℝ)/2),div_mul_cancel₀ _ two_ne_zero,mul_one_div]
private theorem q4L {q S n r : ℕ} {kp Z1 δ : ℝ} (hq : 0 < q) (hS : 0 < S) (hkp : 0 < kp)
 (hkp1 : kp ≤ 1) (hZ1 : 1 / 2 * √(π / ((q : ℝ) * kp)) ≤ Z1) (hn : n ≤ r)
 (hqr : (1 / 4 + δ) * (r : ℝ) ≤ (q : ℝ)) (hqle : q ≤ r) (hSr : S ≤ 2 * r) (hδ : 0 < δ)
 (hgain : (256 * (q : ℝ)) ^ ((n : ℝ) / (2 * (q : ℝ))) / (S : ℝ) ^ 2 ≤
 (16 * (160 : ℝ) ^ 4 * Real.exp 8) ^ (-(8 : ℝ)))
 (hSbig : (16 * (160 : ℝ) ^ 4 * Real.exp 8) ^ (8 : ℝ) ≤ (S : ℝ))
 (hh0_pos : 0 < Nat.floor (q08 * (S : ℝ)))
 (hr_tail : 48 * (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) ≤ 1) (σ : Fin q → Bool) :
 let h0 := Nat.floor (q08 * (S : ℝ))
 (∑ d ∈ (qT q S).filter (fun d => 2 * q0C q h0 d < q), (∏ b : Fin (2 * q), q8 S (d b)) *
 (∫ ts in q6 n ×ˢ q6 n, Real.exp (-(kp / π ^ 2) * ∑ b : Fin (2 * q),
 qR n ts.1 ts.2 (qy (σ (Fin.mk (b.1 / 2) (qV b)))) (d b))) /
 Z1 ^ (2 * n)) ≤ Real.exp (-(r : ℝ)) := by
 intro h;have _:=hqle;have _:=hh0_pos;have Sp:=qM hS;have iS:=q1R Sp.le
 have qr4 : (r : ℝ)/4≤q:=by linarith[q0 hδ.le (qO r)]
 have n4 : n≤4*q:=by exact_mod_cast (show (n : ℝ)≤4*q by linarith[q16 hn])
 set K : ℝ:=160^4;set G:=(256*(q : ℝ))^((n : ℝ)/(2*q));set M:=16*K*exp 8
 have G0 : 0≤G:=q13 (q0 q3x (qO q)) _;have KG k:=q0 (qj (q1L 160) q) (qj G0 k)
 let P c:=univ.filter fun b=>σ (z2h b)=c;let Q c:=(univ.filter (σ · = c)).card
 let E u v (A J : Finset _) (d : Fin (2*q)->ℤ):=
  (∀ b∈A,d b= if b∈P true then u else v)∧∀ i∈J,(d (z20 i)-d (z21 i)).natAbs<h
 let ef A:=(A∩P true).card-Q true+((A∩P false).card-Q false)
 let U A : Finset (Finset _):=if q<8*ef A∨q≤8*(A.card-2*ef A) then {∅}
  else univ.filter fun J=>q<8*J.card∧∀ i∈J,z20 i∉A∧z21 i∉A
 let W:=univ.filter fun A : Finset _=>2*ef A≤A.card
 let T u v A d:=K^q*G^ef A*∑ J∈U A,if E u v A J d then ∏ b,q8 S (d b) else 0
 have pp : ∑ x∈qd S,∑ y∈qd S,(if (x-y).natAbs<h then q8 S x*q8 S y else 0)≤
   2*q08:=(qu (g:=fun x=>q8 S x*(2*q08)) fun x _=>by
  simp_rw[←mul_ite_zero,←mul_sum,←sum_filter];refine q7 ((qu fun _ _=>q2Z hS _).trans ?_) (q0a S x)
  rw[sum_const,nsmul_eq_mul,mul_one_div,q0L Sp]
  exact (q16 ((card_le_card (t:=Icc (x-h+1) (x+h-1)) fun y hy=>by
   have:=z2f hy;rw[mem_Icc];omega).trans
   (by rw[Int.card_Icc];omega : _≤2*h))).trans
   (by push_cast;linarith[Nat.floor_le (q0 q5P.1.le Sp.le)])).trans_eq
   (by rw[←sum_mul,qd,q2S hS,one_mul])
 refine ((qu (g:=fun d=>∑ u∈qd S,∑ v∈qd S,∑ A∈W,T u v A d) fun d hd=>?_).trans
  ?_).trans (?_ : ∑ _∈qd S,∑ _∈qd S,∑ _ : Finset (Fin (2*q)),(1/4 : ℝ)^q*exp (-2*r)≤_)
 · have X c : ∃ t∈qd S,∃ B⊆P c,(∀ b∈B,d b=t)∧let L:=(P c).sup fun u=>((P c).filter (d · = d u)).card
     B.card-Q c=L-Q c∧2*(L-Q c)≤B.card:=by
    let fc u:=((P c).filter (d · = d u)).card;set L:=(P c).sup fc;by_cases hc : Q c<L
    · obtain⟨u,hu,hm⟩:=exists_max_image (P c) fc (nonempty_iff_ne_empty.2 fun e=>by simp[e,L] at hc)
      have e : fc u=L:=le_antisymm (Finset.le_sup (f:=fc) hu) (Finset.sup_le hm)
      have : L≤2*Q c:=e▸z2s σ c▸card_filter_le (P c) _
      exact⟨d u,Fintype.mem_piFinset.1 (mem_filter.1 hd).1 u,_,filter_subset _ _,
       fun _ b=>(mem_filter.1 b).2,by change fc u-Q c=L-Q c;rw[e],by change 2*(L-Q c)≤fc u;omega⟩
    · exact⟨0,mem_Icc.2 ⟨by omega,by omega⟩,∅,by simp,by simp,by simp;omega,by simp;omega⟩
   obtain⟨u,hu,Ap,Aps,Apd,Apc,Ap2⟩:=X true;obtain⟨v,hv,Am,Ams,Amd,Amc,Am2⟩:=X false
   have dp : Disjoint (P true) (P false):=disjoint_filter.2 fun _ _ a b=>by simp[a] at b
   let A:=Ap∪Am;have pn : 0≤∏ b,q8 S (d b):=q0g fun _ _=>q0a ..;have i1 : A∩P true=Ap:=by
    simp[A,union_inter_distrib_right,Aps,disjoint_iff_inter_eq_empty.1 (dp.symm.mono_left Ams)]
   have i2 : A∩P false=Am:=by
    simp[A,union_inter_distrib_right,Ams,disjoint_iff_inter_eq_empty.1 (dp.mono_left Aps)]
   have dA b (hb : b∈A) : d b= if b∈P true then u else v:=by
    rcases mem_union.1 hb with m|m
    · rw[if_pos (Aps m)];exact Apd b m
    rw[if_neg (disjoint_right.1 dp (Ams m))];exact Amd b m
   obtain⟨J,hJ,ev⟩ : ∃ J∈U A,E u v A J d:=by
    dsimp[U];split_ifs
    · exact⟨∅,mem_singleton_self _,dA,by simp⟩
    · let J0:=univ.filter fun i=>(d (z20 i)-d (z21 i)).natAbs<h∧z20 i∉A∧z21 i∉A
      refine⟨J0,mem_filter.2 ⟨mem_univ _,?_,fun _ i=>(z2f i).2⟩,dA,fun _ i=>(z2f i).1⟩
      have h1:=card_filter_add_card_filter_not (fun i=>h≤(d (z20 i)-d (z21 i)).natAbs) (s:=univ)
      simp only[card_univ,z2F,not_le] at h1
      have h3:=(card_le_card (s:=univ.filter fun i=>(d (z20 i)-d (z21 i)).natAbs<h)
       (t:=J0∪A.image z2h) fun i hi=>by
       by_cases t : z20 i∈A∨z21 i∈A
       · rcases t with m|m<;>exact mem_union_right _ (mem_image.2 ⟨_,m,by simp[z2e]⟩)
       · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _,(mem_filter.1 hi).2,not_or.1 t⟩)
       ).trans (card_union_le _ _)
      change q0C q h d+_=q at h1;have:=card_image_le (s:=A) (f:=z2h);have:=z2f hd;omega
   rw[mul_div_assoc,mul_comm (∏ b,_)];refine (ql (q6t hq hkp hkp1 hZ1 n4 σ d) pn).trans ?_
   rw[←congr_arg₂ (· + ·) (i1.symm▸Apc) (i2.symm▸Amc)]
   have f0 x y B J : 0≤ if E x y B J d then ∏ b,q8 S (d b) else 0:=by split_ifs;exacts[pn,le_rfl]
   have nn x y B : 0≤T x y B d:=q0 (KG _) (qL fun _ _=>f0 ..)
   exact (q7 ((if_pos ev).symm.trans_le (q2b (fun J' _=>f0 u v A J') hJ)) (KG _)).trans
    ((q2b (f:=(T u v · d)) (fun _ _=>nn ..) (mem_filter.2 ⟨mem_univ A,by
     dsimp only[ef];rw[i1,i2,card_union_of_disjoint (dp.mono Aps Ams)];omega⟩)).trans
     ((q2b (f:=fun y=>∑ B∈W,T u y B d) (fun _ _=>qL fun _ _=>nn ..) hv).trans
      (q2b (f:=fun x=>∑ y∈qd S,∑ B∈W,T x y B d) (fun _ _=>qL fun _ _=>qL fun _ _=>nn ..) hu)))
 · rw[sum_comm];refine qu fun u _=>?_;rw[sum_comm];refine qu fun v _=>?_
   rw[sum_comm];refine (qu fun A hA=>?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _=>by positivity)
   dsimp[T];rw[←mul_sum,sum_comm]
   refine (q7 (qu (g:=fun J=>(1/(S : ℝ))^A.card*(2*q08)^J.card) fun J hJ=>?_) (KG _)).trans ?_
   · have JA : ∀ i∈J,z20 i∉A∧z21 i∉A:=by
      dsimp[U] at hJ;split_ifs at hJ
      · simp[mem_singleton.1 hJ]
      exact (z2f hJ).2
     let g b x:=if b∈A->x= if b∈P true then u else v then q8 S x else 0
     have gn b x : 0≤g b x:=by dsimp only[g];split_ifs<;>simp[q0a]
     have gb b : ∑ x∈qd S,g b x≤ if b∈A then 1/(S : ℝ) else 1:=by
      by_cases hb : b∈A
      · rw[if_pos hb];simp only[g,hb,forall_true_left,sum_ite_eq']
        by_cases m : (if b∈P true then u else v)∈qd S<;>[rw[if_pos m];rw[if_neg m]]
        exacts[q2Z hS _,iS]
      · simp only[g,hb,IsEmpty.forall_iff,↓reduceIte];exact (q2S hS).le
     let f i x y:=if i∈J then if (x-y).natAbs<h then q8 S x*q8 S y else 0
      else g (z20 i) x*g (z21 i) y
     have fn i x y : 0≤f i x y:=by
      dsimp[f];split_ifs;exacts[q0 (q0a ..) (q0a ..),le_rfl,q0 (gn ..) (gn ..)]
     refine (sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _=>
      by split_ifs;exacts[q0g fun _ _=>q0a ..,le_rfl]).trans
      ((qu (g:=fun d=>∏ i,f i (d (z20 i)) (d (z21 i))) fun d _=>?_).trans
       ((qh (?_ : _=∏ i,∑ x∈qd S,∑ y∈qd S,f i x y)).trans ?_))
     · split_ifs with hd
       · rw[q3T q];refine (q29 fun i _=>?_).le;by_cases hi : i∈J
         · simp[f,hi,hd.2 i hi]
         simp only[f,if_neg hi];exact congr_arg₂ _ (if_pos (hd.1 _)).symm (if_pos (hd.1 _)).symm
       exact q0g fun _ _=>fn ..
     · simp_rw[←sum_product',prod_univ_sum];exact sum_bij' (fun d _ i=>(d (z20 i),d (z21 i)))
        (fun p _ b=>if b.1 % 2=0 then (p (z2h b)).1 else (p (z2h b)).2)
        (fun _ d=>Fintype.mem_piFinset.2 fun _=>
         mem_product.2 ⟨Fintype.mem_piFinset.1 d _,Fintype.mem_piFinset.1 d _⟩)
        (fun _ p=>Fintype.mem_piFinset.2 fun b=>by
         have:=mem_product.1 (Fintype.mem_piFinset.1 p (z2h b))
         split_ifs;exacts[this.1,this.2])
        (fun d _=>funext fun _=>by split_ifs<;>exact congr_arg d (Fin.ext (by dsimp;omega)) )
        (fun _ _=>funext fun i=>by
         ext<;>dsimp<;>[rw[if_pos (by omega)];rw[if_neg (by omega)]]<;>simp[z2e]) fun _ _=>rfl
     · refine (q2W (fun _ _=>qL fun _ _=>qL fun _ _=>fn ..) fun i _=>
        (?_ : _≤(if i∈J then 2*q08 else 1)*(if z20 i∈A then 1/(S : ℝ) else 1)*
         (if z21 i∈A then 1/(S : ℝ) else 1))).trans_eq ?_
       · by_cases hi : i∈J
         · simpa[f,hi,(JA i hi).1,(JA i hi).2] using pp
         · simp only[f,if_neg hi,←sum_mul,←mul_sum,one_mul]
           exact qi (gb _) (gb _) (qL fun _ _=>gn ..) (by split_ifs<;>positivity)
       · have hc : A.card=(univ.filter (z20 · ∈ A)).card+(univ.filter (z21 · ∈ A)).card:=by
          simpa only[←card_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib] using
           q56 q fun b=>if b∈A then (1 : ℕ) else 0
         simp only[prod_mul_distrib,prod_ite,prod_const_one,mul_one,prod_const,
          filter_mem_eq_inter,univ_inter,mul_assoc,←pow_add,←hc];ring
   · have M1 : 1≤M:=by have:=one_le_exp q18;dsimp[M,K];linarith
     have M0:=q0X qK M1;have M8 : (M^8)⁻¹ ≤ 1:=inv_le_one_of_one_le₀ (q1H M1)
     have B {x : ℝ} (x0 : 0≤x) (hx : x≤(M^8)⁻¹) {k} (hk : q≤8*k) : x^k≤(M^q)⁻¹ :=
      (qt x0 hx k).trans ((by rw[inv_pow,←pow_mul] : _=(M^(8*k))⁻¹).trans_le
       (inv_anti₀ (q0P M0 q) (q1D M1 hk)))
     have e8 : M^(8 : ℝ)=M^8:=z2R M 8;rw[rpow_neg M0.le,e8] at hgain;rw[e8] at hSbig
     have s1 : 1/(S : ℝ)≤(M^8)⁻¹:=one_div (S : ℝ)▸inv_anti₀ (q0P M0 8) hSbig
     set e:=ef A;set m:=A.card-2*e;have g0:=q9 G0 (q5 S)
     have g1:=q1K (n:=e) g0 (hgain.trans M8);have m1:=q1K (n:=m) iS (s1.trans M8)
     rw[←mul_sum,mul_assoc,←mul_assoc (G^e),show G^e*(1/(S : ℝ))^A.card=(G/S^2)^e*(1/S)^m by
      rw[show A.card=2*e+m by have:=z2f hA;omega,pow_add (1/_),pow_mul];have:=Sp.ne'
      field_simp;ring]
     refine (q7 (?_ : _≤2^q*(M^q)⁻¹) (qj (q1L _) q)).trans ?_
     · dsimp[U];split_ifs with hc
       · rw[sum_singleton,card_empty,pow_zero,mul_one]
         refine (?_ : _≤(M^q)⁻¹).trans (q2z (q3Z (qj M0.le q)) (q1H (q28 2)));rcases hc with h1|h1
         · exact (qi (B g0 hgain h1.le) m1 (qj iS m) (q3Z (qj M0.le q))).trans_eq (mul_one _)
         exact (qi g1 (B iS s1 h1) (qj iS m) qa).trans_eq (one_mul _)
       · exact (qi (q3E g1 (qj iS m) m1) ((qu fun J hJ=>B (q0 qe q5P.1.le)
          (by rw[q08];exact qh (by dsimp[M,K];field_simp)) (z2f hJ).1.le
          ).trans (sum_le_univ_sum_of_nonneg fun _=>q3Z (qj M0.le q)))
          (qL fun _ _=>qj (q0 qe q5P.1.le) _) qa).trans_eq (by simp)
     · rw[show K^q*(2^q*(M^q)⁻¹)=(1/8 : ℝ)^q*exp (-8*q) by
        rw[←mul_assoc,←q0h,←div_eq_mul_inv,←q1f,show -8*(q : ℝ)=q * -8 by ring,
         q1g,←q0h];congr 1;rw[exp_neg];have : 0<K:=q0P q3U 4
        dsimp[M];field_simp;ring]
       exact qi (qt (by norm_num) (by norm_num) q) (qS (by linarith)) (qg _) (by positivity)
 · have Ic : ((qd S).card : ℝ)≤4*r:=by exact_mod_cast (by rw[qd,Int.card_Icc];omega : _≤4*r)
   simp only[sum_const,card_univ,Fintype.card_finset,z2F,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,
    pow_mul,←mul_assoc ((2^2 : ℝ)^q),←q0h,show (2 : ℝ)^2*(1/4)=1 by norm_num,one_pow,one_mul,
    show -2*(r : ℝ) = -r + -r by ring,q00]
   linarith[ql (ql (qt (qO _) Ic 2) (qg (-r))) (qg (-r)),ql hr_tail (qg (-r)),
    q0 (q5 (r : ℝ)) (q0 (qg (-r)) (qg (-r)))]
private theorem q6F {q S n r : ℕ} {kp Z1 Rmax : ℝ} (hq : 0 < q) (_hS : 0 < S) (hkp : 0 < kp)
 (hZ1 : 1 / 2 * √(π / ((q : ℝ) * kp)) ≤ Z1) (hqr : (r : ℝ) / 4 ≤ (q : ℝ)) (hn : n ≤ r)
 {M0 : ℕ} (hM0_pos : 0 < M0)
 (hM0 : (n + Nat.floor (q08 * (S : ℝ)) - 1) / Nat.floor (q08 * (S : ℝ)) ≤ M0)
 (hh0 : 0 < Nat.floor (q08 * (S : ℝ))) (hRmax : 8 * (Real.log (64 * π ^ 2 * (M0 : ℝ) ^ 2) + 1) /
 (kp / (8 * π ^ 2 * (M0 : ℝ) ^ 2)) ≤ Rmax) (σ : Fin q → Bool) (d : Fin (2 * q) → ℤ)
 (hwide : q ≤ 2 * q0C q (Nat.floor (q08 * (S : ℝ))) d) :
 let R1 : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
 {ts | Rmax < (∑ j : Fin n, ts.1 j ^ 2) + ∑ k : Fin n, ts.2 k ^ 2}
 (∫ ts in (q6 n ×ˢ q6 n) ∩ R1, Real.exp (-(kp / π ^ 2) * ∑ b : Fin (2 * q),
 qR n ts.1 ts.2 (qy (σ (Fin.mk (b.1 / 2) (qV b)))) (d b))) /
 Z1 ^ (2 * n) ≤ Real.exp (-(r : ℝ)) := by
 intro R1;set h0:=Nat.floor (q08*S);set g:=kp/(8*π^2*M0^2)
 have hg : 0<g:=qH hkp (qk (qk q1t (qQ pi_pos)) (qQ (qM hM0_pos)))
 set a:=(q : ℝ)*g/2;have ha : 0<a:=qH (qk (qM hq) hg) qx;let E (t : Fin n->ℝ):=exp (-a*∑ j,t j^2)
 have iE : Integrable E:=(Integrable.fintype_prod (f:=fun (_ : Fin n) u=>
  exp (-a*u^2)) fun _=>z2G ha).congr
  (.of_forall fun _=>by simp[E,←q1b,mul_sum])
 have gi : Integrable fun x : _×_=>exp (-a*Rmax)*(E x.1*E x.2):=(iE.mul_prod iE).const_mul _
 have hi : ∫ x in (q6 n×ˢq6 n)∩R1,exp (-(kp/π^2)*∑ b,qR n x.1 x.2 (qy (σ (z2h b))) (d b))≤
   exp (-a*Rmax)*(π/a)^n:=by
  refine (q23 ((q20 (q1e (q02 (qW fun _ _=>z2r ..))) (q1a.prod q1a)).mono_set
   Set.inter_subset_left) gi.integrableOn ((q0E.prod q0E).inter (isOpen_lt continuous_const
    ((qW fun j _=>((q0G j).comp continuous_fst).pow 2).add
     (qW fun k _=>((q0G k).comp continuous_snd).pow 2))).measurableSet) ?_).trans
   ((setIntegral_le_integral gi (.of_forall fun _=>q0 (qg _) (q0 (qg _) (qg _)))).trans_eq ?_)
  · rintro x ⟨hx,hR : Rmax<_⟩;set N:=(∑ j,x.1 j^2)+∑ k,x.2 k^2
    set S0:=∑ b,qR n x.1 x.2 (qy (σ (z2h b))) (d b)
    have rn u v : 0≤qR n x.1 x.2 u v:=q0w (qL fun _ _=>q5 _) (qL fun _ _=>q7m _ (q5 _))
    have sl : (q : ℝ)*N≤8*M0^2*S0:=by
     have P : (q0C q h0 d : ℝ)*N≤4*M0^2*S0:=by
      dsimp only[S0];rw[q0C,←nsmul_eq_mul,←sum_const,q56 q,mul_sum]
      refine ((qu (g:=fun i=>4*(M0 : ℝ)^2*(qR n x.1 x.2 (qy (σ i)) (d (z20 i))+
      qR n x.1 x.2 (qy (σ i)) (d (z21 i)))) fun i hi=>?_).trans
      (sum_le_univ_sum_of_nonneg fun _=>
       q0 (q0 qZ (q5 M0)) (q0w (rn ..) (rn ..)))).trans_eq (qF fun i _=>?_)
      · set h:=(d (z20 i)-d (z21 i)).natAbs;have hi : h0≤h:=(mem_filter.1 hi).2
        have hh:=lt_of_lt_of_le hh0 hi
        have Mh : (n+h-1)/h≤M0:=le_trans (by
         rcases n with _|m
         · simp[Nat.div_eq_of_lt (by omega : h-1<h),Nat.div_eq_of_lt (by omega : h0-1<h0)]
         · simpa only[add_right_comm m 1,Nat.add_sub_cancel,Nat.add_div_right _ hh,
            Nat.add_div_right _ hh0,add_le_add_iff_right] using
            Nat.div_le_div_left hi hh0) hM0
        have:=(q0f (q5l hh hx.1) (q5l hh hx.2)).trans ((mul_add _ _ _).symm.trans_le
         (ql (qt (qO _) (q16 Mh) 2) (q0w (qL fun _ _=>q5 _) (qL fun _ _=>q5 _))))
        linarith[q7 (q5r x.1 x.2 (q3s (σ i)) (sub_ne_zero.1 (Int.natAbs_pos.1 hh))) (q5 (M0 : ℝ))]
      · change _*(qR _ _ _ (qy (σ i)) _+_)=_*(qR _ _ _ (qy (σ (z2h (z20 i)))) _+
         qR _ _ _ (qy (σ (z2h (z21 i)))) _);rw[(z2e i).1,(z2e i).2]
     linarith[ql (show (q : ℝ)≤2*q0C q h0 d by exact_mod_cast hwide)
      (q0w (qL fun _ _=>q5 _) (qL fun _ _=>q5 _) : 0≤N)]
    rw[←q00,←q00];refine qS ?_;have h1:=q7 sl hg.le;have h2:=q7 (show Rmax≤N from hR.le) ha.le
    rw[show g*(8*M0^2*S0)=kp/π^2*S0 by dsimp[g];have:=(qM hM0_pos).ne';field_simp] at h1
    linarith[show g*(q*N)=2*(a*N) by dsimp only[a];ring,neg_mul (kp/π^2) S0,
     show -a*Rmax+(-a*∑ j,x.1 j^2 + -a*∑ k,x.2 k^2) = -(a*Rmax)-a*N by dsimp only[N];ring]
  · rw[q0I,Measure.volume_eq_prod,integral_prod_mul E E,show ∫ t,E t=√(π/a)^n by
     simp_rw[E,mul_sum,q1b];rw[integral_fintype_prod_volume_eq_pow fun u=>exp (-a*u^2),z2F,
      integral_gaussian a],←q0h,mul_self_sqrt (q9 pi_pos.le ha.le)]
 rw[div_eq_mul_inv];set C:=64*π^2*(M0 : ℝ)^2;have : 0<Z1:=lt_of_lt_of_le (by positivity) hZ1
 refine (qi hi (z2z hq hkp hZ1) (by positivity) (by positivity)).trans ?_
 rw[mul_assoc,←q0h,show π/a*(4*q*kp/π)=C by dsimp[a,g,C];field_simp;ring,
  ←exp_log (by positivity : 0<C),←q1g,←q00];refine qS ?_
 have lg : 0≤log C:=log_nonneg (by
  have : (1 : ℝ)≤π^2*M0^2:=by
   simpa using qi (q1H (by linarith[two_le_pi])) (q1H (Nat.one_le_cast.2 hM0_pos)) qa (q5 _)
  linarith[show C=64*(π^2*M0^2) by ring])
 have aR:=qi (show (r : ℝ)/8*g≤a by dsimp[a];linarith[ql hqr hg.le]) hRmax (by positivity) ha.le
 rw[show (r : ℝ)/8*g*(8*(log C+1)/g)=r*(log C+1) by field_simp] at aR;linarith[ql (q16 hn) lg]
private def qC {q : ℕ} (d : Fin (2 * q) → ℤ) (t : ℤ) : ℕ :=
 (Finset.univ.filter fun b : Fin (2 * q) => d b = t).card
private theorem q5q (k : ℕ) : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp k :=
 (q2b (f:=fun j=>(k : ℝ)^j/j.factorial) (fun _ _=>q9 (qj (qO k) _) (qO _))
  (mem_range.2 k.lt_succ_self)).trans (sum_le_exp_of_nonneg (qO k) (k+1))
private theorem q3N (c : ℝ) : Integrable (fun z : ℝ => Real.exp (c * z) * Real.exp (-(z ^ 2 / 2)))
    :=
 (show (fun z=>exp (c*z)*exp (-(z^2/2)))=fun z=>exp (c^2/2)*exp (-(1/2)*(z-c)^2) by
  ext;rw[←q00,←q00];congr 1;ring)▸((z2G (by norm_num)).comp_sub_right c).const_mul _
private noncomputable def q19 (a : ℝ) (k : ℕ) : ℝ := (1 / √(2 * π)) * ∫ z in Set.Ioi (0 : ℝ),
 ((Real.exp (√(2 * a) * z) - 1) ^ k + (Real.exp (-(√(2 * a) * z)) - 1) ^ k) *
 Real.exp (-(z ^ 2 / 2))
private theorem q4j (c k) : Integrable fun z=>
 ((exp (c*z)-1)^k+(exp (-(c*z))-1)^k)*exp (-(z^2/2)) :=by
 have h b : Integrable fun z=>(exp (b*z)-1)^k*exp (-(z^2/2)):=by
  have e : (fun z=>(exp (b*z)-1)^k*exp (-(z^2/2)))=fun z=>∑ j∈range (k+1),
    (-1)^(k-j)*k.choose j*(exp (j*b*z)*exp (-(z^2/2))):=by
   ext z;simp only[sub_eq_add_neg,add_pow,sum_mul,←q1g]
   exact qF fun _ _=>by rw[←mul_assoc];ring
  exact e▸q2h _ fun _ _=>(q3N _).const_mul _
 exact ((h c).add (h (-c))).congr (.of_forall fun _=>by dsimp[Pi.add_apply];rw[neg_mul,add_mul])
private theorem q7i {a : ℝ} (ha : 0 ≤ a) : (∀ k, 0 ≤ q19 a k) ∧ (∀ {N M : ℕ}, N ≤ M →
 ∑ k ∈ Finset.range (M + 1), q19 a k * (N.choose k : ℝ) = Real.exp (a * (N : ℝ) ^ 2)) ∧
 q19 a 0 = 1 ∧ q19 a 1 = Real.exp a - 1 := by
 have N {n m : ℕ} (nm : n≤m) : ∑ k∈range (m+1),q19 a k*n.choose k=exp (a*n^2):=by
  have B u : ∑ k∈range (m+1),(n.choose k : ℝ)*u^k=(1+u)^n:=by
   rw[←sum_subset (range_mono (Nat.succ_le_succ nm)) fun _ _ h=>by
    simp[Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (not_lt.1 (mt mem_range.2 h)))],
    add_comm 1,add_pow]
   exact qF fun _ _=>by ring
  set s:=√(2*a);set c:=(n : ℝ)*s
  rw[show ∑ k∈range (m+1),q19 a k*n.choose k=1/√(2*π)*∑ k∈range (m+1),
    ∫ z in Set.Ioi 0,(n.choose k : ℝ)*(((exp (s*z)-1)^k+(exp (-(s*z))-1)^k)*
     exp (-(z^2/2))) by rw[q0O];exact qF fun _ _=>by rw[q19,q0I];ring,
   ←q2O _ fun k _=>((q4j s k).const_mul _).integrableOn]
  simp_rw[←mul_assoc,←sum_mul,mul_add,sum_add_distrib,B,add_sub_cancel,←q1g]
  rw[q43 (g:=fun z=>exp (c*z)*exp (-(z^2/2))+exp (-c*z)*exp (-(z^2/2))) measurableSet_Ioi
    fun _ _=>by simp only[c,add_mul,neg_mul,mul_neg,mul_assoc],
   q2N (q3N c).integrableOn (q3N (-c)).integrableOn,
   show ∫ z in Set.Ioi (0 : ℝ),exp (-c*z)*exp (-(z^2/2))=
    ∫ z in (Set.Ioi 0)ᶜ,exp (c*z)*exp (-(z^2/2)) by
    have h:=integral_comp_neg_Iic (0 : ℝ) fun z=>exp (-c*z)*exp (-(z^2/2))
    rw[neg_zero] at h;rw[Set.compl_Ioi,←h];exact setIntegral_congr_fun measurableSet_Iic fun _ _=>by
     simp only[mul_neg,neg_mul,neg_neg,neg_sq],integral_add_compl measurableSet_Ioi (q3N c),
   show (fun z=>exp (c*z)*exp (-(z^2/2)))=fun z=>exp (-(1/2)*z^2+c*z) by
    ext;rw[←q00];congr 1;ring,q50 (by norm_num) c,show π/(1/2)=2*π by ring,
   show c^2/(4*(1/2))=a*n^2 by dsimp[c,s];rw[q0h,q0d (q0 qe ha)];ring]
  have:=q17 (qk qx pi_pos);field_simp
 have h0 : q19 a 0=1:=by simpa using N (m:=0) le_rfl
 refine⟨fun k=>q0 (q1R (qA _)) (q3i measurableSet_Ioi fun z (hz : 0<z)=>q0 ?_ (qg _)),
  N,h0,by linarith[(by simpa[sum_range_succ] using N (m:=1) le_rfl : q19 a 0*1+q19 a 1*1=exp a)]⟩
 set t:=√(2*a)*z;have : |exp (-t)-1|≤exp t-1:=by
  rw[abs_of_nonpos (by linarith[exp_le_one_iff.2 (q41 (q0 (qA (2*a)) hz.le))])]
  linarith[q0 (qg (-t)) (q5 (exp t-1)),show exp (-t)*(exp t-1)^2=exp t+exp (-t)-2 by
   linear_combination (exp t-2)*(by rw[←q00,neg_add_cancel,exp_zero] : exp (-t)*exp t=1)]
 linarith[(q2p (abs_pow (exp (-t)-1) k▸qt (qo _) this k)).1]
private theorem q7h {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) (hak : a * (k : ℝ) ≤ 1 / 4) :
 q19 a k / (k.factorial : ℝ) ≤ 6 * (12 * √a) ^ k := by
 have kp:=qM hk;set s:=√(2*a);set b:=k*s;set r:=√(2*k)
 have bk : b^2≤k/2:=by dsimp[b,s];rw[q0h,q0d (q0 qe ha)];linarith[ql hak kp.le]
 have bn : 0≤b:=q0 kp.le (qA _);have br : b≤r:=by rw[←q1E bn];exact q1M (by linarith)
 set C:=2*(2*s*r)^k*exp (b^2/2);have sn : 0≤2*s*r:=q0 (q0 qe (qA _)) (qA _)
 have Cn : 0≤C:=q0 (q0 qe (qj sn k)) (qg _)
 have ig:=((z2G (by norm_num : (0 : ℝ)<1/4)).comp_sub_right b).const_mul C;have h1 : q19 a k≤3*C:=by
  refine (q7 ((q23 (q4j s k).integrableOn ig.integrableOn measurableSet_Ioi fun z (hz : 0<z)=>
   ?_).trans ((setIntegral_le_integral ig (.of_forall fun _=>q0 Cn (qg _))).trans_eq (by
    rw[q0I,integral_sub_right_eq_self (fun u=>exp (-(1/4)*u^2)) b,
     integral_gaussian,show π/(1/4)=2*(2*π) by ring,sqrt_mul qe])))
   (q1R (qA (2*π)))).trans (by
   rw[show 1/√(2*π)*(C*(√2*√(2*π)))=√2*C by have:=q17 (qk qx pi_pos);field_simp]
   exact ql (by rw[←q1E q10];exact q1M (by norm_num)) Cn)
  set t:=s*z;have ht : 0≤t:=q0 (qA _) hz.le;set u:=z-b;have e1 : exp t-1≤t*exp t:=by
   have:=ql (add_one_le_exp (-t)) (qg t);rw[←q00,neg_add_cancel,exp_zero] at this;linarith
  have e2 : |exp (-t)-1|≤t*exp t:=by
   rw[abs_of_nonpos (by linarith[exp_le_one_iff.2 (q41 ht)])]
   exact (by linarith[add_one_le_exp (-t)] : _≤t).trans (q1S ht (one_le_exp ht))
  have hs : (exp t-1)^k+(exp (-t)-1)^k≤2*(s^k*z^k*exp (b*z)):=by
   have : (t*exp t)^k=s^k*z^k*exp (b*z):=by simp only[t,b,q0h,←q1g,mul_assoc]
   linarith[qt (by linarith[one_le_exp ht]) e1 k,
    (le_abs_self _).trans (abs_pow (exp (-t)-1) k▸qt (qo _) e2 k)]
  have zk : z^k≤(2*r)^k*exp (u^2/4):=(qt hz.le
   (by linarith[le_abs_self u,le_max_left |u| r,le_max_right |u| r] : z≤2*max |u| r)
   k).trans (by
   rw[q0h,q0h,mul_assoc];refine q7 ?_ (qj qe k);rcases max_choice |u| r with h|h<;>rw[h]
   · refine (abs_le_of_sq_le_sq' ?_ (q0 (qj (qA _) k) (qg _))).2
     have p:=qt (q9 (q5 u) (q0 qe kp.le))
      (by linarith[add_one_le_exp (u^2/(2*k))] : _≤exp (u^2/(2*k))) k
     rw[q1f,←q1g,show k*(u^2/(2*k))=u^2/2 by field_simp,q0L (q0P (qk qx kp) k)] at p
     rwa[q0h,←pow_mul |u|,mul_comm k,pow_mul,qP,←pow_mul r,mul_comm k,pow_mul,
      q0d (q0 qe kp.le),←q1g,show ((2 : ℕ) : ℝ)*(u^2/4)=u^2/2 by push_cast;ring,mul_comm]
   · exact q1S (qj (qA _) k) (one_le_exp (q9 (q5 u) qZ)))
  refine (ql hs (qg _)).trans ((qh (show _=2*s^k*exp (b^2/2)*
   (z^k*exp (-(1/2)*u^2)) by linear_combination 2*s^k*z^k*(by dsimp[u];rw[←q00,←q00];congr 1;ring :
     exp (b*z)*exp (-(z^2/2))=exp (b^2/2)*exp (-(1/2)*u^2)))).trans
   ((q7 (ql zk (qg _)) (q0 (q0 qe (qj (qA _) k)) (qg _))).trans_eq ?_))
  refine (by simp only[q0h];ring : _=2*(2*s*r)^k*exp (b^2/2)*
   (exp (u^2/4)*exp (-(1/2)*u^2))).trans (by dsimp[C,u];rw[←q00];congr 2;ring)
 have sk : √(k : ℝ)^k/k.factorial≤exp (1/2)^k:=(abs_le_of_sq_le_sq' (by
  have f:=qM k.factorial_pos;rw[q1f,←pow_mul,mul_comm k,pow_mul,q0d kp.le,←q1g,←q1g,
   show ((2 : ℕ) : ℝ)*(k*(1/2))=k by push_cast;ring]
  exact (q1U (qj kp.le k) f (sq (k.factorial : ℝ)▸q1S f.le
   (Nat.one_le_cast.2 k.factorial_pos))).trans (q5q k)) (qj (qg _) k)).2
 have sr : 2*s*r=4*√a*√k:=by
  rw[mul_assoc,←sqrt_mul (q0 qe ha),show 2*a*(2*k)=2^2*(a*k) by ring,
   sqrt_mul (q5 2),q1E qe,sqrt_mul ha];ring
 refine ((q07 (h1.trans (q7 (q7 (q1g (1/4) k▸qS (by linarith) :
  exp (b^2/2)≤exp (1/4)^k) (q0 qe (qj sn k))) q10)) (qO _)).trans
  (?_ : _≤6*(4*exp (3/4)*√a)^k)).trans
  (q7 (qt (by positivity) (ql (by linarith[(qS (by norm_num : (3/4 : ℝ)≤1)).trans q2k])
   (qA a)) k) q1o)
 rw[sr,q0h,show 3*(2*((4*√a)^k*√(k : ℝ)^k)*exp (1/4)^k)/k.factorial=
  6*((4*√a)^k*exp (1/4)^k*(√(k : ℝ)^k/k.factorial)) by ring]
 exact (q7 (q7 sk (by positivity)) q1o).trans_eq (by
  rw[←q0h,←q0h];congr 2;rw[mul_assoc,←q00];norm_num;ring)
private theorem q5o {q S : ℕ} (hS : 0 < S) (k : ℤ → ℕ) :
 ∑ d ∈ qT q S, (∏ b : Fin (2 * q), q8 S (d b)) * (∏ t ∈ qd S, ((qC d t).choose (k t) : ℝ)) ≤
 ∏ t ∈ qd S, (2 * (q : ℝ) * q8 S t) ^ (k t) / ((k t).factorial : ℝ) := by
 have C (d : Fin (2*q)->ℤ) t : ((qC d t).choose (k t) : ℝ)=
   ∑ B∈powersetCard (k t) univ,if ∀ b∈B,d b=t then 1 else 0:=by
  rw[sum_boole,qC,←card_powersetCard];congr 2;ext
  simp only[mem_filter,mem_powersetCard,subset_iff,mem_univ,imp_true_iff,true_and];exact and_comm
 simp_rw[C,prod_sum,mul_sum];rw[sum_comm]
 refine (qu (g:=fun _=>∏ t∈qd S,q8 S t^k t) fun B hB=>?_).trans ?_
 · let g b x:=if ∀ t : {y // y∈qd S},b∈B t.1 t.2->x=t.1 then q8 S x else 0
   have gn b x : 0≤g b x:=by dsimp only[g];split_ifs;exacts[q0a ..,le_rfl]
   refine (qh (?_ : _=∏ b,∑ x∈qd S,g b x)).trans ?_
   · rw[prod_univ_sum];refine qF fun d _=>?_;rw[prod_boole];split_ifs with h
     · rw[mul_one];exact q29 fun b _=>(if_pos fun t=>h t (mem_attach _ t) b).symm
     · rw[mul_zero];symm;by_contra z;exact h fun t _ b m=>by
        by_contra u;exact z (prod_eq_zero (mem_univ b) (if_neg fun f=>u (f t m)))
   by_cases hd : Set.PairwiseDisjoint ↑(qd S).attach fun t : {x // x∈qd S}=>B t.1 t.2
   · rw[←prod_subset (subset_univ ((qd S).attach.biUnion fun t=>B t.1 t.2)) (fun b _ m=>by
       simp only[mem_biUnion,mem_attach,true_and,not_exists] at m
       rw[qF fun _ _=>if_pos fun t ht=>(m t ht).elim];exact q2S hS),
      prod_biUnion hd,←prod_attach (qd S) fun x=>q8 S x^k x]
     exact q2W (fun _ _=>q0g fun _ _=>qL fun _ _=>gn ..) fun t _=>
      (q2W (g:=fun _=>q8 S t.1) (fun _ _=>qL fun _ _=>gn ..) fun b m=>by
       rw[sum_eq_single_of_mem t.1 t.2 fun _ _ x=>by dsimp[g];exact if_neg fun h=>x (h t m)]
       dsimp[g];split_ifs;exacts[le_rfl,q0a ..]).trans_eq
       (by rw[prod_const,(mem_powersetCard.1 (mem_pi.1 hB t.1 t.2)).2])
   · simp only[Set.PairwiseDisjoint,Set.Pairwise,mem_coe,mem_attach,forall_true_left,
      not_forall,not_disjoint_iff] at hd
     obtain⟨s,t,ne,b,ms,mt⟩:=hd
     rw[prod_eq_zero (mem_univ b) (q44 fun x _=>if_neg fun f=>ne (Subtype.ext
      ((f s ms).symm.trans (f t mt))))];exact q0g fun _ _=>qj (q0a ..) _
 · rw[sum_const,nsmul_eq_mul,card_pi,Nat.cast_prod,←q37]
   refine q2W (fun _ _=>q0 (qO _) (qj (q0a ..) _)) fun t _=>?_
   rw[card_powersetCard,card_univ,z2F,q0h,mul_div_right_comm]
   refine ql ((q22 (qM (k t).factorial_pos)).2 ?_) (qj (q0a ..) _)
   exact_mod_cast (mul_comm _ (k t).factorial).trans_le
    (Nat.descFactorial_eq_factorial_mul_choose (2*q) (k t)▸Nat.descFactorial_le_pow _ _)
private theorem q5O {q S : ℕ} (hq : 0 < q) (hS : 0 < S) {α : ℝ} (hα : 0 < α) {M : ℕ} (hM1 : 1 ≤ M)
 (haM : α * (M : ℝ) ≤ (q : ℝ) / 4) (hqS : 2304 * α * ((q : ℝ) / (S : ℝ)) ^ 2 ≤ (q : ℝ)) : ∑ d ∈ qT q
 S, (if ∀ t ∈ qd S, qC d t ≤ M then (∏ b : Fin (2 * q), q8 S (d b)) * Real.exp ((α / (q : ℝ)) * ∑ t
 ∈ qd S, (qC d t : ℝ) ^ 2) else 0) ≤ Real.exp (4 * α + 6912 * α * ((q : ℝ) / (S : ℝ))) := by
 have Q:=qM hq;set a:ℝ:=α/q;have ha:=q9 hα.le Q.le;have A:a*M≤1/4:=by rw[q0n,q0L Q];linarith
 obtain⟨o,N,C,D⟩:=q7i ha;let f k x:=q19 a k*((2*q*q8 S x)^k/k.factorial)
 refine(qu fun d _=>show _≤(∏b,q8 S (d b))*∏t∈qd S,∑k∈range (M+1),q19 a k*(qC d t).choose k by
  split_ifs with h
  · rw[q0O,q1b];exact(congr_arg _ (q29 fun t m=>N (h t m))).ge
  · exact q0 (q0g fun _ _=>q0a ..) (q0g fun _ _=>qL fun _ _=>q0 (o _) (qO _))).trans ?_
 simp_rw[prod_sum,mul_sum];rw[sum_comm]
 refine((qu fun v _=>show _≤(∏t∈(qd S).attach,q19 a (v t.1 t.2)) * ∏t∈(qd S).attach,(2*q*q8 S t.1)^v
  t.1 t.2/(v t.1 t.2).factorial by
  rw[show∑d∈qT q S,_=_ from qF fun _ _=>by rw[q37,q2Q],←q0O]
  have u (g:ℤ→ℕ→ℝ):(∏t∈(qd S).attach,g t.1 (v t.1 t.2)) = ∏t∈qd S,g t (if m:t∈qd S then v t m else
    0) :=
   (q29 fun _ _=>by simp).trans (prod_attach ..)
  simpa only[u fun t n=>(2*q*q8 S t)^n/n.factorial,show∀d:Fin (2*q)→ℤ,_=_ from fun d=>u fun t n=>(qC
   d t).choose n]using q7 (q5o (q:=q) hS fun t => if m:t∈qd S then v t m else 0) (q0g fun _ _=>o
   _)).trans_eq
  (show _=∏t∈qd S,∑k∈range (M+1),f k t by
   rw[prod_sum];exact qF fun _ _=>q37.symm)).trans ((q2W (fun t _=>qL fun _ _ =>
  q0 (o _) (q9 (qj (q0 (q0 qe Q.le) (q0a ..)) _) (qO _))) fun t _ => show _≤exp (4*α*q8 S
  t+6912*α*q*q8 S t^2)by
  set L:=2*(q:ℝ)*q8 S t;have E:=q0 (q0 qe Q.le) (q0a S t)
  have e x:(12*√a*(2*q*x))^2=576*α*q*x^2:=by
   rw[q0h,q0h,q0d ha];field_simp;ring1
  have r:12*√a*L≤1/2:=(q7 (q7 (q2Z hS t) (q0 qe Q.le)) (q0 q3F (qA a))).trans (le_of_sq_le_sq (by
    have:=qQ (qM hS);rw[e,q31,q09,q0L this];rw[q1f,q09,q0L this]at hqS
    exact le_of_mul_le_mul_left (by linarith) Q) (q5c qK).le)
  obtain⟨m,rfl⟩:∃m,M=m+1:=⟨M-1,by omega⟩
  rw[sum_range_succ' _ (m+1),sum_range_succ' _ m];simp only[C,D,pow_zero,
   pow_one,zero_add,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,div_one,q0V]
  have g:=((qu fun j (hj:j∈range m) => show f (j+2) t≤6*(12*√a*L)^2*(1/2)^j by
   dsimp only[f];rw[←mul_div_assoc,q4v]
   refine(ql (q7h ha (k:=j+2) (by omega) ((q7 (q16 (show j+2≤m+1 by
    rw[mem_range]at hj;omega)) ha).trans A)) (qj E _)).trans ?_
   rw[q0j,←q0h,pow_add,mul_comm _ (_^2),←q0j]
   exact q7 (qt (by positivity) r j) (q0 q1o (q5 _))).trans_eq (q0O ..).symm).trans (q7 (show
   _≤(2:ℝ)by rw[geom_sum_eq (by norm_num1)];norm_num1;linarith[q0P (q5c qK) m]) (q0 q1o (q5 _)))
  have:=(q1S ha (mod_cast hM1)).trans A;refine le_trans ?_ (add_one_le_exp _)
  linarith[ql (q47 ha (by linarith)) E,g,e (q8 S t),show 2*a*L=4*α*q8 S t
   by dsimp only[a,L];field_simp;ring1]).trans ?_)
 have H:∑t∈qd S,q8 S t=1:=q2S hS;rw[←q1b];refine qS ?_;rw[q2M,←q0O,←q0O,H,q0V]
 linarith[q7 ((qu fun t _=>q1d (q8 S t)▸ql (q2Z hS t) (q0a ..)).trans_eq (by rw[←q0O,H,q0V])) (q0
  (by positivity:0≤6912*α) Q.le),show 6912*α*q*(1/S)=6912*α*(q/S)by ring1]
private theorem q5y {q S m : ℕ} (hS : 0 < S) (hm : 1 ≤ m) : ∑ d ∈ qT q S, (if ∃ t ∈ qd S, m ≤ qC d t
 then ∏ b : Fin (2 * q), q8 S (d b) else 0) ≤ 2 * (S : ℝ) * (6 * (q : ℝ) / ((S : ℝ) * (m : ℝ))) ^ m
 := by
 refine((qu fun d _=>show _≤(∏b,q8 S (d b))*∑t∈qd S,((qC d t).choose m:ℝ)by
  have p:=q0g fun b (_:b∈univ)=>q0a S (d b);split_ifs with h
  · obtain⟨t,w,l⟩:=h;exact q1S p ((Nat.one_le_cast.2 (Nat.choose_pos l)).trans (q2b (f:=fun t=>((qC
     d t).choose m:ℝ)) (fun _ _=>qO _) w))
  · exact q0 p (qL fun _ _=>qO _)).trans_eq ((qF fun _ _=>q0O ..).trans sum_comm)).trans ((qu fun t
  ht=>show _≤(6*(q:ℝ)/(S*m))^m by
   have u (f:ℤ→ℕ→ℝ) (z:∀s,f s 0=1) : (∏s∈qd S,f s (if s=t then m else 0))=f t m:=by
    rw[prod_eq_single t (fun _ _ h=>by simp[h,z]) (absurd ht),if_pos rfl]
   have d:=q5o (q:=q) hS fun s => if s=t then m else 0
   simp_rw[u (fun s n=>(2*q*q8 S s)^n/n.factorial) (by simp),show∀x:Fin (2*q)→ℤ,_=_ from fun x=>u
    (fun s n=>(qC x s).choose n) (by simp)]at d
   have p:=qM m.factorial_pos;have c:=q0 qe (qO q)
   rw[show 6*(q:ℝ)/(S*m)=2*q*(1/S)*(3/m)by ring1,q0h]
   refine d.trans ((div_eq_mul_one_div ..).trans_le (qi (qt (q0 c (q0a ..)) (q7 (q2Z hS t) c) m) ?_
    (q1R p.le) (by positivity)))
   rw[q1f,div_le_div_iff₀ p (q0P (qM hm) m),q1k]
   exact((q0L p).1 (q5q m)).trans (ql (by simpa[←q1g]using qt (qg 1) q2k m) (qO _))).trans ?_)
 rw[sum_const,nsmul_eq_mul]
 exact ql (mod_cast show _≤2*S by simp only[qd,Int.card_Icc];omega) (by positivity)
private noncomputable def q0l (x : ℝ) : ℝ := (1 / √(2 * π)) * exp (-(x ^ 2 / 2))
private theorem z3g (a : ℝ) :
 Integrable (fun u => q0l u * exp (a * u)) ∧ ∫ u, q0l u * exp (a * u) = exp (a ^ 2 / 2) := ⟨((q3N
 a).const_mul (1/√(2*π))).congr (.of_forall fun _=>by unfold q0l;ring1),by
  simp_rw[show∀u,q0l u*exp (a*u)=exp (a^2/2)*q0l (u-a)from fun u=>by
   simp only[q0l];rw[q0j,←q00,mul_left_comm,←q00];congr 2;ring1]
  rw[q0I,integral_sub_right_eq_self q0l,show∫u,q0l u=1 from q6E,q0V]⟩
private noncomputable def qb {ι : Type*} [Fintype ι] (z : ι → ℝ) : ℝ := ∏ i : ι, q0l (z i)
private theorem q0p {ι : Type*} [Fintype ι] (z : ι → ℝ) : 0 < qb z :=
 prod_pos fun _ _=>by unfold q0l;positivity
private theorem q1X {ι : Type*} [Fintype ι] : Integrable (qb : (ι → ℝ) → ℝ) ∧ (∫ z : ι → ℝ, qb z =
    1)
 := ⟨.fintype_prod fun _=>by simpa using(z3g 0).1,by
 rw[show(∫z:ι→ℝ,qb z)=_ from integral_fintype_prod_eq_prod fun _ x=>q0l x]
 simp only[q0l,q6E,prod_const_one]⟩
private theorem q1N {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} (hfm : AEStronglyMeasurable f) {C : ℝ}
 (hC : ∀ z, |f z| ≤ C) : Integrable (fun z => qb z * f z) :=
 (q1X.1.mul_const C).mono' (q1X.1.aestronglyMeasurable.mul hfm) (.of_forall fun
 z=>by rw[norm_eq_abs,qz,q0y (q0p z)];exact q7 (hC z) (q0p z).le)
private theorem z3c {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ} {P : (ι → ℝ) → Prop}
 [DecidablePred P] (g : ℝ → (ι → ℝ) → ℝ) {t u B : ℝ} (ht : 0 ≤ t) (g0 : ∀ s x, 0 ≤ g s x) (ge : ∀ s
 x, P x → u < |f x| ∧ exp (s * f x) ≤ g s x) (hi : ∀ s, |s| = t → Integrable (fun x => qb x * g s x)
 ∧ ∫ x, qb x * g s x ≤ exp B) : (∫ x, qb x * if P x then 1 else 0) ≤ 2 * exp (-t * u + B) := by
 obtain⟨i1,b1⟩:=hi t (q0u ht);obtain⟨i2,b2⟩:=hi (-t) ((q1v t).trans (q0u ht))
 refine(integral_mono_of_nonneg (.of_forall fun _=>q0 (q0p _).le (q0M _ qa)) ((i1.add i2).const_mul
  (exp (-t*u))) (.of_forall fun x=>?_)).trans ((q0I ..).trans_le ((q7 ((q2N i1 i2).le.trans (show
  _≤2*exp B by linarith)) (qg _)).trans_eq (by rw[q2Q,←q00])))
 change _≤_*(qb x*_+qb x*_);rw[←mul_add,q2Q];refine q7 ?_ (q0p x).le;split_ifs with p
 · rw[mul_add];rcases lt_abs.1 (ge t x p).1 with l | l
   · exact q2s ((one_le_exp (by linarith[q7 l.le ht])).trans ((q00 ..).le.trans (q7 (ge t x p).2 (qg
      _)))) (q0 (qg _) (g0 ..))
   · exact le_add_of_nonneg_of_le (q0 (qg _) (g0 ..)) ((one_le_exp (by linarith[q7 l.le ht])).trans
      ((q00 ..).le.trans (q7 (ge _ x p).2 (qg _))))
 · exact q0 (qg _) (q0w (g0 ..) (g0 ..))
private theorem q39 {ι : Type*} [Fintype ι] (c : ι → ℝ) {σ2 u : ℝ} (hσ : 0 < σ2) (hc : ∑ i, c i ^ 2
    ≤
 σ2) (hu : 0 ≤ u) : (∫ z : ι → ℝ, qb z * (if u < |∑ i, c i * z i| then (1 : ℝ) else 0)) ≤ 2 *
 Real.exp (-(u ^ 2) / (2 * σ2)) :=
 (z3c (fun s z=>∏i,exp (s*c i*z i)) (B:=(u/σ2)^2*σ2/2) (q9 hu hσ.le) (fun _ _=>q0g fun _ _=>qg _)
 (fun _ _ h=>⟨h,by simp_rw[q0O,←q0j,q1b];rfl⟩) fun s hs => ⟨(Integrable.fintype_prod fun i=>(z3g
 (s*c i)).1).congr (.of_forall fun _=>by simp[qb,q37]),by
  simp_rw[qb,←q37];rw[show∫z,_=_ from integral_fintype_prod_eq_prod fun i x => q0l x*exp (s*c
   i*x)];simp_rw[(z3g _).2,←q1b,q0h,←qP s,hs,←q2g,←q0O]
  exact qS (q07 (q7 hc (q5 _)) qe)⟩).trans_eq (by congr 2;field_simp;ring1)
private noncomputable def q0S {ι κ : Type*} [Fintype ι] [Fintype κ] (K : Matrix ι κ ℝ) : ℝ := ∑ j :
 ι, ∑ k : κ, (K j k) ^ 2
private def q26 {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (θ : ℝ) : Prop := ∀ u v : Fin n → ℝ,
 dotProduct u (K *ᵥ v) ≤ θ * √(∑ j, u j ^ 2) * √(∑ k, v k ^ 2)
private theorem z3d {n} (K : Matrix (Fin n) (Fin n) ℝ) (u v) :
 u ⬝ᵥ Kᵀ *ᵥ v = v ⬝ᵥ K *ᵥ u := by
 rw[Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct_comm]
private theorem z3n {ι} [Fintype ι] (u : ι → ℝ) : 0 ≤ ∑ i, u i ^ 2 := qL fun _ _ => q5 _
private def q0e {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (t s : Fin n → ℝ) : ℝ := (∑ j, t j ^ 2) + (∑
 k, s k ^ 2) + 2 * dotProduct t (K *ᵥ s)
private theorem q3q {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {a η : ℝ} (ha : 0 < a) (hη0 : 0 < η) (hη1
    :
 η ≤ 1) (hK : q26 K (1 - η)) : (∀ t s, q0e K t s = (∑ j, (t j + (K *ᵥ s) j) ^ 2) + dotProduct s ((1
 - Kᵀ * K) *ᵥ s)) ∧ (∀ t s, q0e Kᵀ s t = q0e K t s) ∧ (∀ t s, η * ((∑ j, t j ^ 2) + ∑ k, s k ^ 2) ≤
 q0e K t s) ∧ Integrable (fun ts : (Fin n → ℝ) × (Fin n → ℝ) => Real.exp (-a * q0e K ts.1 ts.2)) ∧
 (∀ {f : (Fin n → ℝ) × (Fin n → ℝ) → ℝ}, AEStronglyMeasurable f → ∀ {C : ℝ}, (∀ ts, |f ts| ≤ C) →
 Integrable (fun ts => Real.exp (-a * q0e K ts.1 ts.2) * f ts)) := by
 have l t s:η*((∑j,t j^2)+∑k,s k^2)≤q0e K t s:=by
  have:=hK (-t) s;simp only[neg_dotProduct,Pi.neg_apply,neg_sq,q0j]at this;rw[q0e]
  linarith[q7 (show 2*(√(∑j,t j^2)*√(∑k,s k^2))≤(∑j,t j^2)+∑k,s k^2 by
   linarith[q5 (√(∑j,t j^2)-√(∑k,s k^2)),q0d (z3n t),q0d (z3n s)]) (q2E hη1)]
 have p:Integrable fun t:Fin n→ℝ=>exp (-(a*η)*∑j,t j^2) := (Integrable.fintype_prod fun
  _=>integrable_exp_neg_mul_sq (qk ha hη0)).congr (.of_forall fun _=>by simp[←q1b,q0O])
 have i:Integrable fun x:(Fin n→ℝ) × (Fin n→ℝ)=>exp (-a*q0e K x.1 x.2) := (p.mul_prod p).mono' (show
  Continuous _ by unfold q0e dotProduct Matrix.mulVec;fun_prop
   ).aestronglyMeasurable (.of_forall fun x=>by
   rw[q2X (qg _),←q00];exact qS (by linarith[q7 (l x.1 x.2) ha.le]))
 refine⟨fun t s=>?_,fun t s=>by simp only[q0e,z3d];ring1,l,i,fun {f} m {C} h =>
  (i.mul_const C).mono' (i.aestronglyMeasurable.mul m) (.of_forall fun x=>by
   rw[norm_eq_abs,qz,q0y (q1T _)];exact q7 (h x) (qg _))⟩
 rw[Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,←Matrix.mulVec_mulVec,z3d]
 simp only[q0e,add_sq,q2M,dotProduct,q0O,q0j,←q1d];ring1
private noncomputable def q1O (q n : ℕ) (d : Fin (2 * q) → ℤ) (σ : Fin q → Bool) : Matrix (Fin n)
 (Fin n) ℝ := Matrix.of fun j k => (1 / (2 * (q : ℝ))) * ∑ b : Fin (2 * q), if (j.1 : ℤ) - (k.1 : ℤ)
 = d b then qy (σ (Fin.mk (b.1 / 2) (qV b))) else 0
private def q2w {n : ℕ} (P1 P2 : Fin n → Prop) [DecidablePred P1] [DecidablePred P2] (K : Matrix
 (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k => if P1 j ∧ P2 k then K j k
 else 0
private theorem q6O {n : ℕ} (P1 P2 : Fin n → Prop) [DecidablePred P1] [DecidablePred P2] {K : Matrix
 (Fin n) (Fin n) ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (hK : q26 K θ) : q26 (q2w P1 P2 K) θ ∧ q0S (q2w P1 P2 K) ≤
 q0S K := ⟨fun u v=>by
  rw[show u ⬝ᵥ q2w P1 P2 K *ᵥ v=(fun j => if P1 j then u j else 0) ⬝ᵥ K *ᵥ fun k => if P2 k then v k
   else 0 by
   simp only[dotProduct,Matrix.mulVec,q2w,Matrix.of_apply,q0O]
   exact qF fun j _=>qF fun k _=>by by_cases a:P1 j<;>by_cases b:P2 k<;>simp[a,b]]
  refine(hK ..).trans (qi (q7 (q1M (qu fun _ _=>?_)) hθ) (q1M (qu fun _ _=>?_)) (qA _) (q0 hθ (qA
   _)))<;>split_ifs<;>simp[q5],
 qu fun _ _=>qu fun _ _=>by simp only[q2w,Matrix.of_apply];split_ifs<;>simp[q5]⟩
private noncomputable def q1h (n : ℕ) (t s : Fin n → ℝ) (σ : ℝ) (d : ℤ) : ℝ := (∑ j : Fin n, (t j +
 σ * qc n s ((j.1 : ℤ) - d)) ^ 2) + ∑ k : Fin n, if 0 ≤ (k.1 : ℤ) + d ∧ (k.1 : ℤ) + d < (n : ℤ) then
 0 else s k ^ 2
private theorem z3e {n} (z : ℤ) (g : Fin n → ℝ) :
 (if h : 0 ≤ z ∧ z < n then g ⟨z.toNat, by omega⟩ else 0) = ∑ k : Fin n, if (k.1 : ℤ) = z then g k
 else 0 := by
 split_ifs with h
 · rw[sum_eq_single ⟨z.toNat,by omega⟩ (fun _ _ m=>if_neg fun _=>m (Fin.ext (by dsimp;omega)))
    (absurd (mem_univ _)),if_pos (Int.toNat_of_nonneg h.1)]
 · exact(q44 fun _ _=>if_neg (by omega)).symm
private theorem z3f {n} (s : Fin n → ℝ) (z : ℤ) (f : ℝ → ℝ) (h : f 0 = 0) :
 f (qc n s z) = ∑ k : Fin n, if (k.1 : ℤ) = z then f (s k) else 0 := by
 simpa only[qc,apply_dite f,h]using z3e z fun k=>f (s k)
private theorem z3k {n} (s : Fin n → ℝ) (d : ℤ) (f : ℝ → ℝ) (h : f 0 = 0) :
 (∑ j : Fin n, f (qc n s (j.1 - d))) = ∑ k : Fin n, if 0 ≤ (k.1 : ℤ) + d ∧ (k.1 : ℤ) + d < n then f
 (s k) else 0 := by
 simp_rw[z3f s _ f h];rw[sum_comm];exact qF fun k _=>by
  simpa only[eq_sub_iff_add_eq,eq_comm,dite_eq_ite]using(z3e (k.1+d) fun _=>f (s k)).symm
private theorem z3q {n} (c : ℝ) (s : Fin n → ℝ) (z : ℤ) :
 qc n (fun k => c * s k) z = c * qc n s z := by simp only[qc];split_ifs<;>simp
private theorem z3y (c : Bool) : qy c ^ 2 = 1 ∧ |qy c| = 1 := by cases c <;> simp [qy]
private theorem q4U {q S n : ℕ} (hq : 0 < q) (d : Fin (2 * q) → ℤ) (σ : Fin q → Bool) :
 let K := q1O q n d σ
 (∀ t s : Fin n → ℝ, ∑ b : Fin (2 * q), q1h n t s (qy (σ (Fin.mk (b.1 / 2) (qV b)))) (d b) = 2 * (q
 : ℝ) * q0e K t s) ∧ (∀ {h0 M0 : ℕ}, 0 < h0 → 0 < M0 → (n + h0 - 1) / h0 ≤ M0 → q ≤ 2 * q0C q h0 d →
 q26 K (1 - 1 / (16 * (M0 : ℝ) ^ 2))) ∧ (d ∈ qT q S → q0S K ≤ ((n : ℝ) / (4 * (q : ℝ) ^ 2)) * ∑ t ∈
 qd S, (qC d t : ℝ) ^ 2) := by
 intro K;have Q:=qM hq
 have Z (z:ℤ) {c:ℝ} (h:0≤c):(∑j:Fin n,if (j.1:ℤ)=z then c else 0)≤c:=by
  rw[←z3e];split_ifs<;>simp[h]
 have O t s:(∑b:Fin (2*q),q1h n t s (qy (σ ⟨b.1/2,qV b⟩)) (d b)) = 2*q*q0e K t s:=by
  have b c x:q1h n t s (qy c) x=(∑j,t j^2)+(∑k,s k^2) + 2*qy c*∑j:Fin n,∑k:Fin n,if (j.1:ℤ)-k.1=x
    then t j*s k else 0:=by
   simp_rw[q1h,add_sq,q0h,(z3y c).1,q1k,q2M,show∀j:Fin n,2*t j*(qy c*qc n s (j.1-x))=2*qy c*(t j*qc
    n s (j.1-x))from fun _ =>
    by ring1,←q0O,z3k s x (· ^ 2) (by norm_num1),add_assoc,←q2M,ite_add_ite,zero_add,
    add_zero,ite_self,show∀j:Fin n,t j*qc n s (j.1-x)=_ from fun j=>z3f s _ (t j * ·) (q1s _),show∀j
    k:Fin n,((k.1:ℤ)=j.1-x)↔(j.1:ℤ)-k.1=x by omega];ring1
  simp_rw[b];simp only[q2M,sum_const,card_univ,Fintype.card_fin,Nat.cast_mul,
   Nat.cast_ofNat,nsmul_eq_mul,q0e,K,q1O,dotProduct,Matrix.mulVec,Matrix.of_apply,mul_add]
  congr 1;simp_rw[q0O,q2B,q0O];rw[sum_comm];exact(qF fun _ _=>sum_comm).trans (qF fun _ _=>qF fun _
   _=>qF fun _ _=>by split_ifs<;>[field_simp;ring1])
 have R u v c (x y:ℤ) (h:ℕ) (_:x-y=h) : (∑j:Fin n,(u j-qc n u (j.1-h))^2)≤2*(q1h n u v (qy c) x+q1h
   n u v (qy c) y):=by
  let f (j:Fin n):=u j+qy c*qc n v (j.1-x);let g (j:Fin n):=qc n u (j.1-h)+qy c*qc n v (j.1-x)
  have T:∑j,g j^2≤q1h n u v (qy c) y:=by
   simp_rw[show∀j,g j^2=(∑i:Fin n,if (i.1:ℤ)=j.1-h then (u i+qy c*qc n v (i.1-y))^2 else 0)+∑k:Fin
    n,if j.1<h∧(k.1:ℤ)=j.1-x then v k^2 else 0 from fun j=>by
    by_cases a:h≤j.1
    · have o:0≤(j.1:ℤ)-h∧(j.1:ℤ)-h<n:=⟨by omega,by omega⟩
      rw[←z3e,dif_pos o,q44 fun _ _=>if_neg (by omega),add_zero]
      simp only[g,qc,dif_pos o,show(j.1:ℤ)-x=((j.1:ℤ)-h).toNat-y by omega]
    · rw[←z3e,dif_neg (by omega),zero_add]
      simp only[g,show qc n u (j.1-h)=0 from dif_neg (by omega),zero_add,q0h,(z3y c).1,q1k,show
       j.1<h by omega,true_and];exact z3f v _ (· ^ 2) (by norm_num1),q2M,q1h]
   refine q0f ?_ ?_<;>rw[sum_comm]<;>refine qu fun k _=>?_
   · simpa[eq_sub_iff_add_eq,eq_comm]using Z (k.1+h) (q5 _)
   · split_ifs
     · exact qh (q44 fun _ _=>if_neg (by omega))
     · exact(qu fun j _=>show _ ≤ if (j.1:ℤ)=k.1+x then v k^2 else 0 by
        split_ifs<;>[rfl;omega;exact q5 _;rfl]).trans (Z _ (q5 _))
  refine(qu fun j _=>show _≤2*(f j^2+g j^2)by
   linarith[q5 (f j+g j),show u j-qc n u (j.1-h)=f j-g j by ring1]).trans ?_
  rw[←q0O,q2M];linarith[show∑j,f j^2≤q1h n u v (qy c) x from le_add_of_nonneg_right (qL fun _
   _=>by split_ifs<;>simp[q5])]
 refine⟨O,fun {h0 M0} hh0 hM0 hM hw=>?_,fun hd=>?_⟩
 · have:=qM hM0
   have U (u v:Fin n→ℝ):1/(8*(M0:ℝ)^2)*∑j,u j^2≤q0e K u v:=by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp[q0e]
    let x (i:Fin q):=d ⟨2*i.1,qX i⟩;let y (i:Fin q):=d ⟨2*i.1+1,qU i⟩
    have t:=qu fun i (_:i∈univ)=>show(if h0≤(x i-y i).natAbs then 1/(2*(M0:ℝ)^2)*∑j,u j^2 else 0) ≤
      q1h n u v (qy (σ i)) (x i)+q1h n u v (qy (σ i)) (y i)by
     split_ifs with m
     · set h:=(x i-y i).natAbs;have V:=hh0.trans_le m
       have a (k:ℕ) (p:0<k):(n+k-1)/k=(n-1)/k+1:=by
        rw[show n+k-1=n-1+k by omega,Nat.add_div_right _ p]
       have W:(n+h-1)/h≤M0:=by
        have:(n-1)/h≤_:=Nat.div_le_div_left m hh0;have:=a h V;have:=a h0 hh0;omega
       have r:=(le_total 0 (x i-y i)).elim (fun _=>R u v (σ i) (x i) (y i) h (by omega)) fun
        _=>add_comm (q1h n u v _ (y i)) _▸R u v (σ i) (y i) (x i) h (by omega)
       rw[one_div_mul_eq_div,q0L (by positivity)]
       linarith[(q6j V u).trans (ql (qt (qO _) (q16 W) 2) (z3n _)),q7 r (q5 M0)]
     · refine q0w ?_ ?_<;>exact q0w (z3n _) (qL fun _ _=>by split_ifs<;>simp[q5])
    rw[←sum_filter,sum_const,nsmul_eq_mul,show∑i:Fin q,_=2*q*q0e K u v by
     rw[←O,q56 q];exact qF fun i _=>by
      simp only[x,y,show(⟨2*i.1/2,_⟩:Fin q)=i from Fin.ext (q2m _),show(⟨(2*i.1+1)/2,_⟩:Fin q)=i
       from Fin.ext (q2n _)]]at t
    have:(q:ℝ)≤2*q0C q h0 d:=mod_cast hw
    exact le_of_mul_le_mul_left (((ql (by linarith:(q:ℝ)/2≤q0C q h0 d) (by positivity)).trans
     t).trans_eq' (by field_simp;ring1)) (qk qx Q)
   intro u v;set A:=√(∑j,u j^2);set B:=√(∑k,v k^2);by_cases h:∑j,u j^2=0∨∑k,v k^2=0
   · rcases h with h | h<;>simp[A,B,h,show∀w:Fin n→ℝ,∑i,w i^2=0→w=0 from fun w z=>funext fun
      i=>sq_eq_zero_iff.1 ((sum_eq_zero_iff_of_nonneg fun _ _=>q5 _).1 z i (mem_univ _))]
   obtain⟨X,Y⟩:=not_or.1 h;have g:=U ((-A⁻¹) • u) (B⁻¹ • v)
   simp only[q0e,Pi.smul_apply,smul_eq_mul,q0h,neg_sq,inv_pow,←q0O,Matrix.mulVec_smul,
    dotProduct_smul,smul_dotProduct,A,B,q0d (z3n _),inv_mul_cancel₀ X,inv_mul_cancel₀ Y,q0V]at g
   rw[q0j,←q0L (qk (q17 ((z3n u).lt_of_ne' X)) (q17 ((z3n v).lt_of_ne' Y))),div_eq_mul_inv,
    mul_inv_rev];simp only[q1I,mul_inv_rev]at g ⊢
   linarith[show u ⬝ᵥ K *ᵥ v*(B⁻¹*A⁻¹)=A⁻¹*(B⁻¹*(u ⬝ᵥ K *ᵥ v))by ring1]
 · have c:0≤1/(4*(q:ℝ)^2):=by positivity
   refine(qu fun j _=>qu fun k _=>show K j k^2≤1/(4*q^2)*∑t∈qd S,if (k.1:ℤ)=j.1-t then(qC d t:ℝ)^2
    else 0 by
    refine((qP _).symm.trans_le (qt (qo _) (show |K j k|≤1/(2*q)*qC d (j.1-k.1)by
     simp only[K,q1O,Matrix.of_apply,qz,q0u (q1R (q0 qe Q.le))];exact q7 ((q2J ..).trans_eq
      (by simp[qC,←sum_boole,apply_ite abs,(z3y _).2,eq_comm])) (q1R (q0 qe Q.le))) 2)).trans
     ?_
    simp_rw[q0h,show(1/(2*(q:ℝ)))^2=1/(4*q^2)by ring1,
     show∀t:ℤ,((k.1:ℤ)=j.1-t)↔(j.1:ℤ)-k.1=t by omega,sum_ite_eq]
    refine q7 ?_ c;split_ifs with m
    · rfl
    · simp[show qC d (j.1-k.1)=0 from card_eq_zero.2 (filter_eq_empty_iff.2 fun b _ h => m
       (h▸Fintype.mem_piFinset.1 hd b))]).trans ?_
   simp_rw[←q0O,div_eq_mul_one_div (n:ℝ),mul_comm (n:ℝ),q0j];refine q7 ?_ c
   rw[(qF fun _ _=>sum_comm).trans sum_comm,q0O]
   exact qu fun _ _=>(qu fun _ _=>Z _ (q5 _)).trans_eq (q0Q n _)
private def q0R (q S n r : ℕ) (kp η Rmax : ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
 let c0 := 1 / (2 * (q : ℝ) * kp)
 let L1 := √(2 / (kp * η))
 let L2 := 24 / (kp * η)
 let L3 := √(8 / (kp * η))
 let e8 := (r : ℝ) ^ (-(1 : ℝ) / 8)
 {ts | ((∑ j, ts.1 j ^ 2) + ∑ k, ts.2 k ^ 2 ≤ Rmax) ∧ (∀ j, |ts.1 j| ≤ L1 * √(Real.log (r : ℝ) / (q
 : ℝ))) ∧ (∀ k, |ts.2 k| ≤ L1 * √(Real.log (r : ℝ) / (q : ℝ))) ∧ (∀ d ∈ qd S, |∑ j : Fin n, ts.1 j *
 qc n ts.2 ((j.1 : ℤ) - d)| ≤ L2 * √(Real.log (r : ℝ) / (r : ℝ))) ∧ (|∑ j : Fin n, ∑ k : Fin n, q8 S
 ((j.1 : ℤ) - (k.1 : ℤ)) * ts.1 j * ts.2 k| ≤ e8 / √(q : ℝ)) ∧ (|∑ j : Fin n, ∑ j' : Fin n, if j =
 j' then 0 else ts.1 j * ts.1 j' * ∑ d ∈ qd S, q8 S d * qc n ts.2 ((j.1 : ℤ) - d) * qc n ts.2 ((j'.1
 : ℤ) - d)| ≤ e8 / (q : ℝ)) ∧ (|∑ j : Fin n, q1j S n j.1 * (ts.1 j ^ 2 - c0)| ≤ e8) ∧ (|∑ k : Fin n,
 q1j S n k.1 * (ts.2 k ^ 2 - c0)| ≤ e8) ∧ (|∑ j : Fin n, ∑ k : Fin n, q8 S ((j.1 : ℤ) - (k.1 : ℤ)) *
 (ts.1 j ^ 2 * ts.2 k ^ 2 - c0 ^ 2)| ≤ e8 / (q : ℝ)) ∧ (∀ a : Fin S, |∑ j : Fin n, qw S n (a.1 +
 j.1) * ts.1 j| ≤ L3 * √(Real.log (r : ℝ))) ∧ (∀ a : Fin S, |∑ k : Fin n, qw S n (a.1 + k.1) * ts.2
 k| ≤ L3 * √(Real.log (r : ℝ))) ∧ (|∑ j : Fin n, ∑ k : Fin n, q8 S ((j.1 : ℤ) - (k.1 : ℤ)) * ts.1 j
 * ts.2 k ^ 2| ≤ e8 / √(q : ℝ)) ∧ (|∑ j : Fin n, ∑ k : Fin n, q8 S ((j.1 : ℤ) - (k.1 : ℤ)) * ts.1 j
 ^ 2 * ts.2 k| ≤ e8 / √(q : ℝ))}
private theorem q2d (n : ℕ) (z : ℤ) : Continuous (fun s : Fin n → ℝ => qc n s z) :=
 by unfold qc;split_ifs<;>fun_prop
private theorem q3a (q S n r : ℕ) (kp η Rmax : ℝ) : MeasurableSet (q0R q S n r kp η Rmax) ∧ (∀ t s,
 (t, fun k => -s k) ∈ q0R q S n r kp η Rmax → (t, s) ∈ q0R q S n r kp η Rmax) ∧ (∀ t s, (t, s) ∈ q0R
 q S n r kp η Rmax → (t, fun k => -s k) ∈ q0R q S n r kp η Rmax) := by
 have:∀z,Continuous fun x:(Fin n→ℝ) × (Fin n→ℝ)=>qc n x.2 z := fun z=>(q2d n z).comp continuous_snd
 have m t s (h:(t,s)∈q0R q S n r kp η Rmax):(t,fun k => -s k)∈q0R q S n r kp η Rmax:=by
  simpa only[q0R,Set.mem_ofPred_eq,show∀z,qc n (fun k => -s k) z = -qc n s z from fun
   z=>by simpa using z3q (-1) s z,neg_sq,q1v,mul_neg,neg_mul,neg_neg,q3I]using h
 refine⟨IsClosed.measurableSet ?_,fun t s h=>by simpa only[neg_neg]using m t _ h,m⟩
 simp only[q0R,Set.ofPred_and,Set.ofPred_forall]
 repeat first
  | refine IsClosed.inter ?_ ?_
  | refine isClosed_iInter fun _=>?_
  | exact isClosed_le (by fun_prop) continuous_const
  | exact isClosed_le (qW fun j _=>qW fun i _=>by
     by_cases h:j=i<;>simp only[h,↓reduceIte]<;>fun_prop).abs continuous_const
private theorem q4e {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {q S n : ℕ} (hq : 0 < q) (hS : 0 < S)
    (hq_big
 : 8 / (4 * p * (1 - p)) ^ 2 ≤ (q : ℝ)) :
 let kp := 4 * p * (1 - p)
 let γ := (1 - 2 * p) / (kp * (q : ℝ))
 let ρ2 : Fin (S + n) → ℝ := fun x => qG p (2 * (γ * qw S n x.1))
 (∀ x, 0 < ρ2 x ∧ ρ2 x < 1) ∧ (∀ x, |ρ2 x - p - (1 - 2 * p) / (2 * (q : ℝ)) * qw S n x.1| ≤ 1 / (2 *
 kp ^ 2 * (q : ℝ) ^ 2)) ∧ (∀ x, |ρ2 x - p| ≤ 1 / (kp * (q : ℝ))) ∧ (∀ x, kp - 4 / (kp ^ 2 * (q : ℝ)
 ^ 2) ≤ 4 * ρ2 x * (1 - ρ2 x)) ∧ (∀ x, kp / 2 ≤ 4 * ρ2 x * (1 - ρ2 x)) ∧ (∀ x, |4 * ρ2 x * (1 - ρ2
 x) - kp| ≤ 3 / (kp * (q : ℝ))) := by
 intro kp γ ρ2;have hk:=qk (qk q0v hp0) (q2c hp1);have Q:=qM hq
 have K:=qk hk Q;set s:=1/(kp*q);set v:=1-2*p;have B : |v|≤1:=q1m ⟨by linarith,by linarith⟩
 have E:8*s≤kp:=by
  have:=(q0L (qQ hk)).1 hq_big;dsimp only[s];rw[q09,q0V,q0L K];linarith
 have F:s^2≤s/8:=by
  have:=q7 (by linarith[q24 p]:s≤1/8) (q60 K).le;rw[q1d];linarith
 have G:s^2=1/(kp^2*q^2):=by dsimp only[s];field_simp
 have H x : |ρ2 x-p-v/(2*q)*qw S n x.1|≤1/(2*kp^2*q^2) ∧ |ρ2 x-p|≤s ∧ kp-4/(kp^2*q^2)≤4*ρ2 x*(1-ρ2
   x)∧kp/2≤4*ρ2 x*(1-ρ2 x) ∧ |4*ρ2 x*(1-ρ2 x)-kp|≤3/(kp*q):=by
  set w:=qw S n x.1;obtain⟨a,c⟩:=q25 hS n x.1;have D : |v| * w≤1:=(qi B c a qa).trans_eq (q0V 1)
  have M : |v| * w/q≤s:=(q07 D Q.le).trans (q1Z K (q1w Q.le (q24 p)))
  have N:(2*(γ*w))^2≤4*s^2:=((qP _).symm.trans_le (qt (qo _) (show |2*(γ*w)|≤2*s by
    rw[qz,qz,q0y qx,q2A,q0y K,q0u a]
    exact q7 (by simpa only[γ,s,v,q0n,one_div_mul_eq_div]using q07 D K.le) qe)
   2)).trans_eq (by ring1)
  obtain⟨o,_,_,r⟩:=q3P hp0 hp1 (2*(γ*w));have:=(q2c hp1).ne'
  rw[show p*(1-p)*(2*(γ*w))=v/(2*q)*w by
   dsimp [γ,kp,v];field_simp;ring1]at o
  rw[show 4*v*p*(1-p)*(2*(γ*w))=2*(v^2*w/q)by
   dsimp [γ,kp,v];field_simp]at r
  have O:=q9 (q0 (q5 v) a) Q.le
  have R:=(q07 (ql (show v^2 ≤ |v| by rw[←qP,q1d];exact q1w (qo v) B) a) Q.le).trans M
  have b : |v/(2*q)*w|≤s/2:=by
   rw[qz,q2A,q0y (qk qx Q),q0u a,show |v|/(2*q)*w = |v| * w/q/2 by ring1];exact q07 M qe
  have U : |ρ2 x-p-v/(2*q)*w|≤s^2/2:=o.trans (by linarith)
  have I:=sub_add_cancel (ρ2 x-p) (v/(2*q)*w)▸q0N (ρ2 x-p-v/(2*q)*w) _
  have V:=q2p (r.trans N);dsimp only[kp,ρ2]at V ⊢;have:=q60 K
  exact⟨U.trans_eq (by rw[G,div_div];ring1),by linarith,
   by rw[←mul_one_div,←G];linarith,by linarith,
   by rw[←mul_one_div];exact q1m ⟨by linarith,by linarith⟩⟩
 exact⟨fun x=>⟨(q2u hp0 hp1 _).1,(q2u hp0 hp1 _).2.1⟩,fun x=>(H x).1,fun x=>(H x).2.1,fun x=>(H
  x).2.2.1,fun x=>(H x).2.2.2.1,fun x=>(H x).2.2.2.2⟩
private theorem q3l {ρ kp ε u : ℝ} (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ ≤ 1) (hkp : 0 ≤ kp) (hε : 0 ≤ ε) (hlo :
    kp
 - ε ≤ 4 * ρ * (1 - ρ)) (hu : |u| ≤ 1) : ‖qf ρ u‖ ≤ Real.exp (-(kp / 2) * u ^ 2 + (kp / 6) * u ^ 4 +
 (ε / 2) * u ^ 2) := (le_of_sq_le_sq (b:=exp (-(4*ρ*(1-ρ)/2)*sin u^2)) (by
 rw[q2F,←q1g];exact le_trans (by push_cast;linarith) (add_one_le_exp _)) (qg _)).trans (qS (by
 linarith[ql hlo (q5 (sin u)),q7 (show sin u^2≤u^2 by
  simpa[qP]using qt (qo _) abs_sin_le_abs 2) hε,q7 (q4F hu) hkp]))
private theorem q4h {ρ kp u : ℝ} (hρ : kp / 2 ≤ 4 * ρ * (1 - ρ)) (hkp : 0 ≤ kp) : ‖qf ρ u‖ ≤
    Real.exp
 (-(kp / 40) * qE u ^ 2) := le_of_sq_le_sq (by
 rw[q2F,←q1g];refine le_trans ?_ (add_one_le_exp _)
 have s:4/π^2*qE u^2≤sin u^2:=by
  simpa[q0h,q1f,qP,show(2:ℝ)^2=4 by norm_num1]using qt (q0 (by positivity) (q3R u)) (q5m u) 2
 have c:(1:ℝ)/20≤2/π^2:=(div_le_div_iff₀ (by norm_num1) (qQ pi_pos)).2
  (by linarith[qt pi_pos.le pi_le_four 2])
 push_cast;linarith[ql hρ (q5 (sin u)),q7 s (q9 hkp qe),ql (q7 c hkp) (q5 (qE u)),show
  kp/2*(4/π^2*qE u^2)=kp*(2/π^2)*qE u^2 by ring1]) (qg _)
private theorem q5z {q S n : ℕ} (hS : 0 < S) {ρ : Fin (S + n) → ℝ} {t s : Fin n → ℝ} {g : Bool → ℤ →
 ℝ} (hg : ∀ c a ap, ‖q0k S n ρ t (fun k => qy c * s k) a ap‖ ≤ Real.exp (g c ((ap.1 : ℤ) - (a.1 :
 ℤ)))) : q06 q S n ρ t s ≤ (1 / 2 : ℝ) ^ q * ∑ σ : Fin q → Bool, ∑ d ∈ qT q S, (∏ b : Fin (2 * q),
 q8 S (d b)) * Real.exp (∑ b : Fin (2 * q), g (σ (Fin.mk (b.1 / 2) (qV b))) (d b)) := by
 have T:=qM hS;let F c:=(∑d∈qd S,q8 S d*exp (g c d))^2
 have m c : ‖q0Z S n ρ t fun k=>qy c*s k‖ ^ 2≤F c:=qt (norm_nonneg _) (by
  rw[q0Z,norm_div,norm_pow,Complex.norm_real,q2X T.le,q0L (qQ T),q2B]
  refine((q2K ..).trans (qu fun a _=>(q2K ..).trans (qu fun b _=>hg c a b))).trans_eq ?_
  rw[←Fintype.sum_prod_type' (f:=fun a b:Fin S=>exp (g c (b.1-a.1)))]
  simp_rw[show∀x:Fin S × Fin S,exp (g c (x.2.1-x.1.1))=∑d∈qd S,if (x.2.1:ℤ)-x.1.1=d then exp (g c
   d)else 0 from fun _=>by
   rw[qd,sum_ite_eq,if_pos (mem_Icc.2 ⟨by omega,by omega⟩)]]
  rw[sum_comm];exact qF fun _ _=>by
   rw[←sum_filter,sum_const,nsmul_eq_mul,←q3r,mul_right_comm,q2f _ (qQ T).ne']) 2
 rw[q06,show ‖q0Z S n ρ t s‖ = ‖q0Z S n ρ t fun k=>qy true*s k‖ by simp[qy],
  show(fun k => -s k)=fun k=>qy false*s k by ext;simp[qy],q1f,div_eq_inv_mul,
  ←inv_pow,←one_div]
 refine q7 ((qt (by positivity) (q0f (m true) (m false)) q).trans_eq ?_) (by positivity)
 rw[show(F true+F false)^q=∏_:Fin q,∑c,F c by simp[Fintype.univ_bool],
  Fintype.prod_sum];exact qF fun σ _=>by
  rw[show(∏i,F (σ i))=∏b:Fin (2*q),∑d∈qd S,q8 S d*exp (g (σ ⟨b.1/2,qV b⟩) d)by
   rw[q3T q];exact q29 fun i _=>by
    simp only[F,q1d,show(⟨2*i.1/2,_⟩:Fin q)=i from Fin.ext (q2m _),show(⟨(2*i.1+1)/2,_⟩:Fin q)=i
     from Fin.ext (q2n _)],
   prod_univ_sum];exact qF fun _ _=>by rw[q37,q1b]
private theorem q74 {α : Type*} (s : Finset α) (p f g : α → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈
    s,
 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, p i * (f i * g i) ≤ √(∑ i ∈ s, p i * f i ^ 2) * √(∑ i ∈
 s, p i * g i ^ 2) := by
 have h:=sum_mul_sq_le_sq_mul_sq s (fun i=>√(p i)*f i) fun i=>√(p i)*g i
 have u (v:α→ℝ):∑i∈s,(√(p i)*v i)^2=∑i∈s,p i*v i^2 := qF fun i m=>by rw[q0h,q0d (hp i m)]
 rw[show∑i∈s,√(p i)*f i*_=_ from qF fun i m=>by
  rw[mul_mul_mul_comm,mul_self_sqrt (hp i m)],u,u]at h
 rw[←sqrt_mul (qL fun i m=>q0 (hp i m) (q5 _)),←q1E (qL fun i m=>q0 (hp i m) (q0 (hf i m) (hg i
  m)))];exact q1M h
private theorem q5Q {q n : ℕ} {kp Z1 : ℝ} (hq2 : 2 ≤ q) (hn4 : (n : ℝ) ≤ 4 * (q : ℝ)) (hkp : 0 < kp)
 (hZ1 : √(π / ((q : ℝ) * kp)) * (1 - 1 / (q : ℝ)) ≤ Z1) : (π / ((q : ℝ) * kp)) ^ n / Z1 ^ (2 * n) ≤
 Real.exp 16 := by
 have Q:(0:ℝ)<q:=qM (by omega);have:=q1Z qx (q16 hq2);have c:0<1-1/(q:ℝ):=by linarith
 have p:=qH pi_pos (qk Q hkp);rw[q2a]
 refine((q1U (q0P p n).le (q0P (qk p (qQ c)) n) (qt (by positivity)
  (by simpa[q0h,q0d p.le]using qt (q0 (qA _) c.le) hZ1 2) n)).trans_eq
  (by rw[q0h,div_mul_eq_div_div,q4s (q0P p n).ne',←q2a,one_div,inv_pow])).trans ((qt (inv_nonneg.2
  c.le) (show _≤exp (2/q)by
   rw[←exp_log c,←exp_neg]
   exact qS ((q6p (q5c qK) (q1R Q.le) (by linarith)).trans_eq (by ring1))) _).trans
   (by rw[←q1g];refine qS ?_;push_cast;rw[q09,q0L Q];linarith))
private theorem q6Z {S n : ℕ} {kp ε Rmax : ℝ} {ρ2 : Fin (S + n) → ℝ} (hkp0 : 0 < kp) (hmem : ∀ x, 0
    <
 ρ2 x ∧ ρ2 x < 1) (hlo : ∀ x, kp - ε ≤ 4 * ρ2 x * (1 - ρ2 x)) (hkp2_half : ∀ x, kp / 2 ≤ 4 * ρ2 x *
 (1 - ρ2 x)) (hε : 0 ≤ ε) {ts : (Fin n → ℝ) × (Fin n → ℝ)} (hR : (∑ j, ts.1 j ^ 2) + ∑ k, ts.2 k ^ 2
 ≤ Rmax) (ht' : ∀ j, |ts.1 j| ≤ 1 / 2) (hs' : ∀ k, |ts.2 k| ≤ 1 / 2) (c : Bool) (a0 ap : Fin S) :
 ‖q0k S n ρ2 ts.1 (fun k => qy c * ts.2 k) a0 ap‖ ≤ Real.exp (min (-(kp / π ^ 2) * qR n ts.1 ts.2
 (qy c) ((ap.1 : ℤ) - (a0.1 : ℤ))) (-(kp / 2) * q1h n ts.1 ts.2 (qy c) ((ap.1 : ℤ) - (a0.1 : ℤ)) +
 (4 / 3) * kp * ((∑ j, ts.1 j ^ 4) + ∑ k, ts.2 k ^ 4) + ε * Rmax)) := by
 refine exp_monotone.map_min.trans_ge (le_min (q4J hkp2_half hkp0.le ts.1 ts.2 (q3s c) a0 ap) ?_)
 set g:=qy c;set d:ℤ:=ap.1-a0.1;obtain⟨g2,ga⟩:=z3y c
 let e u v := -(kp/2)*(u+g*v)^2+4/3*kp*(u^4+v^4)+ε*(u^2+v^2)
 have l u v (hu : |u|≤1/2) (hv : |v|≤1/2) x : ‖qf (ρ2 x) (u+g*v)‖ ≤ exp (e u v):=by
  refine(q3l (hmem x).1.le (hmem x).2.le hkp0.le hε (hlo x) (by
   have:=q0N u (g*v);rw[qz,ga,q1k]at this;linarith)).trans (qS ?_)
  have s:(u+g*v)^2≤2*(u^2+v^2):=by
   linarith[q5 (u-g*v),show(g*v)^2=v^2 by rw[q0h,g2,q1k]]
  dsimp only[e];linarith[q7 (show(u+g*v)^4≤8*(u^4+v^4)by
   linarith[qt (q5 _) s 2,q5 (u^2-v^2)]) (q9 hkp0.le q1o),q7 s (q9 hε qe)]
 rw[q0k,q32,q32,mul_right_comm,q3z,q3z,q3z,←q37]
 refine(qi (q2W (fun _ _=>by positivity) fun j _ => show _≤exp (e (ts.1 j) (qc n ts.2 (j.1-d)))by
  set w:=qc n ts.2 (j.1-d);have b:=l (ts.1 j) w (ht' j)
   (by dsimp only[w,qc];split_ifs<;>[exact hs' _;norm_num1]) ⟨a0.1+j.1,qv a0 j⟩
  by_cases h:ap.1≤a0.1+j.1∧a0.1+j.1<ap.1+n
  · simpa only[if_pos h,dif_pos h,norm_one,q1k,show w=ts.2 ⟨a0.1+j.1-ap.1,qD h⟩from (dif_pos
     ⟨by omega,by omega⟩).trans (congr_arg _ (Fin.ext (by dsimp;omega)))]using b
  · simpa[h,show w=0 from dif_neg (by omega)]using b) (q2W (fun _ _=>norm_nonneg _) fun k _=>show
  _≤exp (if 0≤(k.1:ℤ)+d∧(k.1:ℤ)+d<n then 0 else e 0 (ts.2 k))by
   simp only[show(a0.1≤ap.1+k.1∧ap.1+k.1<a0.1+n) ↔ 0≤(k.1:ℤ)+d∧(k.1:ℤ)+d<n by omega];split_ifs
   · simp
   · rw[←zero_add (g*ts.2 k)];exact l 0 (ts.2 k) (by norm_num1) (hs' k) _)
  (q0g fun _ _=>norm_nonneg _) (q0g fun _ _=>qg _)).trans ?_
 simp_rw[←q1b,←q00];refine qS ?_
 have m p (hp:p≠0):(∑j:Fin n,qc n ts.2 (j.1-d)^p)+(∑k:Fin n,if 0≤(k.1:ℤ)+d∧(k.1:ℤ)+d<n then 0 else
   ts.2 k^p)=∑k,ts.2 k^p:=by
  simp_rw[z3k ts.2 d (· ^ p) (zero_pow hp),←q2M,ite_add_ite,add_zero,zero_add,ite_self]
 simp_rw[show∀P [Decidable P] x,(if P then 0 else e 0 x) = -(kp/2)*(if P then 0 else x^2) +
  4/3*kp*(if P then 0 else x^4)+ε*(if P then 0 else x^2)from fun _ _ _=>by
  split_ifs<;>[ring1;(dsimp only[e];rw[zero_add,q0h,g2];ring1)],e,q2M,←q0O,mul_add,q2M,q1h]
 linarith[congr_arg (4/3*kp * ·) (m 4 (by omega)),congr_arg (ε * ·) (m 2 (by omega)),q7 hR hε]
private theorem q1G {α : Type*} [MeasurableSpace α] {ι : Type*} [Countable ι] {P : ι → α → Prop} (h
    :
 ∀ i, MeasurableSet {x | P i x}) : MeasurableSet {x | ∀ i, P i x} :=
 by simpa only[Set.ofPred_forall]using .iInter h
private theorem q4i {α : Type*} [MeasurableSpace α] {ι : Type*} (s : Finset ι) {P : ι → α → Prop} (h
    :
 ∀ i ∈ s, MeasurableSet {x | P i x}) : MeasurableSet {x | ∃ i ∈ s, P i x} :=
 (show {x | ∃i∈s,P i x} = ⋃ i∈s,{x | P i x} by ext;simp)▸s.measurableSet_biUnion h
private theorem q5w {m : ℕ} {V u t : ℝ} (_hu : 0 < u) (ht : 0 < t) (htV : t * V ≤ 1 / 4) (v : Fin m
    →
 ℝ) (hv : ∀ j, |v j| ≤ V) : (∫ x : Fin m → ℝ, qb x * if u < |∑ j, v j * (x j ^ 2 - 1)| then (1 : ℝ)
 else 0) ≤ 2 * Real.exp (-t * u + 4 * (m : ℝ) * t ^ 2 * V ^ 2) :=
 z3c (fun s x=>∏j,exp (s*v j*(x j^2-1))) ht.le (fun _ _=>q0g fun _ _=>qg _) (fun _ _
 h=>⟨h,by simp_rw[q0O,←q0j,q1b];rfl⟩) fun s hs=>by
 have u j:Integrable (fun x=>q0l x*exp (s*v j*(x^2-1))) ∧ (∫x,q0l x*exp (s*v j*(x^2-1)))≤exp
   (4*t^2*V^2):=by
  set r:=s*v j;have hr : |r|≤t*V:=by rw[qz,hs];exact q7 (hv j) ht.le
  have:=(q2p (hr.trans htV)).2;have d:0<1-2*r:=by linarith
  simp_rw[show∀x,q0l x*exp (r*(x^2-1))=exp (-r)/√(2*π) * exp (-((1-2*r)/2)*x^2)from fun x=>by
   rw[q0l,one_div_mul_eq_div,q0n,←q00,←q4v,←q00];congr 2;ring1]
  refine⟨(integrable_exp_neg_mul_sq (q5c d)).const_mul _,?_⟩
  rw[q0I,show∫x,exp (-((1-2*r)/2)*x^2)=_ by
    simpa only[neg_mul]using integral_gaussian ((1-2*r)/2),q0n,mul_div_assoc,
   ←sqrt_div (by positivity),show π/((1-2*r)/2)/(2*π)=(1-2*r)⁻¹ by field_simp,
   sqrt_inv,←q1I]
  refine(le_of_sq_le_sq ?_ (qg _)).trans (qS (by
   simpa only[qP,q0h,←q0j]using q7 (qt (qo r) hr 2) qZ))
  rw[q1f,q0d d.le,←q1g,←q1g,q0L d];push_cast
  rw[show 2 * -r = -(2*r)by ring1,exp_neg,inv_le_iff_one_le_mul₀ (q1T _),mul_right_comm,
   ←q00];exact le_trans (by linarith[q0 (q5 r) (by linarith:0≤1-4*r)]) (ql (add_one_le_exp _) d.le)
 refine⟨(Integrable.fintype_prod fun j=>(u j).1).congr (.of_forall fun _=>by simp[qb,q37]),?_⟩
 simp_rw[qb,←q37];rw[show∫x,_=_ from integral_fintype_prod_eq_prod fun j x => q0l x*exp (s*v
  j*(x^2-1))]
 exact(q2W (fun _ _=>q33 fun _=>by unfold q0l;positivity) fun j _=>(u j).2).trans_eq
  (by simp only[←q1b,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];congr 1;ring1)
private theorem q4N {m : ℕ} {R V u : ℝ} (hm : (m : ℝ) ≤ R) (hR : 0 < R) (hV : 0 < V) (hu : 0 < u)
    (hus
 : u ≤ 2 * R * V) (v : Fin m → ℝ) (hv : ∀ j, |v j| ≤ V) : (∫ x : Fin m → ℝ, qb x * if u < |∑ j, v j
 * (x j ^ 2 - 1)| then (1 : ℝ) else 0) ≤ 2 * Real.exp (-(u ^ 2 / (16 * R * V ^ 2))) := by
 set t:=u/(8*R*V^2)
 refine(q5w hu (by positivity) (by
  rw[q0n,div_le_div_iff₀ (by positivity) q0v];linarith[ql hus hV.le]) v hv).trans (q7 (qS
  ((add_le_add_right (ql (ql (q7 hm qZ) (q5 t)) (q5 V)) _).trans_eq
   (by dsimp only[t];field_simp;ring1))) qe)
private theorem q4O : ∀ m {b : ℝ}, 0 ≤ b → ∀ t (g : Fin m → (Fin m → ℝ) → ℝ),
 (∀ k, Measurable (g k)) → (∀ k x y, (∀ i : Fin m, i.1 < k.1 → x i = y i) → g k x = g k y) →
 let F x := qb x*∏k,if |g k x|≤b then exp (t*x k*g k x)else 0
 Integrable F∧∫x,F x≤exp (m*t^2*b^2/2)
 | 0,_,_,_,_,_,_=>⟨by simpa only[univ_eq_empty,prod_empty,q0V]using q1X.1,
   by simp[q1X.2]⟩
 | m+1,b,hb,t,g,gm,gd=>by
  intro F;set r := |t| * b
  have hi:Integrable F:=(Integrable.fintype_prod fun _=>((z3g r).1.add (z3g (-r)).1).congr
   (.of_forall fun _=>(mul_add ..).symm)).mono' (q1X.1.aestronglyMeasurable.mul (measurable_prod _
   fun k _=>Measurable.ite (q0K (q04 (gm k)) measurable_const) (q3f ((q0b (qI k)).mul (gm k)))
    measurable_const).aestronglyMeasurable) (.of_forall fun x=>by
   have q u:0≤q0l u:=by unfold q0l;positivity
   rw[q2X (q0 (q0p x).le (q0g fun _ _=>q0M _ (qg _))),qb,←q37]
   refine q2W (fun _ _=>q0 (q _) (q0M _ (qg _))) fun k _=>q7 ?_ (q _);split_ifs with c
   · refine(qS ((le_abs_self _).trans (show _≤r * |x k| by
      rw[qz,qz,mul_right_comm];exact ql (q7 c (qo t)) (qo _)))).trans ?_
     rcases abs_choice (x k)with h | h<;>simp[h,neg_mul,mul_neg,qg]
   · exact q0w (qg _) (qg _))
  let e:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (m+1)=>ℝ) (.last m)).symm
  have mp:MeasurePreserving e (volume.prod volume) volume := (volume_preserving_piFinSuccAbove _
   _).symm
  have ec (i:Fin m) u y:e (u,y) i.castSucc=y i :=
   congr_fun Fin.succAbove_last i▸Fin.insertNth_apply_succAbove (α:=fun _=>ℝ) _ u y i
  let g' (i:Fin m) y:=g i.castSucc (e (0,y))
  obtain⟨i1,i2⟩:=q4O m hb t g' (fun _=>(gm _).comp (by fun_prop)) fun i x y h=>gd _ _ _ fun j
   o=>by rw[show j=Fin.castSucc ⟨j.1,o.trans i.2⟩from rfl,ec,ec,h _ o]
  have hp:Integrable (fun p=>F (e p)) _:=(mp.integrable_comp_emb e.measurableEmbedding).2 hi
  refine⟨hi,?_⟩;change ∫x,F x≤_
  rw[←mp.integral_comp e.measurableEmbedding F,integral_prod_symm _ hp]
  refine(q21 hp.integral_prod_right (i1.mul_const (exp (t^2*b^2/2))) fun y=>?_).trans ((q5d
   ..).trans_le ((ql i2 (qg _)).trans_eq (by rw[←q00];push_cast;congr 1;ring1)))
  have w k u:g k (e (u,y))=g k (e (0,y)):=gd k _ _ fun j o=>by
   rw[show j=Fin.castSucc ⟨j.1,o.trans_le (Fin.is_le k)⟩from rfl,ec,ec]
  dsimp only;simp_rw[show∀u,F (e (u,y))=(qb y*∏i,if |g' i y|≤b then exp (t*y i*g' i y)else 0)*(q0l u
   * if |g (.last m) (e (0,y))|≤b then exp (t*g (.last m) (e (0,y))*u)else 0)from fun u=>by
   simp only[F,qb,Fin.prod_univ_castSucc,w,ec,g',mul_right_comm t u, show e (u,y) (.last m)=u from
    Fin.insertNth_apply_same (α:=fun _=>ℝ) _ u y];ring1,q0I]
  refine q7 ?_ (q0 (q0p y).le (q0g fun _ _=>q0M _ (qg _)));split_ifs with c
  · rw[(z3g _).2,q0h,←qP (g ..)];exact qS (q07 (q7 (qt (qo _) c 2) (q5 t)) qe)
  · simp[qg]
private theorem q5N {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} {a η c τ1 : ℝ} (ha : 0 < a) (hη0 : 0 < η)
 (hη2 : η ≤ 1 / 2) (hK : q26 K (1 - η)) (hc : 0 ≤ c) (hct : (4 / η) * c * τ1 ^ 2 ≤ 1 / 2) {h : (Fin
 n → ℝ) × (Fin n → ℝ) → ℝ} (hhm : Measurable h) (hh0 : ∀ ts, 0 ≤ h ts) (hh1 : ∀ ts, h ts ≤ 1) : (∫
 ts : (Fin n → ℝ) × (Fin n → ℝ), Real.exp (-a * q0e K ts.1 ts.2) * (Real.exp (c * a * ((∑ j, ts.1 j
 ^ 4) + ∑ k, ts.2 k ^ 4)) * (if (∀ j, |ts.1 j| ≤ τ1) ∧ (∀ k, |ts.2 k| ≤ τ1) then 1 else 0) * h ts))
 ≤ (π / a) ^ n * Real.exp (12 * c * (n : ℝ) / a) * (∫ y : Fin n → ℝ, qb y * ∫ z : Fin n → ℝ, qb z *
 h (fun j => √(1 / (2 * a)) * y j, fun k => √(1 / (2 * a)) * z k)) ^ (η / (2 * (2 - η))) * min
 (Real.exp (2 * q0S K / η)) ((√2 / √η) ^ n) := by
 have M:0<1-η:=by linarith
 have N:0<1-η/2:=by linarith
 have d3:0<2-η:=by linarith
 set d:=(1-η)/(1-η/2);set w:=η/(2*(2-η));set P:=(π/a)^n
 have V:=qH M N;have W:=qH hη0 (qk qx d3);have U:=qH pi_pos ha;have T:=q0P U n
 have ws:d+w+w=1:=by dsimp only[d,w];field_simp;ring1
 set K':=d⁻¹ • K
 have Kp:q26 K' (1-η/2):=fun u v=>by
  rw[Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,inv_div]
  exact(q7 (hK u v) (q9 N.le M.le)).trans_eq (by rw[←q0j,←q0j,q2f _ M.ne'])
 obtain⟨hs,_,_,iA,_⟩:=q3q ha (q5c hη0) (by linarith) Kp
 have H:(1-K'ᵀ*K').IsHermitian:=by
  ext;simp[Matrix.sub_apply,Matrix.one_apply,eq_comm,Matrix.mul_apply,mul_comm]
 let b:=H.eigenvectorBasis;let μ:=H.eigenvalues
 have bo i k:(b i:Fin n→ℝ) ⬝ᵥ b k = if i=k then 1 else 0:=by
  simpa[EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]using orthonormal_iff_ite.1
   b.orthonormal i k
 have hv i:η/2≤μ i∧μ i≤1:=by
  let v:Fin n→ℝ:=b i;have o:v ⬝ᵥ v=1:=by simpa using bo i i
  have e:v ⬝ᵥ (1-K'ᵀ*K') *ᵥ v=μ i:=by
   rw[H.mulVec_eigenvectorBasis,dotProduct_smul,smul_eq_mul,o,q0V]
  rw[Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,←Matrix.mulVec_mulVec,z3d,o]at e
  have g:=Kp (K' *ᵥ v) v;simp only[dotProduct,←q1d]at o e g;rw[o,sqrt_one,q0V]at g
  set s:=√(∑j,(K' *ᵥ v) j^2);rw[←q0d (z3n _)]at e g
  exact⟨by linarith[q5 (s-(1-η/2)),sub_sq s (1-η/2),
   show(1-η/2)^2≤1-η/2 from q1d _▸q1w N.le (by linarith)],by linarith[q5 s]⟩
 set A:=∏i,(√(μ i))⁻¹;have X:0<A:=prod_pos fun i _ => inv_pos.2 (q17 (q0X (q5c hη0) (hv i).1))
 set u:=√(1/(2*a));have hu:0<u:=by positivity
 have sr (g:(Fin n→ℝ)→ℝ):(∫t,exp (-a*∑j,t j^2)*g t) = √(π/a)^n*∫y,qb y*g fun j=>u*y j:=by
  have q:=Measure.integral_comp_smul volume (fun t:Fin n→ℝ=>exp (-a*∑j,t j^2)*g t) u
  simp only[Module.finrank_fin_fun,abs_inv,q0y (q0P hu n),Pi.smul_def,smul_eq_mul,show∀y:Fin n→ℝ,exp
   (-a*∑j,(u*y j)^2)=√(2*π)^n*qb y from fun y=>by
    simp_rw[qb,q0l,q0O,q1b,show√(2*π)^n=∏_:Fin n,√(2*π)by simp,←q37]
    exact q29 fun _ _=>by
     rw[←q0j,mul_one_div_cancel (q17 (qk qx pi_pos)).ne',q1k,q0h,q0d (q1R (q0 qe ha.le))]
     congr 1;field_simp,q0j,q0I]at q
  rwa[eq_comm,inv_mul_eq_iff_eq_mul₀ (q0P hu n).ne',←q0j,←q0h,←sqrt_mul (by positivity),show
   1/(2*a)*(2*π)=π/a by field_simp]at q
 let G (x:(Fin n→ℝ) × (Fin n→ℝ)):=exp (-a*((∑j,x.1 j^2)+∑k,x.2 k^2))
 let g1 (x:(Fin n→ℝ) × (Fin n→ℝ)):=exp (-a*q0e K' x.1 x.2)
 have hZ:∫x,g1 x=P*A:=by
  let L:=MeasurableEquiv.toLp 2 (Fin n→ℝ);let e:=L.trans (b.measurableEquiv.symm.trans L.symm)
  have mp:MeasurePreserving e:=(PiLp.volume_preserving_ofLp _).comp
   (b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp _))
  rw[Measure.volume_eq_prod,integral_prod_symm _ iA]
  simp_rw[hs,mul_add,q00,q5d,show∀s,(∫t:Fin n→ℝ,exp (-a*∑j,(t j+(K' *ᵥ s) j)^2))=√(π/a)^n from fun
   s=>by
   simpa only[Pi.add_apply]using(integral_add_right_eq_self (fun t:Fin n→ℝ=>exp (-a*∑j,t j^2)) (K'
    *ᵥ s)).trans (by simpa[q1X.2]using sr 1),
   q0I,←mp.integral_comp e.measurableEmbedding fun s=>exp (-a*s ⬝ᵥ (1-K'ᵀ*K') *ᵥ s),show∀z,e z ⬝ᵥ
   (1-K'ᵀ*K') *ᵥ e z=∑i,μ i*z i^2 from fun z=>by
    have m i:(1-K'ᵀ*K') *ᵥ (b i:Fin n→ℝ)=μ i • (b i:Fin n→ℝ) := H.mulVec_eigenvectorBasis i
    rw[show e z=∑i,z i • (b i:Fin n→ℝ)from funext fun j=>by
     change (b.repr.symm _).ofLp j=_;rw[←b.sum_repr_symm];simp[L]]
    simp only[Matrix.mulVec_sum,Matrix.mulVec_smul,m,smul_smul,dotProduct_sum,
     sum_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,bo]
    exact qF fun _ _=>by simp[q1d];ring1,q0O,neg_mul,←q0j,q1b]
  rw[show(∫x:Fin n→ℝ,_)=_ from integral_fintype_prod_eq_prod fun i v => exp (-(a*μ
   i*v^2)),show(∏i,_)=√(π/a)^n*A by
   rw[show√(π/a)^n=∏_:Fin n,√(π/a)by simp,←q37]
   exact q29 fun _ _=>by rw[show∫v,_=_ by simpa[neg_mul]using integral_gaussian _,
    div_mul_eq_div_div,sqrt_div U.le,div_eq_mul_inv],←q0j,←q0h,mul_self_sqrt U.le]
 have Aw:A^d≤min (exp (2*q0S K/η)) ((√2/√η)^n):=le_min ((rpow_le_rpow X.le ((q2W (fun _
  _=>by positivity) fun i _=>show _≤exp ((1-μ i)/η)by
   have l:=q0X (q5c hη0) (hv i).1;refine le_of_sq_le_sq ?_ (qg _)
   rw[inv_pow,q0d l.le,←q1g,show(μ i)⁻¹=(1-μ i)/μ i+1 by field_simp;ring1]
   exact(add_le_add_left (q1U (q2E (hv i).2) (q5c hη0) (hv i).1) 1).trans ((add_one_le_exp
    _).trans_eq (by congr 1;push_cast;ring1))).trans_eq
   (show _=exp ((∑i,(1-μ i))/η)by rw[←q1b,←q2g])) V.le).trans (by
   rw[←q3Y];refine qS ?_;have t:∑i,μ i=_:=H.trace_eq_sum_eigenvalues.symm
   simp only[K',Matrix.trace,Matrix.diag,Matrix.sub_apply,Matrix.one_apply,↓reduceIte,
    sum_sub_distrib,Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
    ←q1d,q0h,←q0O]at t
   rw[sum_sub_distrib,t,sub_sub_cancel,sum_comm (f:=fun i j=>K j i^2),←q0S,show d⁻¹^2*q0S
    K/η*d=d⁻¹*q0S K/η by field_simp,inv_div]
   exact q07 (ql ((q0L M).2 (by linarith)) (qL fun _ _=>z3n _)) hη0.le))
  ((rpow_le_rpow X.le ((q2W (fun _ _=>by positivity) fun i _=>show _≤√2/√η from (inv_anti₀ (q17 (q5c
   hη0)) (q1M (hv i).1)).trans_eq (by
    rw[sqrt_div hη0.le 2,inv_div])).trans_eq (by
    simp only[prod_const,card_univ,Fintype.card_fin])) V.le).trans
   (rpow_le_self_of_one_le (q1H ((one_le_div (q17 hη0)).2 (q1M (by linarith:η≤2)))) ((q0L N).2
    (by linarith))))
 set r:=w⁻¹*c;have hr:=q0 (inv_nonneg.2 W.le) hc;have wn:=W.ne'
 set u0:=3*√2*(r/a)+1;set B:=u0^(2*n);have Y:0<B:=by positivity
 let J x:=1+r*a*x^4*exp (a/2*x^2);let f x:=exp (-a*x^2)*J x
 have O x:f x=exp (-a*x^2)+r*a*(x^4*exp (-(a/2)*x^2)):=by
  dsimp only[f,J];rw[mul_add,q0V,show exp _*_ = r*a*(x^4*(exp (-a*x^2)*exp
   (a/2*x^2)))by ring1,←q00];congr 4;ring1
 have i1:=integrable_exp_neg_mul_sq ha;have i2:=(q38 (q5c ha) 4).const_mul (r*a)
 have Ie:∫x,f x=√(π/a)*u0:=by
  simp_rw[O];rw[q2N i1 i2,show∫x,exp (-a*x^2)=_ by
   simpa[neg_mul]using integral_gaussian a,q0I,(q4a (q5c ha)).2.1,show
   π/(a/2)=2*(π/a)by field_simp,sqrt_mul qe];dsimp only[u0];field_simp;ring1
 have Bw:B^w≤exp (12*c*n/a):=(rpow_le_rpow Y.le (qt (by positivity) ((add_le_add_left (ql (c:=6)
  (by linarith[show√2≤2 from sqrt_le_iff.2 ⟨qe,by norm_num1⟩]) (q9 hr ha.le)) 1).trans
   (add_one_le_exp _)) _) W.le).trans_eq (by
  rw[←q1g,←q3Y];congr 1;push_cast;linear_combination 12*c*n/a*inv_mul_cancel₀ wn)
 let F (t:Fin n→ℝ):=∏j,f (t j)
 have j1:Integrable F := .fintype_prod fun _=>(i1.add i2).congr (.of_forall fun x=>(O x).symm)
 let C (x:(Fin n→ℝ) × (Fin n→ℝ)):=F x.1*F x.2;have iB:Integrable C:=j1.mul_prod j1
 have Bi:∫x,C x=P*B:=by
  rw[Measure.volume_eq_prod,integral_prod_mul F F,show∫t,F t=_ from integral_fintype_prod_eq_prod
   fun _ x=>f x]
  simp only[Ie,prod_const,card_univ,Fintype.card_fin];rw[←pow_add,←two_mul,q0h,q2a,q0d U.le]
 let R x:=G x*h x
 have iC:Integrable R:=by
  simpa[R,G,q0e]using(q3q ha qK le_rfl (K:=0) (by simp[q26])).2.2.2.2 hhm.aestronglyMeasurable fun
   x=>(q0u (hh0 x)).trans_le (hh1 x)
 set E:=∫y,qb y*∫z,qb z*h (fun j=>u*y j,fun k=>u*z k)
 have Ci:∫x,R x=P*E:=by
  rw[Measure.volume_eq_prod,q3D _ iC];simp_rw[R,G,mul_add,q00,q0j,q0I,show∀y,∫z,exp (-a*∑k,z k^2)*h
   (y,z)=_ from fun y=>sr fun z=>h (y,z),mul_left_comm (exp _)];rw[q0I,sr,←q0j,←q0h,mul_self_sqrt
   U.le]
 have E0:=nonneg_of_mul_nonneg_right (Ci▸q33 fun _=>q0 (qg _) (hh0 _)) T;by_cases hE:E=0
 · rw[integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _=>q0 (qg _) (hh0
    _)) iC).1 (by rw[Ci,hE,q1s])).mono fun _ z=>by
    simp[(mul_eq_zero.1 z).resolve_left (q1T _).ne'])];positivity
 have Z:=E0.lt_of_ne' hE;set S:=A^d*B^w*E^w
 have k1:=iA.const_mul (d/A);have k2:=iB.const_mul (w/B);have k3:=iC.const_mul (w/E)
 refine(integral_mono_of_nonneg (.of_forall fun x=>q0 (qg _) (q0 (q0 (qg _) (q0M _ qa)) (hh0 x)))
  (((k1.add k2).add k3).const_mul S) (.of_forall fun x=>?_)).trans ?_
 · have Jp y:0<J y:=by dsimp only[J];positivity
   set Q:=exp (-2*a*(x.1 ⬝ᵥ K' *ᵥ x.2));set p:=(∏j,J (x.1 j))*∏k,J (x.2 k)
   have hp:0≤p:=by positivity
   have m:=q7 (geom_mean_le_arith_mean3_weighted V.le W.le W.le (q9 (qg _:0≤Q) X.le) (q9 hp Y.le)
    (q9 (hh0 x) Z.le) ws) (q0 (by positivity:0≤S) (qg _:0≤G x))
   rw[q0j S,div_rpow (qg _) X.le,div_rpow hp Y.le,div_rpow (hh0 x) Z.le,mul_left_comm S,q7r rfl (q0Y
    X _).ne' (q0Y Y _).ne' (q0Y Z _).ne']at m
   have eA:exp (-a*q0e K' x.1 x.2)=G x*Q:=by
    simp only[G,Q,q0e,←q00];congr 1;ring1
   have eB:F x.1*F x.2=G x*p:=by
    simp only[F,f,G,p,q37,←q1b,q0O,mul_add,q00];ring1
   dsimp only;refine le_trans ?_ (m.trans_eq (by dsimp [g1,C,R];rw[eA,eB];ring1))
   split_ifs with t
   · have pr (v:Fin n→ℝ) (hv:∀i,|v i|≤τ1):exp (r*a*∑i,v i^4) ≤ ∏i,J (v i):=by
      rw[q0O,q1b];refine q2W (fun _ _=>qg _) fun i _=>?_;set y:=r*a*v i^4
      have l:r*v i^2≤1/2:=(q7 ((qP _).symm.trans_le (qt (qo _) (hv i) 2)) hr).trans ((ql (ql
       (by rw[inv_div];exact q07 (by linarith) hη0.le) hc) (q5 τ1)).trans hct)
      have:=ql (add_one_le_exp (-y)) (qg y)
      rw[add_mul,q1k,←q00,neg_add_cancel,exp_zero]at this;dsimp only[J]
      linarith[q7 (qS (by linarith[ql l (q0 ha.le (q5 (v i)))]:y≤a/2*v i^2)) (by positivity:0≤y)]
     set D:=exp (-2*a*(x.1 ⬝ᵥ K *ᵥ x.2))
     rw[q0V,show Q^d=D by
       simp only[Q,D,K',Matrix.smul_mulVec,dotProduct_smul,smul_eq_mul,←q3Y];congr 1
       linear_combination -2*a*(x.1 ⬝ᵥ K *ᵥ x.2)*inv_mul_cancel₀ V.ne',
      show exp (-a*q0e K x.1 x.2)=G x*D by simp only[G,D,q0e,←q00];congr 1;ring1,
      q0j D,←q0j (G x) D]
     exact q7 (qi ((rpow_le_rpow (q0 (qg _) (qg _)) (qi (pr _ t.1) (pr _ t.2) (qg _) (q0g fun _
      _=>(Jp _).le)) W.le).trans_eq' (by
       rw[←q00,←q3Y,←mul_add];congr 1
       linear_combination c*a*((∑j,x.1 j^4)+∑k,x.2 k^4)*inv_mul_cancel₀ wn))
      ((eq_or_lt_of_le (hh0 x)).elim (fun z=>by rw[←z,zero_rpow wn]) fun q => self_le_rpow_of_le_one
       q.le (hh1 x) (by linarith)) (hh0 x) (by positivity))
      (q0 (qg _) (qg _))
   · simp only[q1s,q3K];exact q0 (qg _) (q0 (q0 (by positivity) (by positivity)) (rpow_nonneg (hh0
      x) _))
 · have k {g:(Fin n→ℝ) × (Fin n→ℝ)→ℝ} {v z} (hz:0<z) (e:∫x,g x=P*z) : ∫x,v/z*g
     x=P*v:=by rw[q0I,e,mul_left_comm,q2f _ hz.ne']
   exact((q0I ..).trans (congr_arg _ (((q2N (k1.add k2) k3).trans (congr_arg₂ _ ((q2N k1 k2).trans
    (congr_arg₂ _ (k X hZ) (k Y Bi))) (k Z Ci))).trans (by
    rw[←mul_add,←mul_add,ws,q0V])))).trans_le ((ql (ql (q7 Bw (by positivity)) (by positivity))
    T.le).trans ((q7 Aw (by positivity)).trans_eq' (by ring1)))
private theorem q5G {m : ℕ} {P : (Fin m → ℝ) → Prop} [DecidablePred P] (hm : MeasurableSet {x : Fin
    m
 → ℝ | P x}) : Integrable (fun x : Fin m → ℝ => qb x * if P x then (1 : ℝ) else 0) :=
 q1N (Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable fun _=>q1W _
private theorem z3p {n} (P : (Fin n → ℝ) → (Fin n → ℝ) → Prop)
 [∀ y z, Decidable (P y z)] (m : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | P p.1 p.2}) :
 Integrable fun p : (Fin n → ℝ) × (Fin n → ℝ) => qb p.1 * (qb p.2 * if P p.1 p.2 then 1 else 0) :=
 (((q1X (ι:=Fin n)).1.mul_prod q1X.1).indicator m).congr (.of_forall fun
  _=>by dsimp [Set.indicator];split_ifs<;>ring1)
private theorem q52 {n : ℕ} (P : (Fin n → ℝ) → (Fin n → ℝ) → Prop) [∀ y z, Decidable (P y z)] (hm :
 MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | P p.1 p.2}) : Integrable (fun y : Fin n → ℝ => qb y
 * ∫ z : Fin n → ℝ, qb z * if P y z then (1 : ℝ) else 0) :=
 (z3p P hm).integral_prod_left.congr (.of_forall fun _=>by dsimp;exact q0I ..)
private theorem q4V {n : ℕ} (P : (Fin n → ℝ) → (Fin n → ℝ) → Prop) [∀ y z, Decidable (P y z)] (hm :
 MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | P p.1 p.2}) : (∫ y : Fin n → ℝ, qb y * ∫ z : Fin n →
 ℝ, qb z * if P y z then (1 : ℝ) else 0) = (∫ z : Fin n → ℝ, qb z * ∫ y : Fin n → ℝ, qb y * if P y z
 then (1 : ℝ) else 0) := by
 have h:=z3p P hm;simp_rw[←q0I];rw[←q3D _ h,integral_prod_symm _ h]
 exact q3d (.of_forall fun _=>q3d (.of_forall fun _=>q2Q ..))
private theorem q3Q {n : ℕ} {P : (Fin n → ℝ) → (Fin n → ℝ) → Prop} [∀ y z, Decidable (P y z)] {B :
    ℝ}
 (hbd : ∀ z : Fin n → ℝ, (∫ y : Fin n → ℝ, qb y * if P y z then (1 : ℝ) else 0) ≤ B) (hm :
 MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | P p.1 p.2}) : (∫ y : Fin n → ℝ, qb y * ∫ z : Fin n →
 ℝ, qb z * if P y z then (1 : ℝ) else 0) ≤ B := by
 rw[q4V P hm];exact(integral_mono_of_nonneg (.of_forall fun _=>q0 (q0p _).le (q33 fun _=>q0 (q0p
  _).le (q0M _ qa))) (q1X.1.mul_const B) (.of_forall fun _=>q7 (hbd _) (q0p _).le)).trans_eq
  (by rw[q5d,q1X.2,q1k])
private theorem q3m {n : ℕ} {ι : Type*} (s : Finset ι) (P : ι → (Fin n → ℝ) → Prop) [∀ i,
 DecidablePred (P i)] [DecidablePred fun x => ∃ i ∈ s, P i x] (hm : ∀ i ∈ s, MeasurableSet {x : Fin
 n → ℝ | P i x}) {B : ℝ} (hbd : ∀ i ∈ s, (∫ x : Fin n → ℝ, qb x * if P i x then (1 : ℝ) else 0) ≤ B)
 : (∫ x : Fin n → ℝ, qb x * if ∃ i ∈ s, P i x then (1 : ℝ) else 0) ≤ s.card * B := by
 have i j (m:j∈s):=q5G (hm j m)
 refine(integral_mono_of_nonneg (.of_forall fun _=>q0 (q0p _).le (q0M _ qa)) (q2h s i) (.of_forall
  fun x=>?_)).trans ((q2O s i).trans_le (by simpa using qu hbd))
 dsimp only;rw[←q0O];refine q7 ?_ (q0p x).le;split_ifs with h
 · obtain⟨j,m,p⟩:=h;exact(if_pos p).symm.trans_le (q2b (f:=fun j => if P j x then 1 else 0) (fun _
    _=>q0M _ qa) m)
 · exact qL fun _ _=>q0M _ qa
private noncomputable def q3j (S n : ℕ) (j j' : Fin n) (z : Fin n → ℝ) : ℝ := ∑ d ∈ qd S, q8 S d *
 qc n z ((j.1 : ℤ) - d) * qc n z ((j'.1 : ℤ) - d)
private theorem q5V (S n : ℕ) (j j' : Fin n) : Measurable (q3j S n j j') :=
 measurable_sum _ fun _ _=>(q0b (q2d n _).measurable).mul (q2d n _).measurable
private theorem z3u {r β L : ℝ} (hr : 1 ≤ r) (hβ : 2 ≤ β) (hL : L = log r) :
 (∀ {x}, β * L ≤ x → exp (-x) ≤ r ^ (-β)) ∧ r * exp (-(2 * β * L)) ≤ r ^ (-β) ∧ r ^ 2 * exp (-(3 * β
 * L)) ≤ r ^ (-β) := by
 have p:=q0X qK hr;have e k (hk:0≤k):r^k*exp (-(k+1)*β*L)≤r^(-β):=by
  rw[hL,mul_comm _ (log r),←rpow_def_of_pos p,←q42 p]
  exact q1l hr (by linarith[q0 hk (by linarith:0≤β-1)])
 exact⟨fun h=>by rw[rpow_def_of_pos p,←hL];exact qS (by linarith),
  by simpa[show -(2*β*L) = -(1+1)*β*L by ring1]using e 1 qa,
  by simpa[show -(3*β*L) = -(2+1)*β*L by ring1]using e 2 qe⟩
private theorem q7g {q S n r : ℕ} {kp κ c0 β LG u1 bM u7 : ℝ} (hq : 0 < q) (hS : 0 < S) (hrR : (0 :
    ℝ)
 < r) (hr1 : (1 : ℝ) ≤ r) (hkp0 : 0 < kp) (hκ0 : 0 < κ) (hc0_eq : c0 = 1 / (2 * ((q : ℝ) * kp)))
 (hβ2 : 2 ≤ β) (hLG : 0 < LG) (hLG_eq : LG = Real.log (r : ℝ)) (hnr : (n : ℝ) ≤ r) (hSr_lo : κ * (r
 : ℝ) ≤ (S : ℝ)) (hu1 : 0 < u1) (hu1_sq : u1 ^ 2 = 4 * β * LG) (hbM_eq : bM = √(6 * β * ((n : ℝ) +
 1) * LG) * (u1 / (S : ℝ))) (hu7 : 0 < u7) (hu7_eq : u7 = 2 * (q : ℝ) * kp ^ 2 * (r : ℝ) ^ (-(1 : ℝ)
 / 8)) (hu7_lo : (1 / 4 : ℝ) * kp ^ 4 * ((r : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ)) ≤ u7 ^ 2) (hm4 : 3072 * β
 ^ 4 * LG ^ 4 / (kp ^ 4 * κ ^ 2) ≤ (r : ℝ) ^ (3 / 4 : ℝ)) : (∫ z : Fin n → ℝ, qb z * if (∀ k, |z k|
 ≤ u1) ∧ ∃ p : Fin n × Fin n, p.2.1 < p.1.1 ∧ bM < |q3j S n p.1 p.2 z| then (1 : ℝ) else 0) ≤ 2 * (r
 : ℝ) ^ (-β) ∧ (∫ y : Fin n → ℝ, qb y * ∫ z : Fin n → ℝ, qb z * if (∀ j j' : Fin n, j'.1 < j.1 →
 |q3j S n j j' z| ≤ bM) ∧ (r : ℝ) ^ (-(1 : ℝ) / 8) / (q : ℝ) < |∑ j : Fin n, ∑ j' : Fin n, if j = j'
 then 0 else (√c0 * y j) * (√c0 * y j') * ∑ d ∈ qd S, q8 S d * qc n (fun k => √c0 * z k) ((j.1 : ℤ)
 - d) * qc n (fun k => √c0 * z k) ((j'.1 : ℤ) - d)| then (1 : ℝ) else 0) ≤ 4 * (r : ℝ) ^ (-β) := by
 have T:=qM hS;have hβ:0<β:=by linarith
 have C:0<c0:=by rw[hc0_eq];positivity
 have M:0<bM:=by rw[hbM_eq];positivity
 have L a b:√c0*a*(√c0*b)=c0*(a*b):=by rw[mul_mul_mul_comm,mul_self_sqrt C.le]
 have X {P:(Fin n→ℝ)→Prop} [DecidablePred P] {b u} (hb:0<b) (hu:0<u) (g:Fin n→(Fin n→ℝ)→ℝ)
   (m:∀k,Measurable (g k)) (d:∀k x y,(∀i:Fin n,i.1<k.1→x i=y i)→g k x=g k y) (h:∀x,P x→(∀k,|g k
   x|≤b)∧u < |∑k,x k*g k x|) : (∫x,qb x * if P x then 1 else 0)≤2*exp (-(u^2/(2*(n+1)*b^2))):=by
  set t:=u/((n+1)*b^2)
  exact(z3c (fun s x=>∏k,if |g k x|≤b then exp (s*x k*g k x)else 0) (t:=t) (B:=(n+1)*t^2*b^2/2)
   (by positivity) (fun _ _=>q0g fun _ _=>q0M _ (qg _)) (fun s x p=>⟨(h x
   p).2,by rw[q0O,q1b];exact qh (q29 fun k _=>by
    rw[if_pos ((h x p).1 k),q0j])⟩) fun s hs=>by
   obtain⟨i,o⟩:=q4O n hb.le s g m d;exact⟨i,o.trans (qS (by
    rw[←qP s,hs];exact q07 (ql (ql (by linarith) (q5 t)) (q5 b)) qe))⟩).trans_eq
   (by congr 2;dsimp only[t];field_simp;ring1)
 obtain⟨A,D,E⟩:=z3u hr1 hβ2 hLG_eq;refine⟨?_,q3Q (fun z=>?_) ?_⟩
 · have b:=q3m (univ:Finset (Fin n × Fin n)) (fun p z=>(∀k,|z k|≤u1)∧p.2.1<p.1.1 ∧ bM < |q3j S n p.1
    p.2 z|) (fun p _=>(q1G fun k=>q0K (q04 (qI k)) measurable_const).inter ((MeasurableSet.const
    _).inter (q0r (q04 (q5V S n p.1 p.2))))) (B:=2*exp (-(3*β*LG))) fun p _=>by
    by_cases o:p.2.1<p.1.1
    · set m:=p.1.1-p.2.1;let g (k:Fin n) z:=q8 S (p.1.1-k.1)*qc n z (k.1-m)
      refine(X (qH hu1 T) M g (fun _=>q0b (q2d n _).measurable) (fun _ _ _
       h=>by dsimp only[g,qc];split_ifs<;>[rw[h _ (by dsimp;omega)];rfl]) fun z h=>⟨fun k=>by
        rw[qz,q0u (q0a ..),←one_div_mul_eq_div];exact qi (q2Z hS _)
         (by unfold qc;split_ifs<;>[exact h.1 _;simp[hu1.le]]) (qo _) (q1R T.le),
        h.2.2.trans_eq (congr_arg abs ?_)⟩).trans_eq (by
       have:=(qH hu1 T).ne';congr 2;rw[hbM_eq,q0h,q0d (by positivity)];field_simp;ring1)
      symm;simp_rw[q3j,show∀d:ℤ,qc n z (p.1.1-d)=_ from fun _ => z3f z _ id
       rfl,mul_sum,sum_mul];rw[sum_comm];refine qF fun k _=>?_
      simp_rw[id,mul_ite,ite_mul,q1s,q3K,show∀d:ℤ,((k.1:ℤ)=p.1.1-d) ↔ (p.1.1:ℤ)-k.1=d
       by omega,sum_ite_eq];split_ifs with d
      · simp only[g,show(k.1:ℤ)-m=p.2.1-(p.1.1-k.1)by omega];ring1
      · simp[g,q8,show¬((p.1.1:ℤ)-k.1).natAbs<S by simp[qd]at d;omega]
    · simp only[o,false_and,and_false,↓reduceIte,q1s,integral_zero];positivity
   simp only[mem_univ,true_and,exists_and_left,card_univ,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,←q1d]at b
   linarith[ql (qt (qO n) hnr 2) (qg (-(3*β*LG))),E]
 · by_cases o:∀j i:Fin n,i.1<j.1 → |q3j S n j i z|≤bM
   · let g (j:Fin n) (y:Fin n→ℝ):=∑i,if i.1<j.1 then q3j S n j i z*y i else 0
     have m j:Measurable (g j):=q0m fun i _=>by split_ifs<;>[exact q0b (qI i);fun_prop]
     simp_rw[and_iff_right o,show∀y:Fin n→ℝ,(∑j:Fin n,∑i:Fin n,if j=i then 0 else√c0*y j*(√c0*y
      i)*∑d∈qd S,q8 S d*qc n (fun k=>√c0*z k) (j.1-d) * qc n (fun k=>√c0*z k) (i.1-d))=2*c0^2*∑j,y
       j*g j y from fun y=>by
      let u (j i:Fin n) := if i.1<j.1 then y j*(q3j S n j i z*y i)else 0
      simp_rw[z3q,mul_assoc (q8 S _),L,show∀j i:Fin n,(∑d∈qd S,q8 S d*(c0*(qc n z (j.1-d)*qc n z
       (i.1-d))))=c0*q3j S n j i z from fun _ _=>by simp_rw[q3j,q0O];exact qF fun _ _=>by ring1,
       show∀j i:Fin n,(if j=i then 0 else c0*(y j*y i)*(c0*q3j S n j i z)) = c0^2*(u j i+u i j)from
        fun j i=>by
        have e:q3j S n i j z=q3j S n j i z:=qF fun _ _=>mul_right_comm ..
        dsimp only[u];simp_rw[Fin.ext_iff];split_ifs<;>first | omega | ring1 | rw[e];ring1,
       ←q0O];simp_rw[q2M];rw[sum_comm (f:=fun j i=>u i j),←two_mul,←q0j,mul_comm _ 2]
      exact congr_arg _ (qF fun _ _=>by simp_rw[g,q0O,u,mul_ite,q1s])]
     set B:=2*√(β*r*LG)*bM;have G:0<B:=by positivity
     have U:=q5G (P:=fun y=>∃j∈(univ:Finset (Fin n)),B < |g j y|) (q4i univ fun j _=>q0r (q04 (m
      j)))
     have V:=q5G (P:=fun y=>(∀j,|g j y|≤B)∧u7 < |∑j,y j*g j y|) ((q1G fun j=>q0K (q04 (m j))
      measurable_const).inter (q0r (q04 (q0m fun j _=>(qI j).mul (m j)))))
     refine(integral_mono_of_nonneg (.of_forall fun _=>q0 (q0p _).le (q0M _ qa)) (U.add V)
      (.of_forall fun y=>by
       change _≤qb y*_+qb y*_;rw[←mul_add];refine q7 ?_ (q0p y).le
       by_cases w:∃j∈(univ:Finset (Fin n)),B < |g j y|
       · rw[if_pos w];split_ifs<;>norm_num1
       rw[if_neg w];split_ifs with p s<;>norm_num1
       exact s ⟨fun j=>le_of_not_gt fun l=>w ⟨j,mem_univ _,l⟩,by
        have:=qM hq;have h:0<2*c0^2:=by positivity
        rwa[qz,q0y h,←div_lt_iff₀' h,show(r:ℝ)^(-(1:ℝ)/8)/(q:ℝ)/(2*c0^2) = u7
         by rw[hu7_eq,hc0_eq];field_simp]at p⟩)).trans
      ((q2N U V).trans_le ((q0f (b:=2*r^(-β)) (d:=2*r^(-β)) ?_ ?_).trans_eq (by ring1)))
     · refine(q3m univ (fun j y=>B < |g j y|) (fun j _=>q0r (q04 (m j))) (B:=2*exp (-(2*β*LG))) fun
        j _=>?_).trans (by
        simp only[card_univ,Fintype.card_fin];linarith[ql hnr (qg (-(2*β*LG))),D])
       simpa only[g,ite_mul,q3K,B,q0h,q0d (by positivity:0≤β*r*LG),show
        -(2^2*(β*r*LG)*bM^2)/(2*(r*bM^2)) = -(2*β*LG)by field_simp] using q39 (fun i => if i.1<j.1
        then q3j S n j i z else 0) (qk hrR (qQ M)) ((qu fun i
         _=>by split_ifs with h<;>[exact(qP _).symm.trans_le (qt (qo _)
          (o j i h) 2);simp[q5]]).trans (by rw[q0Q];exact ql hnr (q5 bM))) G.le
     · refine(X G hu7 g m (fun _ _ _ h=>qF fun i _=>by
        split_ifs with l<;>[rw[h i l];rfl]) fun _=>id).trans (q7 (A ((q22 (by positivity)).2
        (le_trans ?_ hu7_lo))) qe)
       have d:((n:ℝ)+1)/S≤2/κ:=by
        rw[div_le_div_iff₀ T hκ0];linarith[ql (by linarith:(n:ℝ)+1≤2*r) hκ0.le]
       rw[show β*LG*(2*(n+1)*B^2)=192*β^4*LG^4*r*((n+1)/S)^2 by
        dsimp only[B];rw[hbM_eq,q0h,q0h,q0h,q1f,q1f,hu1_sq,q0d (by positivity),q0d (by positivity)]
        ring1]
       refine(q7 (qt (by positivity) d 2) (by positivity)).trans (by
        have:=q7 hm4 (show 0≤(1/4:ℝ)*kp^4*r by positivity)
        rw[show(1/4:ℝ)*kp^4*r*(3072*β^4*LG^4/(kp^4*κ^2)) = 192*β^4*LG^4*r*(2/κ)^2
         by field_simp;ring1]at this
        exact this.trans_eq (by ring1))
   · simp only[o,false_and,↓reduceIte,q1s,integral_zero];positivity
 · have:∀z,Continuous fun p:(Fin n→ℝ) × (Fin n→ℝ)=>qc n p.2 z := fun z=>(q2d n z).comp
    continuous_snd
   simp_rw[z3q];exact(q1G fun j=>q1G fun i=>by
    by_cases h:i.1<j.1<;>simp only[h,true_imp_iff,false_imp_iff]
    · exact q0K (q04 ((q5V S n j i).comp measurable_snd)) measurable_const
    · exact .univ).inter (q0r (q04 (qW fun j _=>qW fun i _=>by
    split_ifs<;>[exact continuous_const;fun_prop]).measurable))
private theorem q75 {q S n r : ℕ} {kp η κ c0 β LG : ℝ} (hq : 0 < q) (hS : 0 < S) (hrR : (0 : ℝ) < r)
 (hr1 : (1 : ℝ) ≤ r) (hkp0 : 0 < kp) (hη0 : 0 < η) (hκ0 : 0 < κ) (hc0_eq : c0 = 1 / (2 * ((q : ℝ) *
 kp))) (hβ_eq : β = 1 / η) (hβ2 : 2 ≤ β) (hLG : 0 < LG) (hLG_eq : LG = Real.log (r : ℝ)) (hqr : (r :
 ℝ) / 4 ≤ (q : ℝ)) (hnr : (n : ℝ) ≤ r) (hSr_lo : κ * (r : ℝ) ≤ (S : ℝ)) (hSr2 : (S : ℝ) ≤ 2 * (r :
 ℝ)) (hpd_row : ∀ j : Fin n, ∑ k : Fin n, q8 S ((j.1 : ℤ) - (k.1 : ℤ)) ≤ 1) (hr34 : (r : ℝ) ^ 2 *
 ((r : ℝ) ^ (-(1 : ℝ) / 8)) ^ 2 = (r : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ)) (hm3 : 8 * β ^ 2 * LG ^ 2 / (kp ^
 2 * κ) ≤ (r : ℝ) ^ (3 / 4 : ℝ)) : (∫ y : Fin n → ℝ, qb y * ∫ z : Fin n → ℝ, qb z * if ∑ k, z k ^ 2
 ≤ 5 * (r : ℝ) ∧ ∃ d ∈ qd S, 24 / (kp * η) * √(LG / (r : ℝ)) < |∑ j : Fin n, (√c0 * y j) * qc n (fun
 k => √c0 * z k) ((j.1 : ℤ) - d)| then (1 : ℝ) else 0) ≤ 8 * (r : ℝ) ^ (-β) ∧ (∫ z : Fin n → ℝ, qb z
 * if ∃ j : Fin n, 2 * √(β * LG / (S : ℝ)) < |∑ k : Fin n, q8 S ((j.1 : ℤ) - (k.1 : ℤ)) * z k| then
 (1 : ℝ) else 0) ≤ 2 * (r : ℝ) ^ (-β) ∧ (∫ y : Fin n → ℝ, qb y * ∫ z : Fin n → ℝ, qb z * if (∀ j :
 Fin n, |∑ k, q8 S ((j.1 : ℤ) - (k.1 : ℤ)) * z k| ≤ 2 * √(β * LG / (S : ℝ))) ∧ (r : ℝ) ^ (-(1 : ℝ) /
 8) / √(q : ℝ) < |∑ j : Fin n, ∑ k : Fin n, q8 S ((j.1 : ℤ) - (k.1 : ℤ)) * (√c0 * y j) * (√c0 * z
 k)| then (1 : ℝ) else 0) ≤ 2 * (r : ℝ) ^ (-β) := by
 have Q:=qM hq;have T:=qM hS;have hβ:0<β:=by linarith
 have C:0<c0:=by rw[hc0_eq];positivity
 have L a b:√c0*a*(√c0*b)=c0*(a*b):=by rw[mul_mul_mul_comm,mul_self_sqrt C.le]
 obtain⟨A,D,_⟩:=z3u hr1 hβ2 hLG_eq;refine⟨q3Q (fun z=>?_) ?_,?_,q3Q (fun z=>?_) ?_⟩
 · by_cases o:∑k,z k^2≤5*r
   · set u:=24/(kp*η)*√(LG/r)/c0
     simp_rw[and_iff_right o,z3q,L,←q0O,qz,q0y C,←div_lt_iff₀' C,mul_comm _ (qc n z _)]
     refine(q3m (qd S) (fun d y=>u < |∑j,qc n z (j.1-d)*y j|) (fun _ _=>q0r (q04 (q0m fun i _=>q0b
      (qI i)))) (B:=2*exp (-(2*β*LG))) fun d _=>?_).trans (by
      have:((qd S).card:ℝ)≤4*r:=(q16 (show _≤2*S by
       simp only[qd,Int.card_Icc];omega)).trans (by push_cast;linarith)
      linarith[ql this (qg (-(2*β*LG))),D])
     refine(q39 _ (by positivity) ((z3k z d (· ^ 2) (by norm_num1)).trans_le ((qu fun _
      _=>by split_ifs<;>simp[q5]).trans o)) (by positivity)).trans (q7 (qS ?_) qe)
     rw[q4y,neg_le_neg_iff,q22 (by positivity)]
     refine le_trans ?_ (qt (by positivity) (show 12*β*√(r*LG)≤u by
      rw[show u=48*β*q*√(LG/r)by dsimp only[u];rw[hc0_eq,hβ_eq];field_simp;ring1,
       show(r:ℝ)*LG=r^2*(LG/r)by field_simp,sqrt_mul (q5 r),q1E hrR.le]
      linarith[ql hqr (q0 hβ.le (qA (LG/r)))]) 2)
     have p:=q0 hrR.le hLG.le;rw[q0h,q0h,q0d p];norm_num1
     linarith[ql (q1d β▸ql hβ2 hβ.le) p,q0 (q5 β) p]
   · simp only[o,false_and,↓reduceIte,q1s,integral_zero];positivity
 · simp_rw[z3q];exact(q0K (q0m fun k _=>((qI k).comp measurable_snd).pow_const 2)
    measurable_const).inter (q4i (qd S) fun _ _=>q0r (q04 (q0m fun j _ => (q0b ((qI j).comp
    measurable_fst)).mul (q0b ((q2d n _).measurable.comp measurable_snd)))))
 · have h:=q3m (univ:Finset (Fin n)) (fun j z=>2*√(β*LG/S) < |∑k,q8 S ((j.1:ℤ)-k.1)*z k|) (fun _
    _=>q0r (q04 (q0m fun i _=>q0b (qI i)))) (B:=2*exp (-(2*β*LG))) fun j _=>(q39 (fun k:Fin n=>q8 S
    (j.1-k.1)) (qH qK T) ((qu fun k _=>q1d (q8 S _)▸ql (q2Z hS _) (q0a ..)).trans
      (by rw[←mul_sum];exact q34 (q1R T.le) (hpd_row j)))
     (by positivity)).trans_eq (by rw[q0h,q0d (by positivity)];congr 2;field_simp)
   simp only[mem_univ,true_and,card_univ,Fintype.card_fin]at h;linarith[ql hnr (qg (-(2*β*LG))),D]
 · by_cases o:∀j:Fin n,|∑k,q8 S (j.1-k.1)*z k|≤2*√(β*LG/S)
   · let g (j:Fin n):=∑k,q8 S (j.1-k.1)*z k
     simp_rw[and_iff_right o,mul_assoc (q8 S _),L,show∀y:Fin n→ℝ,(∑j:Fin n,∑k:Fin n,q8 S
      (j.1-k.1)*(c0*(y j*z k)))=c0*∑j,g j*y j from fun
      _=>by simp_rw[g,q0O,q2B,q0O];exact qF fun _ _=>qF fun _ _=>by ring1,
      qz,q0y C,←div_lt_iff₀' C]
     set v:=4*β*LG/κ;have V:0<v:=by positivity
     refine(q39 g V ((qu fun j _=>show g j^2≤4*β*LG/S by
      simpa only[qP,q0h,q0d (by positivity:0≤β*LG/S),q09,show(2:ℝ)^2*(β*LG)=4*β*LG by ring1]using qt
       (qo _) (o j) 2).trans (by
      rw[q0Q,q09,div_le_div_iff₀ T hκ0];have c:0≤4*β*LG:=by positivity
      linarith[ql (q7 hnr c) hκ0.le,q7 hSr_lo c])) (by positivity)).trans (q7 (q4y (2*v) _▸A ((q22
      (qk qx V)).2 ?_)) qe)
     set e:=(r:ℝ)^(-(1:ℝ)/8);have:r*e^2=r^(3/4:ℝ):=mul_left_cancel₀ hrR.ne' (by rw[←q0j,←q1d,hr34])
     rw[q1f,q1f,q0d Q.le,hc0_eq,show e^2/q/(1/(2*(q*kp)))^2 =
      kp^2*(4*q*e^2)by field_simp;ring1,show β*LG*(2*v) =
      kp^2*(8*β^2*LG^2/(kp^2*κ))by dsimp only[v];field_simp;ring1]
     exact q7 (hm3.trans (this▸ql (by linarith) (q5 e))) (q5 kp)
   · simp only[o,false_and,↓reduceIte,q1s,integral_zero];positivity
 · exact(q1G fun _=>q0K (q04 ((q0m fun i _=>q0b (qI i)).comp measurable_snd))
    measurable_const).inter (q0r (q04 (q0m fun j _=>q0m fun k _ => (q0b (q0b ((qI j).comp
    measurable_fst))).mul (q0b ((qI k).comp measurable_snd)))))
private abbrev z4M := @MeasurableSet
private abbrev z4O := @IntegrableOn
private abbrev z4i := @Set.indicator_of_mem
private abbrev z4D := @dotProduct
private abbrev z4U := @mul_sum
private abbrev z4Q := @Nat.cast_ofNat
private abbrev z4E := @mem_filter
private abbrev z4G := @Integrable
private abbrev z4L := @Set.Icc
private abbrev z4T := @DecidablePred
private abbrev z4Y := @Decidable
private abbrev z4Z := @setIntegral_le_integral
private abbrev z4q := @pow_le_pow_of_le_one
private abbrev z4j := @sum_le_univ_sum_of_nonneg
private abbrev z4x (n : ℕ) :=Fin n->ℝ
private abbrev z4X (n : ℕ) :=z4x n×z4x n
private abbrev z4J (n : ℕ) :=Finset (Fin n)
private abbrev z4K (n : ℕ) :=Matrix (Fin n) (Fin n) ℝ
private abbrev z40 (q : ℕ) :=Fin (2*q)->ℤ
private theorem z4N {α} [LinearOrder α] {a b : α} (h : ¬b < a) :a≤b:=not_lt.1 h
private noncomputable abbrev z4V (q : ℕ) :=(1/2:ℝ)^q
private noncomputable abbrev z4B (n : ℕ) :=q6 n ×ˢ q6 n
private theorem z43 {n} :IsCompact (z4B n):=q1a.prod q1a
private theorem z45 {n} :z4M (z4B n):=q0E.prod q0E
private noncomputable abbrev z4F (q S h : ℕ) :=(qT q S).filter (q≤2*q0C q h ·)
private abbrev z4R := @add_le_add_right
private abbrev z4C := @measurable_const
private abbrev z4I := @Set.inter_subset_left
private abbrev z4S := @sum_le_sum_of_subset_of_nonneg
private theorem z4k {X} {s : Set X} {f : X -> ℝ} (h : ∀ x, 0 ≤ f x) x :0≤s.indicator f x:=
 Set.indicator_nonneg (fun x _=>h x) x
private noncomputable def z4W (S) {q} (d : z40 q) :=∏b,q8 S (d b)
private theorem z4P (S) {q} (d : z40 q) :0≤z4W S d:=q0g fun _ _=>q0a S _
private abbrev z41 := @Nat.one_le_cast
private noncomputable abbrev z48 (r : ℕ) :=(r:ℝ)^(-(1:ℝ)/8)
private noncomputable abbrev z44 {n} (x : z4X n) :=(∑j,x.1 j^4)+∑k,x.2 k^4
private def z4v {n} (P : z4x n -> z4x n -> Prop) [∀ y z, z4Y (P y z)] (B : ℝ) :Prop:=z4M {p:z4X n|P
 p.1 p.2}∧(∫y,qb y*∫z,qb z*if P y z then(1:ℝ) else 0)≤B
private theorem z4u {n} {P Q : z4x n -> z4x n -> Prop} [∀ y z, z4Y (P y z)]
 [∀ y z, z4Y (Q y z)] {A B} (hP : z4v P A) (hQ : z4v Q B) :
 z4v (fun y z=>P y z∨Q y z) (A+B):=⟨hP.1.union hQ.1,q1
 (q21 (q52 _ (hP.1.union hQ.1)) ((q52 _ hP.1).add (q52 _ hQ.1)) fun y=>by
  have m:Measurable (Prod.mk y:z4x n->z4X n):=by fun_prop
  have i1:=q5G (P:=P y) (hP.1.preimage m);have i2:=q5G (P:=Q y) (hQ.1.preimage m)
  dsimp;rw[←mul_add,←q2N i1 i2]
  refine q7 (q21 (q5G (P:=fun z=>P y z∨Q y z) ((hP.1.union hQ.1).preimage m)) (i1.add i2) fun z=>?_)
   (q0p y).le
  dsimp;rw[←mul_add]
  exact q7 (by by_cases p:P y z <;> by_cases q:Q y z <;> simp[p,q]) (q0p z).le)
 (by dsimp;rw[q2N (q52 _ hP.1) (q52 _ hQ.1)];exact q0f hP.2 hQ.2)⟩
private theorem z4z {n} {Q : z4x n -> Prop} [z4T Q] {B} (m : z4M {z | Q z})
 (h : (∫ z, qb z * if Q z then (1 : ℝ) else 0) ≤ B) :z4v (fun _ z=>Q z) B:=
 ⟨m.preimage measurable_snd,by
  rw[q4V (fun _ z=>Q z) (m.preimage measurable_snd)]
  simpa only[integral_mul_const,q1X.2,one_mul]using h⟩
private theorem z4d {n} {Q : z4x n -> Prop} [z4T Q] {B} (m : z4M {x | Q x})
 (h : (∫ x, qb x * if Q x then (1 : ℝ) else 0) ≤ B) :z4v (fun y z=>Q y∨Q z) (B+B):=
 z4u ⟨m.preimage measurable_fst,by simpa only[integral_mul_const,q1X.2,one_mul]using h⟩
  (z4z m h)
private theorem z4n {n} {P : z4x n -> z4x n -> Prop} [∀ y z, z4Y (P y z)] {Q : z4x n -> Prop}
 [z4T Q] {B} (hB : 0 ≤ B) (hQ : z4M {z | Q z}) (hP : z4M {p : z4X n | P p.1 p.2})
 (h : ∀ z, Q z -> (∫ y, qb y * if P y z then (1 : ℝ) else 0) ≤ B) :
 z4v (fun y z=>Q z∧P y z) B:=
 have m:=(hQ.preimage measurable_snd).inter hP
 ⟨m,q3Q (fun z=>by by_cases z0:Q z <;> [simpa[z0]using h z z0;simpa[z0]using hB]) m⟩
private theorem q6M {q S n r : ℕ} {kp e k R : ℝ} :
 0<q->0<S->4≤r->0<kp->kp≤1->0<e->e≤1/2->0<k->k≤1->(r:ℝ)/4≤q->q≤r->n≤r->k*r≤S->S≤2*r->65536/(kp^4*
 e^4*k^2)*(log r+1)^4≤(r:ℝ)^(3/4:ℝ)->
 let c:=1/(2*((q:ℝ)*kp));(∫y,qb y*∫z,qb z*Set.indicator {p:z4X n|((∑j,p.1 j^2)+∑i,p.2 i^2≤R)∧p∉q0R q
  S n r kp e R} 1 (√c•y,√c•z))≤44*(r:ℝ)^(-(1/e)):=by
 intro hq hS hr4 k0 k1 e0 e2 K0 K1 q4 ql' hn Sl Sh rg c
 have qR:=qM hq;have rR:=q30 hr4;have r1:(1:ℝ)≤r:=z41.2 (by omega)
 have nr:=q16 hn;have Sr:(S:ℝ)≤2*r:=by exact_mod_cast Sh
 have c0:0<c:=qH qK (qk qx (qk qR k0));have sc:=q17 c0;set L:=log r
 have L1:1≤L:=(le_log_iff_exp_le rR).2
  (q1 q2k (by linarith[show(4:ℝ)≤r by exact_mod_cast hr4]))
 have L0:=q0X qK L1;set b:=1/e;have b2:2≤b:=(q22 e0).2 (by linarith)
 have b0:=q0X qx b2;set rb:=(r:ℝ)^(-b);have rb0:=q0 qe (q13 rR.le (-b))
 have br {x} (hx:b*L≤x):exp (-x)≤rb:=by
  rw[show rb=exp (-(b*L)) by dsimp[rb,L];rw[rpow_def_of_pos rR,mul_neg,mul_comm]]
  exact qS (neg_le_neg hx)
 have br2:r*exp (-(2*b*L))≤rb:=by
  rw[show -(2*b*L)=L*(-2*b) by ring,←rpow_def_of_pos rR,
   ←rpow_one_add' rR.le (by linarith)];exact q1l r1 (by linarith)
 set e8:=z48 r;have e80:0<e8:=q0Y rR _
 have r34:(r:ℝ)^2*e8^2=r*(r:ℝ)^(3/4:ℝ):=by
  rw[←rpow_natCast e8,←q2j rR.le,←rpow_natCast (r:ℝ),←q42 rR,
   ←rpow_one_add' rR.le (by norm_num)];congr 1;norm_num
 have mn (C:ℝ) (a1 a2 a3 m:ℕ) (hC:0≤C∧C≤65536:=by norm_num) (h1:a1≤4:=by omega)
  (h2:a2≤4:=by omega) (h3:a3≤2:=by omega) (hm:m≤4:=by omega) :
  C*b^a2*L^m/(kp^a1*k^a3)≤(r:ℝ)^(3/4:ℝ):=by
  have d0:0<kp^4*e^4*k^2:=by positivity
  rw[show C*b^a2*L^m/(kp^a1*k^a3)=C/(kp^a1*e^a2*k^a3)*L^m by
   simp only[b,one_div,inv_pow];ring]
  exact q1 (qi (q1 (q1U hC.1 d0 (qi (qi (z4q k0.le k1 h1) (z4q e0.le (by linarith) h2) (qj e0.le _)
   (qj k0.le _)) (z4q K0.le K1 h3) (q5 k) (by positivity))) (q07 hC.2 d0.le)) (q1 (qt L0.le (by
   linarith) m) (q1D (by linarith) hm)) (qj L0.le m) (by positivity)) rg
 have cq {V u:ℝ} (hV:0<V) (hu:0<u) (hi:u≤2*r*V) (v:z4x n) (hv:∀i,|v i|≤ V) (hl:b*L*(16*r*V^2)≤
  u^2):(∫x,qb x*if u < |∑i,v i*(x i^2-1)| then(1:ℝ) else 0)≤2*rb:=q1 (q4N nr rR hV hu hi v hv) (q7
  (br ((q22 (by positivity)).2 hl)) qe)
 have gu {ι} [Fintype ι] {w} (w0:0≤w) (P : ι -> z4x n->Prop) [∀i,z4T (P i)]
  [z4T fun y=>∃i,P i y] (hm:∀i,z4M {y|P i y}) (hc:(Fintype.card ι : ℝ)≤w*r)
  (hb:∀i,(∫y,qb y*if P i y then(1:ℝ) else 0)≤2*exp (-(2*b*L))) :
  z4v (fun y z=>(∃i,P i y)∨∃i,P i z) (2*w*rb+2*w*rb):=z4d (q4n hm) (q1
   (by simpa using q3m (univ:Finset ι) P (fun i _=>hm i) fun i _=>hb i)
   (q1 (by linarith[ql hc (qg (-(2*b*L)))]:_≤2*w*_) (q7 br2 (q0 qe w0))))
 have ub {w} (w0:0≤w) (w1:w≤1):2*(q:ℝ)*w*e8≤2*r ∧
  1/4*w^2*(r*(r:ℝ)^(3/4:ℝ))≤(2*q*w*e8)^2:=
  have t:=q0 w0 e80.le
  ⟨by simpa[mul_assoc]using q7 (qi (q16 ql') (mul_le_one₀ w1 e80.le
    (rpow_le_one_of_one_le_of_nonpos r1 (by norm_num))) t rR.le) qe,
   by rw[←r34,show 1/4*w^2*((r:ℝ)^2*e8^2)=(r/4*(w*e8)*2)^2 by ring,
    show 2*(q:ℝ)*w*e8=q*(w*e8)*2 by ring]
      exact qt (by positivity) (ql (ql q4 t) qe) 2⟩
 set u1:=2*√(b*L);have u10:=qk qx (q17 (qk b0 L0))
 have u1s:u1^2=4*b*L:=by rw[q0h,q0d (q0 b0.le L0.le)];ring
 have pd (f:Fin n->ℤ) (hf:Function.Injective f):∑i,q8 S (f i)≤1:=by
  rw[←q2S hS,←sum_image fun _ _ _ _ h=>hf h,←sum_filter_of_ne (p:=(· ∈ qd S)) fun d _ h=>
   by by_cases s:d.natAbs<S <;> [exact mem_Icc.2 (by omega);exact(h (if_neg s)).elim]]
  exact z4S (fun _ h=>(z4E.1 h).2) fun _ _ _=>q0a S _
 have pr (j:Fin n):∑i:Fin n,q8 S (j.1-i.1)≤1:=pd _ fun _ _ _=>Fin.ext (by omega)
 have m1:z4M {v:z4x n|∀i,|v i|≤ u1}:=q1G fun i=>q0K (q04 (qI i)) z4C
 have p0:=z4z (Q:=fun z:z4x n=>5*(r:ℝ)<∑i,z i^2) (q0r (by fun_prop))
  (q1 (q21 (q5G (q0r (by fun_prop))) (q5G (P:=fun z=>4*(r:ℝ) < |∑i,1*(z i^2-1)|)
   (q0r (by fun_prop))) fun z=>q7 (by
   split_ifs with g1 g2 <;> simp only[one_mul,sum_sub_distrib,q4o,le_rfl,qa]at *
   exact(g2 (by linarith[le_abs_self ((∑i,z i^2)-n)])).elim) (q0p z).le)
   (q1 (q5w (qk q0v rR) (t:=1/4) (by norm_num) (by norm_num) _ fun _=>abs_one.le)
    (q7 (q1 (qS (by linarith:_ ≤ -(3/4*(r:ℝ)))) (br (by
     linarith[show 2*b*L≤(r:ℝ)^(3/4:ℝ) by simpa using mn 2 0 1 0 1,
      show(r:ℝ)^(3/4:ℝ)≤r by simpa using q1l r1 (by norm_num:(3/4:ℝ)≤1)])))
    qe)))
 have p1:=gu qa (fun j (y:z4x n)=>u1 < |y j|) (fun _=>q0r (by fun_prop)) (by simpa using nr)
  fun j=>q1 (by simpa using q39 (fun i=>if i=j then 1 else 0) qK (by simp) u10.le)
   (qh (congr_arg (2*exp ·) (by rw[u1s];ring)))
 have p8:=gu qe (fun(a:Fin S) (y:z4x n)=>√(8/(kp*e))*√L <
  |∑j,qw S n (a.1+j.1)*(√c*y j)|) (fun _=>q0r (by fun_prop)) (by simpa using Sr)
  fun a=>by
   simp_rw[mul_left_comm _ √c,←z4U,qz,q0y sc,←div_lt_iff₀' sc]
   exact q1 (q39 _ (qk q0v qR) (q1 (qu (g:=fun _=>1) fun j _=>by
     have w:=q25 hS n (a.1+j.1);simpa using qt w.1 w.2 2)
     (by rw[q4o];linarith)) (by positivity)) (qh (congr_arg (2*exp ·) (by
     rw[div_pow,mul_pow,q0d (by positivity),q0d L0.le,q0d c0.le]
     dsimp[c,b];field_simp;ring)))
 have p5:=z4d (Q:=fun y:z4x n=>e8 < |∑j,q1j S n j.1*((√c*y j)^2-c)|)
  (q0r (by fun_prop)) (by
   have he:e8/c=2*q*kp*e8:=by simp only[c,q4q];ring
   simp_rw[show ∀y:z4x n,(∑j,q1j S n j.1*((√c*y j)^2-c)) =
    c*∑j,q1j S n j.1*(y j^2-1) from fun _=>by
     rw[q0O];exact qF fun _ _=>by rw[q0h,q0d c0.le];ring,qz,q0y c0,←div_lt_iff₀' c0]
   refine cq qK (qH e80 c0) (by rw[he,mul_one];exact(ub k0.le k1).1) _
    (fun j=>(q0u (q4l hS n j.1).1).symm▸(q4l hS n j.1).2) ?_
   rw[he];linarith[(ub k0.le k1).2,q7 ((q0L (qQ k0)).1 (by simpa using mn 64 2 1 0 1)) rR.le])
 obtain⟨e2',ez,e3⟩:=q75 hq hS rR r1 k0 e0 K0 rfl rfl b2 L0 rfl q4 nr Sl Sr pr r34
  (by simpa only[pow_one]using mn 8 2 2 1 2)
 have qm z:Measurable fun p:z4X n=>qc n (√c•p.2) z:=(q2d n z).measurable.comp (by fun_prop)
 have mk {P:z4x n->z4x n->Prop} [∀y z,z4Y (P y z)] {B} (h:(∫y,qb y*∫z,qb z*if P y z then(1:ℝ) else
  0)≤B) (m:z4M {p:z4X n|P p.1 p.2}):z4v P B:=⟨m,h⟩
 have p2:=mk e2' ((q0K (by fun_prop) z4C).inter (q4i (qd S) fun _ _=>q0r (q04 (q0m fun j _=>(q0b
  ((qI j).comp measurable_fst)).mul (qm _)))))
 have p3:=z4u (z4z (q4n fun _=>q0r (by fun_prop)) ez) (mk e3 ((q1G fun _=>q0K (by fun_prop)
  z4C).inter (q0r (by fun_prop))))
 set u7:=2*(q:ℝ)*kp^2*e8;have u70:0<u7:=by positivity
 obtain⟨uh,ul⟩:=ub (q5 kp) (q1K k0.le k1);rw[←pow_mul]at ul
 have vb {z:z4x n} (hz:∀i,|z i|≤ u1) (j:Fin n) :
  |∑i:Fin n,q8 S (j.1-i.1)*z i^2|≤ u1^2:=
  (q0u (qL fun _ _=>q0 (q0a S _) (q5 _))).symm ▸
  q1 (qu fun i _=>q7 (by simpa[qP]using qt (qo _) (hz i) 2) (q0a S _))
   (q2B _ _ _▸q1w (q5 u1) (pr j))
 have p7:=z4u (z4z (q0r (by fun_prop)) (cq qK u70 (by simpa using uh) _
   (fun i=>(q0u (qL fun _ _=>q0a S _)).symm▸pd (fun j=>(j.1:ℤ)-i.1) fun _ _ e=>Fin.ext (by
    dsimp at e;omega))
   (by linarith[ul,q7 ((q0L (q0P k0 4)).1 (by simpa using mn 64 4 1 0 1)) rR.le])))
  (z4n rb0 m1 (q0r (by fun_prop)) fun z hz=>cq (qQ u10) u70
   (q1 uh (q1S (q0 qe rR.le) (by rw[u1s];linarith[qi b2 L1 qa b0.le]))) _ (vb hz)
   (by rw[u1s];linarith[ul,q7 ((q0L (q0P k0 4)).1 (by simpa using mn 1024 4 3 0 3)) rR.le]))
 let P9 (y z:z4x n):=e8/√q < |∑j:Fin n,∑i:Fin n,q8 S (j.1-i.1)*(√c*y j)*(√c*z i)^2|
 have p9a:=z4n rb0 m1 (P:=P9) (q0r (by fun_prop)) fun z hz=>by
  have w y:P9 y z↔e8/√q/(c*√c) < |∑j,(∑i:Fin n,q8 S (j.1-i.1)*z i^2)*y j|:=
   by dsimp[P9];rw[show(∑j:Fin n,∑i:Fin n,q8 S (j.1-i.1)*(√c*y j) *
       (√c*z i)^2)=c*√c*∑j,(∑i:Fin n,q8 S (j.1-i.1)*z i^2)*y j by
       simp_rw[mul_pow,q0d c0.le,sum_mul,z4U];exact qF fun _ _=>qF fun _ _=>by ring,
      qz,q0y (qk c0 sc),div_lt_iff₀' (qk c0 sc)]
  simp_rw[w];refine q1 (q39 _ (σ2:=r*(u1^2)^2) (by positivity)
   (q1 (qu fun j _=>by simpa[qP]using qt (qo _) (vb hz j) 2) (q0Q n _▸ql nr (q5 _)))
   (by positivity)) (q7 ?_ qe)
  rw[q4y];refine br ((q22 (by positivity)).2 ?_)
  rw[show(e8/√q/(c*√c))^2=8*kp^3*q^2*e8^2 by
   rw[div_pow,div_pow,mul_pow,q0d qR.le,q0d c0.le];dsimp[c];field_simp;ring,u1s]
  have h9:=ql (q7 (qt (q9 rR.le qZ) q4 2) (q0 q18 (qj k0.le 3))) (q5 e8)
  linarith[show 8*kp^3*((r:ℝ)/4)^2*e8^2=1/2*kp^3*(r*r^(3/4:ℝ))
   by rw[←r34];ring,q7 ((q0L (q0P k0 3)).1 (by simpa using mn 64 3 3 0 3)) rR.le]
 have p9:=z4u p9a (B:=2*rb) (Q:=fun y z=>(∀i,|y i|≤ u1)∧P9 z y) ⟨p9a.1.preimage measurable_swap,(q4V
  (fun y z=>(∀i,|y i|≤ u1)∧P9 z y) (p9a.1.preimage measurable_swap)).trans_le p9a.2⟩
 set bM:=√(6*b*(n+1)*L)*(u1/S);obtain⟨em,ey⟩:=q7g hq hS rR r1 k0 K0 rfl b2 L0 rfl nr Sl u10 u1s rfl
  u70 rfl ul (mn 3072 4 4 2 4)
 have p4:=z4u (z4z (Q:=fun z=>(∀i,|z i|≤ u1)∧∃p:Fin n×Fin n,p.2.1<p.1.1 ∧
   bM < |q3j S n p.1 p.2 z|) (m1.inter (q4n fun p=>(MeasurableSet.const _).inter
   (q0r (q04 (q5V S n p.1 p.2))))) em) (mk ey ((q1G fun j=>q1G fun j'=>by
   by_cases h:j'.1<j.1
   · simpa[h]using(q0K (q04 ((q5V S n j j').comp measurable_snd)) z4C:z4M {p:z4X n|_})
   · simp[h]).inter (q0r (q04 (q0m fun j _=>q0m fun j' _=>by
    by_cases h:j=j'
    · simp only[h,↓reduceIte];exact z4C
    · simp only[h,↓reduceIte];exact(by fun_prop :
       Measurable fun p:z4X n=>√c*p.1 j*(√c*p.1 j')).mul
       (measurable_sum _ fun _ _=>(q0b (qm _)).mul (qm _)))))))
 have hP:=z4u (z4u (z4u p0 p1) (z4u p2 p3)) (z4u (z4u p4 p5) (z4u p7 (z4u p8 p9)))
 let E:Set (z4X n):={p|((∑j,p.1 j^2)+∑i,p.2 i^2≤R)∧p∉q0R q S n r kp e R}
 let g (y z:z4x n):ℝ:=E.indicator 1 (√c•y,√c•z)
 have gm:Measurable fun p:z4X n=>g p.1 p.2:=(z4C.indicator ((q0K q5M z4C).inter (q3a q S n r kp e
  R).1.compl)).comp (by fun_prop)
 have pm:Measurable (qb:z4x n->ℝ):=by unfold qb q0l;fun_prop
 have h0 y z:0≤g y z∧g y z≤1:=⟨z4k (fun _=>qa) _,Set.indicator_le_self' (fun _ _=>qa) _⟩
 suffices hc:∀y z,(√c•y,√c•z)∈E->_ by
  refine q1 (q1 (q21 ((((q1X (ι:=Fin n)).1.mul_prod q1X.1).mono'
  ((pm.comp measurable_fst).mul ((pm.comp measurable_snd).mul gm)).aestronglyMeasurable
  (ae_of_all _ fun p=>by
   change ‖qb p.1*(qb p.2*g p.1 p.2)‖ ≤ _;rw[q2X (q0 (q0p _).le (q0 (q0p _).le (h0 _ _).1)),←q0j]
   exact q34 (q0 (q0p _).le (q0p _).le) (h0 _ _).2)).integral_prod_left.congr
  (ae_of_all _ fun y=>q0I (qb y) _)) (q52 _ hP.1) fun y=>q7 (q21
  (q1N (gm.comp measurable_prodMk_left).aestronglyMeasurable (C:=1) fun z=>(q0u (h0 y z).1).symm▸(h0
   y z).2)
  (q5G (hP.1.preimage measurable_prodMk_left)) fun z=>q7 (by
   by_cases h:(√c•y,√c•z)∈E <;>
    [rw[z4i h,Pi.one_apply,if_pos (hc y z h)];(rw[Set.indicator_of_notMem h];exact q0M _ qa)])
   (q0p z).le) (q0p y).le)
   hP.2) (by dsimp[rb,b]at rb0 ⊢;linarith)
 rintro y z ⟨hR,hn0⟩
 have bd {u} (hu :|u|≤ u1) : |√c*u|≤ √(2/(kp*e))*√(L/q):=by
  rw[qz,q0y sc];refine q1 (q7 hu sc.le) (qh ?_)
  rw[←sqrt_mul (by positivity),show u1=√(4*b*L) by rw[←u1s,q1E u10.le],
   ←sqrt_mul c0.le]
  exact congr_arg _ (by dsimp[c,b];field_simp;ring)
 have c':1/(2*(q:ℝ)*kp)=c:=by dsimp only[c];rw[mul_assoc]
 by_contra h;simp only[Set.mem_ofPred_eq,not_or]at h
 obtain⟨⟨⟨n0,ny,nz⟩,n2,n3a,n3b⟩,⟨⟨n4a,n4b⟩,n5y,n5z⟩,⟨n7b,n7a⟩,⟨n8y,n8z⟩,n9a,n9b⟩:=h
 have y1 j :|y j|≤ u1:=z4N fun l=>ny ⟨j,l⟩;have z1 i :|z i|≤ u1:=z4N fun l=>nz ⟨i,l⟩
 refine hn0 ⟨hR,fun j=>bd (y1 j),fun i=>bd (z1 i),
  fun d hd=>z4N fun l=>n2 ⟨z4N n0,d,hd,l⟩,
  z4N fun l=>n3b ⟨fun j=>z4N fun l'=>n3a ⟨j,l'⟩,l⟩,
  z4N fun l=>n4b ⟨fun j j' hl=>z4N fun l'=>n4a ⟨z1,(j,j'),hl,l'⟩,l⟩,
  by simpa only[Pi.smul_apply,smul_eq_mul,c',not_lt]using n5y,
  by simpa only[Pi.smul_apply,smul_eq_mul,c',not_lt]using n5z, ?_,
  fun a=>z4N fun l=>n8y ⟨a,l⟩,fun a=>z4N fun l=>n8z ⟨a,l⟩,z4N fun l=>n9a ⟨z1,l⟩, ?_⟩
 · simp only[Pi.smul_apply,smul_eq_mul]
   rw[show(∑j:Fin n,∑i:Fin n,q8 S (j.1-i.1)*((√c*y j)^2*(√c*z i)^2 -
    (1/(2*(q:ℝ)*kp))^2))=c^2*((∑j,(∑i:Fin n,q8 S (j.1-i.1)*z i^2) *
     (y j^2-1))+∑i,(∑j:Fin n,q8 S (j.1-i.1))*(z i^2-1)) by
    simp_rw[c',mul_pow,q0d c0.le,sum_mul]
    rw[sum_comm (f:=fun i j:Fin n=>q8 S (j.1-i.1)*(z i^2-1)),←q2M,z4U]
    exact qF fun _ _=>by rw[←q2M,z4U];exact qF fun _ _=>by ring,
    qz,q0y (qQ c0),show e8/q=c^2*(2*u7) by dsimp only[u7,c];field_simp]
   exact q7 (q1 (q0N _ _) (by linarith[z4N fun l=>n7a ⟨z1,l⟩,z4N n7b])) (q5 c)
 · simp only[Pi.smul_apply,smul_eq_mul]
   rw[show(∑j:Fin n,∑i:Fin n,q8 S (j.1-i.1)*(√c*y j)^2*(√c*z i)) =
    ∑i:Fin n,∑j:Fin n,q8 S (i.1-j.1)*(√c*z i)*(√c*y j)^2 by
    rw[sum_comm];exact qF fun i _=>qF fun j _=>by
     simp only[q8,←Int.natAbs_neg (j.1-i.1:ℤ),neg_sub];ring]
   exact z4N fun l=>n9b ⟨y1,l⟩
private theorem z4a q (c : ℝ) :z4V q*∑_:Fin q->Bool,c=c:=by
 simp[←mul_assoc,←mul_pow]
private noncomputable def q27 (q S n h : ℕ) (kp : ℝ) (p : z4X n) :ℝ:=z4V q*∑s:Fin q->Bool,∑d∈(qT q
 S).filter (2*q0C q h · < q),z4W S d*exp (-(kp/π^2)*∑b,qR n p.1 p.2 (qy (s ⟨b.1/2,qV b⟩)) (d b))
private theorem z4b {q S n r : ℕ} {kp Z d0 : ℝ}
    :0<q->0<S->1≤r->0<kp->kp≤1->0<Z->1/2*√(π/(q*kp))≤Z->n≤
 r->(1/4+d0)*r≤q->q≤r->S≤2*r->0<d0->(256*(q:ℝ))^((n:ℝ)/(2*q))/S^2≤(16*160^4*exp 8)^(-(8:ℝ))->(16*
 (160:ℝ)^4*exp 8)^(8:ℝ)≤S->0 < ⌊q08*S⌋₊ -> 48*(r:ℝ)^2*exp (-(r:ℝ))≤1->z4O (q27 q S n ⌊q08*S⌋₊ kp)
 (z4B n)∧∀U,(∫p in(z4B n)∩U,q27 q S n ⌊q08*S⌋₊ kp p)/Z^(2*n)≤z48 r:=by
 intro hq hS hr k0 k1 Z0 hZ hn q4 ql' Sr hd hg Sb hh ht
 have hc (s:Fin q->Bool) (d:z40 q):Continuous fun p:z4X n=>
  z4W S d*exp (-(kp/π^2)*∑b,qR n p.1 p.2 (qy (s ⟨b.1/2,qV b⟩)) (d b)):=
  q02 (q1e (q02 (qW fun _ _=>(qW fun j _=>(q1y.comp ((q2H j).add
   (q02 ((q2d n _).comp continuous_snd)))).pow 2).add (qW fun k _=>by
   split_ifs;exacts [continuous_const,(q1y.comp (q2T k)).pow 2]))))
 have hi s d:z4O _ (z4B n):=q20 (hc s d) z43
 have bi:z4O (q27 q S n ⌊q08*S⌋₊ kp) (z4B n):=q20 (q02 (qW fun s _=>continuous_finsetSum _ fun d _=>
  hc s d)) z43
 refine⟨bi,fun _=>q1 (q07 (q45 bi (ae_of_all _ fun _=>q0 (by positivity) (qL fun _ _=>qL fun _ _=>q0
  (z4P S _) (qg _))) z4I.eventuallyLE) (qj Z0.le _)) ?_⟩
 unfold q27;rw[q0I,q2P,q2O _ fun s _=>q2h _ fun d _=>hi s d,q2g]
 refine q1 (q7 (qu (g:=fun _=>exp (-(r:ℝ))) fun s _=>by
  rw[q2O _ fun d _=>hi s d,q2g]
  simpa only[q0I,z4W]using q4L hq hS k0 k1 hZ hn q4 ql' Sr hd hg Sb hh ht s) (by positivity)) ?_
 rw[z4a,exp_neg];exact q1 (inv_anti₀ (qM hr) (by linarith[add_one_le_exp (r:ℝ)]))
  (rpow_neg_one (r:ℝ)▸q1l (z41.2 hr) q58)
private noncomputable def z4f (q S r M0 : ℕ) (d : z40 q) :=
 let a:ℝ:=32*M0^2;let M:=⌊(q:ℝ)/(8*a)⌋₊;(if ∀u∈qd S,qC d u≤M then exp (a/q*∑u∈qd S,(qC d u:ℝ)^2)
  else 0)+if ∃u∈qd S,M+1≤qC d u then(6*(M0:ℝ))^r else 0
private theorem z4y (q S r M0) (d : z40 q) :0≤z4f q S r M0 d:=q0w (q0M _ (qg _)) (q0M _ (by
 positivity))
private theorem z4m {n} (J K' : z4J n) (t) :
 z4M {p:z4X n|(∀j∉J,|p.1 j|≤ t)∧∀k∉K',|p.2 k|≤ t}:=
 (q1G fun j=>by by_cases m:j∈J <;> simp[m,q0K (q2H j).abs.measurable z4C]).inter
  (q1G fun k=>by by_cases m:k∈K' <;> simp[m,q0K (q2T k).abs.measurable z4C])
private theorem z4e {n} (t) :z4M {p:z4X n|(∀j,|p.1 j|≤ t)∧∀k,|p.2 k|≤ t}:=
 by simpa using z4m (∅ : z4J n) ∅ t
private noncomputable def z4r (a t r) :=(z4L (-t) t).indicator (fun x=>exp (-a*x^2+8/3*a*x^4))
 r
private noncomputable def z4p {n} (K : z4K n) (a t) (J K' : z4J n) (x : z4X n) :=(∏m∈
 (J.disjSum K')ᶜ,z4r a t (Sum.elim x.1 x.2 m))*exp (-2*a*z4D x.1 (K *ᵥ x.2))
private theorem z4w {n} (K : z4K n) (a t) (J K' : z4J n) (x : z4X n) :z4p K a t J K' x=exp (-a*
 ((∑j,if j∉J then x.1 j^2 else 0)+(∑k,if k∉K' then x.2 k^2 else 0)+2*z4D x.1 (K *ᵥ x.2))+8/3*a*((∑j,
 if j∉J then x.1 j^4 else 0)+∑k,if k∉K' then x.2 k^4 else 0))*if(∀j∉J,|x.1 j|≤ t)∧∀k∉K',|x.2 k|≤ t
 then 1 else 0:=by
 let S:=(J.disjSum K')ᶜ;let u:=Sum.elim x.1 x.2
 have mc:(∀m∈S,|u m|≤ t)↔(∀j∉J,|x.1 j|≤ t)∧∀k∉K',|x.2 k|≤ t:=by
  simp[S,u,Sum.forall]
 have sm p:∑m∈S,u m^p =
  (∑j,if j∉J then x.1 j^p else 0)+∑k,if k∉K' then x.2 k^p else 0:=by
  rw[←filter_univ_mem S,sum_filter,Fintype.sum_sum_type];simp[S,u]
 by_cases h:∀m∈S,|u m|≤ t
 · rw[if_pos (mc.1 h),mul_one,z4p,show ∏m∈S,z4r a t (u m) =
    exp (-a*∑m∈S,u m^2+8/3*a*∑m∈S,u m^4) by
    rw[z4U,z4U,←q2M,q1b];exact prod_congr rfl fun m hm=>
     z4i (s:=z4L (-t) t) (abs_le.1 (h m hm)) _,sm 2,sm 4,←q00]
   exact congr_arg exp (by ring)
 · rw[if_neg (mt mc.2 h),mul_zero,z4p];have ⟨m,hm,hl⟩:∃m∈S,¬|u m|≤ t:=by
    by_contra g;exact h fun m hm=>not_not.1 fun l=>g ⟨m,hm,l⟩
   rw[prod_eq_zero hm (Set.indicator_of_notMem (s:=z4L (-t) t) (mt abs_le.2 hl) _),zero_mul]
private theorem z4h {q S n r M0 : ℕ} {kp Z : ℝ} {K : z4K n} {d : z40 q} {h : z4X n -> ℝ} :
 0<q->1≤M0->0<kp->n≤r->(n:ℝ)≤4*q->0<Z->(π/(q*kp))^n/Z^(2*n)≤exp 16->q26 K (1-1/(16*(M0:ℝ)^2))->q0S
 K≤(n:ℝ)/(4*q^2)*∑u∈qd S,(qC d u:ℝ)^2->Measurable h->(∀x,0≤h x)->(∀x,h x≤1)->
 let a:ℝ:=q*kp;let e:ℝ:=1/(16*M0^2);let t:=√e/8;let f (x:z4X n):=exp (-a*q0e K x.1 x.2)*(exp (8/3*a*
  ((∑j,x.1 j^4)+∑k,x.2 k^4))*(if(∀j,|x.1 j|≤ t)∧∀k,|x.2 k|≤ t then 1 else 0)*h x);z4G f∧(∫x,f x)/
  Z^(2*n)≤exp (16+128/kp)*(∫y,qb y*∫z,qb z*h (√(1/(2*a))•y,√(1/(2*a))•z))^(e/(2*(2-e)))*z4f q S r M0
  d:=by
 intro hq hM k0 hn n4 Z0 Zr Ko Ks hm h0 h1 a e t f
 have qR:=qM hq;have ha:=qk qR k0;have e0:0<e:=by positivity
 have M1:(1:ℝ)≤M0:=z41.2 hM;have e2:e≤1/2:=(q4r (by positivity) qx).2 (by linarith[q1H (n:=2) M1])
 refine⟨(q3q ha e0 (by linarith) Ko).2.2.2.2 (((by fun_prop:Measurable _).mul (q7u _ (z4e t))).mul
  hm).aestronglyMeasurable (C:=exp (8/3*a*(2*n*t^4))) fun x=>?_, ?_⟩
 · rw[q0u (q0 (q0 (qg _) (q0M _ qa)) (h0 x))];split_ifs with hx
   · have p {u} (hu :|u|≤ t):u^4≤t^4:=by
      simpa[show |u|^ 4=u^4 by linear_combination (|u|^ 2+u^2)*qP u]using
       qt (qo u) hu 4
     rw[mul_one];exact q1 (q34 (qg _) (h1 x)) (qS (q7 (by
      linarith[q0Q n (t^4),qu (s:=univ) fun j _=>p (hx.1 j),
       qu (s:=univ) fun k _=>p (hx.2 k)]) (by positivity)))
   · simp[qg]
 · have ct:4/e*(8/3)*t^2≤1/2:=by
    dsimp[t];rw[div_pow,q0d e0.le];field_simp;norm_num
   have hh:=q07 (q5N ha e0 e2 Ko (by norm_num) ct hm h0 h1) (qj Z0.le (2*n))
   rw[mul_div_right_comm,mul_div_right_comm,mul_div_right_comm]at hh
   have i0:0≤∫y,qb y*∫z,qb z*h (√(1/(2*a))•y,√(1/(2*a))•z):=q33 fun y=>q0 (q0p y).le (q33 fun z=>q0
    (q0p z).le (h0 _))
   refine q1 hh (qi (ql (by
     rw[q00];exact qi Zr (qS ((div_le_div_iff₀ ha k0).2
      (by change 12*(8/3)*n*kp≤128*(q*kp);linarith[ql n4 k0.le]))) (qg _) (qg _))
    (q13 i0 _)) ?_ (le_min (qg _) (qj (q9 (qA 2) (qA e)) n)) (q0 (qg _) (q13 i0 _)))
   dsimp[z4f];by_cases hc:∀u∈qd S,qC d u ≤ ⌊(q:ℝ)/(8*(32*M0^2))⌋₊
   · rw[if_pos hc];refine q2s (q1 (min_le_left _ _) (qS ?_)) (q0M _ (by positivity))
     rw[show 2*q0S K/e=32*M0^2*q0S K by simp only[e,q4q];ring,
      show 32*(M0:ℝ)^2/q*∑u∈qd S,(qC d u:ℝ)^2 =
       32*M0^2*(1/q*∑u∈qd S,(qC d u:ℝ)^2) by ring]
     exact q7 (q1 Ks (ql ((div_le_div_iff₀ (by positivity) qR).2 (by linarith[ql n4 qR.le]))
      (qL fun _ _=>q5 _))) (by positivity)
   · rw[if_neg hc,zero_add,
      if_pos (by by_contra g;exact hc fun u hu=>z4N fun l=>g ⟨u,hu,l⟩)]
     refine q1 (min_le_right _ _) (q1 (qt (by positivity) ?_ n) (q1D (by linarith) hn))
     rw[div_eq_mul_inv,←sqrt_inv,
      show e⁻¹ = (4*(M0:ℝ))^2 by simp only[e,one_div,inv_inv];ring,q1E (by positivity)]
     linarith[ql (q1E (by norm_num:(0:ℝ)≤3/2)▸q1M (by norm_num):√2≤3/2)
      (q0 qZ (qO M0))]
private theorem z4g {q S r : ℕ} {a k c : ℝ} :0<q->0<S->0<k->0<a->0<c->c≤2->q≤r->k*r≤S->64*a≤q->2304*
 (c*a)*((q:ℝ)/S)^2≤q->∑d∈qT q S,(if ∀u∈qd S,qC d u ≤ ⌊(q:ℝ)/(8*a)⌋₊ then z4W S d*exp (c*a/q*∑u∈qd S,
 (qC d u:ℝ)^2) else 0)≤exp (c*((4+6912/k)*a)):=by
 intro hq hS hk ha hc c2 ql' Sr h1 h2;have ca:=qk hc ha
 refine q1 (q5O hq hS ca (Nat.floor_pos.2 ((one_le_div (qk q1t ha)).2 (by linarith))) ?_ h2) (qS ?_)
 · have f:=q7 (Nat.floor_le (q9 (qO q) (qk q1t ha).le)) ca.le
   rw[show c*a*((q:ℝ)/(8*a))=c*q/8 by field_simp]at f
   linarith[q07 (ql c2 (qO q)) q18]
 · linarith[q7 ((q4r (qM hS) hk).2 (by linarith[q7 (q16 ql') hk.le]):(q:ℝ)/S≤1/k)
    (q0 (qr 6912) ca.le),
    show 4*(c*a)+6912*(c*a)*(1/k)=c*((4+6912/k)*a) by ring]
private theorem z4t {q S r : ℕ} {a k : ℝ} :0<q->0<S->0<k->0<a->q≤r->k*r≤S->∑d∈qT q S,(if ∃u∈qd S,
 ⌊(q:ℝ)/(8*a)⌋₊ + 1≤qC d u then z4W S d else 0)≤2*S*(48*a/(k*r))^(⌊(q:ℝ)/(8*a)⌋₊ + 1):=by
 intro hq hS hk ha ql' Sr;set m:=⌊(q:ℝ)/(8*a)⌋₊ + 1;have mp:=Nat.succ_pos ⌊(q:ℝ)/(8*a)⌋₊
 refine q1 (q5y hS mp) (q7 (qt (by positivity) ?_ m) (q0 qe (qO S)))
 rw[div_le_div_iff₀ (qk (qM hS) (qM mp)) (qk hk (qM (hq.trans_le ql')))]
 have:(q:ℝ)<m*(8*a):=(div_lt_iff₀ (qk q1t ha)).1
  (by simpa[m]using Nat.lt_floor_add_one ((q:ℝ)/(8*a)))
 exact q1 (qi (by linarith:6*(q:ℝ)≤48*a*m) Sr (q0 hk.le (qO r)) (by positivity))
  (qh (by ring))
private theorem z4c {p R : ℝ} {q S n M0 : ℕ} :
 0<p->p<1->2≤q->0<S->1≤M0->0<R->(n:ℝ)≤4*q->(128+8*R)/(4*p*(1-p))^2≤q->
 let kp:=4*p*(1-p);let e:ℝ:=1/(16*M0^2);let t:=√e/8;let ep:ℝ:=4/(kp^2*q^2)
 let r2:=fun x:Fin (S+n)=>qG p (2*((1-2*p)/(kp*q)*qw S n x.1));let Z:=π*q11 q p
 0<kp∧kp≤1∧0<e∧e≤1/2∧0<t∧t≤1/2∧0<Z∧1/2*√(π/
  (q*kp))≤Z∧(π/(q*kp))^n/Z^(2*n)≤exp 16∧exp (2*q*ep*R)≤3∧(∀x,0<r2 x∧r2 x<1)∧(∀x,kp-ep≤4*r2 x*(1-r2
  x))∧∀x,kp/2≤4*r2 x*(1-r2 x):=by
 intro p0 p1 q2 hS hM R0 n4 qb' kp e t ep r2 Z;have hq:0<q:=by omega
 have k0:=qk (qk q0v p0) (q2c p1);have e0:0<e:=by positivity
 have e2:e≤1/2:=(q4r (by positivity) qx).2
  (by linarith[q1H (n:=2) (z41.2 hM:(1:ℝ)≤M0)])
 have h8:128/kp^2≤q:=q1 (q07 (by linarith) (q5 kp)) qb';obtain⟨z1,z2,z0⟩:=q3S p0 p1 h8
 obtain⟨rm,_,_,rl,rh,_⟩:=q4e p0 p1 hq hS (q1 (q07 (by norm_num) (q5 kp)) h8)
 refine⟨k0,q24 p,e0,e2,qH (q17 e0) q1t,
  by change √e/8≤_;linarith[sqrt_le_one.2 (by linarith:e≤1)],
  qk pi_pos z0,z2,q5Q q2 n4 k0 z1,q1 (qS ?_) q2k,rm,rl,rh⟩
 rw[show 2*(q:ℝ)*ep*R=8*R/kp^2/q by dsimp[ep];field_simp;ring,
  q2L (qM hq)]
 exact q1 (q07 (by linarith) (q5 kp)) qb'
private theorem z4s {q S n h : ℕ} (hS : 0 < S) {r2 : Fin (S + n) -> ℝ} {kp} (k0 : 0 < kp)
 (rh : ∀ x, kp / 2 ≤ 4 * r2 x * (1 - r2 x)) {p : z4X n} (g : Bool -> ℤ -> ℝ) :(∀c a ap, ‖q0k S n r2
 p.1 (qy c•p.2) a ap‖ ≤ exp (g c (ap.1-a.1)))->q06 q S n r2 p.1 p.2≤q27 q S n h kp p+z4V q*∑s:Fin
 q->Bool,∑d∈z4F q S h,z4W S d*exp (∑b,g (s ⟨b.1/2,qV b⟩) (d b)):=by
 intro hg
 refine q1 (q5z hS (g:=fun c d=>min (-(kp/π^2)*qR n p.1 p.2 (qy c) d) (g c d)) fun c a ap=>
  exp_monotone.map_min▸le_min (q4J rh k0.le p.1 p.2 (q3s c) a ap) (hg c a ap)) ?_
 simp only[q27,←mul_add,←q2M];refine q7 (qu fun _ _=>?_) (by positivity)
 rw[←sum_filter_add_sum_filter_not (qT q S) (2*q0C q h · < q)]
 exact q0f (qu fun _ _=>q7 (qS (q0O _ _ _▸qu fun _ _=>min_le_left _ _)) (z4P S _)) (q1 (qu fun _ _=>
  q7 (qS (qu fun _ _=>min_le_right _ _)) (z4P S _)) (qh (sum_congr (by ext;simp) fun _ _=>rfl)))
private theorem q7d {p δ κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hκ0 : 0 < κ) (hκ1 : κ ≤
    1)
 {q S n r M0 : ℕ} {Rmax : ℝ} (hq2 : 2 ≤ q) (hS : 0 < S) (hr4 : 4 ≤ r) (hM0 : 1 ≤ M0)
 (hR0 : 0 < Rmax) (hn : n ≤ r) (hqr_δ : (1 / 4 + δ) * (r : ℝ) ≤ (q : ℝ)) (hqle : q ≤ r)
 (hSr_lo : κ * (r : ℝ) ≤ (S : ℝ)) (hSr_hi : S ≤ 2 * r) (hh0 : 0 < Nat.floor (q08 * (S : ℝ)))
 (hM0_le : (n + Nat.floor (q08 * (S : ℝ)) - 1) / Nat.floor (q08 * (S : ℝ)) ≤ M0)
 (hgain : (256 * (q : ℝ)) ^ ((n : ℝ) / (2 * (q : ℝ))) / (S : ℝ) ^ 2 ≤
 (16 * (160 : ℝ) ^ 4 * Real.exp 8) ^ (-(8 : ℝ)))
 (hSbig : (16 * (160 : ℝ) ^ 4 * Real.exp 8) ^ (8 : ℝ) ≤ (S : ℝ))
 (hr_tail : 48 * (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) ≤ 1)
 (hq_big : (128 + 8 * Rmax) / (4 * p * (1 - p)) ^ 2 ≤ (q : ℝ))
 (hr_mgf : let α1 : ℝ := 32 * (M0 : ℝ) ^ 2
 64 * α1 ≤ (q : ℝ) ∧ 4608 * α1 * ((q : ℝ) / (S : ℝ)) ^ 2 ≤ (q : ℝ) ∧ 2 * (S : ℝ) *
 (48 * α1 / (κ * (r : ℝ))) ^ (Nat.floor ((q : ℝ) / (8 * α1)) + 1) * (6 * (M0 : ℝ)) ^ r ≤ 1)
 (hr_g : 65536 / ((4 * p * (1 - p)) ^ 4 * (1 / (16 * (M0 : ℝ) ^ 2)) ^ 4 * κ ^ 2) *
 (Real.log (r : ℝ) + 1) ^ 4 ≤ (r : ℝ) ^ (3 / 4 : ℝ)) :
 let kp := 4 * p * (1 - p)
 let η0 : ℝ := 1 / (16 * (M0 : ℝ) ^ 2)
 let τ1 : ℝ := √η0 / 8
 let γ := (1 - 2 * p) / (kp * (q : ℝ))
 let ρ2 : Fin (S + n) → ℝ := fun x => qG p (2 * (γ * qw S n x.1))
 let Z1 := π * q11 q p
 let R3 : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {ts | (∑ j, ts.1 j ^ 2) + ∑ k, ts.2 k ^ 2 ≤ Rmax ∧
 ((∀ j, |ts.1 j| ≤ τ1) ∧ (∀ k, |ts.2 k| ≤ τ1)) ∧ ts ∉ q0R q S n r kp η0 Rmax}
 (∫ ts in (q6 n ×ˢ q6 n) ∩ R3, q06 q S n ρ2 ts.1 ts.2) / Z1 ^ (2 * n) ≤
 (265 * Real.exp (16 + 128 / kp + (4 + 6912 / κ) * (32 * (M0 : ℝ) ^ 2))) *
 (r : ℝ) ^ (-(1 : ℝ) / 8) := by
 intro kp e t _ r2 Z R3;set R:=Rmax;have rR:=q30 hr4;have hq:0<q:=by omega
 have q4:(r:ℝ)/4≤q:=by linarith[q0 hδ0.le rR.le]
 have n4:(n:ℝ)≤4*q:=by linarith[q16 hn]
 obtain⟨k0,k1,e0,e2,_,th,Z0,Z2,Zr,e3,rm,rl,rh⟩:=z4c hp0 hp1 hq2 hS hM0 hR0 n4 hq_big
 obtain⟨bi,bb⟩:=z4b hq hS (by omega) k0 k1 Z0 Z2 hn hqr_δ hqle hSr_hi hδ0 hgain hSbig hh0 hr_tail
 let a:ℝ:=q*kp;set a1:ℝ:=32*M0^2
 have ha1:=qk q5g (qQ (qM (show 0<M0 by omega)));obtain⟨m1,m2,m3⟩:=hr_mgf
 set E:=(4+6912/κ)*a1;let W:=z4F q S ⌊q08*S⌋₊
 let S0:Set (z4X n):={x|((∑j,x.1 j^2)+∑k,x.2 k^2≤R)∧x∉q0R q S n r kp e R}
 have sm:z4M S0:=(q0K q5M z4C).inter (q3a q S n r kp e R).1.compl
 let hf:z4X n->ℝ:=S0.indicator 1;have f0 x:0≤hf x:=z4k (fun _=>qa) _
 have Ew:(∫y,qb y*∫z,qb z*hf (√(1/(2*a))•y,√(1/(2*a))•z)) ^
  (e/(2*(2-e)))≤44*z48 r:=by
  have d2:0<2-e:=by linarith
  refine q1 (rpow_le_rpow (q33 fun y=>q0 (q0p y).le (q33 fun z=>q0 (q0p z).le (f0 _))) (q6M hq hS
   hr4 k0 k1 e0 e2 hκ0 hκ1 q4 hqle hn hSr_lo hSr_hi hr_g) (by positivity)) ?_
  rw[mul_rpow (qr 44) (q13 rR.le _),←q2j rR.le,
   show -(1/e)*(e/(2*(2-e))) = -(1/(2*(2-e))) by
    rw[neg_mul,one_div,inv_mul_eq_div,div_right_comm,div_self e0.ne']]
  exact qi (rpow_le_self_of_one_le (q28 44) ((q2L (qk qx d2)).2 (by linarith))) (q1l (z41.2 (by
   omega)) ((neg_div (8:ℝ) 1).symm▸neg_le_neg (q1Z (qk qx d2) (by linarith)))) (q13 rR.le _) (qr 44)
 let F (s:Fin q->Bool) (d:z40 q) (x:z4X n):=exp (-a*q0e (q1O q n d s) x.1 x.2+8/3*a*z44 x)
 let U:=z4B n∩R3;have bi':z4O _ U:=bi.mono_set z4I
 have Bm:z4M U:=z45.inter ((q0K q5M z4C).inter ((z4e t).inter (q3a q S n r kp e R).1.compl))
 have Fi s d:z4O (F s d) U:=(q20 (by
  unfold F q0e;simp only[dotProduct,Matrix.mulVec];fun_prop) z43).mono_set z4I
 have si s:z4O (fun x=>∑d∈W,3*z4W S d*F s d x) U:=q2h _ fun d _=>(Fi s d).const_mul _
 have i0:=q07 (q23 ((q20 (q3M q S n r2) z43).mono_set z4I)
  (bi'.add ((q2h univ fun s _=>si s).const_mul (z4V q))) Bm fun x ⟨_,hR,ht',_⟩=>by
   refine q1 (z4s hS k0 rh (fun c d=>-(kp/2)*q1h n x.1 x.2 (qy c) d+4/3*kp*z44 x+4/(kp^2*q^2)*R) fun
    c a0 ap=>q1 (q6Z k0 rm rl rh (by positivity) hR (fun j=>q1 (ht'.1 j) th) (fun k=>q1 (ht'.2 k)
    th) c a0 ap) (qS (min_le_right _ _))) (z4R (q7 (qu fun s _=>qu fun d _=>?_) (by positivity)) _)
   simp only[q2M,←z4U,(q4U (S:=S) (n:=n) hq d s).1,q0Q,Nat.cast_mul,z4Q]
   rw[q00,show 3*z4W S d*F s d x=z4W S d*(F s d x*3) by ring]
   exact q7 (qi (qh (congr_arg exp (by ring))) (q1 (qh (congr_arg exp (by ring))) e3)
    (qg _) (qg _)) (z4P S d)) (qj Z0.le (2*n))
 dsimp at i0
 rw[q2N bi' ((q2h univ fun s _=>si s).const_mul (z4V q)),add_div,q0I,q2P,q2O univ fun s _=>si s,
  q2g]at i0
 have df:∑d∈W,z4W S d*z4f q S r M0 d≤exp E+1:=by
  refine q1 (z4S (filter_subset _ _) fun _ _ _=>q0 (z4P S _) (z4y q S r M0 _)) ?_
  simp_rw[z4f,mul_add,q2M,mul_ite,mul_zero]
  refine q0f (by simpa using z4g hq hS hκ0 ha1 qK (q28 2) hqle hSr_lo m1 (by linarith)) (q1 ?_ m3)
  simpa only[q2B,ite_mul,zero_mul]using ql (z4t hq hS hκ0 ha1 hqle hSr_lo) (qj (q0 q1o (qO M0)) r)
 set C:=44*exp (16+128/kp)*z48 r;have c0:0≤C:=by positivity
 have w1 s:(∫x in U,∑d∈W,3*z4W S d*F s d x)/Z^(2*n) ≤
  264*exp (16+128/kp+E)*z48 r:=by
  rw[q2O _ fun d _=>(Fi s d).const_mul _,q2g];simp_rw[q0I,q2P]
  refine q1 (qu (g:=fun d=>3*z4W S d*(C*z4f q S r M0 d)) fun d hd=>q7 ?_ (q0 q10 (z4P S d))) ?_
  · obtain⟨db,hw⟩:=z4E.1 hd;obtain⟨_,ko,ks⟩:=q4U (S:=S) (n:=n) hq d s
    obtain⟨fi,fb⟩:=z4h hq hM0 k0 hn n4 Z0 Zr (ko hh0 hM0 hM0_le hw) (ks db) (h:=hf) (z4C.indicator
     sm) f0 fun _=>Set.indicator_le_self' (fun _ _=>qa) _
    refine q1 (q07 (q1 (qh (q43 Bm fun x hx=>?_)) (z4Z fi (ae_of_all _ fun x=>q0 (qg _) (q0 (q0 (qg
     _) (q0M _ qa)) (f0 x))))) (qj Z0.le (2*n))) (q1 fb (q1 (ql (q7 Ew (qg _)) (z4y q S r M0 d)) (qh
     (by ring))))
    have m:x∈S0:=⟨hx.2.1,hx.2.2.2⟩;dsimp[F,hf]
    rw[if_pos hx.2.2.1,z4i m,Pi.one_apply,mul_one,mul_one,q00]
  · simp_rw[←mul_assoc,mul_right_comm _ _ C,mul_assoc (3*C),←z4U]
    exact q1 (q7 df (q0 q10 c0)) (q1 (by linarith[q7 (one_le_exp (by positivity:0≤E)) c0] :
     3*C*(exp E+1)≤6*C*exp E)
     (qh (by dsimp[C];rw[q00 (16+128/kp) E];ring)))
 refine q1 i0 (q1 (q0f (bb R3) (q1 (q7 (qu (g:=fun _=>_) fun s _=>w1 s) (by positivity)) (qh (z4a q
  _)))) ?_)
 have ep:=q2z (q0Y rR (-(1:ℝ)/8)).le (one_le_exp (by positivity:0≤16+128/kp+E))
 dsimp[z48,E,a1]at ep ⊢;linarith
private theorem q6A {n} (J K' : z4J n) {K : z4K n} {a t} :0<a->0<t->2≤a*t^2->(∀j∈J,∀k,K j k=0)->(∀j,
 ∀k∈K',K j k=0)->z4G (z4p K a t ∅ ∅)->z4O (z4p K a t J K') (z4B n)∧(∫x in z4B n,z4p K a t J K' x)≤
 (2*√(π*a))^(J.card+K'.card)*∫x,z4p K a t ∅ ∅ x:=by
 intro ha ht at' KJ KK fi;have r0 r:0≤z4r a t r:=z4k (fun _=>qg _) r
 have cc:Continuous fun x:z4X n=>exp (-a*((∑j,if j∉J then x.1 j^2 else 0) +
  (∑k,if k∉K' then x.2 k^2 else 0)+2*z4D x.1 (K *ᵥ x.2))+8/3*a *
   ((∑j,if j∉J then x.1 j^4 else 0)+∑k,if k∉K' then x.2 k^4 else 0)):=by
  simp only[dotProduct,Matrix.mulVec,←sum_filter];fun_prop
 refine⟨(q20 cc z43).mono' ((cc.measurable.mul
  (q7u _ (z4m J K' t))).aestronglyMeasurable.congr (ae_of_all _ fun x=>(z4w K a t J K' x).symm))
  (ae_of_all _ fun x=>by rw[z4w];split_ifs <;> simp[qg]), ?_⟩
 let S:=J.disjSum K';let P:=(· ∈ S);set D:=J.card+K'.card
 have cP:Fintype.card {m // P m}=D:=(Fintype.card_coe S).trans (card_disjSum J K')
 let e:z4X n ≃ᵐ ({m // P m}->ℝ)×({m // ¬P m}->ℝ):=(MeasurableEquiv.sumPiEquivProdPi fun _:Fin n ⊕
  Fin n=>ℝ).symm.trans (MeasurableEquiv.piEquivPiSubtypeProd (fun _=>ℝ) P)
 have mp:MeasurePreserving e volume volume:=by
  convert (volume_measurePreserving_sumPiEquivProdPi_symm (fun _:Fin n ⊕ Fin n=>ℝ)).trans
   (volume_preserving_piEquivPiSubtypeProd (fun _=>ℝ) P)
 let G (v:{m // ¬P m}->ℝ):=z4p K a t J K' (e.symm (0,v));let g1 (u:{m // P m}->ℝ):=∏m,z4r a t (u m)
 have ev u v m:Sum.elim (e.symm (u,v)).1 (e.symm (u,v)).2 m =
  if h:P m then u ⟨m,h⟩ else v ⟨m,h⟩:=by cases m <;> rfl
 have sp u v:z4p K a t J K' (e.symm (u,v))=G v ∧
  z4p K a t ∅ ∅ (e.symm (u,v))=g1 u*G v:=by
  have w m (h:¬P m):Sum.elim (e.symm (u,v)).1 (e.symm (u,v)).2 m =
   Sum.elim (e.symm (0,v)).1 (e.symm (0,v)).2 m:=by simp[ev,h]
  have c1:∏m∈Sᶜ,z4r a t (Sum.elim (e.symm (u,v)).1 _ m) =
   ∏m∈Sᶜ,z4r a t (Sum.elim (e.symm (0,v)).1 _ m):=
   prod_congr rfl fun m hm=>by rw[w m (mem_compl.1 hm)]
  have c2:z4D (e.symm (u,v)).1 (K *ᵥ (e.symm (u,v)).2) =
   z4D (e.symm (0,v)).1 (K *ᵥ (e.symm (0,v)).2):=by
   simp only[dotProduct,Matrix.mulVec,z4U];refine qF fun j _=>qF fun k _=>?_
   by_cases hj:j∈J; · simp[KJ j hj]
   by_cases hk:k∈K'; · simp[KK j k hk]
   rw[show(e.symm (u,v)).1 j=(e.symm (0,v)).1 j from w (.inl j) (mt inl_mem_disjSum.1 hj),
    show(e.symm (u,v)).2 k=(e.symm (0,v)).2 k from w (.inr k) (mt inr_mem_disjSum.1 hk)]
  refine⟨by dsimp only[G,z4p];rw[c1,c2], ?_⟩
  dsimp only[G,g1,z4p];rw[show(∅ : z4J n).disjSum ∅ = ∅ from rfl,compl_empty,←mul_assoc,
   c2];congr 1
  rw[←prod_sdiff (subset_univ S),mul_comm,←compl_eq_univ_sdiff,c1];congr 1
  rw[←prod_coe_sort S];exact Fintype.prod_congr _ _ fun m=>by rw[ev,dif_pos m.2]
 let I:=z4L (-(π/2)) (π/2);let B2:Set ({m // ¬P m}->ℝ):=Set.univ.pi fun _=>I
 have il:(∫x in z4B n,z4p K a t J K' x)=π^D*∫v in B2,G v:=by
  rw[show z4p K a t J K'=fun x=>(1:ℝ)*G (e x).2 from funext fun x=>by
    simpa only[one_mul,Prod.mk.eta,e.symm_apply_apply]using(sp (e x).1 (e x).2).1,
   show z4B n=e ⁻¹' ((Set.univ.pi fun _=>I) ×ˢ B2) from Set.ext fun x=>
    ⟨fun h=>⟨fun⟨m,_⟩ _=>by cases m;exacts [h.1 _ trivial,h.2 _ trivial],
      fun⟨m,_⟩ _=>by cases m;exacts [h.1 _ trivial,h.2 _ trivial]⟩,
     fun h=>⟨fun j _=>if p:P (.inl j) then h.1 ⟨_,p⟩ trivial else h.2 ⟨_,p⟩ trivial,
      fun k _=>if p:P (.inr k) then h.1 ⟨_,p⟩ trivial else h.2 ⟨_,p⟩ trivial⟩⟩,
   mp.setIntegral_preimage_emb e.measurableEmbedding (fun z=>(1:ℝ)*G z.2),
   Measure.volume_eq_prod,setIntegral_prod_mul (fun _=>1) G]
  simp only[setIntegral_const,smul_eq_mul,mul_one,Measure.real,I,volume_pi_pi,
   Real.volume_Icc,show π/2 - -(π/2)=π by ring,prod_const,card_univ,cP,
   ENNReal.toReal_pow,ENNReal.toReal_ofReal pi_pos.le]
 have ir:(∫u,g1 u)*(∫v in B2,G v)≤∫x,z4p K a t ∅ ∅ x:=by
  refine q1 ?_ (z4Z fi (s:=e ⁻¹' (Set.univ ×ˢ B2)) (ae_of_all _ fun _=>q0 (q0g fun _ _=>r0 _) (qg
   _)))
  rw[show z4p K a t ∅ ∅ = fun x=>g1 (e x).1*G (e x).2 from funext fun x=>by
    simpa only[Prod.mk.eta,e.symm_apply_apply]using(sp (e x).1 (e x).2).2,
   mp.setIntegral_preimage_emb e.measurableEmbedding (fun z=>g1 z.1*G z.2),
   Measure.volume_eq_prod,setIntegral_prod_mul g1 G,Measure.restrict_univ]
 have gl:(1/2*√(π/a))^D≤∫u,g1 u:=by
  rw[integral_fintype_prod_volume_eq_pow (z4r a t),cP];refine qt (by positivity) ?_ _
  have ms:z4M {r|t < |r|}:=q0r (by fun_prop)
  have gs:=integral_add_compl ms (integrable_exp_neg_mul_sq ha)
  rw[integral_gaussian a,←integral_indicator ms.compl]at gs
  have:=q21 ((integrable_exp_neg_mul_sq ha).indicator ms.compl)
   (show z4G (z4r a t) from((by fun_prop:Continuous fun r=>
    exp (-a*r^2+8/3*a*r^4)).continuousOn.integrableOn_compact
    isCompact_Icc).integrable_indicator measurableSet_Icc) fun r=>by
    dsimp only[z4r];by_cases h :|r|≤ t
    · rw[z4i (show r∈{r|t < |r|}ᶜ by simp[h]),
       z4i (show r∈z4L (-t) t from abs_le.1 h)]
      exact qS (le_add_of_nonneg_right (q0 (by linarith) (q1L r)))
    · simp[h,mt abs_le.2 h]
  have e1:(2:ℝ)≤exp 1:=by linarith[add_one_le_exp (1:ℝ)]
  have:exp (-a*t^2)≤1/4:=q1 (qS (by linarith : -a*t^2 ≤ -(1+1)))
   (by rw[exp_neg,←one_div,q00];exact q1Z q0v (by linarith[qi e1 e1 qe (qg 1)]))
  linarith[q5K ha ht.le,ql (by linarith:2*exp (-a*t^2)≤1/2) (qA (π/a))]
 rw[il,show π^D=(2*√(π*a))^D*(1/2*√(π/a))^D by
  rw[←mul_pow];congr 1;rw[mul_mul_mul_comm,←sqrt_mul (q0 pi_pos.le ha.le),
   show π*a*(π/a)=π^2 by field_simp,q1E pi_pos.le];ring,mul_assoc]
 exact q7 (q1 (ql gl (q33 fun _=>q0 (q0g fun _ _=>r0 _) (qg _))) ir) (by positivity)
private def q3t {n} (J K' : z4J n) :Fin n ⊕ Fin n->Finset ℤ
 | .inl j=>K'.image fun k=>(j.1:ℤ)-k.1
 | .inr k=>J.image fun j=>(j.1:ℤ)-k.1
private noncomputable def q2r {n} (kp t ep R : ℝ) (J K' : z4J n) (bd : Finset ℤ)
 (x : z4X n) (c d) :=(if d∈bd then kp*t^2/320 else -(kp*t^2/320))-kp/2*((∑j,if j∉J
 then x.1 j^2 else 0)+(∑k,if k∉K' then x.2 k^2 else 0)+2*qy c*∑j,∑k,if(j∉J∧k∉K')∧(j.1:ℤ)-k.1=d then
 x.1 j*x.2 k else 0)+4/3*kp*((∑j,if j∉J then x.1 j^4 else 0)+∑k,if k∉K' then x.2 k^4 else 0)+ep*R
private theorem q6S {S n m : ℕ} {kp t ep R : ℝ} {r2 : Fin (S + n) -> ℝ} {s0 : Fin n ⊕ Fin n}
 {x : z4X n} {c : Bool} {a ap : Fin S} :
 0<kp->0<t->t≤1/2->0≤ep->(∀x,0<r2 x∧r2 x<1)->(∀x,kp-ep≤4*r2 x*(1-r2 x))->(∀x,kp/2≤4*r2 x*(1-r2 x))->
 1≤m->x∈z4B n->(∑j,x.1 j^2)+∑k,x.2 k^2≤R->(Sum.casesOn s0 (fun j=>t < |x.1 j|) fun k=>t < |x.2 k|)->
 ((∑j,if t/16^m < |x.1 j|∧|x.1 j|≤ t/16^(m-1) then x.1 j^2 else 0)+∑k,if t/16^m < |x.2 k|∧|x.2 k|≤
 t/16^(m-1) then x.2 k^2 else 0)≤t^2/160->
 let J:=univ.filter (t/16^m < |x.1 ·|);let K':=univ.filter (t/16^m < |x.2 ·|);‖q0k S n r2 x.1 (qy c•
  x.2) a ap‖ ≤ exp (q2r kp t ep R J K' (q3t J K' s0) x c (ap.1-a.1)):=by
 intro k0 t0 th ep0 rm rl rh m1 hb hR bg an J K';have hJ j:j∈J↔t/16^m < |x.1 j|:=by simp[J]
 have hK k:k∈K'↔t/16^m < |x.2 k|:=by simp[K']
 simp_rw[ite_and,←sum_filter (s:=univ)]at an
 rw[show univ.filter _=J from rfl,show univ.filter _=K' from rfl]at an;clear_value J K'
 set a1:ℝ:=t/16^m;set a2:ℝ:=t/16^(m-1);set d:ℤ:=ap.1-a.1;set g:=qy c
 have ar:a2=16*a1:=by
  dsimp[a1,a2];conv_rhs=>rw[show m=m-1+1 by omega,pow_succ];field_simp
 have al:a1≤t/16:=by simpa using q1U t0.le (q0P q2i 1) (q1D (q28 16) m1)
 have a2t:a2≤t:=q5b t0.le (q1H (q28 16));have gs k :|g*x.2 k|=|x.2 k|:=by cases c <;> simp[g,qy]
 have p1 j :|x.1 j|≤ π/2:=q1m (hb.1 j trivial);have p2 k :|x.2 k|≤ π/2:=q1m (hb.2 k trivial)
 have js j (h:j∉J) :|x.1 j|≤ a1:=z4N (mt (hJ j).2 h)
 have ks k (h:k∉K') :|x.2 k|≤ a1:=z4N (mt (hK k).2 h)
 let c0:=-(kp*t^2/160);have cn:c0≤0:=q41 (by positivity);let ov u v i:=v≤u+i∧u+i<v+n
 let ix (j:Fin n) (h:ov a.1 ap.1 j.1):Fin n:=⟨a.1+j.1-ap.1,qD h⟩
 let gJ (j:Fin n):=if t < |x.1 j|∧ ∀k∈K',(j.1:ℤ)-k.1≠d then c0 else 0
 let gK (k:Fin n):=if t < |x.2 k|∧ ∀j∈J,(j.1:ℤ)-k.1≠d then c0 else 0
 have gb:(∑j,gJ j)+∑k,gK k≤(if d∈q3t J K' s0 then 0 else c0):=by
  have np {P} [z4Y P]:(if P then c0 else 0)≤0:=by split_ifs;exacts [cn,le_rfl]
  have sn (f:z4x n) (hf:∀i,f i≤0):∑i,f i≤0:=sum_nonpos fun i _=>hf i
  have sl (f:z4x n) (hf:∀i,f i≤0) i:∑j,f j≤f i:=
   neg_le_neg_iff.1 (by simpa using q2b (fun j _=>q5f (hf j)) (mem_univ i))
  split_ifs with hd; · exact add_nonpos (sn _ fun _=>np) (sn _ fun _=>np)
  rcases s0 with j|k
  · linarith[sl gJ (fun _=>np) j,sn gK fun _=>np,show gJ j=c0 from if_pos ⟨bg,fun k hk e=>hd
     (mem_image.2 ⟨k,hk,e⟩)⟩]
  · linarith[sl gK (fun _=>np) k,sn gJ fun _=>np,show gK k=c0 from if_pos ⟨bg,fun j hj e=>hd
     (mem_image.2 ⟨j,hj,e⟩)⟩]
 let A u:=-(kp/2)*u^2+4/3*kp*u^4+ep*u^2
 have leA v : -(kp/2)*v^2≤A v:=by
  dsimp[A];linarith[q0 k0.le (q1L v),q0 ep0 (q5 v)]
 have gl (P:Prop) [z4Y P] u (hp:P->t < |u|) (C:ℝ) (c1:0<C) (c2:C≤160) :
  -(kp/C)*u^2≤(if P then c0 else 0):=by
  split_ifs with h
  · rw[neg_mul,div_mul_eq_mul_div];exact neg_le_neg (q1 (q07 (q7 (qP u▸qt t0.le (hp h).le 2) k0.le)
     q3w) (q1U (by positivity) c1 c2))
  · exact mul_nonpos_of_nonpos_of_nonneg (q41 (q9 k0.le c1.le)) (q5 u)
 have f1 i (P Q:Prop) [z4Y P] [z4Y Q] {u v} (uv :|u|=|v|) (hv :|v|≤ π/2)
  (hs:¬P -> |v|≤ a1) (hq:Q->t < |v|) :
  ‖qf (r2 i) u‖ ≤ exp (if ¬P then A v else if Q then c0 else 0):=by
  have u2:u^2=v^2:=by rw[←qP u,uv,qP]
  by_cases h:¬P
  · rw[if_pos h];refine q1 (q3l (rm i).1.le (rm i).2.le k0.le ep0 (rl i)
     (by rw[uv];linarith[hs h,al,th])) (qS ?_)
    rw[show u^4=v^4 by linear_combination (u^2+v^2)*u2,u2]
    dsimp[A];linarith[q0 k0.le (q1L v),q0 ep0 (q5 v)]
  · rw[if_neg h];exact q1 (q4h (rh i) k0.le) (qS (by
     rw[q3o (uv▸hv),qP,u2];exact gl Q v hq 40 (qY 40) (by norm_num)))
 have fo i (Q:Prop) [z4Y Q] {u v u0 v0} (hu :|u|=|u0|) (hv :|v|=|v0|)
  (up :|u0|≤ π/2) (ub:a1 < |u0|) (vs :|v0|≤ a1) (hq:Q->t < |u0|) :
  ‖qf (r2 i) (u+v)‖ ≤ exp ((if Q then c0 else 0)+(if |u0|≤ a2 then kp/2*u0^2 else 0) +
   A v0):=by
  refine q1 ?_ (qS (z4R (leA v0) _));by_cases ha :|u0|≤ a2
  · rw[if_pos ha,if_neg fun e=>(q1 ha a2t).not_gt (hq e),zero_add]
    exact q1 (q4M (rm i).1.le (rm i).2.le _) (exp_zero▸qS
     (by linarith[q7 (by simpa[qP]using qt (qo _) (q1 vs ub.le) 2:v0^2≤u0^2) k0.le]))
  · rw[if_neg ha,add_zero];refine q1 (q4h (rh i) k0.le) (qS (q1 ?_ (add_le_add_left (gl Q u0 hq 160
     q3U le_rfl) _)))
    have yl :|v0|≤|u0|/ 16:=by linarith
    have w:=q4W (u+v) v;rw[add_sub_cancel_right,q3o (hu▸up),
     q3o (show |v|≤ π/2 by rw[hv];linarith[two_le_pi]),hu,hv]at w
    have sq:=q7 (qt (by positivity) (by linarith[qo u0]:3 *|u0|/ 4≤qE (u+v)) 2)
     (q9 k0.le (qr 40))
    rw[div_pow,mul_pow,qP]at sq
    linarith[q7 (by simpa[div_pow,qP]using qt (qo v0) yl 2:v0^2≤u0^2/16^2) k0.le,
     q0 k0.le (q5 u0)]
 have sg (k:Fin n) (P:Fin n->Prop) [z4T P] (f:Fin n->ℝ) (h:∀i,P i->i=k):(∑i,if P i then f i else 0)=
  if P k then f k else 0:=sum_eq_single k (fun i _ ne=>if_neg (mt (h i) ne)) (by simp)
 let ej j:=if j∉J then A (x.1 j) else gJ j;let ek k:=if k∉K' then A (x.2 k) else gK k
 let bj j:=if j∈J ∧|x.1 j|≤ a2 then kp/2*x.1 j^2 else 0
 let bk k:=if k∈K' ∧|x.2 k|≤ a2 then kp/2*x.2 k^2 else 0;rw[q0k,q32,q32,q3z,q3z,q3z]
 refine q1 (qi (qi (q2W (fun _ _=>norm_nonneg _) fun j _=>
   show _≤exp (if ov a.1 ap.1 j.1 then 0 else ej j) by
    split_ifs;exacts [by simp,f1 _ _ _ rfl (p1 j) (js j) (·.1)])
  (q2W (fun _ _=>norm_nonneg _) fun k _=>
   show _≤exp (if ov ap.1 a.1 k.1 then 0 else ek k) by
    split_ifs;exacts [by simp,f1 _ _ _ (gs k) (p2 k) (ks k) (·.1)])
  (q0g fun _ _=>norm_nonneg _) (q0g fun _ _=>qg _))
  (q2W (fun _ _=>norm_nonneg _) fun j _=>show _≤exp (
   (if ov a.1 ap.1 j.1 then ej j+bj j else 0) +
   (if h:ov a.1 ap.1 j.1 then ek (ix j h)+bk (ix j h) else 0)-kp/2 *
   (2*g*∑k,if(j∉J∧k∉K')∧(j.1:ℤ)-k.1=d then x.1 j*x.2 k else 0)) by
   by_cases h:ov a.1 ap.1 j.1
   · set k:=ix j h;have ed:(j.1:ℤ)-k.1=d:=by dsimp[k,ix,d];omega
     rw[dif_pos h,if_pos h,dif_pos h,sg k _ _ fun _ w=>Fin.ext (by
      have:=w.2;dsimp[k,ix,d]at *;omega)]
     change _≤exp (ej j+bj j+(ek k+bk k)-_);by_cases hj:j∈J <;> by_cases hk:k∈K'
     · simpa[ej,ek,bj,bk,hj,hk,show gJ j=0 from if_neg (·.2 k hk ed),show gK k=0 from if_neg (·.2 j
        hj ed)]using q1 (q4M (rm _).1.le (rm _).2.le _) (exp_zero▸qS (q0w (q0M _ (by positivity))
        (q0M _ (by positivity))))
     · simpa[ej,ek,bj,bk,hj,hk]using fo _ _ rfl (gs k) (p1 j) ((hJ j).1 hj) (ks k hk) (·.1)
     · rw[add_comm (x.1 j)]
       simpa[ej,ek,bj,bk,hj,hk,add_comm (A (x.1 j))]using fo _ _ (gs k) rfl (p2 k) ((hK k).1 hk) (js
        j hj) (·.1)
     · rw[if_pos ⟨⟨hj,hk⟩,ed⟩]
       simp only[ej,ek,bj,bk,hj,hk,not_false_eq_true,↓reduceIte,false_and,add_zero,Pi.smul_apply,
        smul_eq_mul]
       refine q1 (q3l (rm _).1.le (rm _).2.le k0.le ep0 (rl _)
        (q1 (q0N (x.1 j) (g*x.2 k)) (by rw[gs k];linarith[js j hj,ks k hk,al,th]))) (qS ?_)
       have s2:(g*x.2 k)^2=x.2 k^2:=by rw[←qP,gs,qP]
       have u2:(x.1 j+g*x.2 k)^2≤2*(x.1 j^2+x.2 k^2):=by
        linarith[q5 (x.1 j-g*x.2 k),s2]
       dsimp[A];linarith[q7 (show(x.1 j+g*x.2 k)^4≤8*(x.1 j^4+x.2 k^4) by
        linarith[qt (q5 _) u2 2,q5 (x.1 j^2-x.2 k^2),
         show(x.1 j+g*x.2 k)^4=((x.1 j+g*x.2 k)^2)^2 by ring])
         (q9 k0.le q1o),q7 u2 (q9 ep0 qe),show -(kp/2)*(x.1 j+g*x.2 k)^2 =
         -(kp/2)*(x.1 j^2+x.2 k^2+2*g*(x.1 j*x.2 k)) by
          linear_combination -(kp/2)*s2]
   · rw[dif_neg h,if_neg h,dif_neg h,sum_eq_zero fun k _=>if_neg fun w=>h
      (by have:(j.1:ℤ)-k.1=ap.1-a.1:=w.2;omega)];simp)
  (q0g fun _ _=>norm_nonneg _) (by positivity)) ?_
 simp_rw[←q1b,←q00];refine qS ?_
 have mk (f:z4x n):(∑j,if h:ov a.1 ap.1 j.1 then f (ix j h) else 0) +
  ∑k:Fin n,(if ov ap.1 a.1 k.1 then 0 else f k)=∑k,f k:=by
  have o {k} (g:z4x n) P [z4T P] (h:∀i,P i->i=k) (p:P k) :
   (∑i,if P i then g i else 0)=g k:=by rw[sg k _ _ h,if_pos p]
  simp_rw[show ∀j,(if h:ov a.1 ap.1 j.1 then f (ix j h) else 0) =
   ∑k:Fin n,if a.1+j.1=ap.1+k.1 then f k else 0 from fun j=>by
    split_ifs with h;exacts [(o f _ (fun _ _=>Fin.ext (by dsimp[ix];omega))
     (by dsimp[ix];omega)).symm,(sum_eq_zero fun _ _=>if_neg (by omega)).symm]]
  rw[sum_comm,←q2M];refine qF fun k _=>?_;split_ifs with h
  · rw[add_zero];exact o (fun _=>f k) (k:=⟨ap.1+k.1-a.1,by omega⟩) _ (fun _ _=>Fin.ext
     (by dsimp;omega)) (by dsimp;omega)
  · simp[show ∀j:Fin n,a.1+j.1≠ap.1+k.1 by omega]
 have sp (U:z4J n) (u gn:z4x n) (g0:∀i∉U,gn i=0) :
  (∑i,if i∉U then A (u i) else gn i) ≤
  -(kp/2)*(∑i,if i∉U then u i^2 else 0)+4/3*kp *
   (∑i,if i∉U then u i^4 else 0)+ep*(∑i,u i^2)+∑i,gn i:=by
  simp only[z4U,←q2M];exact qu fun i _=>by
   by_cases h:i∈U
   · simp[h,q0 ep0 (q5 _)]
   · simp only[h,g0 i h,A,↓reduceIte,not_false_eq_true];linarith
 have sb (U:z4J n) (u:z4x n):(∑i,if i∈U ∧|u i|≤ a2 then kp/2*u i^2 else 0) =
  kp/2*∑i∈U,if |u i|≤ a2 then u i^2 else 0:=by
  simp_rw[z4U,mul_ite,mul_zero,←sum_filter];exact sum_congr (by ext;simp) fun _ _=>rfl
 have sj:(∑j:Fin n,if ov a.1 ap.1 j.1 then 0 else ej j) +
  ∑j:Fin n,(if ov a.1 ap.1 j.1 then ej j+bj j else 0)≤(∑j,ej j)+∑j,bj j:=by
  rw[←q2M,←q2M];exact qu fun _ _=>by
   split_ifs;exacts [by linarith,by simpa using q0M _ (by positivity)]
 have ds:(∑j,if h:ov a.1 ap.1 j.1 then ek (ix j h)+bk (ix j h) else 0) =
  (∑j,if h:ov a.1 ap.1 j.1 then ek (ix j h) else 0) +
  ∑j,if h:ov a.1 ap.1 j.1 then bk (ix j h) else 0:=by
  rw[←q2M];exact qF fun _ _=>by split_ifs <;> simp
 have sk:=z4R (qL (s:=univ) fun k _=>show 0≤(if ov ap.1 a.1 k.1 then 0 else bk k)
  by split_ifs;exacts [le_rfl,q0M _ (by positivity)])
  (∑j,if h:ov a.1 ap.1 j.1 then bk (ix j h) else 0)
 rw[add_zero,mk bk]at sk;have:=mk ek;rw[sb J x.1]at sj;rw[sb K' x.2]at sk
 simp only[sub_eq_add_neg,q2M,sum_neg_distrib,←z4U,q2r,ds];dsimp only[c0]at gb ⊢
 linarith[gb,sp J x.1 gJ fun j h=>if_neg fun w=>h ((hJ j).2 (by linarith)),
  sp K' x.2 gK fun k h=>if_neg fun w=>h ((hK k).2 (by linarith)),
  show(if d∈q3t J K' s0 then(0:ℝ) else c0)+kp/2*(t^2/160) =
   if d∈q3t J K' s0 then kp*t^2/320 else -(kp*t^2/320) by split_ifs <;> ring,
  q7 an (q9 k0.le qe),q7 hR ep0]
private theorem q6I {q S r M0 N h : ℕ} {kp k t a0 : ℝ} {bd : Finset ℤ} :
 0<k->0<q->0<S->(r:ℝ)/4≤q->q≤r->k*r≤S->0<kp->kp≤1->0<t->t≤1/2->1≤M0->a0=32*M0^2->64*a0≤q->
 4608*a0*((q:ℝ)/S)^2≤q->3*(N:ℝ)/S≤kp*t^2/640->2*(S:ℝ)*(48*a0/(k*r))^(⌊(q:ℝ)/(8*a0)⌋₊+1)*
 (18*M0)^r≤exp (-(kp*t^2/1280)*r)->bd.card≤N->
 ∑d∈z4F q S h,z4W S d*(exp (∑b,if d b∈bd then kp*t^2/320 else -(kp*t^2/320))*z4f q S r M0 d)≤
 2*exp ((4+6912/k)*a0)*exp (-(kp*t^2/1280)*r):=by
 intro K0 hq hS q4 ql' Sl k0 k1 t0 th hM ea r1 r2 NS tl bc;set v:=kp*t^2/320
 have ha:0<a0:=ea▸qk q5g (qQ (qM (by omega)));have v0:0<v:=by positivity
 have v1:2*v≤1/8:=by dsimp[v];linarith[q3E k1 (q5 t) (q1K t0.le (by linarith))]
 let ev d:=if d∈bd then v else -v
 have h1:∑d∈qd S,q8 S d*exp (2*ev d)≤exp (-v):=by
  refine q1 (qu fun d _=>show _≤q8 S d*(1-3*v/2)+if d∈bd then 3/(S:ℝ) else 0 by
   dsimp[ev];split_ifs
   · exact le_add_of_nonneg_of_le (q0 (q0a S d) (by linarith)) (q1 (qi (q2Z hS d)
      (q1 (qS (by linarith)) q2k) (qg _) (by positivity)) (qh (by ring)))
   · rw[add_zero,mul_neg];exact q7 (q1 (qS (by linarith[ql v1 v0.le]))
      (q4H (by linarith) (by linarith))) (q0a S d)) ?_
  rw[q2M,←q2B,show ∑d∈qd S,q8 S d=1 from q2S hS,one_mul,←sum_filter,sum_const,
   nsmul_eq_mul]
  linarith[ql (q16 ((card_le_card (s:=(qd S).filter (· ∈ bd)) fun _ h=>(z4E.1 h).2).trans bc))
   (q9 q10 (qO S)),show(N:ℝ)*(3/S)=3*N/S by ring,show v=kp*t^2/320 from rfl,
   add_one_le_exp (-v)]
 have bm:∑d∈qT q S,z4W S d*exp (2*∑b,ev (d b))≤exp (-(kp*t^2/640)*r):=by
  rw[show(∑d∈qT q S,_)=(∑d∈qd S,q8 S d*exp (2*ev d))^(2*q) by
   change ∑d∈Fintype.piFinset fun _:Fin (2*q)=>qd S,(∏b,q8 S (d b))*_=_
   simp_rw[z4U,q1b,←prod_mul_distrib,←prod_univ_sum (t:=fun _:Fin (2*q)=>qd S)
    (f:=fun _ d=>q8 S d*exp (2*ev d))];simp]
  refine q1 (qt (qL fun _ _=>q0 (q0a S _) (qg _)) h1 _) ?_
  rw[←q1g,Nat.cast_mul,z4Q,show -(kp*t^2/640)*r = -(2*(r/4*v)) by dsimp[v];ring]
  exact qS (by linarith[ql q4 v0.le])
 refine q1 (z4S (filter_subset _ _) fun _ _ _=>q0 (z4P S _) (q0 (qg _) (z4y q S r M0 _))) ?_
 simp_rw[z4f,←ea,mul_add,q2M]
 have se x:√(exp (2*x))=exp x:=by rw[show(2:ℝ)=(2:ℕ) from rfl,q1g,q1E (qg x)]
 have s1:=q1 (q74 _ _ _ _ (fun _ _=>z4P S _) (fun _ _=>qg _) fun _ _=>q0M _ (qg _)) (qi
  (by simp_rw[←q1g,z4Q];exact q1 (q1M bm) (qh (by
   rw[show -(kp*t^2/640)*r=2*(-(kp*t^2/1280)*r) by ring,se])))
  (q1 (q1M (q1 (qu fun d _=>by
   by_cases h:∀u∈qd S,qC d u ≤ ⌊(q:ℝ)/(8*a0)⌋₊
   · rw[if_pos h,if_pos h,←q1g,z4Q]
     exact q7 (qS (qh (by rw[←mul_assoc,mul_div_assoc]))) (z4P S d)
   · rw[if_neg h,if_neg h,zero_pow (by omega),mul_zero])
   (z4g hq hS K0 ha qx le_rfl ql' Sl r1 (by linarith)))) (qh (se _))) (qA _) (qg _))
 let P (d:z40 q):=∃u∈qd S, ⌊(q:ℝ)/(8*a0)⌋₊ + 1≤qC d u
 have s2:=q1 (qu (s:=qT q S) fun d _=>show z4W S d*(exp (∑b,ev (d b)) *
  if P d then(6*(M0:ℝ))^r else 0)≤(if P d then z4W S d else 0)*(18*M0)^r by
   split_ifs
   · rw[show(18:ℝ)*M0=3*(6*M0) by ring,q0h 3]
     exact q7 (ql (q1 (qS (q1 (qu (g:=fun _=>v) fun _ _=>by
       dsimp only[ev];split_ifs <;> linarith) (show _≤(r:ℝ) by
       rw[q0Q,Nat.cast_mul,z4Q,mul_right_comm];exact q1 (ql v1 (qO q))
        (by linarith[q16 ql',qO q])))) (by rw[←mul_one (r:ℝ),q1g];exact qt (qg _) q2k r))
      (by positivity)) (z4P S d)
   · simp) (q2B _ _ _▸q1 (ql (z4t hq hS K0 ha ql' Sl) (by positivity)) tl)
 rw[mul_comm (exp (-(kp*t^2/1280)*r))]at s1
 linarith[q2z (qg (-(kp*t^2/1280)*r)) (one_le_exp (by positivity:0≤(4+6912/k)*a0))]
private theorem q7c {p δ κ : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 < δ) (hκ0 : 0 < κ) (_hκ1 : κ ≤
    1)
 {q S n r M0 : ℕ} {Rmax : ℝ} (hq2 : 2 ≤ q) (hS : 0 < S) (_hr4 : 4 ≤ r) (hM0 : 1 ≤ M0)
 (hR0 : 0 < Rmax) (hn : n ≤ r) (hqr_δ : (1 / 4 + δ) * (r : ℝ) ≤ (q : ℝ)) (hqle : q ≤ r)
 (hSr_lo : κ * (r : ℝ) ≤ (S : ℝ)) (hSr_hi : S ≤ 2 * r) (hh0 : 0 < Nat.floor (q08 * (S : ℝ)))
 (hM0_le : (n + Nat.floor (q08 * (S : ℝ)) - 1) / Nat.floor (q08 * (S : ℝ)) ≤ M0)
 (hgain : (256 * (q : ℝ)) ^ ((n : ℝ) / (2 * (q : ℝ))) / (S : ℝ) ^ 2 ≤
 (16 * (160 : ℝ) ^ 4 * Real.exp 8) ^ (-(8 : ℝ)))
 (hSbig : (16 * (160 : ℝ) ^ 4 * Real.exp 8) ^ (8 : ℝ) ≤ (S : ℝ))
 (hr_tail : 48 * (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) ≤ 1)
 (hq_big : (128 + 8 * Rmax) / (4 * p * (1 - p)) ^ 2 ≤ (q : ℝ)) (hr_r2 : let kp := 4 * p * (1 - p)
 let η0 : ℝ := 1 / (16 * (M0 : ℝ) ^ 2)
 let τ1 : ℝ := √η0 / 8
 let α0 : ℝ := 32 * (M0 : ℝ) ^ 2
 let L : ℕ := Nat.ceil (160 * Rmax / τ1 ^ 2) + 1
 let NL : ℕ := Nat.floor (Rmax / (τ1 / (16 : ℝ) ^ L) ^ 2)
 64 * α0 ≤ (q : ℝ) ∧ 4608 * α0 * ((q : ℝ) / (S : ℝ)) ^ 2 ≤ (q : ℝ) ∧
 2 ≤ (q : ℝ) * kp * τ1 ^ 2 ∧ 3 * (NL : ℝ) / (S : ℝ) ≤ kp * τ1 ^ 2 / 640 ∧
 2 * (S : ℝ) * (48 * α0 / (κ * (r : ℝ))) ^ (Nat.floor ((q : ℝ) / (8 * α0)) + 1) *
 (18 * (M0 : ℝ)) ^ r ≤ Real.exp (-(kp * τ1 ^ 2 / 1280) * (r : ℝ)) ∧
 12 * ((r + 1 : ℕ) : ℝ) * (L : ℝ) * (((NL + 1 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) ^ NL) ^ 2 *
 (4 * √(r : ℝ)) ^ (2 * NL) * Real.exp (16 + 256 / kp + (4 + 6912 / κ) * α0) *
 Real.exp (-(kp * τ1 ^ 2 / 1280) * (r : ℝ)) ≤ (r : ℝ) ^ (-(1 : ℝ) / 8)) :
 let kp := 4 * p * (1 - p)
 let η0 : ℝ := 1 / (16 * (M0 : ℝ) ^ 2)
 let τ1 : ℝ := √η0 / 8
 let γ := (1 - 2 * p) / (kp * (q : ℝ))
 let ρ2 : Fin (S + n) → ℝ := fun x => qG p (2 * (γ * qw S n x.1))
 let Z1 := π * q11 q p
 let R2 : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {ts | (∑ j, ts.1 j ^ 2) + ∑ k, ts.2 k ^ 2 ≤ Rmax ∧
 ¬((∀ j, |ts.1 j| ≤ τ1) ∧ (∀ k, |ts.2 k| ≤ τ1))}
 (∫ ts in (q6 n ×ˢ q6 n) ∩ R2, q06 q S n ρ2 ts.1 ts.2) / Z1 ^ (2 * n) ≤
 2 * (r : ℝ) ^ (-(1 : ℝ) / 8) := by
 intro kp e t _ r2 Z R2;set R:=Rmax;have hq:0<q:=by omega
 have q4:(r:ℝ)/4≤q:=by linarith[q0 hδ0.le (qO r)]
 have n4:(n:ℝ)≤4*q:=by linarith[q16 hn]
 obtain⟨k0,k1,_,e2,t0,th,Z0,Z2,Zr,e3,rm,rl,rh⟩:=z4c hp0 hp1 hq2 hS hM0 hR0 n4 hq_big
 obtain⟨bi,bb⟩:=z4b hq hS (by omega) k0 k1 Z0 Z2 hn hqr_δ hqle hSr_hi hδ0 hgain hSbig hh0 hr_tail
 set a:ℝ:=q*kp;have ha:=qk (qM hq) k0;let am (k:ℕ):=t/16^k
 set L:=⌈160*R/t^2⌉₊ + 1;set N:=⌊R/am L^2⌋₊
 obtain⟨r1,r2',at',NS,tl,fn'⟩:=hr_r2;let ep:ℝ:=4/(kp^2*q^2);let W:=z4F q S ⌊q08*S⌋₊;let B:=z4B n
 let Fs:Finset (z4J n):=univ.filter (·.card≤N)
 have Fc:(Fs.card:ℝ)≤(N+1:ℕ)*((r+1:ℕ):ℝ)^N:=by
  exact_mod_cast show Fs.card≤(N+1)*(r+1)^N by
   rw[show Fs=(range (N+1)).biUnion (powersetCard · univ) by ext;simp[Fs]]
   refine card_biUnion_le.trans ((sum_le_sum (g:=fun _=>(r+1)^N) fun c hc=>?_).trans (by simp))
   simpa[Nat.choose_eq_descFactorial_div_factorial]using(Nat.div_le_self _ _).trans
    ((n.descFactorial_le_pow c).trans ((Nat.pow_le_pow_left (by omega) c).trans
    (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.1 (mem_range.1 hc)))))
 let ix:=Fs ×ˢ Fs ×ˢ (univ:Finset (Fin n ⊕ Fin n))
 let cl (J K':z4J n):={x:z4X n|(∀j∉J,|x.1 j|≤ t)∧∀k∉K',|x.2 k|≤ t}
 let fe J K' bd (s:Fin q->Bool) (d:z40 q):=(cl J K').indicator fun x=>exp (∑b,q2r kp t ep R J K' bd
  x (s ⟨b.1/2,qV b⟩) (d b))
 let fw (i:z4J n×z4J n×(Fin n ⊕ Fin n)) x:=z4V q*∑s,∑d∈W,z4W S d*fe i.1 i.2.1 (q3t i.1 i.2.1 i.2.2)
  s d x
 have ei J K' bd s d:z4O (fe J K' bd s d) B:=
  (q20 (by simp only[q2r,←sum_filter];fun_prop) z43).indicator (z4m J K' t)
 have wi i:z4O (fw i) B:=(q2h _ fun _ _=>q2h _ fun _ _=>(ei _ _ _ _ _).const_mul _).const_mul _
 have fn i x:0≤fw i x:=q0 (by positivity) (qL fun _ _=>qL fun _ _=>q0 (z4P S _) (z4k (fun _=>qg _)
  _))
 have sp:(∫x in B∩R2,q06 q S n r2 x.1 x.2) ≤
  (∫x in B∩R2,q27 q S n ⌊q08*S⌋₊ kp x)+∑i∈ix,∫x in B,fw i x:=by
  have bi':z4O _ (B∩R2):=bi.mono_set z4I;have wi' i:z4O _ (B∩R2):=(wi i).mono_set z4I
  refine q1 (q23 ((q20 (q3M q S n r2) z43).mono_set z4I) (bi'.add (q2h ix fun i _=>wi' i))
   (z45.inter ((q0K q5M z4C).inter (z4e t).compl)) fun x ⟨hb,hR,bg⟩=>?_) ?_
  · have ⟨s0,hs⟩:∃s0:Fin n ⊕ Fin n,Sum.casesOn s0 (t < |x.1 ·|) (t < |x.2 ·|):=by
     by_contra h;exact bg ⟨fun j=>z4N fun l=>h ⟨.inl j,l⟩,fun k=>z4N fun l=>h ⟨.inr k,l⟩⟩
    have an {u v} (h:u≤v):am v≤am u:=q1U t0.le (by positivity) (q1D (q28 16) h)
    let g m u:=if am m < |u|∧|u|≤ am (m-1) then u^2 else 0
    have ⟨m,hm,ma⟩:∃m∈Icc 1 L,((∑j,g m (x.1 j))+∑k,g m (x.2 k))≤t^2/160:=by
     by_contra h
     have u1 u:∑m∈Icc 1 L,g m u≤u^2:=by
      rw[←sum_filter,sum_const,nsmul_eq_mul]
      exact q1w (q5 u) (Nat.cast_le_one.2 (card_le_one.2 fun a1 i1 a2 i2=>le_antisymm (z4N fun l=>
       (z4E.1 i2).2.1.not_ge (q1 (z4E.1 i1).2.2 (an (by omega)))) (z4N fun l=>
       (z4E.1 i1).2.1.not_ge (q1 (z4E.1 i2).2.2 (an (by omega))))))
     have:(L:ℝ)*(t^2/160)<R:=lt_of_lt_of_le (by
       rw[show(L:ℝ)*(t^2/160)=∑_∈Icc 1 L,t^2/160 by simp[nsmul_eq_mul]]
       exact sum_lt_sum_of_nonempty (nonempty_Icc.2 (by omega)) fun m hm=>
        not_le.1 fun l=>h ⟨m,hm,l⟩)
      (by rw[q2M,sum_comm,sum_comm (s:=Icc 1 L)];exact q1 (q0f (qu fun _ _=>u1 _)
       (qu fun _ _=>u1 _)) hR)
     have:160*R<L*t^2:=(div_lt_iff₀ (qQ t0)).1
      (by dsimp[L];push_cast;linarith[Nat.le_ceil (160*R/t^2)])
     linarith[mul_div_assoc (L:ℝ) (t^2) 160]
    have cd (u:z4x n) (hu:∑i,u i^2≤R):univ.filter (am m < |u ·|)∈Fs:=
     have aL:0<am L:=by positivity
     z4E.2 ⟨mem_univ _,Nat.le_floor ((q22 (qQ aL)).2 (q1 (by
      rw[←nsmul_eq_mul,←sum_const];exact qu fun i hi=>by
       simpa[qP]using qt aL.le (q1 (an (mem_Icc.1 hm).2) (z4E.1 hi).2.le) 2)
      (q1 (z4j fun _=>q5 _) hu)))⟩
    let J:=univ.filter (am m < |x.1 ·|);let K':=univ.filter (am m < |x.2 ·|)
    have a0t:am m≤t:=q5b t0.le (q1H (q28 16))
    have hc:x∈cl J K':=⟨fun j h=>q1 (z4N (by simpa[J]using h)) a0t,
     fun k h=>q1 (z4N (by simpa[K']using h)) a0t⟩
    refine q1 (z4s hS k0 rh _ fun _ _ _=>
     q6S k0 t0 th (by positivity) rm rl rh (mem_Icc.1 hm).1 hb hR hs ma)
     (z4R (q1 (qh (by
       dsimp only[fw,fe];congr 1;exact qF fun _ _=>qF fun _ _=>by
        rw[z4i hc]))
      (q2b (s:=ix) (f:=(fw · x)) (a:=(J,K',s0)) (fun i _=>fn i x) (mem_product.2
       ⟨cd x.1 (by linarith[qL (s:=univ) fun k _=>q5 (x.2 k)]),
        mem_product.2 ⟨cd x.2 (by linarith[qL (s:=univ) fun j _=>q5 (x.1 j)]),
         mem_univ _⟩⟩))) _)
  · dsimp;rw[q2N bi' (q2h ix fun i _=>wi' i),q2O ix fun i _=>wi' i]
    exact z4R (qu fun i _=>q45 (wi i) (ae_of_all _ (fn i)) z4I.eventuallyLE) _
 set a0:ℝ:=32*M0^2;set B0:=6*(4*√(r:ℝ))^(2*N)*exp (16+256/kp+(4+6912/κ)*a0)*exp (-(kp*t^2/1280)*r)
 have cb i (hi:i∈ix):(∫x in B,fw i x)/Z^(2*n)≤B0:=by
  rcases i with ⟨J,K',s0⟩;simp only[ix,mem_product,mem_univ,and_true,Fs,z4E,true_and]at hi
  set bd:=q3t J K' s0;let sb (d:z40 q):=∑b,if d b∈bd then kp*t^2/320 else -(kp*t^2/320)
  have pw:(2*√(π*a))^(J.card+K'.card)≤(4*√(r:ℝ))^(2*N):=
   q1 (qt (by positivity) (by
    rw[show(4:ℝ)*√r=2*√(4*r) by
     rw[sqrt_mul qZ,(by norm_num:(4:ℝ)=2^2),q1E qe];ring]
    exact q7 (q1M (qi pi_le_four (q1 (q34 (qO q) k1) (q16 hqle)) ha.le qZ)) qe) _)
    (q1D (by linarith[one_le_sqrt.2 (z41.2 (by omega:1≤r))]) (by omega))
  dsimp only[fw];rw[q0I,q2P,q2O _ fun s _=>q2h _ fun d _=>(ei J K' bd s d).const_mul _,q2g]
  refine q1 (q7 (qu fun s _=>?_) (by positivity)) (qh (z4a q B0))
  rw[q2O _ fun d _=>(ei J K' bd s d).const_mul _,q2g];simp_rw[q0I,q2P]
  set C:=3*(4*√(r:ℝ))^(2*N)*exp (16+256/kp)
  have p0' (M:z4K n) U V x:0≤z4p M a t U V x:=q0 (q0g fun _ _=>z4k (fun _=>qg _) _) (qg _)
  refine q1 (qu (g:=fun d=>z4W S d*(C*(exp (sb d)*z4f q S r M0 d))) fun d hd=>q7 ?_ (z4P S d)) ?_
  · obtain⟨db,dw⟩:=z4E.1 hd;obtain⟨_,ko,ks⟩:=q4U (S:=S) (n:=n) hq d s
    let Kp:=q2w (· ∉ J) (· ∉ K') (q1O q n d s)
    obtain⟨po,ph⟩:=q6O (· ∉ J) (· ∉ K') (by linarith) (ko hh0 hM0 hM0_le dw)
    obtain⟨fi,fb⟩:=z4h hq hM0 k0 hn n4 Z0 Zr po (q1 ph (ks db)) (h:=fun _=>1) z4C (fun _=>qa) fun
     _=>le_rfl
    have fe':z4p Kp a t ∅ ∅ = fun x=>exp (-a*q0e Kp x.1 x.2)*(exp (8/3*a*z44 x)*if(∀j,|x.1 j|≤ t)∧
     ∀k,|x.2 k|≤ t then 1 else 0)
    :=funext fun x=>by simp[z4w,q0e,q00,mul_assoc]
    simp only[q1X.2,one_rpow,mul_one]at fi fb;rw[←fe']at fi fb
    obtain⟨gi,gb⟩:=q6A J K' ha t0 at' (fun j m _=>by simp[Kp,q2w,m])
     (fun _ k m=>by simp[Kp,q2w,m]) fi
    have m1:(∫x in B,fe J K' bd s d x)≤3*exp (sb d)*∫x in B,z4p Kp a t J K' x:=
     q1 (q23 (ei J K' bd s d) (gi.const_mul (exp (2*q*ep*R)*exp (sb d))) z45 fun x _=>by
      dsimp[fe];by_cases hc:x∈cl J K'
      · rw[z4i hc,z4w,
         if_pos (by exact hc),mul_one,←q00,
         ←q00];refine qh (congr_arg exp ?_)
        have ds:∑b,kp/2*(2*qy (s ⟨b.1/2,qV b⟩)*∑j,∑k,
         if(j∉J∧k∉K')∧(j.1:ℤ)-k.1=d b then x.1 j*x.2 k else 0) =
         2*a*z4D x.1 (Kp *ᵥ x.2):=by
         simp only[a,dotProduct,Matrix.mulVec,Kp,q2w,q1O,Matrix.of_apply,z4U]
         rw[sum_comm];refine(qF fun _ _=>sum_comm).trans (qF fun j _=>qF fun k _=>?_)
         by_cases jk:j∉J∧k∉K'
         · rw[if_pos jk];simp_rw[and_iff_right jk,sum_mul,z4U];have:=(qM hq).ne'
           exact qF fun _ _=>by split_ifs <;> [field_simp;simp]
         · simp[jk]
        dsimp[q2r,a];simp only[mul_add,q2M,sum_sub_distrib,ds,q0Q,
         Nat.cast_mul,z4Q];ring
      · rw[Set.indicator_of_notMem hc];exact q0 (by positivity) (p0' _ _ _ _))
     (by rw[q0I];exact ql (ql e3 (qg _)) (q3i z45 fun x _=>p0' _ _ _ x))
    have p':=q07 (q1 m1 (q7 (q1 gb (ql pw (q33 (p0' _ _ _)))) (by positivity))) (qj Z0.le (2*n))
    rw[q2P,q2P]at p'
    exact q1 p' (q1 (q7 (q7 (q1 fb (ql (qS (z4R (q07 (by norm_num:(128:ℝ)≤256) k0.le) 16))
      (z4y q S r M0 d))) (by positivity)) (by positivity))
     (qh (by dsimp only[C];ring)))
  · simp_rw[mul_left_comm _ C,←z4U]
    exact q1 (q7 (q6I hκ0 hq hS q4 hqle hSr_lo k0 k1 t0 th hM0 rfl r1 r2' NS tl
     (by cases s0;exacts [card_image_le.trans hi.2,card_image_le.trans hi.1])) (by positivity))
     (qh (by dsimp[B0,C];rw[q00 (16+256/kp)];ring))
 have wt:(∑i∈ix,(∫x in B,fw i x)/Z^(2*n))≤z48 r:=by
  refine q1 (qu fun i hi=>cb i hi) (q1 ?_ fn')
  simp only[ix,sum_const,card_product,card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,
   Nat.cast_mul,Nat.cast_add]
  refine q1 (ql (q1 (qh (by ring:_=1*((Fs.card:ℝ)^2*(2*n))))
   (qi (z41.2 (by omega)) (qi (qt (qO _) Fc 2) (q7 (q16 (by omega:n≤r+1)) qe)
    (q0 qe (qO n)) (by positivity)) (by positivity) (qO L))) (by positivity))
   (by dsimp[B0,a0,N,am,L];push_cast;exact qh (by ring))
 have f0:=q07 sp (qj Z0.le (2*n));rw[add_div,q2g]at f0
 have b1:=bb R2;dsimp[B,z48]at f0 b1 wt;linarith
private theorem z5i : ∀{p:ℝ},0≤p→p≤1→|1-2*p|≤1∧(1-2*p)^2≤1:=by
 intro p h0 h1;have h:|1-2*p|≤1:=q1m ⟨by linarith,by linarith⟩;exact⟨h,qP (1-2*p)▸q1K (qo _) h⟩
private theorem z52 : ∀{a b c d:ℝ},|a|≤c→|b|≤d→|a*b|≤c*d:=by
 intro a b c d h1 h2;exact q5e (qz a b) (qi h1 h2 (qo _) (q1 (qo a) h1))
private theorem z5d : ∀{a b:ℝ},|a|≤b→|2*a|≤2*b:=by
 intro a b h;rw[qz,q0y qx];exact q7 h qe
private theorem z5a : ∀{x y a b u v:ℝ},|a|≤u→|b|≤v→x=a+b→u+v≤y→|x|≤y:=by
 intro x y a b u v ha hb h hs;exact h▸q1 (q0N a b) (q1 (q0f ha hb) hs)
private theorem z5c : ∀{x:ℂ}{y:ℝ}{a b c:ℂ}{u v w:ℝ},‖a‖≤u→‖b‖≤v→‖c‖≤w→x=a+b+c→u+v+w≤y→‖x‖≤y:=by
 intro x y a b c u v w ha hb hc h hs
 exact h▸q1 (q1r _ _) (q1 (q0f (q1 (q1r _ _) (q0f ha hb)) hc) hs)
private theorem z5n : ∀(x:ℂ),0≤‖x‖:=by
 intro x;exact norm_nonneg x
private theorem z5w : ∀(x:ℂ),‖x‖≤|x.re|+|x.im|:=by
 intro x;exact Complex.norm_le_abs_re_add_abs_im x
private noncomputable def z5v {S : ℕ} (f : Fin S → Fin S → ℝ) : ℝ:=(∑ a,∑ b,f a b)/S^2
private theorem z5u : ∀{S:ℕ},(0:ℝ)<S→∀(c d:ℝ) (f:Fin S→Fin S→ℝ),z5v (fun a b=>c*f a b+d)=c*z5v
    f+d:=by
 intro S h c d f;simp only[z5v,q2M,←mul_sum,q0Q];field_simp
private def z5o {S n : ℕ} {α : Type*} [Zero α] (f : Fin n → Fin n → α) (a b : Fin S)
 (j : Fin n) : α :=
 if h:b.1≤a.1+j.1∧a.1+j.1<b.1+n then f j ⟨a.1+j.1-b.1,qD h⟩ else 0
private theorem z5p : ∀{S n:ℕ}{α:Type*}[CommMonoid α](g:Fin n→Fin n→α) (a b:Fin S),(∏ j:Fin n,if
 h:b.1≤a.1+j.1∧a.1+j.1<b.1+n then g j ⟨a.1+j.1-b.1,qD h⟩ else 1)=∏ k:Fin n,if
 h:a.1≤b.1+k.1∧b.1+k.1<a.1+n then g ⟨b.1+k.1-a.1,qD h⟩ k else 1:=by
 intro S n α _ g a b
 have e (x y:Fin S) (f:Fin n→Fin n→α) (j:Fin n) : (if h:y.1≤x.1+j.1∧x.1+j.1<y.1+n then f j
  ⟨x.1+j.1-y.1,qD h⟩ else 1) =
  ∏ k:Fin n,if x.1+j.1=y.1+k.1 then f j k else 1:=by
  split_ifs with h
  · rw[prod_eq_single ⟨x.1+j.1-y.1,qD h⟩ (fun _ _ h'=>if_neg fun _ => h' (Fin.ext
    (by dsimp only;omega))) fun h'=>(h' (mem_univ _)).elim,
    if_pos (by dsimp only;omega)]
  · exact(prod_eq_one fun k _=>if_neg (by have:=k.2;omega)).symm
 simp_rw[e a b g,e b a fun k j=>g j k,eq_comm (a:=b.1+_)];exact prod_comm
private theorem z5s : ∀{S n:ℕ}(u:Fin n→ℝ) (a b:Fin S),∑ j,z5o (fun _ k=>u k^2) a b j≤∑ k,u k^2:=by
 intro S n u a b
 have h:=congrArg Multiplicative.toAdd (z5p (fun _ k=>Multiplicative.ofAdd (u k^2)) a b)
 simp only[toAdd_prod] at h
 exact q5e ((qF fun _ _=>by dsimp only[z5o];split_ifs <;> rfl).trans h) (qu fun _
  _=>by split_ifs <;> [exact le_rfl;exact q5 _])
private theorem q72 : ∀{S n:ℕ},(∀ F:ℤ→ℝ,z5v (S:=S) (fun a b=>F (b.1-a.1))=∑ d∈qd S,q8 S d*F d)∧(∀
 H:Fin n→Fin n→ℝ,z5v (S:=S) (fun a b=>∑ j,z5o H a b j)=∑ j,∑ k,q8 S (j.1-k.1)*H j k):=by
 intro S n;have f (F:ℤ→ℝ):z5v (S:=S) (fun a b=>F (b.1-a.1))=∑ d∈qd S,q8 S d*F d:=by
  rw[z5v,←Fintype.sum_prod_type',←sum_fiberwise_of_maps_to (g:=fun p:Fin S × Fin S=>(p.2.1:ℤ)-p.1.1)
   (fun p _=>(mem_Icc.2 (by have:=p.1.2;have:=p.2.2;omega):_∈qd S)),q2g]
  exact qF fun _ _=>by
   rw[qF fun _ h=>by rw[(mem_filter.1 h).2],sum_const,nsmul_eq_mul,q4v,q3r]
 refine⟨f,fun H => ?_⟩
 have o (a b:Fin S) (j:Fin n) : z5o H a b j=∑ k:Fin n,if(b.1:ℤ)-a.1=j.1-k.1 then H j k else 0:=by
  dsimp only[z5o];split_ifs with h
  · rw[sum_eq_single ⟨a.1+j.1-b.1,qD h⟩ (fun _ _ h'=>if_neg fun _ => h' (Fin.ext
    (by dsimp only;omega))) fun h'=>(h' (mem_univ _)).elim,
    if_pos (by dsimp only;omega)]
  · exact(sum_eq_zero fun k _=>if_neg (by have:=k.2;omega)).symm
 simp_rw[o];rw[f fun d=>∑ j,∑ k,if d=(j.1:ℤ)-k.1 then H j k else 0]
 simp_rw[mul_sum,mul_ite,mul_zero];rw[sum_comm]
 refine(qF fun _ _=>sum_comm).trans (qF fun j _=>qF fun k _ => ?_)
 rw[sum_ite_eq'];split_ifs with m;· rfl
 rw[←q3r,filter_eq_empty_iff.2 fun p _ _ => m (mem_Icc.2
  (by have:=p.1.2;have:=p.2.2;omega))];norm_num
private noncomputable def z5h (p : ℝ) (q S n : ℕ) (x : Fin (S + n)) : ℝ :=qG p
 (2*((1-2*p)/(4*p*(1-p)*q)*qw S n x.1))
private noncomputable def q1p {S n : ℕ} (p : ℝ) (ρ : Fin (S + n) → ℝ) (v : Fin n → ℝ)
 (a : Fin S) (j : Fin n) : ℂ:= -2*Complex.I*(ρ ⟨a.1+j.1,qv a j⟩-p:ℝ)*qs p (v j)
private noncomputable def q0c {S n : ℕ} (p : ℝ) (ρ : Fin (S + n) → ℝ) (v : Fin n → ℝ)
 (a : Fin S) : ℂ:= -∑ j,q1p p ρ v a j
private noncomputable def q0A {S n : ℕ} (ρ : Fin (S + n) → ℝ) (t u : Fin n → ℝ) (a b : Fin S)
 (j : Fin n) : ℂ :=
 let x:=ρ ⟨a.1+j.1,qv a j⟩
 z5o (fun i k=>((4*x*(1-x):ℝ):ℂ)*qs x (t i)*qs x (u k)) a b j
private noncomputable def q01 {S n : ℕ} (ρ : Fin (S + n) → ℝ) (t u : Fin n → ℝ)
 (a b : Fin S) : ℂ:= -∑ j,q0A ρ t u a b j
private noncomputable def q1n {S n : ℕ} (ρ : Fin (S + n) → ℝ) (t u : Fin n → ℝ)
 (a b : Fin S) : ℂ:=∑ j,q0A ρ t u a b j^2
private noncomputable def q2l {S n : ℕ} (p : ℝ) (ρ : Fin (S + n) → ℝ) (t u : Fin n → ℝ)
 (a b : Fin S) : ℂ :=
 (∏ j,(1-q1p p ρ t a j))*(∏ k,(1-q1p p ρ u b k))*∏ j,(1-q0A ρ t u a b j)
private noncomputable def q1q {S n : ℕ} (p : ℝ) (ρ : Fin (S + n) → ℝ) (t u : Fin n → ℝ) : ℂ :=(∑ a,∑
 b,q2l p ρ t u a b)/((S:ℝ)^2:ℂ)
private theorem q55 : ∀{S n:ℕ}(u:Fin n→ℝ) (a b:Fin S) (j:Fin n),qc n u (j.1-(b.1-a.1))=z5o (fun _
    k=>u
 k) a b j:=by
 intro S n u a b j
 by_cases h:b.1≤a.1+j.1∧a.1+j.1<b.1+n
 · rw[qc,z5o,dif_pos (by omega),dif_pos h];exact congrArg u (Fin.ext (by dsimp only;omega))
 · rw[qc,z5o,dif_neg (by omega),dif_neg h]
private theorem q4Z : ∀{S:ℕ},(0:ℝ)<S→∀(g:Fin S→Fin S→ℂ){B:ℝ},(∀ a b,‖g a b‖≤B)→‖(∑ a,∑ b,g a
 b)/((S:ℝ)^2:ℂ)‖≤B:=by
 intro S hS g B hg;rw[q3c,q3X,Complex.norm_real,norm_of_nonneg hS.le,q0L (qQ hS)]
 exact q2C (q1 (q2K _ _) (qu fun a _=>q1 (q2K _ _) (qu fun b _=>hg a b))) (by rw[q0Q,q0Q];ring)
private theorem q5H : ∀{S:ℕ},(0:ℝ)<S→∀(g f:Fin S→Fin S→ℝ){A E B:ℝ},z5v f=A→(∀ a b,|g a b-f a
 b|≤E)→|A|≤B→|z5v g|≤E+B:=by
 intro S hS g f A E B h0 he ha
 refine z5a (a:=z5v fun a b=>g a b-f a b) ?_ ha (by simp only[z5v,←h0,←add_div,←q2M,sub_add_cancel])
  le_rfl
 rw[z5v,q2A,q0y (qQ hS),q0L (qQ hS)]
 exact q2C (q1 (q2J _ _) (qu fun a _=>q1 (q2J _ _) (qu fun b _=>he a b))) (by rw[q0Q,q0Q];ring)
private theorem q57 : ∀{p r k u w K:ℝ},0<p→p<1→0<r→ r<1→0≤k→k≤1→
 K≤1/6→|r-p|≤K^2→|4*r*(1-r)-k|≤3*K^2→|u|≤K→|w|≤K→
 let d:=(4*r*(1-r));let c:ℂ:=(d*qs r u*qs r w);let m:=(|u| *
 |w|);‖c‖≤9*m∧‖c‖≤1/2∧|c.re-k*(u*w)|≤16*K^2*m∧|c.im-k*(1-2*p)*(u*w^2+u^2*w)|≤26*K^3*m∧
 |2*d*(qs r u).im*(qs r
 w).im-2*k*(1-2*p)^2*(u^2*w^2)|≤26*K^4*u^2∧|c.im|≤8*K*m∧
 k^2*(u^2*w^2)-160*K^4*u^2≤(c^2).re:=by
 intro p r k u w K p0 p1 r0 r1 k0 k1 K6 rd kd uK wK d c m;have hK:=q1 (qo u) uK
 have c1:|d|≤1:=q5e (q0u (q0 (q0 qZ r0.le) (q2c r1).le)) (q24 r)
 have ka:|k|≤1:=q5e (q0u k0) k1;obtain⟨s1,sq1⟩:=z5i r0.le r1.le
 have r2:|-2*(r-p)|≤2*K^2:=by rw[q4z,q1v];exact z5d rd
 have hm {x:ℝ}(hx:|x|≤K):x^2≤K^2∧|(qs r x).im|≤2*K * |x| ∧ |(qs r x).re-x|≤3*K^2 * |x|∧|(qs r
  x).im|≤|x|:=by
  obtain⟨a,_,_,b,_⟩:=q3n r0.le r1.le (q1 hx (q1 K6 q5Z));have x2:x^2≤K^2:=qP x▸qt (qo _) hx 2
  exact⟨x2,q1 b (by rw[←qP,sq,q0j];exact q7 (ql hx (qo _)) qe),q1 a
   (by rw[pow_succ,qP,q0j];exact q7 (ql x2 (qo _)) q10),
   q1 b (by rw[←qP,sq];linarith[ql (q1 hx K6) (qo x),qo x])⟩
 obtain⟨_,ui,ur2,_,un⟩:=q3n r0.le r1.le (q1 uK (q1 K6 q5Z))
 obtain⟨_,wi,wr2,wi2,wn⟩:=q3n r0.le r1.le (q1 wK (q1 K6 q5Z))
 obtain⟨u2,uiK,urK,ui1⟩:=hm uK;obtain⟨w2,wiK,wrK,wi1⟩:=hm wK;have cn:‖c‖≤9*m:=by
  simp only[c,q32,Complex.norm_real,Real.norm_eq_abs]
  exact q2C (qi (qi c1 un (z5n _) qa) wn (z5n _) (q0 qa (q0 q10 (qo _)))) (by ring)
 have re0:c.re=d*((qs r u).re*(qs r w).re-(qs r u).im*(qs r w).im):=by
  dsimp only[c];rw[mul_assoc,Complex.re_ofReal_mul,Complex.mul_re]
 have im0:c.im=d*((qs r u).re*(qs r w).im+(qs r u).im*(qs r w).re):=by
  dsimp only[c];rw[mul_assoc,Complex.im_ofReal_mul,Complex.mul_im]
 have cr:|c.re-k*(u*w)|≤16*K^2*m:=z5a (z52 kd (qz u w).le)
  (z52 c1 (z5a (x:=(qs r u).re*(qs r w).re-(qs r u).im*(qs r w).im-u*w) (z5a (z52 urK wr2) (z52
   (le_refl |u|) wrK) rfl le_rfl)
   (q5e (q1v _) (z52 uiK wiK)) (by ring) le_rfl))
  (by rw[re0];dsimp only[d];ring) (qh (by dsimp only[m];ring))
 have hg {x y:ℝ}(hr:|(qs r x).re-x|≤3*K^2 * |x|) (hi:|(qs r y).im-(1-2*r)*y^2|≤2*y^4) (iK:|(qs r
  y).im|≤2*K * |y|) (y2:y^2≤K^2) (yK:|y|≤K) :
  |(qs r x).re*(qs r y).im-(1-2*r)*(x*y^2)|≤8*K^3*(|x| * |y|) :=
  z5a (z52 hr iK) (z52 (le_refl |x|) (q1 hi (q7 (by
   rw[show y^4=y^2*(|y| * |y|) by rw[←sq |y|,qP];ring]
   exact q2C (qi y2 (ql yK (qo _)) (q0 (qo _) (qo _)) (q5 K)) (by ring) : y^4≤K^3 * |y|) qe)))
    (by ring) (qh (by ring))
 have p2 {x:ℝ}(hx:|x|≤K):|x^2|≤K * |x|:=by rw[abs_pow,sq];exact ql hx (qo x)
 have ci:|c.im|≤8*K*m:=by
  rw[im0];exact q2C (z52 c1 (z5a (z52 ur2 wiK) (z52 uiK wr2) rfl le_rfl)) (by dsimp only[m];ring)
 have m1:u^2*w^2≤K^4:=q2C (qi u2 w2 (q5 _) (q5 _)) (by ring)
 have m2:w^4≤K^4 :=q2C (q5e (show w^4=(w^2)^2 by ring) (qt (q5 _) w2 2)) (by ring)
 have uw:u^4*w^2=u^2*w^2*u^2:=by ring
 refine⟨cn,q1 cn (by linarith[qi (q1 uK K6) (q1 wK K6) (qo _) (by norm_num)]),cr,
  z5a (z52 (z5a (x:=d*(1-2*r)-k*(1-2*p)) (z52 kd s1) (z52 ka r2) (by dsimp only[d];ring) le_rfl)
   (z5a (z52 (le_refl |u|) (p2 wK)) (z52 (p2 uK) (le_refl |w|)) rfl le_rfl))
   (z52 c1 (z5a (hg urK wi wiK w2 wK) (hg wrK ui uiK u2 uK) rfl le_rfl))
   (by rw[im0];dsimp only[d];ring) (qh (by dsimp only[m];ring)),
  z5a (z52 (z5d (z5a (x:=d*(1-2*r)^2-k*(1-2*p)^2) (y:=7*K^2) (z52 kd (q5e (q0u (q5 (1-2*r))) sq1))
   (z52 (z52 ka (z5a s1 (z5i p0.le p1.le).1 rfl le_rfl)) r2)
   (by dsimp only[d];ring) (qh (by ring))))
   (q5e (q0u (q0 (q5 u) (q5 w))) (q7 w2 (q5 u))))
   (z52 (z5d c1) (z5a (x:=(qs r u).im*(qs r w).im-(1-2*r)^2*(u^2*w^2)) (y:=6*K^4*u^2) (z52 ui wi2)
    (z52 (z52 s1 (q0u (q5 u)).le) wi) (by ring)
    (by linarith[uw,ql m1 (q5 u),ql m2 (q5 u)])))
   (by ring) (qh (by ring)),ci,?_⟩
 have r5:|c.re|≤5*m:=by
  rw[re0];exact q2C (z52 c1 (z5a (z52 ur2 wr2) (q5e (q1v _) (z52 ui1 wi1)) (sub_eq_add_neg _ _)
   le_rfl)) (by dsimp only[m];ring)
 have m4:K^2*m^2≤K^4*u^2:=by
  dsimp only[m];rw[q0h,qP,qP];exact q2C (q7 (q7 w2 (q5 u)) (q5 K)) (by ring)
 have df:|c.re^2-(k*(u*w))^2|≤96*K^4*u^2:=by
  rw[show c.re^2-(k*(u*w))^2=(c.re-k*(u*w))*(c.re+k*(u*w)) by ring]
  refine q1 (z52 cr (z5a r5 (z52 ka (qz u w).le) rfl le_rfl)) ?_
  linarith[show 16*K^2*m*(5*m+1*(|u| * |w|))=96*(K^2*m^2) by
   dsimp only[m];ring]
 rw[sq c,Complex.mul_re];linarith[(q2p df).1,qP c.im▸qt (qo _) ci 2,m4]
private def z5E (q n : ℕ) (k R K ε e : ℝ) : Prop :=0<K∧K≤ε∧1000000*ε≤1∧1000000*ε^2≤e/√q∧
 1000000*ε^3≤e/q ∧
 1/(q:ℝ)≤K^2∧1/(k*q)≤K^2∧(n:ℝ)/(k*q)^2≤ε^2 ∧
 ∀ m:ℕ,R*K^(m+1)≤ε^(m+1)
private theorem z5b : ∀{R K ε s:ℝ},(∀ m,R*K^(m+1)≤ε^(m+1))→0<K→s≤R→∀(m:ℕ),K^(m+1)*s≤ε^(m+1):=by
 intro R K ε s h hK hs m;rw[mul_comm];exact q1 (ql hs (q0P hK _).le) (h m)
private theorem z54 : ∀{q n:ℕ}{k R K ε e s:ℝ},z5E q n k R K ε e→s≤R→K^4*s≤ε^3:=by
 intro q n k R K ε e s E hs
 exact q1 (z5b E.2.2.2.2.2.2.2.2 E.1 hs 3)
  (by rw[pow_succ];exact q34 (qj (q1 E.1.le E.2.1) 3) (by linarith[E.2.2.1]))
private theorem z5f : ∀{p:ℝ},0<p→p<1→∀{q S n:ℕ}{k R K ε e:ℝ}{ρ:Fin (S+n)→ℝ},0<q→0<S→0<e→z5E q n k R
    K
 ε e→(∀ x,|ρ x-p-(1-2*p)/(2*q)*qw S n x.1|≤1/(2*k^2*q^2))→(∀ x,|ρ x-p|≤1/(k*q))→∀(v:Fin
 n→ℝ),(∀ i,|v i|≤K)→∑ i,v i^2≤R→(∀ a:Fin S,|∑ i,qw S n (a.1+i.1)*v i|/q≤ε^2)→∀(a:Fin S),(∀
 i,‖q1p p ρ v a i‖≤1/2)∧(∑ i,‖q1p p ρ v a i‖^2≤e/(200*q))∧(∑ i,‖q1p p ρ v a
 i‖^3≤e/(400*q))∧|(q0c p ρ v a).re - -((1-2*p)^2/q)*∑ i,qw S n (a.1+i.1)*v i^2|≤e/(4*q)∧‖q0c
 p ρ v a‖≤8*ε^2∧‖q0c p ρ v a‖≤e/(10*√q):=by
 intro p p0 p1 q S n k R K ε e ρ hq hS e0 hE ra rl v vK vR v8 a
 have s4:=z54 hE vR;obtain⟨K0,Kε,ε1,ε2,ε3,h1q,hδ,hnq,RK⟩:=hE
 have p2:=(z5i p0.le p1.le).1;have hq0:=qM hq;have ε0:=K0.trans_le Kε;have K6:K≤1/6:=by linarith
 have v2 (i):|v i|≤1/2:=q1 (vK i) (q1 K6 q5Z)
 have d2 (x):(1/(k*q))^2≤K^4 :=q2C (qt (q1 (qo _) (rl x)) hδ 2) (by ring)
 have dl (x):|ρ x-p|≤K^2:=q1 (rl x) hδ;have n1 (i):‖q1p p ρ v a i‖≤6*K^2 * |v i|:=by
  simp only[q1p,q32,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,
   Real.norm_eq_abs]
  exact q2C (qi (q7 (dl _) qe) (q3n p0.le p1.le (v2 i)).2.2.2.2 (z5n _) (q0 qe (q5 K))) (by
   ring)
 have hh (i):‖q1p p ρ v a i‖≤1/2:=q1 (n1 i) (q1 (q7 (vK i) (q0 q1o (q5 K)))
  (by rw[q0j,←pow_succ];linarith[qt K0.le K6 3]))
 have h2:∑ i,‖q1p p ρ v a i‖^2≤e/q/200 :=q1 (qu fun i _=>q2C (qt (z5n _) (n1 i) 2) (show _=36*(K^4*v
  i^2) by rw[q0h,qP];ring))
  (by rw[←mul_sum,←mul_sum];linarith only[s4,ε3,qj ε0.le 3])
 have ri:(q0c p ρ v a).re=∑ i,-(2*(ρ ⟨a.1+i.1,qv a i⟩-p)*(qs p (v i)).im) ∧(q0c p ρ v a).im=∑ i,2*(ρ
  ⟨a.1+i.1,qv a i⟩-p)*(qs p (v i)).re:=by
  simp only[q0c,q1p,Complex.neg_re,Complex.neg_im,Complex.re_sum,Complex.im_sum, ←sum_neg_distrib,
   Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat,
   Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  exact⟨qF fun _ _=>by ring,qF fun _ _=>by ring⟩
 have w1 (i:Fin n):|(1-2*p)*(1/q)*qw S n (a.1+i.1)|≤K^2:=by
  obtain⟨a0,a1⟩:=q25 hS n (a.1+i.1)
  exact q1 (z52 (z52 p2 (q5e (q0y (qH qK hq0)) h1q)) (q5e (q0u a0) a1)) (by linarith)
 have rb:|(q0c p ρ v a).re|≤4*ε^2:=by
  rw[ri.1];refine q1 (q1 (q2J _ _) (qu fun i _ => ?_))
   (by rw[←mul_sum,←mul_sum];exact q7 (z5b RK K0 vR 1) qZ)
  rw[q1v];exact q2C (z52 (z5d (dl _)) (q3n p0.le p1.le (v2 i)).2.2.2.1) (by ring)
 have ib:|(q0c p ρ v a).im|≤4*ε^2:=by
  rw[ri.2]
  refine z5a (a:=(1-2*p)*(1/q)*∑ i,qw S n (a.1+i.1)*v i) (b:=∑ i,(2*(ρ ⟨a.1+i.1,qv a i⟩-p)*(qs p (v
   i)).re - (1-2*p)*(1/q)*(qw S n (a.1+i.1)*v i)))
   (show _≤ε^2 by
    rw[q0j,one_div_mul_eq_div];exact q2C (z52 p2 (by rw[q2A,q0y hq0];exact v8 a)) (q1k _))
   (q1 (q1 (q2J _ _) (qu fun i _=>(by
    obtain⟨fr,_,fr2,_,_⟩:=q3n p0.le p1.le (v2 i)
    exact z5a (z52 (w1 i) (q1 fr (show _≤v i^2 by
     rw[pow_succ,qP];linarith only[ql (q1 (vK i) K6) (q5 (v i)),q5 (v i)])))
     (z52 (q2C (z5d (ra _)) (show _=(1/(k*q))^2 by ring)) (q1 fr2
      (by linarith only[q5 (1 - |v i|),qP (v i)]:_≤1+v i^2)))
     (by ring) (by
      rw[←one_div_pow,q35,mul_one,←add_assoc]
      exact q0f le_rfl (ql (d2 ⟨0,by omega⟩) (q5 (v i)))) :
    _≤K^2*v i^2+1/(k*q)^2+K^4*v i^2)))
    (show _≤3*ε^2 by
     have s2:K^2*∑ i,v i^2≤ε^2:=z5b RK K0 vR 1;rw[q2M,q2M,←mul_sum,←mul_sum,q0Q,mul_one_div]
     linarith only[hnq,s2,s4,show ε^3≤ε^2 by rw[pow_succ];exact q34 (q5 ε) (by linarith only[ε1])]))
   (by rw[mul_sum,←q2M];exact qF fun _ _=>by ring) (qh (by ring))
 have wn:=q1 (z5w _) (by linarith only[rb,ib]:_≤8*ε^2)
 have mc (c:ℝ):e/(c*q)=e/q/c:=by rw[mul_comm,q0T]
 refine⟨hh,mc 200▸h2,mc 400▸q1 (qu fun i _=>show _≤1/2*‖q1p p ρ v a i‖^2 by
  rw[pow_succ'];exact ql (hh i) (q5 _))
  (by rw[←mul_sum];linarith only[h2]),mc 4 ▸ ?_,wn,
  by rw[mul_comm (10:ℝ),←q0T];linarith only[wn,ε2,q5 ε]⟩
 rw[ri.1,mul_sum,←sum_sub_distrib]
 refine q1 (q1 (q2J _ _) (qu fun i _=>(?_:_≤4*(K^4*v i^2))))
  (by rw[←mul_sum,←mul_sum];linarith only[s4,ε3,qj ε0.le 3])
 obtain⟨_,fi,_,fi2,_⟩:=q3n p0.le p1.le (v2 i);have u2:v i^2≤K^2:=by rw[←qP];exact qt (qo _) (vK i) 2
 exact z5a (q5e (q1v _) (z52 (z5d (q1 (ra _) (show _≤K^4/2 by
  rw[show 1/(2*k^2*q^2)=(1/(k*q))^2/2 by ring]
  exact q07 (d2 ⟨0,by omega⟩) qe))) fi2))
  (q5e (q1v _) (z52 (w1 i) (q1 fi (show _≤2*(K^2*v i^2) by
   rw[show v i^4=v i^2*v i^2 by ring];exact q7 (ql u2 (q5 _)) qe))))
  (by ring) (qh (by ring))
private theorem z5g : ∀{p:ℝ},0<p→p<1→∀{q S n:ℕ}{k R K ε e:ℝ}{ρ:Fin (S+n)→ℝ}{t u:Fin
    n→ℝ},0<k→k≤1→0<e→
 z5E q n k R K ε e→(∀ x,0<ρ x∧ρ x<1)→(∀ x,|ρ x-p|≤1/(k*q))→(∀ x,|4*ρ x*(1-ρ
 x)-k|≤3/(k*q))→(∀ j,|t j|≤K)→(∀ i,|u i|≤K)→∑ j,t j^2≤R→(∀ d∈qd S,|∑ j,t j*qc n u
 (j.1-d)|≤ε)→(∀ a b:Fin S,∑ j,z5o (fun i l=>|t i| * |u l|) a b j≤R)→∀(a b:Fin S),let
 d:ℤ:=(b.1-a.1);let X:=(∑ j,t j*qc n u (j.1-d));(∀ j,‖q0A ρ t u a b j‖≤1/2)∧(∑ j,‖q0A ρ t u a
 b j‖^2≤81*ε^2)∧(∑ j,‖q0A ρ t u a b j‖^3≤e/(400*q))∧|(q01 ρ t u a b).re - -k*X|≤16*ε^2∧|(q01
 ρ t u a b).im - -k*(1-2*p)*∑ j,z5o (fun i l=>t i*u l^2+t i^2*u l) a b j|≤e/(4*q)∧‖q01 ρ t u
 a b‖≤10*ε∧(q01 ρ t u a b^2/2-q1n ρ t u a b/2).re≤k^2/2*(X^2-∑ j,t j^2*qc n u
 (j.1-d)^2)+e/q:=by
 intro p p0 p1 q S n k R K ε e ρ t u k0 k1 e0 hE hm rl k2 tK uK tR c3 ol a b d X
 have t4:=z54 hE tR;obtain⟨K0,Kε,ε1,_,ε3,_,hδ,_,RK⟩:=hE
 have ε0:=K0.trans_le Kε;have eq0:=q9 e0.le (qO q)
 have pt (j) (h:b.1≤a.1+j.1∧a.1+j.1<b.1+n) :=
  let x:Fin (S+n):=⟨a.1+j.1,qv a j⟩
  q57 p0 p1 (hm x).1 (hm x).2 k0.le k1 (by linarith) (q1 (rl x) hδ) (q1 (k2 x)
   (by rw[div_eq_mul_one_div];linarith)) (tK j) (uK ⟨a.1+j.1-b.1,qD h⟩)
 have sm {c:ℝ}(hc:0≤c) (m:ℕ){f:Fin n→ℝ} (hf:∀ j,f j≤c*K^(m+1)*z5o (fun i l=>|t i| * |u l|) a b j) :
  ∑ j,f j≤c*ε^(m+1) :=
  q1 (qu fun j _=>hf j) (by rw[←mul_sum,q0j];exact q7 (z5b RK K0 (ol a b) m) hc)
 have r1:|(q01 ρ t u a b).re - -k*X|≤16*ε^2:=by
  simp only[q01,X,Complex.neg_re,Complex.re_sum,←sum_neg_distrib,mul_sum, ←sum_sub_distrib]
  exact q1 (q2J _ _) (sm q12 1 fun j=>by
   rw[q55];dsimp only[q0A,z5o];split_ifs with h
   · rw[←q1v];exact q5e (congrArg abs (by ring)) (pt j h).2.2.1
   · simp)
 have kX:|k*X|≤ε:=q2C (z52 (q5e (q0y k0) k1) (c3 d (mem_Icc.2 (by have:=a.2;have:=b.2;omega)))) (q1k
  _)
 have e1:16*ε^2≤ε:=by rw[sq,←q0j];exact q1w ε0.le (by linarith)
 refine⟨fun j=>by
  dsimp only[q0A,z5o];split_ifs with h
  · exact(pt j h).2.1
  · rw[norm_zero];norm_num,
  sm (qr 81) 1 fun j=>by
   dsimp only[q0A,z5o];split_ifs with h
   · exact q1 (qt (z5n _) (pt j h).1 2) (q5e (by ring) (ql (q7 (show |t j| * |u _|≤K^2
     by rw[sq];exact qi (tK j) (uK _) (qo _) K0.le)
     (qr 81)) (q0 (qo _) (qo _))))
   · simp only[norm_zero,mul_zero];norm_num,
  q1 (sm (qr 729) 2 fun j=>by
   dsimp only[q0A,z5o];split_ifs with h
   · exact q1 (qt (z5n _) (pt j h).1 3) (q5e (by ring) (ql (q7
     (show |t j|^2 * |u ⟨a.1+j.1-b.1,qD h⟩|^2≤K^3 from
      q2C (qi (show _≤K by rw[sq];exact q1 (q1w (qo _) (by linarith[tK j])) (tK j)) (qt (qo _) (uK
       _) 2) (q5 _) K0.le) (by ring)) (qr 729)) (q0 (qo _) (qo _))))
   · simp only[norm_zero,mul_zero];norm_num)
   (by rw[mul_comm (400:ℝ),←q0T];linarith),
  r1,by
   simp only[q01,Complex.neg_im,Complex.im_sum,←sum_neg_distrib,mul_sum,←sum_sub_distrib]
   refine q1 (q1 (q2J _ _) (sm (qr 26) 2 fun j => ?_)) (by rw[mul_comm (4:ℝ),←q0T];linarith)
   dsimp only[q0A,z5o];split_ifs with h
   · rw[←q1v];exact q5e (congrArg abs (by ring)) (pt j h).2.2.2.1
   · simp,
  q1 (z5w _) (q2C (q0f (z5a (q1 r1 e1) (by rwa[q4z,q1v]:|-k*X|≤ε) (sub_add_cancel _ _).symm le_rfl)
   (by
    rw[q01,Complex.neg_im,Complex.im_sum,q1v]
    exact q2C (q1 (q2J _ _) (sm q18 0 fun j=>by
     dsimp only[q0A,z5o];split_ifs with h
     · simpa only[zero_add,pow_one] using (pt j h).2.2.2.2.2.1
     · simp)) (by ring):_≤8*ε)) (by ring)),?_⟩
 set y:=(q01 ρ t u a b).re - -k*X
 have em:|y*(y-2*k*X)|≤48*ε^3:=q2C (z52 r1 (z5a (q1 r1 e1)
  (by rw[q1v,q0j];exact z5d kX:|-(2*k*X)|≤2*ε) (sub_eq_add_neg _ _) le_rfl)) (by ring)
 have s1:(q01 ρ t u a b^2).re≤k^2*X^2+e/q:=by
  rw[sq,Complex.mul_re];linarith[q5 (q01 ρ t u a b).im,(q2p em).2,show (q01 ρ t u a b).re*(q01 ρ t u
   a b).re=k^2*X^2+y*(y-2*k*X) by
    dsimp only[y];ring]
 have s:=qu fun j (_:j∈univ)=>(by
  rw[q55,←q0j 160];dsimp only[q0A,z5o];split_ifs with h
  · exact(pt j h).2.2.2.2.2.2
  · simp only[zero_pow (by omega:2≠0),mul_zero,Complex.zero_re,zero_sub,neg_nonpos]
    exact q0 (q0 q3w (qj K0.le 4)) (q5 (t j)) :
  k^2*(t j^2*qc n u (j.1-d)^2)-160*(K^4*t j^2)≤(q0A ρ t u a b j^2).re)
 rw[sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←Complex.re_sum,←q1n] at s
 rw[Complex.sub_re,Complex.div_ofNat_re,Complex.div_ofNat_re];linarith
private theorem z5t : ∀{q n:ℕ}{ε e:ℝ}{x y z:Fin n→ℂ},0<q→0<e→e≤1→0≤ε→1000000*ε≤1→1000000*ε^3≤e/q→
 e/q≤ε→(∀ i,‖x i‖≤1/2)∧(∑ i,‖x
 i‖^2≤e/(200*q))∧(∑ i,‖x i‖^3≤e/(400*q))∧‖-∑ i,x i‖≤8*ε^2→(∀ i,‖y i‖≤1/2)∧(∑ i,‖y
 i‖^2≤e/(200*q))∧(∑ i,‖y i‖^3≤e/(400*q))∧‖-∑ i,y i‖≤8*ε^2→(∀ i,‖z i‖≤1/2)∧(∑ i,‖z
 i‖^2≤81*ε^2)∧(∑ i,‖z i‖^3≤e/(400*q))∧‖-∑ i,z i‖≤10*ε→let s:=(-∑ i,z i);‖(∏ i,(1-x i))*(∏
 i,(1-y i))*(∏ i,(1-z i))-(1+ -∑ i,x i+ -∑ i,y i+s-(∑ i,z i^2)/2+s^2/2)‖≤e/q:=by
 intro q n ε e x y z hq e0 e1 ε0 ε1 ε3 qε hx hy hz s
 set d:=e/q/200;have dp:=q9 (q9 e0.le (qO q)) (qr 200)
 have d1:d≤1:=by dsimp only[d];linarith[q64 (q1 e1 (Nat.one_le_cast.2 hq)) (qO q)]
 have r2:e/(200*q)=d:=by dsimp only[d];ring
 have r4:e/(400*q)=d/2:=by dsimp only[d];ring
 have ge (w:Fin n→ℂ) (hw:(∀ i,‖w i‖≤1/2)∧∑ i,‖w i‖^3≤e/(400*q)) : ∃ E,∏ i,(1-w i)=Complex.exp (-(∑
  i,w i)-(∑ i,w i^2)/2)*(1+E)∧‖E‖≤d:=by
  obtain⟨E,h,b⟩:=q4G univ w (fun i _=>hw.1 i) (by linarith[hw.2]);exact⟨E,h,by linarith[hw.2]⟩
 obtain⟨A,hA,bA⟩:=ge x ⟨hx.1,hx.2.2.1⟩;obtain⟨B,hB,bB⟩:=ge y ⟨hy.1,hy.2.2.1⟩
 obtain⟨C,hC,bC⟩:=ge z ⟨hz.1,hz.2.2.1⟩;set a:ℂ:= -(∑ i,x i^2)/2-(∑ i,y i^2)/2
 set R:ℂ:= -∑ i,x i+ -∑ i,y i+a-(∑ i,z i^2)/2;set W:=s+R
 have ns (w:Fin n→ℂ):‖∑ i,w i^2‖≤∑ i,‖w i‖^2 :=q1 (q2K _ _) (qu fun _ _=>(q3X _ 2).le)
 have na:‖a‖≤d:=q1 (q5a _ _) (by
  simp only[q3c,norm_neg,Complex.norm_ofNat];linarith[ns x,ns y,hx.2.1,hy.2.1])
 have Rb:‖R‖≤57*ε^2+d:=z5c (q1 (q1r _ _) (q0f hx.2.2.2 hy.2.2.2)) na
  (by rw[norm_neg,q3c,Complex.norm_ofNat]
      linarith[q1 (ns z) hz.2.1,q5 ε]:‖-((∑ i,z i^2)/2)‖≤41*ε^2)
  (by dsimp only[R];ring) (qh (by ring))
 have Rs:‖R‖≤ε:=q1 Rb (by rw[sq,←q0j];dsimp only[d];linarith[ql (by linarith:57*ε≤1/2) ε0])
 have Wn:‖W‖≤11*ε:=q1 (q1r _ _) (by linarith[hz.2.2.2]);have W1:‖W‖≤1:=by linarith
 have mp {u v:ℂ}(hu:‖u‖≤d) (hv:‖v‖≤d):‖u*v‖≤d :=q5e (q32 u v) (q1 (qi hu hv (z5n _) dp) (q34 dp d1))
 rw[hA,hB,hC,show ∀ a b c u v w:ℂ,a*u*(b*v)*(c*w) =a*b*c*(u*v*w) from fun _ _ _ _ _
  _=>by ring,←Complex.exp_add,←Complex.exp_add,
  show -(∑ i,x i)-(∑ i,x i^2)/2+(-(∑ i,y i)-(∑ i,y i^2)/2) +(-(∑ i,z i)-(∑ i,z i^2)/2)=W
   by dsimp only[W,R,a,s];ring]
 have e7:‖(1+A)*(1+B)*(1+C)-1‖≤7*d :=
  z5c (q1 (q1r _ _) (q0f bA bB)) (q1 (q1r _ _) (q0f bC (mp bA bB))) (z5c (mp bA bC) (mp bB bC) (mp
   (mp bA bB) bC) rfl le_rfl) (by ring) (qh (by ring))
 exact z5c (show ‖Complex.exp W*((1+A)*(1+B)*(1+C)-1)‖≤21*d by
  rw[q32,Complex.norm_exp]
  exact q2C (qi (q1 (qS (q1 (Complex.re_le_norm W) W1)) q2k) e7 (z5n _) q10) (by ring))
  (q1 (q6h W1) (show _≤e/q/4 by
   exact q1 (qt (z5n _) Wn 3) (by rw[q0h];linarith[qj ε0 3])))
  (q1 (q1r a (R*(s+R/2))) (q0f na (q5e (q32 R (s+R/2)) (q1 (qi Rb (q1 (q1r s (R/2)) (show _≤11*ε
   by rw[q3c,Complex.norm_ofNat];linarith[hz.2.2.2])) (z5n _)
   (q0w (q0 (qr 57) (q5 ε)) dp)) (show _≤627*ε^3+d by
    rw[show (57*ε^2+d)*(11*ε)=627*ε^3+d*(11*ε) by ring]
    exact q0f le_rfl (q34 dp (by linarith)))))))
  (by dsimp only[W,R];ring) (by dsimp only[d];linarith[qj ε0 3])
private theorem z5k : ∀{p:ℝ},0<p→p<1→∀{q S n r:ℕ}{η R K ε:ℝ}{t u:Fin n→ℝ},0<q→0<S→4≤r→z5E q n
 (4*p*(1-p)) R K ε ((r:ℝ)^(-(1:ℝ)/8))→√(2/(4*p*(1-p)*η))*√(log r/q)≤K→24/(4*p*(1-p)*η)*√(log
 r/r)≤ε→√(8/(4*p*(1-p)*η))*√(log r)/q≤ε^2→8/(4*p*(1-p))^2≤q→(t,u)∈q0R q S n r (4*p*(1-p)) η
 R→let k:=4*p*(1-p);let ρ:=z5h p q S n;let e:ℝ:=(r:ℝ)^(-(1:ℝ)/8);let Λ:=((1-2*p)^2*q0t S
 n/(k*q));(q0Z S n ρ t u=((∏ j,qf p (t j))*∏ i,qf p (u i))*q1q p ρ t u)∧(∀ a b,‖q2l p ρ t u a
 b-(1+q0c p ρ t a+q0c p ρ u b+q01 ρ t u a b-q1n ρ t u a b/2+q01 ρ t u a b^2/2)‖≤e/q)∧|z5v
 (fun a b=>(q0c p ρ t a+q0c p ρ u b).re) - -(Λ/q)|≤3*(e/q)∧z5v (fun a b=>(q01 ρ t u a
 b^2/2-q1n ρ t u a b/2).re)≤2*(e/q)∧‖q1q p ρ t u-1‖≤9*e/√q:=by
 intro p p0 p1 q S n r η R K ε t u hq hS r4 hE LK L2 L3 qb hu k ρ e Λ;set c:=1/(2*(q:ℝ)*k)
 have k0:=qk (qk q0v p0) (q2c p1);have k1:=q24 p;have ka:=q5e (q0y k0) k1
 obtain⟨p21,p2q⟩:=z5i p0.le p1.le;have hq0:=qM hq;have S0:=qM hS;have e0:0<e:=q0Y (q30 r4) _
 have e1:e≤1:=rpow_le_one_of_one_le_of_nonpos (q5h r4) (by norm_num)
 have K0:=hE.1;have ε0:=K0.trans_le hE.2.1;have eq0:=q9 e0.le hq0.le
 obtain⟨hm,ra,rl,_,_,k2⟩:=q4e p0 p1 hq hS (n:=n) qb;obtain⟨avd,avj⟩:=q72 (S:=S) (n:=n)
 obtain⟨hR,ti,ui,c3,c4,c5,c6t,c6u,_,c8t,c8u,c9a,c9b⟩:=hu
 have tK (j):=q1 (ti j) LK;have uK (i):=q1 (ui i) LK
 have fc:q0Z S n ρ t u=((∏ j,qf p (t j))*∏ i,qf p (u i))*q1q p ρ t u:=by
  have K2:K≤1/2:=by linarith[hE.2.1,hE.2.2.1]
  have hg {v:Fin n→ℝ}(hv:∀ i,|v i|≤K) (a:Fin S) (i:Fin n) : qf (ρ ⟨a.1+i.1,qv a i⟩) (v i)=qf p (v
   i)*(1-q1p p ρ v a i):=by
   have z:=q49 p0.le p1.le (q1 (hv i) K2);rw[(div_eq_iff z).1 (q5S z),q1p];ring
  have hH (a b:Fin S) : q0k S n ρ t u a b=((∏ j,qf p (t j))*∏ i,qf p (u i))*q2l p ρ t u a b:=by
   have pk:(∏ j:Fin n,if h:b.1≤a.1+j.1∧a.1+j.1<b.1+n then qf (ρ ⟨a.1+j.1,qv a j⟩) (u ⟨a.1+j.1-b.1,qD
    h⟩) else 1) *
    (∏ i:Fin n,if a.1≤b.1+i.1∧b.1+i.1<a.1+n then 1 else qf (ρ ⟨b.1+i.1,qv b i⟩) (u i))=∏ i,qf (ρ
     ⟨b.1+i.1,qv b i⟩) (u i):=by
    rw[z5p (fun j i=>qf (ρ ⟨a.1+j.1,qv a j⟩) (u i)) a b,←prod_mul_distrib]
    exact prod_congr rfl fun i _=>by
     by_cases h:a.1≤b.1+i.1∧b.1+i.1<a.1+n
     · rw[dif_pos h,if_pos h,mul_one]
       exact congrArg (qf · (u i)) (congrArg ρ (Fin.ext (by dsimp only;omega)))
     · rw[dif_neg h,if_neg h,one_mul]
   have jo:(∏ j:Fin n,if b.1≤a.1+j.1∧a.1+j.1<b.1+n then 1 else qf (ρ ⟨a.1+j.1,qv a j⟩) (t j)) *
    (∏ j:Fin n,if h:b.1≤a.1+j.1∧a.1+j.1<b.1+n then qf (ρ ⟨a.1+j.1,qv a j⟩) (t j+u ⟨a.1+j.1-b.1,qD
     h⟩) else 1) =
    (∏ j,qf (ρ ⟨a.1+j.1,qv a j⟩) (t j)) *
    (∏ j:Fin n,if h:b.1≤a.1+j.1∧a.1+j.1<b.1+n then qf (ρ ⟨a.1+j.1,qv a j⟩) (u ⟨a.1+j.1-b.1,qD h⟩)
     else 1) *
    ∏ j,(1-q0A ρ t u a b j):=by
    simp only[←prod_mul_distrib];refine prod_congr rfl fun j _ => ?_
    dsimp only[q0A,z5o];split_ifs with h
    · have y:=hm ⟨a.1+j.1,qv a j⟩
      have nt:qf (ρ _) (t j)≠0:=q49 y.1.le y.2.le (q1 (tK j) K2)
      have nu:qf (ρ _) (u _)≠0:=q49 y.1.le y.2.le (q1 (uK ⟨a.1+j.1-b.1,qD h⟩) K2)
      rw[(div_eq_iff (mul_ne_zero nt nu)).1 (q78 nt nu)];ring
    · ring
   rw[q0k,mul_right_comm,jo,show ∀ a b c d:ℂ,a*b*c*d=a*(b*d)*c from fun _ _ _ _=>by ring,pk]
   simp_rw[hg tK,hg uK,prod_mul_distrib,q2l];ring
  simp only[q0Z,q1q,hH,←mul_sum,mul_div_assoc]
 have tR:∑ j,t j^2≤R:=q1 (le_add_of_nonneg_right (qL fun _ _=>q5 _)) hR
 have uR:∑ i,u i^2≤R:=q1 (le_add_of_nonneg_left (qL fun _ _=>q5 _)) hR
 have ol (a b:Fin S):∑ j,z5o (fun i l=>|t i| * |u l|) a b j≤R:=by
  have s:=qu fun j (_:j∈univ)=>(by
   dsimp only[z5o];split_ifs with h
   · linarith[q5 (|t j| - |u ⟨a.1+j.1-b.1,qD h⟩|),qP (t j),qP (u ⟨a.1+j.1-b.1,qD h⟩)]
   · positivity :
   z5o (fun i l=>|t i| * |u l|) a b j≤(t j^2+z5o (fun _ l=>u l^2) a b j)/2)
  rw[←sum_div,q2M] at s;linarith[z5s u a b]
 have zt:=z5f p0 p1 hq hS e0 hE ra rl t tK tR fun a=>q1 (q07 (c8t a) hq0.le) L3
 have zu:=z5f p0 p1 hq hS e0 hE ra rl u uK uR fun b=>q1 (q07 (c8u b) hq0.le) L3
 have zo:=z5g p0 p1 k0 k1 e0 hE hm rl k2 tK uK tR (fun d hd=>q1 (c3 d hd) L2) ol;have qε:e/q≤ε:=by
  rw[div_eq_mul_one_div];exact q1 (q1w (q1R hq0.le) e1) (q1 hE.2.2.2.2.2.1 (q1 (show K^2≤K
   by rw[sq];exact q34 K0.le (by linarith[hE.2.1,hE.2.2.1])) hE.2.1))
 have rm (a b):=z5t hq e0 e1 ε0.le hE.2.2.1 hE.2.2.2.2.1 qε ⟨(zt a).1,(zt a).2.1,(zt a).2.2.1,(zt
  a).2.2.2.2.1⟩
  ⟨(zu b).1,(zu b).2.1,(zu b).2.2.1,(zu b).2.2.2.2.1⟩
  ⟨(zo a b).1,(zo a b).2.1,(zo a b).2.2.1,(zo a b).2.2.2.2.2.1⟩
 have v1 (v:Fin n→ℝ) (hv:∀ a,|(q0c p ρ v a).re - -((1-2*p)^2/q)*∑ i,qw S n (a.1+i.1)*v i^2|≤e/(4*q))
  (h6:|∑ i,q1j S n i.1*(v i^2-c)|≤e) :
  |(∑ a,(q0c p ρ v a).re)/S - -(Λ/(2*q))|≤5/4*(e/q):=by
  refine z5a (a:=(∑ a:Fin S,((q0c p ρ v a).re - -((1-2*p)^2/q)*∑ i,qw S n (a.1+i.1)*v i^2))/S) (b:=
   -((1-2*p)^2/q)*∑ i,q1j S n i.1*(v i^2-c))
   (show _≤e/(4*q) by
    rw[q2A,q0y S0,q0L S0]
    exact q2C (q1 (q2J _ _) (qu fun a _=>hv a)) (by rw[q0Q,mul_comm]))
   (show _≤e/q by
    rw[q4z,q1v];exact q2C (z52 (q5e (q0u (q9 (q5 _) hq0.le)) (q07 p2q hq0.le)) h6) (by ring))
   ?_ (qh (by ring))
  have id:(∑ a:Fin S,-((1-2*p)^2/q)*∑ i,qw S n (a.1+i.1)*v i^2)/S - -(Λ/(2*q))= -((1-2*p)^2/q)*∑ i,
   q1j S n i.1*(v i^2-c):=by
   rw[←mul_sum,sum_comm,q2P,sum_div];simp_rw[←sum_mul,mul_div_right_comm]
   change _*∑ i,q1j S n i.1*v i^2-_=_
   simp only[mul_sub,sum_sub_distrib,←sum_mul,←(q4c hS n).1,Λ,c];field_simp
  rw[←id,sum_sub_distrib,sub_div];ring
 refine⟨fc,rm,z5a (v1 t (fun a=>(zt a).2.2.2.1) c6t) (v1 u (fun b=>(zu b).2.2.2.1) c6u)
  (by simp only[z5v,Complex.add_re,q2M,q0Q,←mul_sum];field_simp;ring) (by linarith),
  q1 (q07 (qu fun a _=>qu fun b _=>(zo a b).2.2.2.2.2.2) (q5 _)) (by
   let F (d:ℤ):=(∑ j,t j*qc n u (j.1-d))^2-∑ j,t j^2*qc n u (j.1-d)^2
   change z5v _≤_;rw[z5u S0,avd F]
   have hp (d:ℤ):F d=∑ j,∑ l,if j=l then 0 else t j*t l*(qc n u (j.1-d)*qc n u (l.1-d)):=by
    dsimp only[F];rw[sq,sum_mul];simp_rw[mul_sum];rw[←sum_sub_distrib];refine qF fun j _ => ?_
    rw[←sum_erase_add _ _ (mem_univ j),show t j*qc n u (j.1-d) *
     (t j*qc n u (j.1-d))=t j^2*qc n u (j.1-d)^2 by ring,
     add_sub_cancel_right,←sum_erase_add _ _ (mem_univ j),if_pos rfl,add_zero]
    exact qF fun _ h=>by rw[if_neg (ne_of_mem_erase h).symm];ring
   have of:∑ d∈qd S,q8 S d*F d=∑ j,∑ l,if j=l then 0 else t j*t l*∑ d∈qd S,q8 S d*qc n u (j.1-d)*qc
    n u (l.1-d):=by
    simp_rw[hp,mul_sum];rw[sum_comm]
    exact(qF fun _ _=>sum_comm).trans (qF fun _ _=>qF fun _ _=>by
     split_ifs <;> [simp;exact qF fun _ _=>by ring])
   have c5':k^2/2*∑ d∈qd S,q8 S d*F d≤e/q:=by
    rw[of];exact q1 (q7 (q2p c5).2 (q9 (q5 k) qe)) (q1w eq0 (by linarith[q1K k0.le k1 (n:=2)]))
   linarith),
  ?_⟩
 have eqs:e/q≤e/√q:=q1U e0.le (q17 hq0)
  (by simpa only[mul_self_sqrt hq0.le] using q2z (qA q) (one_le_sqrt.2 (Nat.one_le_cast.2
   hq)))
 have hε2:1000000*ε^2≤e/√q:=hE.2.2.2.1;have b4:‖(∑ a,∑ b,q01 ρ t u a b)/((S:ℝ)^2:ℂ)‖≤4*(e/√q):=by
  refine q1 (z5w _) ?_
  simp only[←Complex.ofReal_pow,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.re_sum,
   Complex.im_sum]
  have mz {w:ℝ}(H:Fin n→Fin n→ℝ):z5v (S:=S) (fun a b=>w*∑ j,z5o H a b j) =w*∑ j,∑ i,q8 S (j.1-i.1)*H
   j i:=by
   simpa only[add_zero,avj] using z5u S0 w 0 fun a b=>∑ j,z5o H a b j
  have br:=q5H S0 (fun a b=>(q01 ρ t u a b).re) (fun a b=> -k*∑ j,z5o (fun i l=>t i*u l) a b j) (mz
   _)
   (fun a b=>q5e (congrArg (fun x=>|(q01 ρ t u a b).re - -k*x|) (qF fun _
    _=>by rw[q55];dsimp only[z5o];split_ifs <;> simp)) (zo a b).2.2.2.1)
   (q2C (z52 (q5e (q1v _) ka) (by simpa only[q0j] using c4)) (q1k _))
  have c9:|∑ j,∑ i,q8 S (j.1-i.1)*(t j*u i^2+t j^2*u i)|≤2*(e/√q) :=z5a c9a c9b
   (by simp only[q35,q2M,←q0j]) (qh (by ring))
  have bi:=q5H S0 (fun a b=>(q01 ρ t u a b).im) (fun a b=> -k*(1-2*p)*∑ j,z5o (fun i l=>t i*u l^2+t
   i^2*u l) a b j)
   (mz (fun i l=>t i*u l^2+t i^2*u l)) (fun a b=>(zo a b).2.2.2.2.1)
   (q2C (z52 (z52 (q5e (q1v _) ka) p21) c9) (show _=2*(e/√q) by ring))
  have a1:16*ε^2≤e/√q/2:=(le_div_iff₀ qx).2 (q5e (by ring) (q1 (ql (by norm_num:(32:ℝ)≤1000000) (q5
   ε)) hε2))
  rw[mul_comm (4:ℝ),←q0T] at bi
  exact q1 (q0f br bi) (q1 (q0f (q0f a1 le_rfl) (q0f (q07 eqs qZ) le_rfl)) (q5e (by ring) (ql
   (by norm_num:(15/4:ℝ)≤4) (q9 e0.le (qA q)))))
 have o:(1:ℂ)=(∑ _:Fin S,∑ _:Fin S,(1:ℂ))/((S:ℝ)^2:ℂ):=by
  rw[eq_div_iff (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 S0.ne'))]
  simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];push_cast;ring
 refine z5c (q4Z S0 (fun a b=>q2l p ρ t u a b-(1+q0c p ρ t a+q0c p ρ u b +q01 ρ t u a b-q1n ρ t u a
  b/2+q01 ρ t u a b^2/2)) rm)
  (q4Z S0 (fun a b=>q0c p ρ t a+q0c p ρ u b) (B:=e/√q/5) fun a b=>q1 (q1r _ _) (q2C (q0f (zt
   a).2.2.2.2.2 (zu b).2.2.2.2.2) (by ring)))
  (q1 (q1r _ _) (q0f b4 (q4Z S0 (fun a b=>q01 ρ t u a b^2/2-q1n ρ t u a b/2) (B:=e/√q/2) fun a b=>q1
   (q5a _ _) (by
    simp only[q3c,q3X,Complex.norm_ofNat]
    have n1:‖q01 ρ t u a b‖^2≤100*ε^2 :=q2C (qt (z5n _) (zo a b).2.2.2.2.2.1 2) (by ring)
    have n3:‖q1n ρ t u a b‖≤81*ε^2 :=q1 (q1 (q2K _ _) (qu fun _ _=>(q3X _ 2).le)) (zo a b).2.1
    linarith only[n1,n3,hε2,q5 ε]))))
  (by conv_lhs=>rw[q1q];rhs;rw[o]
      rw[←sub_div,←add_div,←add_div,←add_div];simp only[←sum_sub_distrib,←sum_add_distrib]
      exact congrArg (· / ((S:ℝ)^2:ℂ)) (sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring))
  (by rw[q2P];linarith only[eqs,q9 e0.le (qA q)])
private theorem q7e : ∀{p:ℝ},0<p→p<1→∀{q S n r:ℕ}{η R:ℝ},0<q→0<S→4≤r→0<η→0<R→n≤r→(r:ℝ)/4≤q→q≤r→
 8/(4*p*(1-p))^2≤q→
 (let k:=4*p*(1-p);4*(R+2/(k*η)+(24/(k*η))^2+√(8/(k*η))+16/k^2+1)*(log
 r+1)≤(r:ℝ)^(1/20:ℝ))→1000000≤(r:ℝ)^(3/40:ℝ)→0<π*q11 q p→let k:=4*p*(1-p);(∫ x in(q6 n×ˢq6
 n)∩q0R q S n r k η R,q06 q S n (z5h p q S n) x.1 x.2)/(π*q11 q p)^(2*n)≤exp
 (-(3/2)*((1-2*p)^2*q0t S n/(k*q))+96*(r:ℝ)^(-(1:ℝ)/8)):=by
 intro p p0 p1 q S n r η R hq hS r4 hη R0 hn qr' ql' qb hD he hZ k
 set ρ:=z5h p q S n;set Λ:=(1-2*p)^2*q0t S n/(k*q)
 set e:ℝ:=(r:ℝ)^(-(1:ℝ)/8);set K:ℝ:=(r:ℝ)^(-(9/20:ℝ));set ε:ℝ:=(r:ℝ)^(-(2/5:ℝ))
 have k0:0<k:=qk (qk q0v p0) (q2c p1);have k1:=q24 p;have kη:=(qk k0 hη).le
 have hq0:=qM hq;have S0:=qM hS;have r0:=q30 r4;have r1:=q5h r4
 have l0:=log_nonneg r1;have e0:0<e:=q0Y r0 _
 have e1:e≤1:=rpow_le_one_of_one_le_of_nonpos r1 (by norm_num)
 have K0:0<K:=q0Y r0 _;have ε0:0<ε:=q0Y r0 _
 have rp {a b:ℝ}(ha:a≤(r:ℝ)^(1/20:ℝ)) (hb: -(19/20)≤b) : a/r≤(r:ℝ)^b :=q1 (q07 ha r0.le)
  (by rw[←rpow_sub_one r0.ne'];exact q1l r1 (by linarith))
 have d1:=q9 qe kη;have d2:=q5 (24/(k*η));have d3:=qA (8/(k*η));have d4:=q9 q12 (q5 k)
 have dr {a:ℝ}(a0:0≤a) (ha:a≤R+2/(k*η)+(24/(k*η))^2 +√(8/(k*η))+16/k^2+1) : 4*a≤(r:ℝ)^(1/20:ℝ)∧
  4*a*log r≤(r:ℝ)^(1/20:ℝ):=by
  have h:=q1 (ql (q7 ha qZ) (by linarith)) hD
  rw[q35,mul_one] at h;exact⟨by linarith[q0 a0 l0],by linarith⟩
 have h1q:1/(q:ℝ)≤4/r:=(div_le_div_iff₀ hq0 r0).2 (by linarith)
 have pw (a b:ℝ) (h:a*(2:ℕ)=b):((r:ℝ)^a)^2=(r:ℝ)^b:=by
  rw[←rpow_natCast,←q2j r0.le,h]
 have K2:K^2=(r:ℝ)^(-(9/10:ℝ)):=pw _ _ (by norm_num)
 have ε2:ε^2=(r:ℝ)^(-(4/5:ℝ)):=pw _ _ (by norm_num);have h1k:1/k≤16/k^2:=by
  rw[div_le_div_iff₀ k0 (qQ k0),sq];linarith[q34 k0.le k1]
 have hE:z5E q n k R K ε e:=⟨K0,q1l r1 (by norm_num),
  q2C (ql (q1 he (q1l r1 (by norm_num:(3/40:ℝ)≤2/5))) ε0.le)
   (by rw[←q42 r0,add_neg_cancel,rpow_zero]),
  q1 (ql (q1 he (q1l r1 (by norm_num:(3/40:ℝ)≤7/40))) (q5 ε)) (by
   rw[ε2,←q42 r0,show (7/40:ℝ)+ -(4/5)= -1/8-1/2 by
    norm_num,
    rpow_sub r0,←sqrt_eq_rpow]
   exact q1U e0.le (q17 hq0) (q1M (q16 ql'))),
  q1 (ql he (qj ε0.le 3)) (by
   rw[←rpow_natCast ε,←q2j r0.le,←q42 r0,show (3/40:ℝ)+ -(2/5)*(3:ℕ)= -1/8-1
    by norm_num,rpow_sub_one r0.ne']
   exact q1U e0.le hq0 (q16 ql')),
  K2▸q1 h1q (rp (by linarith[(dr qa (by linarith)).1]) (by norm_num)),
  K2▸(by
   rw[←one_div_mul_one_div]
   exact q1 (q2C (q7 h1q (q1R k0.le)) (show _=4*(1/k)/r by ring)) (rp (dr (q1R k0.le)
    (by linarith)).1 (by norm_num))),
  ε2▸q1 ((div_le_div_iff₀ (qQ (qk k0 hq0)) r0).2 (by
   have h2:=qt (q9 r0.le qZ) qr' 2
   field_simp at h2 ⊢;linarith[ql (q16 hn) r0.le]):(n:ℝ)/(k*q)^2≤16/k^2/r)
   (rp (by linarith[(dr d4 (by linarith)).1]) (by norm_num)),
  fun m=>q1 (ql (by
   linarith[(dr R0.le (by linarith)).1] :
   R≤(r:ℝ)^(1/20:ℝ)) (q0P K0 _).le) (by
   simp only[K,ε,←rpow_natCast,←q2j r0.le,←q42 r0]
   exact q1l r1 (by push_cast;linarith[qO m]))⟩
 have LK:√(2/(k*η))*√(log r/q)≤K:=by
  rw[←q1E K0.le,←sqrt_mul d1,K2,q09]
  exact q1M (q1 (q2C (q1U (q0 d1 l0) (qH r0 q0v) qr') (show _=4*(2/(k*η))*log r/r by ring)) (rp (dr
   d1 (by linarith)).2 (by norm_num)))
 have L2:24/(k*η)*√(log r/r)≤ε:=by
  rw[←q1E ε0.le,←q1E (q9 q3G kη),←sqrt_mul d2,ε2,q09]
  exact q1M (rp (by linarith[(dr d2 (by linarith)).2,q0 d2 l0]) (by norm_num))
 have L3:√(8/(k*η))*√(log r)/q≤ε^2:=by
  rw[div_eq_mul_one_div,ε2]
  exact q1 (q2C (qi (q7 (by linarith[q5 (√(log r)-1),q0d l0]:√(log r)≤log r+1) d3) h1q (q1R hq0.le)
   (q0 d3 (by linarith)))
   (show _=4*√(8/(k*η))*(log r+1)/r by ring))
   (rp (q1 (ql (q7 (by linarith) qZ) (by linarith)) hD) (by norm_num))
 obtain⟨hm,_,rl,_,_,k2⟩:=q4e p0 p1 hq hS (n:=n) qb
 have hQ (x) (hx:x∈q0R q S n r k η R):q06 q S n ρ x.1 x.2 ≤((∏ j,‖qf p (x.1 j)‖^(2*q))*∏ i,‖qf p
  (x.2 i)‖^(2*q)) *exp (-(3/2)*Λ+96*e):=by
  set t:=x.1;set s:=x.2;set m:Fin n→ℝ:=fun i=> -s i
  obtain⟨fp,rp',wp,pp,np⟩:=z5k p0 p1 hq hS r4 hE LK L2 L3 qb hx
  obtain⟨fm,rm,wm,pm,nm⟩ :=z5k p0 p1 hq hS r4 hE LK L2 L3 qb ((q3a q S n r k η R).2.2 t s hx)
  have sc:z5v (fun a b=>(q01 ρ t s a b).re)+z5v (fun a b=>(q01 ρ t m a b).re) ≤1/2*(Λ/q)+3*(e/q):=by
   have hp (a b:Fin S):(q01 ρ t s a b).re+(q01 ρ t m a b).re ≤2*k*(1-2*p)^2*(∑ j,z5o (fun i l=>t
    i^2*s l^2) a b j)+e/q:=by
    simp only[q01,Complex.neg_re,Complex.re_sum,←neg_add,←q2M,←sum_neg_distrib]
    refine q1 (qu fun j _=>(by
     dsimp only[q0A,z5o];split_ifs with h
     · set y:Fin (S+n):=⟨a.1+j.1,qv a j⟩
       have hd:=(q2p (q57 p0 p1 (hm y).1 (hm y).2 k0.le k1 (by linarith[hE.2.1,hE.2.2.1]) (q1 (rl y)
        hE.2.2.2.2.2.2.1)
        (q1 (k2 y) (by rw[div_eq_mul_one_div];linarith[hE.2.2.2.2.2.2.1]))
        (q1 (hx.2.1 j) LK) (q1 (hx.2.2.1 ⟨a.1+j.1-b.1,qD h⟩) LK)).2.2.2.2.1).2
       rw[show -((((4*ρ y*(1-ρ y):ℝ):ℂ)*qs (ρ y) (t j)*qs (ρ y) (s _)).re +(((4*ρ y*(1-ρ y):ℝ):ℂ)*qs
        (ρ y) (t j)*qs (ρ y) (m _)).re) =
        2*(4*ρ y*(1-ρ y))*(qs (ρ y) (t j)).im*(qs (ρ y) (s _)).im by
        simp only[m,mul_assoc,Complex.mul_re,q6X,q6W,Complex.ofReal_re,Complex.ofReal_im];ring]
       exact q2C (sub_le_iff_le_add'.1 hd) (by ring)
     · simp only[Complex.zero_re,add_zero,neg_zero,mul_zero,zero_add]
       exact q0 (qr 26) (q0 (qj K0.le 4) (q5 _)) :
     _≤2*k*(1-2*p)^2*z5o (fun i l=>t i^2*s l^2) a b j +26*(K^4*t j^2))) ?_
    rw[q2M,←mul_sum,←mul_sum,←mul_sum];refine q0f le_rfl ?_
    linarith[z54 hE (q1 (le_add_of_nonneg_right (qL fun _ _=>q5 _)) hx.1),hE.2.2.2.2.1,q9 e0.le
     hq0.le]
   simp only[z5v,←add_div,←q2M];refine q1 (q07 (qu fun a _=>qu fun b _=>hp a b) (q5 _)) ?_
   change z5v _≤_;rw[z5u S0,(q72 (S:=S) (n:=n)).2];have c7:=(q2p hx.2.2.2.2.2.2.2.2.1).2
   simp only[mul_sub,sum_sub_distrib,←sum_mul,←(q4c hS n).2] at c7
   have mb:=q7 (sub_le_iff_le_add'.1 c7) (q0 (q0 qe k0.le) (q5 (1-2*p)))
   rw[q35,show 2*k*(1-2*p)^2*(q0t S n*(1/(2*(q:ℝ)*k))^2) =1/2*(Λ/q) by dsimp only[Λ];field_simp]
    at mb
   have e2:2*k*(1-2*p)^2*(e/q)≤2*(e/q):=by
    rw[q0j 2,q0j 2];exact q7 (q1w (q9 e0.le hq0.le) (q3E k1 (q5 _) (z5i p0.le p1.le).2)) qe
   exact q2C (q0f (q1 mb (q0f le_rfl e2)) le_rfl) (by ring)
  have ru (u) (hu:∀ a b,‖q2l p ρ t u a b-(1+q0c p ρ t a+q0c p ρ u b+q01 ρ t u a b - q1n ρ t u a
   b/2+q01 ρ t u a b^2/2)‖≤e/q)
   (hw:|z5v (fun a b=>(q0c p ρ t a+q0c p ρ u b).re) - -(Λ/q)|≤3*(e/q))
   (h2:z5v (fun a b=>(q01 ρ t u a b^2/2-q1n ρ t u a b/2).re)≤2*(e/q))
   (hn:‖q1q p ρ t u-1‖≤9*e/√q) :
   ‖q1q p ρ t u‖^2≤1+2*z5v (fun a b=>(q01 ρ t u a b).re) - 2*(Λ/q)+93*(e/q):=by
   have n2:‖q1q p ρ t u-1‖^2≤81*(e/q):=q1 (qt (z5n _) hn 2) (by
    rw[q1f,q0d hq0.le,q0h,sq e,show (9:ℝ)^2=81 by norm_num,q2P]
    exact q7 (q07 (q34 e0.le e1) hq0.le) (qr 81))
   have r':(q1q p ρ t u-1).re≤e/q+z5v (fun a b=>(q0c p ρ t a+q0c p ρ u b).re) +z5v (fun a b=>(q01 ρ
    t u a b).re) +
    z5v (fun a b=>(q01 ρ t u a b^2/2-q1n ρ t u a b/2).re):=by
    refine q5e ?_ (q0f (q0f (q0f (show z5v (fun a b=>(q2l p ρ t u a b-(1+q0c p ρ t a +q0c p ρ u
     b+q01 ρ t u a b-q1n ρ t u a b/2+q01 ρ t u a b^2/2)).re)≤e/q by
     rw[z5v,q0L (qQ S0)]
     exact q2C (qu fun a _=>qu fun b _=>q1 (Complex.re_le_norm _) (hu a b)) (by rw[q0Q,q0Q];ring))
      le_rfl) le_rfl) le_rfl)
    simp only[q1q,z5v,←Complex.ofReal_pow,Complex.sub_re,Complex.div_ofReal_re,Complex.one_re,
     Complex.re_sum,Complex.add_re,←add_div,←q2M,
     q3B (q03 S0.ne' 2),sub_mul,q2f _ (q03 S0.ne' 2),one_mul]
    rw[show (S:ℝ)^2=∑ _:Fin S,∑ _:Fin S,(1:ℝ) by rw[q0Q,q0Q];ring]
    simp only[←sum_sub_distrib];exact qF fun _ _=>qF fun _ _=>by ring
   have n1:‖q1q p ρ t u‖^2=1+2*(q1q p ρ t u-1).re+‖q1q p ρ t u-1‖^2:=by
    simp only[←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
     Complex.one_re,Complex.one_im];ring
   linarith only[n1,r',(q2p hw).2,h2,n2]
  have sn (i):‖qf p (-s i)‖=‖qf p (s i)‖:=by
   rw[←q1E (z5n _),q2F,←q1E (z5n _),q2F];simp only[sin_neg,even_two,Even.neg_pow]
  rw[q06,fp,fm];simp only[q32,norm_prod,sn,q0h]
  rw[←q35,q2P,q0h,q0h,←pow_mul,←pow_mul,←prod_pow,←prod_pow]
  refine q7 (q2C (qt (q9 (q0w (q5 _) (q5 _)) qe) (q1 (by
   linarith only[ru s rp' wp pp np,ru m rm wm pm nm,sc] :
   _≤ -(3/2)*(Λ/q)+96*(e/q)+1) (add_one_le_exp _)) q) ?_)
   (q0 (q0g fun _ _=>qj (z5n _) _) (q0g fun _ _=>qj (z5n _) _))
  rw[←q1g];exact congrArg exp (by field_simp)
 have cb:IsCompact (q6 n×ˢq6 n):=q1a.prod q1a
 have cg:Continuous fun u=>‖qf p u‖^(2*q):=(q1Y p).norm.pow (2*q)
 have pi:=q20 (((continuous_finsetProd univ fun j _=>cg.comp ((q0G j).comp continuous_fst)).mul
  (continuous_finsetProd univ fun i _=>cg.comp ((q0G i).comp continuous_snd))).mul_const
  (exp (-(3/2)*Λ+96*e))) cb
 have d0:∫ t in q6 n,∏ j,‖qf p (t j)‖^(2*q)=(π*q11 q p)^n:=by
  rw[q46 fun _ u=>‖qf p u‖^(2*q),prod_const,card_univ,Fintype.card_fin];refine congrArg (· ^ n) ?_
  rw[intervalIntegral.integral_of_le (by linarith[pi_pos]),←integral_Icc_eq_integral_Ioc,q53]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _=>by rw[pow_mul,q2F]
 rw[q0L (q0P hZ _),mul_comm]
 refine q1 (q23 ((q20 (q3M q S n ρ) cb).mono_set Set.inter_subset_left) (pi.mono_set
  Set.inter_subset_left) ((q0E.prod q0E).inter (q3a q S n r k η R).1)
  fun x hx=>hQ x hx.2) (q2C (q45 pi (ae_of_all _ fun x=>q0 (q0 (q0g fun j _=>qj (z5n (qf p (x.1 j)))
   _) (q0g fun i _=>qj (z5n (qf p (x.2 i))) _)) (qg _))
   (Eventually.of_forall fun _ h=>Set.inter_subset_left h)) ?_)
 rw[integral_mul_const,Measure.volume_eq_prod]
 exact congrArg (· * _) ((setIntegral_prod_mul (fun t:Fin n→ℝ=>∏ j,‖qf p (t j)‖^(2*q)) (fun s:Fin n→
  ℝ=>∏ i,‖qf p (s i)‖^(2*q)) (q6 n) (q6 n)).trans
  (by rw[d0,two_mul,pow_add]))
private theorem z5r : ∀(x:ℝ),∀ᶠ r:ℕ in atTop,x≤r:=by
 intro x;exact eventually_atTop.2 ⟨⌈x⌉₊,fun _ h=>q1 (Nat.le_ceil x) (q16 h)⟩
private theorem z5l : ∀(C:ℝ){β:ℝ},0<β→∀ᶠ r:ℕ in atTop,C≤(r:ℝ)^β:=by
 intro C β h
 filter_upwards [z5r (max C 0^β⁻¹)] with r hr
 exact q1 (le_max_left C 0) (q5e
  (by rw[←q2j (le_max_right C 0),inv_mul_cancel₀ h.ne',rpow_one]:_=(_^_)^β)
  (rpow_le_rpow (q13 (le_max_right C 0) _) hr h.le))
private theorem q3k : ∀(C:ℝ){k:ℕ}{β:ℝ},0<k→0<β→∀ᶠ r:ℕ in atTop,C*(log r+1)^k≤(r:ℝ)^β:=by
 intro C k β hk hβ
 have o:=(((isLittleO_log_rpow_atTop (qH hβ (qM hk))).tendsto_div_nhds_zero.pow k).const_mul
  (2^k*max C 0)).comp tendsto_natCast_atTop_atTop
 rw[zero_pow hk.ne',mul_zero] at o
 filter_upwards [z5r 4,o.eventually (ge_mem_nhds qK)] with r r4 h
 have r0:(0:ℝ)<r:=(by linarith);have l1:=(le_log_iff_exp_le r0).2 (q1 q2k (by linarith))
 have h1:2^k*max C 0*(log r/(r:ℝ)^(β/k))^k≤1:=h
 rw[q1f,←rpow_natCast ((r:ℝ)^_),←q2j r0.le,q2f _ (qM hk).ne',←q2P,q2L (q0Y r0 _),mul_comm (2^k),
  q0j,←q0h] at h1
 exact q1 (qi (le_max_left C 0) (qt (by linarith) (by linarith) k) (qj (by linarith) k)
  (le_max_right C 0)) h1
private theorem z5e : ∀(C:ℝ) (d:ℕ){c:ℝ},0<c→∀ᶠ r:ℕ in atTop,C*(r:ℝ)^d*exp (-c*r)≤1:=by
 intro C d c hc
 filter_upwards [z5r 1,z5r (max C 1*(d+1).factorial/c^(d+1))] with r r1 hK
 have r0:=q0X qK r1;have cr:0<c*r:=qk hc r0
 refine q1 (q2C (qi (ql (le_max_left C 1) (qj r0.le d)) (show exp (-c*r) ≤
  (d+1).factorial/(c^(d+1)*r^(d+1)) by
  rw[q4z,exp_neg,←q1x,←q0h]
  exact q2C ((one_div_le_one_div (q1T _) (qH (q0P cr _) (by positivity))).2
   (q1 (q2b (fun i _=>q9 (qj cr.le i) (qO _)) (mem_range.2 (Nat.lt_succ_self _)))
    (sum_le_exp_of_nonneg cr.le (d+2)))) (one_div_div _ _)) (qg _)
  (q0 (q1 qa (le_max_right C 1)) (qj r0.le d))) (by rw[pow_succ (r:ℝ)];field_simp))
  ((q2L r0).2 hK)
private theorem q6L : ∀{A B a c:ℝ},0<A→1≤B→0<a→0≤c→∀ᶠ r:ℕ in atTop,A*(r:ℝ)^2*(A/r)^(⌊a*r⌋₊
    +1)*B^r≤exp
 (-c*r):=by
 intro A B a c hA hB ha hc;set s:=log B+c+1
 filter_upwards [z5r 1,z5r (A*exp (s/a)),z5e A 2 qK] with r r1 h1 h2
 have r0:=q0X qK r1;have B0:=q0X qK hB
 have p1:(A/r)^(⌊a*r⌋₊ + 1)≤exp (-s*r) :=q1 (q2C (qt (q9 hA.le r0.le) (show _≤exp (-(s/a)) by
  rw[exp_neg,←q1x];exact(div_le_div_iff₀ r0 (q1T _)).2 (by linarith)) _) (q1g _ _).symm)
  (qS (by
   have h:=ql (show a*r≤((⌊a*r⌋₊ + 1:ℕ):ℝ) by
    push_cast;exact(Nat.lt_floor_add_one _).le)
    (q9 (show 0≤s by dsimp only[s];linarith[log_nonneg hB]) ha.le)
   rw[show a*r*(s/a)=s*r by field_simp] at h
   rwa[mul_neg,q4z,neg_le_neg_iff]))
 refine q1 (q2C (ql (q7 p1 (q0 hA.le (q5 _))) (qj B0.le r)) (show _=A*r^2*exp (-r)*exp (-c*r) by
  rw[←exp_log B0,←q1g,q0j (A*_),←q00,q0j (A*_),←q00]
  exact congrArg (A*r^2*exp ·) (by dsimp only[s];ring)))
  (q1w (qg _) (by simpa only[neg_one_mul] using h2))
private theorem z5x : ∀{r L m:ℕ}{E c:ℝ},4≤r→0≤E→24*(L:ℝ)*(m+1:ℕ)^2*64^m*E*(r:ℝ)^(3*m+2)*exp
    (-c*r)≤1→
 12*((r+1:ℕ):ℝ)*L*(((m+1:ℕ):ℝ)*(r+1:ℕ)^m)^2*(4*√r)^(2*m)*E*exp
 (-c*r)≤(r:ℝ)^(-(1:ℝ)/8):=by
 intro r L m E c r4 hE h;have r0:=q30 r4;have r1:=q5h r4
 have r2:((r+1:ℕ):ℝ)≤2*r:=by push_cast;linarith only[r1]
 have h1:(((r+1:ℕ):ℝ)^m)^2≤4^m*r^(2*m) :=q2C (qt (qj (qO _) m) (qt (qO _) r2 m) 2)
  (by rw[←pow_mul,mul_comm m 2,q0h,pow_mul];norm_num)
 have p1:(((m+1:ℕ):ℝ)*(r+1:ℕ)^m)^2*(4*√r)^(2*m) ≤(m+1:ℕ)^2*64^m*r^(3*m):=by
  rw[q0h,pow_mul (4*√r),q0h 4,q0d r0.le,q0h]
  refine q2C (ql (q7 h1 (q5 _)) (q0 (qj (by norm_num) m) (qj r0.le m))) ?_
  rw[show 3*m=2*m+m by ring,pow_add,show (64:ℝ)=4*4^2 by norm_num,q0h];ring
 rw[q0j (12*_*_)]
 refine q1 (q2C (ql (ql (qi (ql (q7 r2 q3F) (qO L)) p1 (by positivity) (by positivity)) hE) (qg _))
  (by rw[pow_succ];ring:_=24*L*(m+1:ℕ)^2*64^m*E*r^(3*m+1)*exp (-c*r)))
  (q1 ((q22 r0).2 ?_) (by rw[q1x,←rpow_neg_one];exact q1l r1 q58))
 rwa[mul_right_comm _ (exp _),q0j _ ((r:ℝ)^_),←pow_succ]
private theorem z5q : ∀{q S n r:ℕ}{k v M N P Q I Λ e C:ℝ},0<S→4≤r→0<k→0<v→0≤I→S≤2*r→n≤r→(r:ℝ)/4≤q→
 1120/k^3≤(r:ℝ)^(7/8:ℝ)→97≤(r:ℝ)^(1/8:ℝ)→
 e=(r:ℝ)^(-(1:ℝ)/8)→Λ≤4/k→M/N^2≤exp
 (Λ/2+2*(S+n:ℕ)/(k^3*q^2))→P=(2*(S:ℝ)^2)^(2*q)/π^(2*n)*I→(2*(S:ℝ)^2)^q*v^n*exp
 (-(Λ/2)-32*n/(q^2*k^3))≤Q→I/(π*v)^(2*n)≤(4+C)*e+exp
 (-(3/2)*Λ+96*e)→0<C→M/N^2*P/Q^2-1≤(194+exp (6/k+1)*(4+C))*e:=by
 intro q S n r k v M N P Q I Λ e C hS r4 k0 hv hI Sh hn qr' ee e9 he hΛ mg f2 m1 sp hC
 have r0:=q30 r4;have S0:=qM hS;have hq:(0:ℝ)<q:=by linarith
 have e0:0<e:=he▸q0Y r0 _
 have d0:=qk (qk (q0P (qk qx (qQ S0)) q) (q0P hv n)) (q1T (-(Λ/2)-32*n/(q^2*k^3)))
 have pf:M/N^2*P/Q^2≤exp (3/2*Λ+e)*(I/(π*v)^(2*n)):=by
  have p0:0≤P:=f2▸q0 (q9 (qj (q0 qe (q5 (S:ℝ))) _) (qj pi_pos.le _)) hI
  refine q1 (q3A (q0 (qg _) p0) (ql mg p0) (qQ d0) (qt d0.le m1 2)) ?_
  rw[f2,q0h (_*_),q0h ((2*_)^q),←pow_mul,←pow_mul,mul_comm q 2,
   mul_comm n 2,←q1g,show exp ((2:ℕ)*(-(Λ/2)-32*n/(q^2*k^3))) =(exp (Λ+64*n/(k^3*q^2)))⁻¹
    by rw[←exp_neg];congr 1;push_cast;ring]
  have e2:exp (3/2*Λ+(2*(S+n:ℕ)+64*n)/(k^3*q^2)) =exp (Λ/2+2*(S+n:ℕ)/(k^3*q^2))*exp
   (Λ+64*n/(k^3*q^2)):=by
   rw[←q00];exact congrArg exp (by ring)
  refine(qh (by
   rw[q0h π,e2];field_simp :
   _=exp (3/2*Λ+(2*(S+n:ℕ)+64*n)/(k^3*q^2)) *(I/(π*v)^(2*n)))).trans
   (ql (qS (q0f le_rfl ?_)) (q9 hI (qj (qk pi_pos hv).le _)))
  have h7:(2*(S+n:ℕ)+64*n:ℝ)≤70*r:=by
   exact_mod_cast (by omega:2*(S+n)+64*n≤70*r)
  refine q1 (q2C (q3A (q0 (qr 70) r0.le) h7 (qk (q0P k0 3) (qQ (qH r0 q0v))) (q7 (qt (q9 r0.le qZ)
   qr' 2) (qj k0.le 3)))
   (by field_simp;ring:_=1120/k^3/r)) ?_
  rw[q0L r0,he,←rpow_add_one r0.ne'];exact q2C ee (congrArg _ (by norm_num))
 have h9:97*e≤1:=by
  rw[he,show -(1:ℝ)/8= -(1/8) by norm_num,rpow_neg r0.le,←q1x,mul_one_div]
  exact(q2L (q0Y r0 _)).2 e9
 have hc:=q1 pf (q7 sp (qg _));rw[q35,←q00,show 3/2*Λ+e+(-(3/2)*Λ+96*e)=97*e by ring] at hc
 linarith only[hc,ql (qS (q0f (q2C (q7 hΛ (by norm_num)) (show _=6/k by ring))
  (by linarith only[h9,e0]) :
  3/2*Λ+e≤6/k+1)) (by positivity:0≤(4+C)*e),q47 (q0 (qr 97) e0.le) h9]
private theorem z5m : ∀{p δ κ:ℝ},0<p→p<1→0<δ→δ≤1/4→0<κ→κ≤1→∃ C:ℝ,0<C∧∃ R₀:ℕ,4≤R₀∧∀ r:ℕ,R₀≤r→
 ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](u:ℕ→Ω→ℕ),(∀
 n,Measurable (u n))→iIndepFun u μ→(∀ n,μ {ω | u n ω=0}=ENNReal.ofReal (1-p)∧μ {ω | u n
 ω=1}=ENNReal.ofReal p)→let q := ⌈(1/4+δ)*r⌉₊;let S := ⌈κ*r⌉₊;let B:=S+r-1;μ {ω | ¬∃(α β:Fin
 q→Fin S) (τ:Fin q→Bool),∀ j,j+1<r→∑ i:Fin q,(if τ i then(1:ℤ) else -1)*((u (2*i.1*B+(α
 i).1+j) ω:ℤ)-u ((2*i.1+1)*B+(β i).1+j) ω)=0}≤ENNReal.ofReal (C*(r:ℝ)^(-(1:ℝ)/8)):=by
 intro p δ κ p0 p1 δ0 δ1 κ0 κ1;set k:=4*p*(1-p);have k0:0<k:=qk (qk q0v p0) (q2c p1)
 have ep:0<q08:=by dsimp only[q08];positivity
 set M := ⌈2/(q08*κ)⌉₊ + 1;have hM:1≤M:=Nat.succ_pos _;have M1:(1:ℝ)≤M:=Nat.one_le_cast.2 hM
 set η:ℝ:=1/(16*M^2);have hη:0<η:=qH qK (qk (qY 16) (qQ (q0X qK M1)))
 set τ:=√η/8;have τ2:0<τ^2:=qQ (qH (q17 hη) q1t);set α:ℝ:=32*M^2
 have α0:0<α:=qk q5g (qQ (q0X qK M1));set P:=8*(log (64*π^2*M^2)+1)/(k/(8*π^2*M^2))
 set R:=max P 0+1;have R0:0<R:=by linarith[le_max_right P 0]
 set C:=265*exp (16+128/k+(4+6912/κ)*α);have C0:0<C:=qk (qY 265) (q1T _)
 refine⟨194+exp (6/k+1)*(4+C),by linarith[qk (q1T (6/k+1)) C0,q1T (6/k+1)],?_⟩
 set G:ℝ:=(16*(160:ℝ)^4*exp 8)^(8:ℝ);have G0:0<G:=by positivity
 set L := ⌈160*R/τ^2⌉₊ + 1;set N := ⌊R/(τ/16^L)^2⌋₊
 set A:=max 4 (48*α/κ);set c:=k*τ^2/1280;have hc:0<c:=qH (qk k0 τ2) (qY 1280)
 obtain⟨R₀,hR⟩:=eventually_atTop.1 ((z5r 8).and ((z5r (2/(q08*κ))).and ((z5r (G/κ)).and ((z5r
  (400000000000/k^2)).and ((z5r (4*((128+8*R)/k^2))).and
  ((z5r (256*α)).and ((z5r (4*(4608*α/κ^2))).and ((z5r (8/(k*τ^2))).and
  ((z5r (1920*N/(κ*k*τ^2))).and ((z5r A).and
  ((z5l (256^2*G/κ^2) (qk q0v δ0)).and ((z5e 48 2 qK).and
  ((q6L (q0X q0v (le_max_left _ _)) (by linarith:(1:ℝ)≤18*M) (qH qK (qk q5g α0)) hc.le).and
  ((z5e (24*L*(N+1:ℕ)^2*64^N*exp (16+256/k+(4+6912/κ)*α)) (3*N+2) hc).and
  ((q3k (65536/(k^4*η^4*κ^2)) (k:=4) (by omega) (by norm_num:(0:ℝ)<3/4)).and
  ((q3k (4*(R+2/(k*η)+(24/(k*η))^2+√(8/(k*η))+16/k^2+1)) (k:=1) Nat.one_pos
   (by norm_num:(0:ℝ)<1/20)).and ((z5l 1000000 (by norm_num:(0:ℝ)<3/40)).and
  ((z5l (1120/k^3) (by norm_num:(0:ℝ)<7/8)).and
  (z5l 97 (by norm_num:(0:ℝ)<1/8))))))))))))))))))))
 refine⟨max R₀ 4,le_max_right _ _,fun r hr Ω _ μ _ u um ui ud => ?_⟩
 intro q S B;set n:=r-1;set e:ℝ:=(r:ℝ)^(-(1:ℝ)/8);set ρ:=z5h p q S n;set Z:=π*q11 q p
 set Λ:=(1-2*p)^2*q0t S n/(k*q);set Q:=q6 n×ˢq6 n
 obtain⟨n8,n1,n2,n3,n4,n5,n6,n7,n9,nA,eg,et,ese,ek,eG,eD,e1,ee,e9⟩ :=hR r ((le_max_left _ _).trans
  hr)
 rw[pow_one] at eD;have r4:4≤r:=le_trans (le_max_right _ _) hr;have r0:=q30 r4;have r1:=q5h r4
 have qδ:(1/4+δ)*r≤q:=Nat.le_ceil _;have qr':(r:ℝ)/4≤q:=by linarith only[qδ,q0 δ0.le r0.le]
 have q2:2≤q:=Nat.cast_le.1 (q1 (q5e (by norm_num) (q07 n8 qZ)) qr')
 have hq:0<q:=lt_of_lt_of_le Nat.zero_lt_two q2;have hq0:=qM hq
 have ql':q≤r:=Nat.ceil_le.2 (by linarith only[δ1,r0,ql δ1 r0.le])
 have Sl:κ*r≤S:=Nat.le_ceil _;have hS:=Nat.ceil_pos.2 (qk κ0 r0)
 have S0:=qM hS;have Sh:S≤2*r:=le_trans (Nat.ceil_le.2 (q1w r0.le κ1)) (by omega)
 have r2:(r:ℝ)≤r^2:=by rw[sq];exact q2z r0.le r1
 have hn:n≤r:=r.sub_le 1;set H := ⌊q08*S⌋₊;have kr:=(div_le_iff₀ (qk ep κ0)).1 n1
 have hH:0<H:=Nat.floor_pos.2 (by linarith only[kr,q7 Sl ep.le]);have Ml:(n+H-1)/H≤M:=by
  have hl:q08*κ*r/2≤H:=by
   linarith only[kr,(Nat.lt_floor_add_one (q08*S)).le,q7 Sl ep.le]
  rw[show n+H-1=n-1+H by omega,Nat.add_div_right _ hH]
  refine Nat.add_le_add_right (Nat.le_of_lt_succ ((Nat.cast_lt (α:=ℝ)).1 ?_)) 1
  have hk:(((n-1)/H:ℕ):ℝ)*(q08*κ*r/2)<r:=(q7 hl (qO _)).trans_lt
   (by exact_mod_cast (Nat.div_mul_le_self (n-1) H).trans_lt (by omega:n-1<r))
  exact((lt_div_iff₀ (qk ep κ0)).2 (lt_of_mul_lt_mul_right (show _*(q08*κ)*r<2*r by
   linarith only[mul_lt_mul_of_pos_left hk qx]) r0.le)).trans_le
   (q1 (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _))
 have gn:(256*(q:ℝ))^((n:ℝ)/(2*q))/S^2 ≤(16*160^4*exp 8)^(-(8:ℝ)):=by
  rw[rpow_neg (by positivity),←q1x]
  have hx:(n:ℝ)/(2*q)≤2-4*δ:=(div_le_iff₀ (qk qx hq0)).2 (q1 (q16 hn) (q1 (q2z r0.le (by
   linarith only[q0 δ0.le (by linarith only[δ1]:0≤1-4*δ)] :
   1≤(2-4*δ)*(2*(1/4+δ))))
   (by linarith only[q7 qδ (by linarith only[δ1]:0≤4-8*δ)])))
  have nm:(256*(q:ℝ))^((n:ℝ)/(2*q))≤256^2*r^2*r^(-(4*δ)) :=
   q1 (q1l (by linarith only[show (1:ℝ)≤q from Nat.one_le_cast.2 hq]) hx) (q1 (rpow_le_rpow (q0 q3x
    hq0.le) (q7 (q16 ql') q3x) (by linarith only[δ1])) (by
     rw[mul_rpow q3x r0.le,q0j,show (r:ℝ)^(2-4*δ)=r^2*r^(-(4*δ)) by
      rw[←rpow_natCast,←q42 r0];exact congrArg ((r:ℝ) ^ ·) (by push_cast;ring)]
     exact ql (by
      rw[show (256:ℝ)^2=(256:ℝ)^(2:ℝ) by norm_num]
      exact q1l (by norm_num) (by linarith only[δ0]))
      (q0 (q5 r) (q13 r0.le _))))
  have hd:(r:ℝ)^(-(4*δ))≤κ^2/(256^2*G):=by
   rw[rpow_neg r0.le,←q1x];exact q2C (q1Z (qH (qk (by norm_num) G0) (qQ κ0)) eg) (one_div_div _ _)
  exact q2C (q3A (q0 (q0 (by norm_num) (q5 r)) (q9 (q5 κ) (q0 (by norm_num) G0.le))) (q1 nm (q7 hd
   (q0 (by norm_num) (q5 r)))) (qQ (qk κ0 r0)) (qt (q0 κ0.le r0.le) Sl 2))
   (by dsimp only[G];field_simp)
 have Sb:G≤S:=q1 ((div_le_iff₀ κ0).1 n2) (by rwa[mul_comm])
 have rt:48*(r:ℝ)^2*exp (-r)≤1:=by simpa only[neg_one_mul] using et
 have qb:(128+8*R)/k^2≤q:=by linarith only[n4,qr']
 have q1':128/k^2≤q:=q1 (q07 (by linarith only[R0]) (q5 _)) qb
 have h6:64*α≤q:=(by linarith only[n5,qr']);have h4:4608*α*((q:ℝ)/S)^2≤q:=by
  have:=q7 (qt (q9 hq0.le S0.le) ((div_le_div_iff₀ S0 κ0).2
   (by linarith only[Sl,q7 (q16 ql') κ0.le]):(q:ℝ)/S≤1/κ) 2) (q0 (qr 4608) α0.le)
  rw[one_div_pow,mul_one_div] at this;linarith only[this,n6,qr']
 have f0:=q9 (q0 q40 α0.le) (q0 κ0.le r0.le)
 have se:4*(r:ℝ)^2*(48*α/(κ*r))^(⌊(q:ℝ)/(8*α)⌋₊ + 1)*(18*M)^r ≤exp (-c*r):=by
  have pM:=qj (q0 q3g (qO M)) r
  exact q1 (q1 (ql (qi (ql (le_max_left _ _) (q5 _)) (qt f0 (show _≤A/r by
   rw[←q0T];exact q07 (le_max_right _ _) r0.le) _) (qj f0 _)
   (q0 (q1 qZ (le_max_left _ _)) (q5 _))) pM) (ql (q7 (pow_le_pow_of_le_one
   (q9 (q1 qZ (le_max_left _ _)) r0.le) ((q2L r0).2 nA) (Nat.add_le_add_right (Nat.floor_mono
    (by rw[show 1/(32*α)*(r:ℝ)=r/4/(8*α) by ring]
        exact q07 qr' (q0 q18 α0.le))) 1)) (q0 (q1 qZ (le_max_left _ _)) (q5 _))) pM)) ese
 have q8':8/k^2≤q:=q1 (q07 (by norm_num) (q5 _)) q1'
 obtain⟨v,m1⟩:=q6m p0 p1 (S:=S) (n:=n) (q1 (q5e (by ring) (q07 n3 qZ)) qr') hS
 have hZ:=qk pi_pos v;have Zp:=qj hZ.le (2*n)
 have cb:IsCompact Q:=q1a.prod q1a;have Qi:=q20 (q3M q S n ρ) cb
 have sm:Measurable fun x:(Fin n→ℝ) × (Fin n→ℝ)=>(∑ j,x.1 j^2)+∑ i,x.2 i^2 :=
  (measurable_sum _ fun j _=>((qI j).comp measurable_fst).pow_const 2).add (measurable_sum _ fun i
   _=>((qI i).comp measurable_snd).pow_const 2)
 have tm:MeasurableSet {x:(Fin n→ℝ) × (Fin n→ℝ) | (∀ j,|x.1 j|≤τ)∧∀ i,|x.2 i|≤τ}:=by
  rw[Set.ofPred_and,Set.ofPred_forall,Set.ofPred_forall]
  exact .inter (.iInter fun j=>q0K (q04 ((qI j).comp measurable_fst)) measurable_const) (.iInter fun
   i=>q0K (q04 ((qI i).comp measurable_snd)) measurable_const)
 let E:Fin 4→Set ((Fin n→ℝ) × (Fin n→ℝ))
  | 0=>{x | R<(∑ j,x.1 j^2)+∑ i,x.2 i^2}
  | 1=>{x | (∑ j,x.1 j^2)+∑ i,x.2 i^2≤R∧¬((∀ j,|x.1 j|≤τ)∧∀ i,|x.2 i|≤τ)}
  | 2=>{x | (∑ j,x.1 j^2)+∑ i,x.2 i^2≤R ∧
   ((∀ j,|x.1 j|≤τ)∧∀ i,|x.2 i|≤τ)∧x∉q0R q S n r k η R}
  | 3=>q0R q S n r k η R
 have mR:=q0K sm (measurable_const (a:=R));have mG:=(q3a q S n r k η R).1
 have em (i):MeasurableSet (E i):=by
  fin_cases i <;> [exact q0r sm;exact mR.inter tm.compl;exact mR.inter (tm.inter mG.compl);
   exact mG]
 have b1:(∫ x in Q∩E 0,q06 q S n ρ x.1 x.2)/Z^(2*n)≤2*e:=by
  obtain⟨_,Z2,_⟩:=q3S p0 p1 q1';obtain⟨_,_,_,_,hk2,_⟩:=q4e p0 p1 hq hS (n:=n) q8'
  let g (σ:Fin q→Bool) (d:Fin (2*q)→ℤ) (x:(Fin n→ℝ) × (Fin n→ℝ)) :=exp (-(k/π^2)*∑ b,qR n x.1 x.2
   (qy (σ ⟨b.1/2,qV b⟩)) (d b))
  have gi (σ d):IntegrableOn (g σ d) Q:=q20 (q1e (continuous_const.mul
   (qW fun b _=>(qW fun j _=>(q1y.comp (((q0G j).comp continuous_fst).add (q02 ((q2d n _).comp
    continuous_snd)))).pow 2).add (qW fun i _=>by
    by_cases h:0≤(i.1:ℤ)+d b∧(i.1:ℤ)+d b<n
    · simp only[if_pos h];exact continuous_const
    · simp only[if_neg h];exact(q1y.comp ((q0G i).comp continuous_snd)).pow 2)))) cb
  have ge (σ d):=((gi σ d).mono_set (Set.inter_subset_left (t:=E 0))).const_mul (∏ b,q8 S (d b))
  have w0 (d:Fin (2*q)→ℤ):=q0g (s:=univ) fun b _=>q0a S (d b)
  have hm:=q23 (Qi.mono_set Set.inter_subset_left) ((q2h _ fun σ _=>q2h _ fun d _=>ge σ d).const_mul
   _) ((q0E.prod q0E).inter (em 0))
   fun x _=>q6x hS ρ hk2 k0.le x.1 x.2
  rw[q0I,q2O _ fun σ _=>q2h _ fun d _=>ge σ d] at hm
  have hσ (σ):(∫ x in Q∩E 0,∑ d∈qT q S,(∏ b,q8 S (d b))*g σ d x)/Z^(2*n) ≤2*exp (-r):=by
   rw[q2O _ fun d _=>ge σ d,q2g];simp_rw[q0I]
   rw[←sum_filter_add_sum_filter_not (qT q S) fun d=>2*q0C q H d<q]
   refine q2C (q0f (q1 (qu fun d _=>q07 (q7 (q45 (gi σ d) (ae_of_all _ fun _=>qg _) (.of_forall fun
    _ (h:_∈_∩E 0)=>h.1)) (w0 d)) Zp)
    (q4L hq hS k0 (q24 p) Z2 hn qδ ql' Sh δ0 gn Sb hH rt σ)) ?_) (two_mul _).symm
   simp_rw[q2P];refine q1 (qu fun d hd=>q7 (q6F hq hS k0 Z2 qr' hn (by omega) Ml hH (q1 (le_max_left
    P 0) (by dsimp only[R];linarith only)) σ d
    (not_lt.1 (mem_filter.1 hd).2)) (w0 d)) ?_
   rw[←sum_mul];refine q2C (ql (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d _ _=>w0 d)
    (qg _)) ?_
   rw[qT,←prod_univ_sum (t:=fun _:Fin (2*q)=>Icc (-(S:ℤ)+1) (S-1)) (f:=fun _ d=>q8 S d),prod_const,
    q2S hS,one_pow,one_mul]
  refine q1 (q07 hm Zp) (q1 (show _≤2*exp (-r) by
   rw[q2P,q2g];refine q2C (q7 (qu fun σ _=>hσ σ) (by positivity)) ?_
   simp only[sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,←q0j,←q0h];norm_num)
   (q7 (q1 ((q22 r0).2 (show exp (-r)*r≤1 by
    rw[mul_comm];exact q1 (ql (by linarith only[r2,q5 r]:(r:ℝ)≤48*r^2) (qg _)) rt))
    (by rw[q1x,←rpow_neg_one];exact q1l r1 q58)) qe))
 have sp:(∫ x in Q,q06 q S n ρ x.1 x.2)/Z^(2*n) ≤(4+C)*e+exp (-(3/2)*Λ+96*e):=by
  let f (x:(Fin n→ℝ) × (Fin n→ℝ)):=q06 q S n ρ x.1 x.2
  have hs:=q23 Qi (q2h _ fun i _=>Qi.indicator (em i)) (q0E.prod q0E) fun x _=>by
   have g (i) (h:x∈E i):f x≤∑ j,(E j).indicator f x :=(Set.indicator_of_mem h f).symm▸q2b (fun _
    _=>Set.indicator_nonneg (fun y _=>q4Y q S n ρ y.1 y.2) x) (mem_univ i)
   by_cases c1:x∈E 0;· exact g 0 c1
   by_cases c2:(∀ j,|x.1 j|≤τ)∧∀ i,|x.2 i|≤τ
   · by_cases c4:x∈E 3;· exact g 3 c4
     exact g 2 ⟨not_lt.1 c1,c2,c4⟩
   · exact g 1 ⟨not_lt.1 c1,c2⟩
  have hi (i):∫ x in Q,(E i).indicator f x=∫ x in Q∩E i,f x:=by
   rw[integral_indicator (em i),Measure.restrict_restrict (em i),Set.inter_comm]
  rw[q2O _ fun i _=>Qi.indicator (em i)] at hs;have hd:=q07 hs Zp
  rw[q2g,Fin.sum_univ_four,hi 0,hi 1,hi 2,hi 3] at hd;have t0:=qk k0 τ2
  have S4:2*(S:ℝ)≤4*r^2:=by linarith only[r2,show (S:ℝ)≤2*r by exact_mod_cast Sh]
  have b2:=q7c p0 p1 δ0 κ0 κ1 q2 hS r4 hM R0 hn qδ ql' Sl Sh hH Ml gn Sb rt qb ⟨h6,h4,
   by change 2≤(q:ℝ)*k*τ^2;linarith only[(div_le_iff₀ t0).1 n7,ql qr' t0.le],
   by rw[div_le_iff₀ S0];change 3*(N:ℝ)≤k*τ^2/640*S
      linarith only[(div_le_iff₀ (qk (qk κ0 k0) τ2)).1 n9,q7 Sl (q9 t0.le (qr 640)),show
       k*τ^2/640*(κ*r)=r*(κ*k*τ^2)/640 by ring],
   q1 (ql (ql S4 (qj f0 _)) (qj (q0 q3g (qO M)) r)) se,z5x r4 (qg _) ek⟩
  have b3:=q7d p0 p1 δ0 κ0 κ1 q2 hS r4 hM R0 hn qδ ql' Sl Sh hH Ml gn Sb rt qb ⟨h6,h4,
   q1 (qi (ql S4 (qj f0 _)) (qt (q0 q1o (qO M)) (ql (by norm_num:(6:ℝ)≤18) (qO M)) r) (qj (q0 q1o
    (qO M)) r)
    (q0 (q0 qZ (q5 r)) (qj f0 _)))
    (q1 se (exp_le_one_iff.2 (by linarith only[qk hc r0])))⟩ eG
  exact q1 hd (q2C (q0f (q0f (q0f b1 b2) b3) (q7e p0 p1 hq hS r4 hη R0 hn qr' ql' q8' eD e1 hZ))
   (by ring))
 refine(le_of_eq (congrArg μ (Set.ext fun ω => ?_))).trans
  ((q6f μ p0 p1 um ui ud q S n (by omega) ((1-2*p)/(k*q)) (q0X (qk (qk (q0P (qk qx (qQ S0)) q) (q0P
   v n)) (q1T _)) m1)).trans
   (ENNReal.ofReal_le_ofReal ?_))
 · change (¬_) ↔ ¬_;rw[show B=S+n by omega]
   exact not_congr (exists_congr fun _=>exists_congr fun _=>exists_congr fun _ => ⟨fun h j=>h j.1
    (by have:=j.2;omega),fun h j hj=>h ⟨j,by omega⟩⟩)
 have dL:(1-2*p)^2*q0t S n/(2*k*q)=Λ/2:=by dsimp only[Λ];field_simp
 exact z5q hS r4 k0 v (q3i (q0E.prod q0E) fun _ _=>q4Y q S n ρ _ _) Sh hn qr' ee e9 rfl
  (q2C (q3A (q0 qa (qO r)) (qi (z5i p0.le p1.le).2 (q1 (q4X hS n).2 (q16 hn)) (q4X hS n).1 qa)
   (qk k0 (qH r0 q0v)) (q7 qr' k0.le)) (by field_simp))
  (q2C (q6y p0 p1 (n:=n) hq hS) (congrArg exp (by rw[dL])))
  (q6g q S n hS ρ) (by rwa[←dL]) sp C0
end
private theorem gs_pairedSlot_fail_prob_bound
    (p δ κ : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ, 4 ≤ R₀ ∧
      ∀ (r : ℕ), R₀ ≤ r →
        ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
          [MeasureTheory.IsProbabilityMeasure μ] (u : ℕ → Ω → ℕ),
          (∀ n : ℕ, Measurable (u n)) →
          ProbabilityTheory.iIndepFun u μ →
          (∀ n : ℕ,
            μ {ω : Ω | u n ω = 0} = ENNReal.ofReal (1 - p) ∧
              μ {ω : Ω | u n ω = 1} = ENNReal.ofReal p) →
          let q : ℕ := Nat.ceil ((1 / 4 + δ) * (r : ℝ))
          let S : ℕ := Nat.ceil (κ * (r : ℝ))
          let B : ℕ := S + r - 1
          μ {ω : Ω |
              ¬ ∃ (α β : Fin q → Fin S) (τ : Fin q → Bool),
                  ∀ j : ℕ, j + 1 < r →
                    ∑ i : Fin q,
                      (if τ i then (1 : ℤ) else -1) *
                        ((u (2 * i.1 * B + (α i).1 + j) ω : ℤ) -
                          (u ((2 * i.1 + 1) * B + (β i).1 + j) ω : ℤ)) = 0} ≤
            ENNReal.ofReal (C * (r : ℝ) ^ (-(1 : ℝ) / 8)) := by
  exact z5m hp0 hp1 hδ0 hδ1 hκ0 hκ1

section Probabilistic
open Finset Filter MeasureTheory ProbabilityTheory Real
private theorem w_sum2 : Summable (fun r : ℕ => 1 / (r : ℝ) ^ 2) :=
  (summable_nat_add_iff 2).mp (summable_of_sum_range_le (fun _ => by positivity) (c := 1) fun n =>
    by
    refine (sum_le_sum (g := fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / (k + 2)) fun k _ => ?_).trans ?_
    · rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith
    · have : ∀ m : ℕ, ∑ k ∈ range m, (1 / ((k : ℝ) + 1) - 1 / (k + 2)) = 1 - 1 / (m + 1) := fun m
      => by
        induction m with | zero => simp | succ t ih => rw [sum_range_succ, ih]; push_cast; ring
      rw [this]; linarith [show (0 : ℝ) ≤ 1 / (n + 1) by positivity])
private theorem w_01 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {v : Ω → ℕ} (hm : Measurable v)
    (h0 : μ {ω | v ω = 0} = ENNReal.ofReal (1 - p)) (h1 : μ {ω | v ω = 1} = ENNReal.ofReal p) :
    μ {ω | v ω = 0 ∨ v ω = 1}ᶜ = 0 := by
  have hd : Disjoint {ω | v ω = 0} {ω | v ω = 1} :=
    Set.disjoint_left.mpr fun _ a b => by change _ = 0 at a; change _ = 1 at b; omega
  have hu : μ ({ω | v ω = 0} ∪ {ω | v ω = 1}) = 1 := by
    rw [measure_union hd (hm (measurableSet_singleton 1)), h0, h1,
      ← ENNReal.ofReal_add (by linarith) hp0]; simp
  change μ ({ω | v ω = 0} ∪ {ω | v ω = 1})ᶜ = 0
  have h0m : MeasurableSet {ω | v ω = 0} := hm (measurableSet_singleton 0)
  have h1m : MeasurableSet {ω | v ω = 1} := hm (measurableSet_singleton 1)
  rw [measure_compl (h0m.union h1m) (measure_ne_top μ _), measure_univ, hu, tsub_self]
private theorem wr {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {u : ℕ → Ω → ℕ} (hu : IsIndepBernoulliSeq μ p u) :
    ∀ᵐ ω ∂μ, IsBinarySeq (fun n => u n ω) :=
  ae_all_iff.mpr fun n => ae_iff.mpr
    (let ⟨a, b, c, d⟩ := hu.2.2 n; w_01 a b (hu.1 n) c d)
private theorem wu {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : ℕ → Set Ω} {f : ℕ → ℝ} (hf :
    ∀ k, 0 ≤ f k) (hs : Summable f) (hle : ∃ k₀, ∀ k, k₀ ≤ k → μ (E k) ≤ ENNReal.ofReal (f k)) : ∀ᵐ
    ω ∂μ, ∃ k₀, ∀ k, k₀ ≤ k → ω ∉ E k := by
  rcases hle with ⟨k₀, hk₀⟩
  have hne : (∑' k, μ (E (k + k₀))) ≠ ⊤ := ne_top_of_le_ne_top ((ENNReal.ofReal_tsum_of_nonneg (fun
    k => hf _) ((summable_nat_add_iff k₀).mpr hs)).symm ▸ ENNReal.ofReal_ne_top)
    (ENNReal.tsum_le_tsum fun k => hk₀ _ (Nat.le_add_left _ _))
  have hae : ∀ᵐ ω ∂μ, ω ∉ limsup (fun k => E (k + k₀)) atTop :=
    ae_iff.mpr (by simpa using measure_limsup_atTop_eq_zero hne)
  filter_upwards [hae] with ω hω
  rw [limsup_eq_iInf_iSup_of_nat] at hω
  have ⟨m, hm⟩ : ∃ m, ∀ n, m ≤ n → ω ∉ E (n + k₀) := by
    by_contra h; exact hω (Set.mem_iInter.mpr fun m => Set.mem_iUnion.mpr (by
      by_contra hn; exact h ⟨m, fun n hmn he => hn ⟨n, Set.mem_iUnion.mpr ⟨hmn, he⟩⟩⟩))
  exact ⟨m + k₀, fun k hk => by
    simpa [Nat.sub_add_cancel (by omega : k₀ ≤ k)] using hm (k - k₀) (by omega)⟩
private theorem w_iprd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℕ → Ω → ℕ} (hm : ∀ n, Measurable (u n)) (hi : iIndepFun u μ) :
    ∀ {t : ℕ} (S : ℕ → Finset ℕ), (∀ i < t, ∀ j < i, Disjoint (S j) (S i)) →
      ∀ (E : ∀ i, Set (S i → ℕ)), (∀ i < t, MeasurableSet (E i)) →
        μ (⋂ i ∈ range t, (fun ω (x : S i) => u x.1 ω) ⁻¹' E i) =
          ∏ i ∈ range t, μ ((fun ω (x : S i) => u x.1 ω) ⁻¹' E i)
  | 0, _, _, _, _ => by simp
  | m + 1, S, hd, E, hE => by
    set B := (range m).biUnion S
    have hB : Disjoint B (S m) := disjoint_left.mpr fun _ h1 h2 => by
      rcases mem_biUnion.mp h1 with ⟨j, hj, h1⟩
      exact disjoint_left.mp (hd m (Nat.lt_succ_self m) j (mem_range.mp hj)) h1 h2
    have hsub : ∀ j : Fin m, ∀ x : S j.1, x.1 ∈ B := fun j x =>
      mem_biUnion.mpr ⟨j.1, mem_range.mpr j.2, x.2⟩
    let F : Set (B → ℕ) := ⋂ j : Fin m, (fun (f : B → ℕ) (x : S j.1) => f ⟨x.1, hsub j x⟩) ⁻¹' E j.1
    have hFm : MeasurableSet F := MeasurableSet.iInter fun j => (hE j.1 (Nat.lt_succ_of_lt
      j.2)).preimage (measurable_pi_iff.mpr fun _ => measurable_pi_apply _)
    have hpF : (fun ω (x : B) => u x.1 ω) ⁻¹' F = ⋂ i ∈ range m, (fun ω (x : S i) => u x.1 ω) ⁻¹' E
      i := by
      ext ω; simp only [F, Set.mem_preimage, Set.mem_iInter, mem_range]
      exact ⟨fun h i l => h ⟨i, l⟩, fun h j => h j.1 j.2⟩
    have hsp : (⋂ i ∈ range (m + 1), (fun ω (x : S i) => u x.1 ω) ⁻¹' E i) = (fun ω (x : B) => u x.1
      ω) ⁻¹' F ∩ (fun ω (x : S m) => u x.1 ω) ⁻¹' E m := by
      rw [hpF]; ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, mem_range]
      exact ⟨fun h => ⟨fun i l => h i (Nat.lt_succ_of_lt l), h m (Nat.lt_succ_self m)⟩,
        fun ⟨a, b⟩ i l => (Nat.lt_succ_iff_lt_or_eq.mp l).elim (a i) fun e => e ▸ b⟩
    rw [hsp, (hi.indepFun_finset B (S m) hB hm).measure_inter_preimage_eq_mul F (E m) hFm (hE m
      (Nat.lt_succ_self m)), hpF, prod_range_succ, w_iprd hm hi S (fun i l => hd i
      (Nat.lt_succ_of_lt l)) E (fun i l => hE i (Nat.lt_succ_of_lt l))]

/-- Summable inhomogeneous bias yields almost-sure linear `maxAPLength`. -/
theorem summableBias_linear_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {u : ℕ → Ω → ℕ} (hu : IsIndepBernoulliSeq μ p u) (hsum : Summable p) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ≤ (maxAPLength (fun n => u n ω) N : ℝ) := by
  filter_upwards [wr hu, wu (fun n => (hu.2.2 n).1) hsum
    ⟨0, fun n _ => (hu.2.2 n).2.2.2.le⟩] with ω hbin ⟨m₀, hm₀⟩
  set X := generatorSeq (fun n => u n ω) m₀
  have hX : 1 ≤ X := w0 _ m₀
  refine ⟨(8 * (X : ℝ))⁻¹, by positivity, fun N hN => (inv_mul_le_iff₀ (by positivity)).mpr ?_⟩
  by_cases hs : N < 8 * X
  · exact ((by exact_mod_cast hs.le : (N : ℝ) ≤ 8 * X)).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast wg _ hN))
  · set q := N / X + 1; set r := Nat.log 2 q
    have hq8 : 8 ≤ q := Nat.succ_le_succ ((Nat.le_div_iff_mul_le hX).mpr (by omega))
    have h2r : 2 ^ r ≤ q := Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
    have hr3 : 3 ≤ r := Nat.le_log_of_pow_le one_lt_two (by omega)
    have h8r : 2 ^ 3 ≤ 2 ^ r := Nat.pow_le_pow_right zero_lt_two hr3
    have hap : 2 ^ r - 1 ≤ maxAPLength (fun n => u n ω) N :=
      (wc (wh (m := m₀) (r := r) (by omega) fun j _ =>
        (hbin _).resolve_right (hm₀ _ (Nat.le_add_right _ _)))).trans
        (we _ ((Nat.mul_le_mul_right X (by omega : 2 ^ r - 1 ≤ N / X)).trans
          (Nat.div_mul_le_self N X)))
    have hNl : N ≤ 8 * X * (2 ^ r - 1) := by
      have h1 : N < (N / X + 1) * X := by linarith [Nat.lt_mul_div_succ N hX]
      have h2 := Nat.mul_le_mul_right X (Nat.lt_pow_succ_log_self one_lt_two q).le
      have h3 : 2 ^ (r + 1) ≤ 8 * (2 ^ r - 1) := by rw [Nat.pow_succ]; omega
      exact h1.le.trans (h2.trans ((Nat.mul_le_mul_right X h3).trans_eq (by ring)))
    exact ((by exact_mod_cast hNl : (N : ℝ) ≤ 8 * X * ((2 ^ r - 1 : ℕ) : ℝ))).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hap) (by positivity))

/-- Bias `O(n^(-alpha))` yields a.s. `exp(c (log N)^alpha)` APs for `c < (log 2)^(1 - alpha)`. -/
theorem decayingBias_stretchedExp_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {p : ℕ → ℝ} {u : ℕ → Ω → ℕ} (hu : IsIndepBernoulliSeq μ p u)
    (hp : ∀ n : ℕ, n₀ ≤ n → p n ≤ (n : ℝ) ^ (-α))
    (c : ℝ) (hc0 : 0 < c) (hc : c < (Real.log 2) ^ (1 - α)) :
    ∀ᵐ ω ∂μ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * (Real.log (N : ℝ)) ^ α) ≤ (maxAPLength (fun n => u n ω) N : ℝ) := by
  have hl2 := w_l2p; have h1a : 0 < 1 - α := by linarith
  have hcr : c / log 2 ^ (1 - α) < 1 := (div_lt_one (by positivity)).mpr hc
  obtain ⟨β, hβ0, hβ1, hcβ⟩ : ∃ β, 0 < β ∧ β < 1 ∧ c < β * log 2 ^ (1 - α) :=
    ⟨_, half_pos (add_pos (by positivity) zero_lt_one), add_div_two_lt_right.mpr hcr,
      (div_lt_iff₀ (by positivity)).mp (left_lt_add_div_two.mpr hcr)⟩; clear hcr
  let rF (k : ℕ) := max 2 ⌊β * (k : ℝ) ^ α⌋₊
  let tF (k : ℕ) := (k - k / 2) / rF k
  let bZ (k i : ℕ) : Set Ω := ⋂ j ∈ range (rF k), {ω | u (k / 2 + i * rF k + j) ω = 0}
  have hfp : ∃ k₀, ∀ k ≥ k₀, μ (⋂ i ∈ range (tF k), (bZ k i)ᶜ) ≤ ENNReal.ofReal (1 / (k : ℝ) ^ 2) :=
    by
    have ht : Tendsto (fun k : ℕ => (k : ℝ) ^ (1 - α) / log k) atTop atTop :=
      ((((tendsto_exp_div_pow_atTop 1).comp (tendsto_log_atTop.const_mul_atTop h1a)).const_mul_atTop
        h1a).congr' (f₂ := fun x : ℝ => x ^ (1 - α) / log x) (by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          have := (log_pos hx).ne'; have := h1a.ne'
          simp only [Function.comp_apply, pow_one, rpow_def_of_pos (zero_lt_one.trans hx),
            mul_comm (log x)]; field_simp)).comp tendsto_natCast_atTop_atTop
    have hev := (ht.eventually_gt_atTop (16 * exp 6)).and ((((tendsto_rpow_atTop hα0).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (8 / β)).and ((((tendsto_rpow_atTop h1a).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop 16).and (eventually_ge_atTop (2 * n₀ + 10))))
    rcases eventually_atTop.mp hev with ⟨k₀, hk₀⟩
    refine ⟨k₀, fun k hk => ?_⟩
    rcases hk₀ k hk with ⟨h1l, hka, h1g, hkn⟩
    have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hβk : 8 < (k : ℝ) ^ α * β := (div_lt_iff₀ hβ0).mp hka; clear hka hk₀
    have hrl : (rF k : ℝ) ≤ (k : ℝ) ^ α := by
      rw [show rF k = ⌊β * (k : ℝ) ^ α⌋₊ from max_eq_right
        ((Nat.le_floor_iff (by positivity)).mpr (by norm_num; linarith))]
      exact (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (by positivity) hβ1.le)
    let S (i : ℕ) := (range (rF k)).image fun j => k / 2 + i * rF k + j
    let E (i : ℕ) : Set (S i → ℕ) := ⋃ x : S i, {g | g x ≠ 0}
    have hpe : ∀ i, (fun ω (x : S i) => u x.1 ω) ⁻¹' E i = (bZ k i)ᶜ := fun i => by ext; simp [E,
        S, bZ]
    have hfe : μ (⋂ i ∈ range (tF k), (bZ k i)ᶜ) = ∏ i ∈ range (tF k), μ (bZ k i)ᶜ := by
      simpa only [hpe] using w_iprd hu.1 hu.2.1 S (fun i _ j hji => disjoint_left.mpr fun _ a b =>
          by
        rcases mem_image.mp a with ⟨u₁, h₁, rfl⟩; rcases mem_image.mp b with ⟨u₂, h₂, e⟩
        have := mem_range.mp h₁; have := mem_range.mp h₂
        have := Nat.mul_le_mul_right (rF k) (show j + 1 ≤ i by omega)
        rw [Nat.add_mul, one_mul] at this; omega) E fun _ _ => MeasurableSet.iUnion fun x =>
          (measurableSet_eq_fun (measurable_pi_apply x) measurable_const).compl
    have hcl : ∀ i ∈ range (tF k), μ (bZ k i)ᶜ ≤ ENNReal.ofReal (exp (-exp (-6))) := fun i _ => by
      have hbz : (μ (bZ k i)).toReal = ∏ m ∈ S i, (1 - p m) := by
        rw [show bZ k i = ⋂ m ∈ S i, {ω | u m ω = 0} by ext; simp [bZ, S],
          hu.2.1.meas_biInter (S := S i) (s := fun m => {ω | u m ω = 0})
            fun _ _ => ⟨{0}, measurableSet_singleton 0, rfl⟩, ENNReal.toReal_prod]
        exact prod_congr rfl fun m _ =>
          by rw [(hu.2.2 m).2.2.1, ENNReal.toReal_ofReal (by linarith [(hu.2.2 m).2.1])]
      have h3a : (3 : ℝ) ^ α ≤ 3 := (rpow_le_rpow_of_exponent_le (by norm_num) hα1.le).trans (by
          simp)
      have hlb : exp (-6) ≤ (μ (bZ k i)).toReal := hbz.symm ▸
        (((exp_le_exp.mpr (show -6 ≤ ((S i).card : ℝ) * (-2 * ((k : ℝ) / 3) ^ (-α)) by
          have hc : ((S i).card : ℝ) ≤ (k : ℝ) ^ α :=
            ((by exact_mod_cast card_image_le.trans_eq (card_range _) : _ ≤ (rF k : ℝ))).trans hrl
          have : ((S i).card : ℝ) * ((k : ℝ) / 3) ^ (-α) ≤ (3 : ℝ) ^ α := by
            rw [rpow_neg (by positivity), div_rpow hkp.le (by norm_num), inv_div, mul_div_assoc',
              div_le_iff₀ (by positivity)]
            linarith [mul_le_mul_of_nonneg_left hc (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) α)]
          linarith)).trans_eq (by rw [exp_nat_mul, ← prod_const])).trans
          (q2W (fun _ _ => exp_nonneg _)
            (f := fun _ => exp (-2 * ((k : ℝ) / 3) ^ (-α))) fun m hm => by
            rcases mem_image.mp hm with ⟨j, _, rfl⟩; set x := p (k / 2 + i * rF k + j)
            have hpm : x ≤ ((k : ℝ) / 3) ^ (-α) := (hp _ (by omega)).trans (by
              rw [rpow_neg (by positivity), rpow_neg (by positivity)]
              exact inv_anti₀ (by positivity) (rpow_le_rpow (by positivity)
                (by have : (k : ℝ) ≤ 3 * ↑(k / 2 + i * rF k + j) := by exact_mod_cast (by omega)
                    linarith) hα0.le))
            have hph : x ≤ 1 / 2 := hpm.trans (by
              rw [rpow_neg (by positivity)]; refine inv_le_of_inv_le₀ (by norm_num) ?_
              rw [one_div, inv_inv, div_rpow hkp.le (by norm_num), le_div_iff₀ (by positivity)]
              linarith [hβk.trans_le (mul_le_of_le_one_right (rpow_nonneg hkp.le α) hβ1.le)])
            have h2 := mul_le_mul_of_nonneg_right ((show 1 ≤ (1 - x) * (1 + 2 * x) by
              linarith [mul_le_mul_of_nonneg_left hph (show 0 ≤ x from (hu.2.2 _).1)]).trans
              (mul_le_mul_of_nonneg_left (show 1 + 2 * x ≤ exp (2 * x) by
                linarith [add_one_le_exp (2 * x)]) (by linarith)))
              (exp_nonneg (-2 * x))
            rw [mul_assoc, ← exp_add, show 2 * x + -2 * x = 0 by ring, exp_zero, mul_one, one_mul]
                at h2
            exact (exp_le_exp.mpr (by linarith)).trans h2))
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [prob_compl_eq_one_sub (s := bZ k i) (MeasurableSet.biInter (countable_toSet _) fun _ _ =>
        hu.1 _ (measurableSet_singleton 0)), ENNReal.toReal_sub_of_le prob_le_one
        ENNReal.one_ne_top, ENNReal.toReal_one]
      linarith [add_one_le_exp (-exp (-6))]
    have htg : (k : ℝ) ^ (1 - α) / 4 ≤ tF k := by
      have h1 : ((k - k / 2 : ℕ) : ℝ) < rF k * (tF k + 1) := by
        exact_mod_cast Nat.lt_mul_div_succ _ (show 0 < rF k by dsimp [rF]; omega)
      have h2 : (k : ℝ) ≤ 2 * ↑(k - k / 2) := by exact_mod_cast (by omega : k ≤ 2 * (k - k / 2))
      have h3 : (k : ℝ) ^ (1 - α) / 2 ≤ tF k + 1 := by
        rw [rpow_sub hkp, rpow_one, div_div, mul_comm _ (2 : ℝ), div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_right hrl (by positivity : (0 : ℝ) ≤ 2 * (tF k + 1))]
      linarith [show (16 : ℝ) < (k : ℝ) ^ (1 - α) from h1g]
    have hlp : 0 < log (k : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < k))
    have hkg := mul_lt_mul_of_pos_right ((lt_div_iff₀ hlp).mp h1l) (exp_pos (-6)); clear h1l
    rw [show 16 * exp 6 * log (k : ℝ) * exp (-6) = 16 * log k * (exp 6 * exp (-6)) by ring,
      ← exp_add, add_neg_cancel, exp_zero, mul_one] at hkg
    refine (hfe ▸ (q2WE hcl).trans_eq (show _ = ENNReal.ofReal (exp (-(tF k : ℝ) * exp
        (-6))) by
      rw [prod_const, card_range, ← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul]
      congr 2; ring)).trans (ENNReal.ofReal_le_ofReal ((exp_le_exp.mpr
      (show -(tF k : ℝ) * exp (-6) ≤ -log ((k : ℝ) ^ 2) by
        rw [log_pow, neg_mul]; push_cast
        linarith [mul_le_mul_of_nonneg_right htg (exp_nonneg (-6))])).trans_eq
      (by rw [exp_neg, exp_log (by positivity), one_div])))
  have hlim : Tendsto (fun k : ℕ => c * (((k : ℝ) + 3) / k) ^ α * log 2 ^ α + 2 * log 2 * ((k : ℝ) ^
    α)⁻¹) atTop (nhds (c * log 2 ^ α)) := by
    have h1 : Tendsto (fun k : ℕ => (((k : ℝ) + 3) / k) ^ α) atTop (nhds 1) := by
      rw [show (1 : ℝ) = (1 + 3 * 0) ^ α by simp]
      exact (((tendsto_const_nhds.add ((tendsto_inv_atTop_zero.comp
        tendsto_natCast_atTop_atTop).const_mul 3)).rpow_const (Or.inr hα0.le)).congr' (by
        filter_upwards [eventually_gt_atTop 0] with k hk
        change (1 + 3 * ((k : ℝ))⁻¹) ^ α = (((k : ℝ) + 3) / k) ^ α
        rw [add_div, div_self (Nat.cast_ne_zero.mpr hk.ne'), div_eq_mul_inv]))
    simpa using ((h1.const_mul c).mul_const (log 2 ^ α)).add ((tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop)).const_mul (2 * log 2))
  rcases eventually_atTop.mp (hlim.eventually (gt_mem_nhds (show c * log 2 ^ α < β * log 2 by
    have := mul_lt_mul_of_pos_right hcβ (rpow_pos_of_pos hl2 α)
    rwa [mul_assoc, ← rpow_add hl2, sub_add_cancel, rpow_one] at this))) with ⟨k₁, hk₁⟩
  filter_upwards [wr hu, wu (fun _ => by positivity) w_sum2 hfp] with ω hbin ⟨k₀, hk₀⟩
  refine ⟨2 ^ (max (max k₀ k₁) 1 + 2), fun N hN => ?_⟩
  set m := Nat.log 2 N; set k := m - 2
  have hmg : max (max k₀ k₁) 1 + 2 ≤ m := Nat.le_log_of_pow_le one_lt_two hN
  have hkg : max (max k₀ k₁) 1 ≤ k := by omega
  have ⟨i, hi, hwi⟩ : ∃ i ∈ range (tF k), ω ∈ bZ k i := by
    by_contra h; exact hk₀ k (((le_max_left _ _).trans (le_max_left _ _)).trans hkg)
      (Set.mem_iInter₂.mpr fun i hi hm => h ⟨i, hi, hm⟩)
  have hpt : k / 2 + i * rF k + rF k ≤ k := by
    have h1 : (i + 1) * rF k ≤ tF k * rF k := Nat.mul_le_mul_right _ (mem_range.mp hi)
    rw [Nat.add_mul, one_mul] at h1; have h2 : tF k * rF k ≤ k - k / 2 := Nat.div_mul_le_self _ _;
      omega
  have hr2 : 2 ≤ rF k := le_max_left _ _; have : 1 ≤ 2 ^ (rF k - 1) := Nat.one_le_two_pow
  have hap : 2 ^ (rF k - 1) ≤ maxAPLength (fun n => u n ω) N :=
    (show 2 ^ (rF k - 1) ≤ 2 ^ rF k - 1 by
      conv_rhs => rw [show rF k = rF k - 1 + 1 by omega, pow_succ]
      omega).trans ((wc (wh (u := fun n => u n ω) (m := k / 2 + i * rF k) (r := rF k) (by omega)
      fun j hj => Set.mem_iInter₂.mp hwi j (mem_range.mpr (by omega)))).trans (we _
      (((Nat.mul_le_mul (Nat.sub_le _ _) ((w2 hbin _).trans (Nat.sub_le _ _))).trans_eq
        (Nat.pow_add _ _ _).symm).trans ((Nat.pow_le_pow_right zero_lt_two (by omega)).trans
        (Nat.pow_log_le_self 2 (by have : 1 ≤ N := Nat.one_le_two_pow.trans hN; omega))))))
  have hN1 : 1 ≤ N := Nat.one_le_two_pow.trans hN
  have hkp : (0 : ℝ) < (k : ℝ) ^ α := rpow_pos_of_pos
    (Nat.cast_pos.mpr ((le_max_right _ _).trans hkg)) α
  have hlN : c * log (N : ℝ) ^ α ≤ c * (((k : ℝ) + 3) / k) ^ α * log 2 ^ α * (k : ℝ) ^ α := by
    have h1 : log (N : ℝ) ≤ (k + 3) * log 2 := (log_le_log (by exact_mod_cast hN1)
      (show (N : ℝ) ≤ 2 ^ (m + 1) by
        exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two N).le)).trans_eq
      (by rw [log_pow, show m + 1 = k + 3 by omega]; push_cast; rfl)
    refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (log_nonneg (by exact_mod_cast hN1)) h1 hα0.le)
      hc0.le).trans_eq ?_
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr ((le_max_right _ _).trans hkg)
    rw [mul_rpow (by positivity) hl2.le, div_rpow (by positivity) hk0.le]
    have := hkp.ne'; field_simp
  have hbd := mul_lt_mul_of_pos_right
    (hk₁ k (((le_max_right _ _).trans (le_max_left _ _)).trans hkg)) hkp
  rw [add_mul, mul_assoc (2 * log 2), inv_mul_cancel₀ hkp.ne', mul_one] at hbd
  have hrg : (β * (k : ℝ) ^ α - 2) * log 2 ≤ ((rF k - 1 : ℕ) : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_right (by
      rw [Nat.cast_sub (show 1 ≤ rF k by omega), Nat.cast_one]
      linarith [Nat.lt_floor_add_one (β * (k : ℝ) ^ α),
        (Nat.cast_le.mpr (le_max_right 2 _) : (⌊β * (k : ℝ) ^ α⌋₊ : ℝ) ≤ rF k)]) hl2.le
  exact ((exp_le_exp.mpr (by linarith)).trans_eq (w_2r _)).trans (by exact_mod_cast hap)
private theorem wy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {u : ℕ → Ω → ℕ} (hu : IsIIDBernoulliSeq μ p u) {A B : Finset ℕ} (hd
    : Disjoint A B) (hne : 1 ≤ A.card + B.card) : (μ {ω | ∑ x ∈ A, u x ω = ∑ y ∈ B, u y ω}).toReal ≤
    max p (1 - p) ∧ (μ {ω | ∑ x ∈ A, u x ω = ∑ y ∈ B, u y ω}).toReal ≤ 1 / √(p * (1 - p) * ↑(A.card
    + B.card)) := by
  have hφ : ∀ {x : ℝ}, |x| ≤ Real.pi / 2 →
      ‖((1 - p : ℝ) : ℂ) + p * Complex.exp (2 * Complex.I * x)‖ ≤
        exp (-(8 * p * (1 - p) / Real.pi ^ 2) * x ^ 2) := fun {x} hx => by
    have hr : 2 * Complex.I * (x : ℂ) = ((2 * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hq : ‖((1 - p : ℝ) : ℂ) + p * Complex.exp (2 * Complex.I * x)‖ ^ 2 = 1 - 4 * p * (1 - p) *
      sin x ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [hr, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_add]
      linear_combination p ^ 2 * sin_sq_add_cos_sq (2 * x) +
        2 * p * (1 - p) * (cos_two_mul' x + sin_sq_add_cos_sq x)
    have hs : (2 / Real.pi) ^ 2 * x ^ 2 ≤ sin x ^ 2 := by
      simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) (mul_abs_le_abs_sin hx) 2
    refine le_of_sq_le_sq ?_ (exp_nonneg _)
    rw [← exp_nat_mul, hq, show (2 : ℕ) * (-(8 * p * (1 - p) / Real.pi ^ 2) * x ^ 2) =
      -4 * p * (1 - p) * ((2 / Real.pi) ^ 2 * x ^ 2) by push_cast; ring]
    linarith [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * p * (1 - p)),
      add_one_le_exp (-4 * p * (1 - p) * ((2 / Real.pi) ^ 2 * x ^ 2))]
  set U := A ∪ B; have hUc : U.card = A.card + B.card := card_union_of_disjoint hd
  let pm (b : Bool) : ℝ := if b then p else 1 - p
  have hpn : ∀ b, 0 ≤ pm b := fun b => by cases b <;> dsimp [pm] <;> linarith
  let sg (x : U) : ℤ := if x.1 ∈ A then 1 else -1
  let mF (f : U → Bool) : ℤ := ∑ x : U, if f x then sg x else 0
  let gd : Finset (U → Bool) := univ.filter fun f => mF f = 0
  let cl (f : U → Bool) : Set Ω := {ω | ∀ x : U, u x.1 ω = (f x).toNat}
  have hsp : ∀ {ω f}, ω ∈ cl f → (mF f = 0 ↔ ∑ x ∈ A, u x ω = ∑ y ∈ B, u y ω) := fun {ω f} hc => by
    have hs : ∀ S ⊆ U, ((∑ x ∈ S, u x ω : ℕ) : ℤ) =
        ∑ x ∈ U.attach, if x.1 ∈ S ∧ f x then 1 else 0 := fun S hS => by
      rw [Nat.cast_sum, ← inter_eq_right.mpr hS, ← filter_mem_eq_inter, sum_filter,
        ← sum_attach U fun n => if n ∈ S then (u n ω : ℤ) else 0]
      exact sum_congr rfl fun x _ => by rw [hc x]; cases f x <;> simp
    have : mF f = ((∑ x ∈ A, u x ω : ℕ) : ℤ) - ((∑ y ∈ B, u y ω : ℕ) : ℤ) := by
      rw [hs A subset_union_left, hs B subset_union_right, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by
        rcases mem_union.mp x.2 with h | h <;> cases f x <;>
          simp [sg, h, disjoint_left.mp hd, disjoint_right.mp hd]
    rw [this, sub_eq_zero, Int.ofNat_inj]
  set G : Set Ω := {ω | ∀ n ∈ U, u n ω = 0 ∨ u n ω = 1}
  have hG0 : μ Gᶜ = 0 := nonpos_iff_eq_zero.mp ((measure_mono fun ω (h : ¬ ∀ n ∈ U, _) => by
    simp only [Set.mem_iUnion, Set.mem_compl_iff]
    by_contra hn; exact h fun n hu => by by_contra h1; exact hn ⟨n, hu, h1⟩).trans
        ((measure_biUnion_finset_le U fun n =>
      {ω | u n ω = 0 ∨ u n ω = 1}ᶜ).trans_eq
      (sum_eq_zero fun n _ => w_01 hp0.le hp1.le (hu.1 n) (hu.2.2 n).1 (hu.2.2 n).2)))
  set E : Set Ω := {ω | ∑ x ∈ A, u x ω = ∑ y ∈ B, u y ω}
  have hun : E ∩ G = ⋃ f ∈ gd, cl f := Set.ext fun ω => ⟨fun ⟨hE, hG⟩ => by
    have hc : ω ∈ cl (fun x => u x.1 ω == 1) := fun x => by rcases hG x.1 x.2 with h | h <;> simp
      [h]
    exact Set.mem_biUnion (mem_filter.mpr ⟨mem_univ _, (hsp hc).mpr hE⟩) hc, fun h => by
    rcases Set.mem_iUnion₂.mp h with ⟨f, hf, hc⟩
    exact ⟨(hsp hc).mp (mem_filter.mp hf).2, fun n hn => by
      have := hc ⟨n, hn⟩; cases f ⟨n, hn⟩ <;> simp [this]⟩⟩
  have hpe : (μ E).toReal = ∑ f ∈ gd, ∏ x : U, pm (f x) := by
    have hEG : μ E = μ (E ∩ G) := le_antisymm ((measure_mono (t := E ∩ G ∪ Gᶜ) fun ω h =>
      (em (ω ∈ G)).imp (And.intro h) id).trans ((measure_union_le _ _).trans (by rw [hG0,
        add_zero])))
      (measure_mono Set.inter_subset_left)
    rw [hEG, hun, measure_biUnion_finset (fun a _ b _ hn => Set.disjoint_left.mpr fun ω h1 h2 =>
      hn (funext fun x => by
        have := (h1 x).symm.trans (h2 x); cases h : a x <;> cases h' : b x <;> simp_all))
      (fun f _ => by
        rw [show cl f = ⋂ x : U, u x.1 ⁻¹' {(f x).toNat} by ext; simp [cl]]
        exact MeasurableSet.iInter fun x => hu.1 x.1 (measurableSet_singleton _)),
      ENNReal.toReal_sum fun _ _ => measure_ne_top μ _]
    refine sum_congr rfl fun f _ => ?_
    let v (f : U → Bool) n := if h : n ∈ U then (f ⟨n, h⟩).toNat else 0
    rw [show cl f = ⋂ n ∈ U, {ω | u n ω = v f n} by ext; simp +contextual [cl, v, Subtype.forall],
      hu.2.1.meas_biInter (s := fun n => {ω | u n ω = v f n}) fun _ _ =>
        ⟨{_}, measurableSet_singleton _, rfl⟩, ENNReal.toReal_prod, ← prod_attach U]
    exact prod_congr rfl fun x _ => by
      simp only [v, x.2, ↓reduceDIte, pm]
      cases f x <;> simp [(hu.2.2 x.1).1, (hu.2.2 x.1).2, hp0.le, (by linarith : 0 ≤ 1 - p)]
  rw [hpe]; constructor
  · set x₀ : U := ⟨(card_pos.mp (show 0 < U.card by omega)).choose,
      (card_pos.mp (show 0 < U.card by omega)).choose_spec⟩
    let fl (f : U → Bool) x := if x = x₀ then !f x else f x
    have hfd : Disjoint gd (gd.image fl) := disjoint_right.mpr fun _ hm hf => by
      rcases mem_image.mp hm with ⟨g, hg, rfl⟩
      have he : mF (fl g) - mF g = 0 := by rw [(mem_filter.mp hf).2, (mem_filter.mp hg).2, sub_self]
      simp only [mF, ← sum_sub_distrib] at he
      rw [sum_eq_single x₀ (fun x _ h => by simp [fl, h]) fun h => absurd (mem_univ _) h] at he
      cases h : g x₀ <;> by_cases hA : x₀.1 ∈ A <;> simp [fl, sg, h, hA] at he
    refine ((sum_le_sum fun f _ => show ∏ x, pm (f x) ≤
        max p (1 - p) * (∏ x, pm (f x) + ∏ x, pm (fl f x)) by
      rw [← mul_prod_erase univ (fun x => pm (f x)) (mem_univ x₀),
        ← mul_prod_erase univ (fun x => pm (fl f x)) (mem_univ x₀),
        prod_congr rfl fun x hx => show pm (fl f x) = pm (f x) by simp [fl, ne_of_mem_erase hx]]
      rw [← add_mul, show pm (f x₀) + pm (fl f x₀) = 1 by
        cases h : f x₀ <;> simp [fl, pm, h], one_mul]
      exact mul_le_mul_of_nonneg_right (by cases f x₀; exacts [le_max_right _ _, le_max_left _ _])
        (prod_nonneg fun _ _ => hpn _)).trans_eq (mul_sum _ _ _).symm).trans
      (mul_le_of_le_one_right (by positivity) ?_)
    rw [sum_add_distrib,
      ← sum_image (f := fun g : U → Bool => ∏ x, pm (g x)) (g := fl) fun a _ b _ e =>
      funext fun x => by have := congr_fun e x; by_cases h : x = x₀ <;> simp_all [fl],
      ← sum_union hfd]
    exact (sum_le_univ_sum_of_nonneg fun _ => prod_nonneg fun _ _ => hpn _).trans_eq
      (by rw [← Fintype.prod_sum]
          exact prod_eq_one fun _ _ => by rw [Fintype.sum_bool]; simp [pm])
  · have hle : -π / 2 ≤ π / 2 := by linarith [Real.pi_pos]
    let Φ (t : ℝ) : ℂ := ∏ x : U, (((1 - p : ℝ) : ℂ) + p * Complex.exp (2 * Complex.I * (sg x * t)))
    have hfo : ((∑ f ∈ gd, ∏ x, pm (f x) : ℝ) : ℂ) = (π : ℂ)⁻¹ * ∫ t in (-π / 2)..(π / 2), Φ t := by
      have hex : ∀ t, Φ t = ∑ f : U → Bool,
          ((∏ x, pm (f x) : ℝ) : ℂ) * Complex.exp (2 * Complex.I * mF f * t) := fun t => by
        simp only [Φ, show ∀ x : U, ((1 - p : ℝ) : ℂ) + p * Complex.exp (2 * Complex.I * (sg x *
          t)) =
          ∑ b : Bool, (pm b : ℂ) * Complex.exp (2 * Complex.I *
            (((if b then sg x else 0 : ℤ) : ℂ) * t)) from fun _ => by simp [pm, add_comm]]
        rw [Fintype.prod_sum]; refine sum_congr rfl fun f _ => ?_
        simp only [prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum, mF, Int.cast_sum,
          mul_sum, sum_mul]; exact congr_arg _ (congr_arg _ (sum_congr rfl fun _ _ => by ring))
      simp_rw [hex]; rw [intervalIntegral.integral_finsetSum fun f _ =>
        (by fun_prop : Continuous fun t : ℝ => ((∏ x, pm (f x) : ℝ) : ℂ) *
          Complex.exp (2 * Complex.I * mF f * t)).intervalIntegrable _ _,
        mul_sum, Complex.ofReal_sum, sum_filter]
      refine sum_congr rfl fun f _ => ?_
      rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (π : ℂ)⁻¹, mul_assoc]
      by_cases hm : mF f = 0
      · simp [hm, show π / 2 - -π / 2 = π by ring, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      · set c : ℂ := 2 * Complex.I * mF f; have hc : c ≠ 0 := by simp [c, hm]
        have hd' : ∀ x ∈ Set.uIcc (-π / 2) (π / 2),
            HasDerivAt (fun t : ℝ => Complex.exp (c * t) / c) (Complex.exp (c * x)) x := fun x _
              => by
          rw [← mul_div_cancel_right₀ (Complex.exp _) hc]
          exact ((Complex.hasDerivAt_exp (c * x)).comp x
            (by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c)).div_const c
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun x : ℝ => Complex.exp (c * x))
          hd' ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _),
          show Complex.exp (c * ((π / 2 : ℝ) : ℂ)) = Complex.exp (c * ((-π / 2 : ℝ) : ℂ)) from
            Complex.exp_eq_exp_iff_exists_int.mpr ⟨mF f, by dsimp only [c]; push_cast; ring⟩]
        simp [hm]
    set b := 8 * p * (1 - p) / π ^ 2 * U.card
    have hbp : 0 < b := by have : 0 < U.card := by omega
                           positivity
    have hn := congr_arg norm hfo
    rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => hpn _),
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg pi_pos.le] at hn
    have hi : ‖∫ t in (-π / 2)..(π / 2), Φ t‖ ≤ √(π / b) :=
      (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hle (Eventually.of_forall
        fun t ht => by
          have ha : |t| ≤ π / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          rw [norm_prod]; refine (q2W (fun _ _ => norm_nonneg _)
            (g := fun _ => exp (-(8 * p * (1 - p) / π ^ 2) * t ^ 2)) fun x _ => ?_).trans_eq
            (by rw [prod_const, card_univ, Fintype.card_coe, ← exp_nat_mul]
                exact congr_arg exp (show _ = -b * t ^ 2 by ring))
          by_cases h : x.1 ∈ A
          · simp only [sg, h, ↓reduceIte, Int.cast_one, one_mul]; simpa using hφ ha
          · simp only [sg, h, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
            rw [show 2 * Complex.I * -(t : ℂ) = 2 * Complex.I * ((-t : ℝ) : ℂ) by push_cast; ring]
            simpa [neg_sq] using hφ (x := -t) (by rwa [abs_neg]))
        ((continuous_exp.comp (continuous_const.mul (continuous_pow 2))).intervalIntegrable _
          _)).trans
      (by rw [intervalIntegral.integral_of_le hle]
          exact (setIntegral_le_integral (integrable_exp_neg_mul_sq hbp)
            (Eventually.of_forall fun _ => exp_nonneg _)).trans_eq (integral_gaussian b))
    rw [hn]; refine (mul_le_mul_of_nonneg_left hi (by positivity)).trans ?_
    rw [show π⁻¹ = √((π ^ 2)⁻¹) by rw [sqrt_inv, sqrt_sq pi_pos.le],
      ← sqrt_mul (by positivity), one_div, ← sqrt_inv]
    refine sqrt_le_sqrt ((le_of_eq (show (π ^ 2)⁻¹ * (π / b) =
      π / (8 * p * (1 - p) * ↑(A.card + B.card)) by simp only [b, hUc]; field_simp)).trans ?_)
    rw [div_le_iff₀ (by positivity), show (p * (1 - p) * ↑(#A + #B))⁻¹ * (8 * p * (1 - p) *
      ↑(#A + #B)) = 8 by field_simp [(sub_pos.mpr hp1).ne']]; exact pi_le_four.trans (by norm_num)
/-- Disjoint `r`-block switches fail below `(1/2 - eps) r^2` a.s. for `p in (0, 1)`. -/
theorem disjointBlockSwitch_barrier_allBias {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {u : ℕ → Ω → ℕ} (hu : IsIIDBernoulliSeq μ p u) :
    ∀ᵐ ω ∂μ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∀ A B : Finset ℕ,
        ¬ IsDisjointBlockSwitch (fun n => u n ω) r
          (Nat.floor ((1 / 2 - ε) * (r : ℝ) ^ 2)) A B := by
  let Kf (r : ℕ) := ⌊(1 / 2 - ε) * (r : ℝ) ^ 2⌋₊
  let bE (r : ℕ) : Set Ω := {ω | ∃ A B, IsDisjointBlockSwitch (fun n => u n ω) r (Kf r) A B}
  set ρ := max p (1 - p)
  have hρ0 : 0 < ρ := lt_max_of_lt_left hp0; have hρ1 : ρ < 1 := max_lt hp1 (by linarith)
  set Cp := 1 / √(p * (1 - p))
  have hCp : 0 < Cp := by positivity
  set s₀ := ⌈4 * Cp ^ 2⌉₊ + 1
  have hlo : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hldr : Tendsto (fun r : ℕ => log (r : ℝ) / r) atTop (nhds 0) :=
    hlo.comp tendsto_natCast_atTop_atTop
  have hlρ : 0 < -log ρ := neg_pos.mpr (log_neg hρ0 hρ1)
  set η₁ := min (1 / 32) ((-log ρ / 2) / (2 * s₀ + 3))
  set Mc := 1 + 2 * log 16 + |log Cp|
  have hev := (hldr.eventually (gt_mem_nhds (by positivity : 0 < η₁))).and
    (((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
      (max 256 ((8 * Mc + 8) / ε))).and (eventually_ge_atTop (⌈2 * (s₀ - log ρ) / (-log ρ)⌉₊ + 64)))
  rcases eventually_atTop.mp hev with ⟨R₀, hR₀⟩
  refine (wu (E := bE) (fun _ => by positivity) w_sum2 ⟨R₀, fun r hr => ?_⟩).mono
    fun ω hω => let ⟨r₀, hr₀⟩ := hω; ⟨r₀, fun r h A B hs => hr₀ r h ⟨A, B, hs⟩⟩
  rcases hR₀ r hr with ⟨hldr', hlrg, hr64'⟩
  have hrp : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hlrs : log (r : ℝ) < 1 / 32 * r := (div_lt_iff₀ hrp).mp (hldr'.trans_le (min_le_left _ _))
  have hlr16 : (256 : ℝ) < log r := (le_max_left _ _).trans_lt hlrg
  have hlrp : 0 < log (r : ℝ) := by linarith
  set K := Kf r
  have hKl : (K : ℝ) ≤ (1 / 2 - ε) * (r : ℝ) ^ 2 := Nat.floor_le (mul_nonneg (by linarith)
    (sq_nonneg _))
  let fam (s : ℕ) := ((range K).powersetCard s).filter fun U =>
    (∀ x ∈ U, x + r ≤ K) ∧ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → x + r ≤ y ∨ y + r ≤ x
  let ev (U A : Finset ℕ) : Set Ω :=
    {ω | ∀ j ∈ range (r - 1), ∑ x ∈ A, u (x + j) ω = ∑ y ∈ U \ A, u (y + j) ω}
  have hsub : bE r ⊆ ⋃ s ∈ Icc 1 (K / r), ⋃ U ∈ fam s, ⋃ A ∈ U.powerset, ev U A := by
    rintro ω ⟨A, B, hd, hc, hb, hsp, hdg⟩
    set U := A ∪ B; set s := U.card
    have hs1 : 1 ≤ s := by change 1 ≤ (A ∪ B).card; rwa [card_union_of_disjoint hd]
    let emb := U.orderEmbOfFin rfl
    have hst : ∀ i : Fin s, i.1 * r ≤ emb i := fun ⟨i, hi⟩ => by
      induction i with
      | zero => simp
      | succ t ih =>
        have hlt : emb ⟨t, by omega⟩ < emb ⟨t + 1, hi⟩ := emb.strictMono (Nat.lt_succ_self t)
        rcases hsp _ (U.orderEmbOfFin_mem rfl _) _ (U.orderEmbOfFin_mem rfl _) hlt.ne with h | h
        · rw [Nat.add_mul, one_mul]; exact (Nat.add_le_add_right (ih _) r).trans h
        · exact (hlt.trans_le ((Nat.le_add_right _ r).trans h)).false.elim
    have hsr : s * r ≤ K := by
      rw [show s * r = (s - 1) * r + r by
        conv_lhs => rw [show s = s - 1 + 1 by omega, Nat.add_mul, one_mul]]
      exact (Nat.add_le_add_right (hst ⟨s - 1, by omega⟩) r).trans
        (hb _ (U.orderEmbOfFin_mem rfl ⟨s - 1, by omega⟩))
    exact Set.mem_biUnion (mem_Icc.mpr ⟨hs1, (Nat.le_div_iff_mul_le (by omega)).mpr hsr⟩)
      (Set.mem_biUnion (mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨fun x hx => mem_range.mpr (by have := hb x hx; omega), rfl⟩, hb, hsp⟩)
        (Set.mem_biUnion (mem_powerset.mpr subset_union_left) fun j hj => by
          rw [union_sdiff_cancel_left hd]; exact hdg j (by have := mem_range.mp hj; omega)))
  have hsp : ∀ s ∈ Icc 1 (K / r), ∀ U ∈ fam s, ∀ A ∈ U.powerset,
      μ (ev U A) ≤ ENNReal.ofReal (min ρ (Cp / √s) ^ (r - 1)) := fun s hs U hU A hA => by
    rcases mem_filter.mp hU with ⟨hUc, _, hUsp⟩
    have hUs := (mem_powersetCard.mp hUc).2; have hAU := mem_powerset.mp hA
    have hcAB : A.card + (U \ A).card = s := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hAU, hUs]
    let S (j : ℕ) := U.image (· + j)
    let E (j : ℕ) : Set (S j → ℕ) := {g |
      ∑ x ∈ A.attach, g ⟨x.1 + j, mem_image_of_mem _ (hAU x.2)⟩ =
        ∑ y ∈ (U \ A).attach, g ⟨y.1 + j, mem_image_of_mem _ (sdiff_subset y.2)⟩}
    have hp : ∀ j, (fun ω (z : S j) => u z.1 ω) ⁻¹' E j =
        {ω | ∑ x ∈ A, u (x + j) ω = ∑ y ∈ U \ A, u (y + j) ω} := fun j => Set.ext fun ω => by
      change (∑ x ∈ A.attach, u (x.1 + j) ω = ∑ y ∈ (U \ A).attach, u (y.1 + j) ω) ↔ _
      rw [sum_attach A fun x => u (x + j) ω, sum_attach (U \ A) fun y => u (y + j) ω]; rfl
    have hme : μ (ev U A) = ∏ j ∈ range (r - 1), μ {ω | ∑ x ∈ A, u (x + j) ω = ∑ y ∈ U \ A, u (y +
      j) ω} := by
      rw [show ev U A = ⋂ j ∈ range (r - 1), (fun ω (z : S j) => u z.1 ω) ⁻¹' E j by
        ext ω; simp [ev, hp], w_iprd hu.1 hu.2.1 (t := r - 1) S
        (fun i hi j hji => disjoint_left.mpr fun _ a b => by
          rcases mem_image.mp a with ⟨x, hx, rfl⟩; rcases mem_image.mp b with ⟨y, hy, e⟩
          by_cases h : x = y; · omega
          rcases hUsp x hx y hy h with h' | h' <;> omega) E fun _ _ =>
        measurableSet_eq_fun (measurable_sum _ fun _ _ => measurable_pi_apply _)
          (measurable_sum _ fun _ _ => measurable_pi_apply _)]
      simp only [hp]
    rw [hme]
    refine (q2WE fun j _ => ?_).trans_eq
      (by rw [prod_const, card_range, ENNReal.ofReal_pow (le_min hρ0.le (by positivity))])
    set Aj := A.image (· + j); set Bj := (U \ A).image (· + j)
    have hdj : Disjoint Aj Bj := disjoint_left.mpr fun _ h1 h2 => by
      rcases mem_image.mp h1 with ⟨x, hx, rfl⟩; rcases mem_image.mp h2 with ⟨y, hy, e⟩
      exact (mem_sdiff.mp hy).2 (Nat.add_right_cancel e.symm ▸ hx)
    have hcj : Aj.card + Bj.card = s := by
      simp [Aj, Bj, card_image_of_injective _ fun _ _ h => Nat.add_right_cancel h, hcAB]
    have hsb := wy hp0 hp1 hu hdj (by have := (mem_Icc.mp hs).1; omega)
    rw [show {ω | ∑ x ∈ A, u (x + j) ω = ∑ y ∈ U \ A, u (y + j) ω} =
        {ω | ∑ x ∈ Aj, u x ω = ∑ y ∈ Bj, u y ω} by
      ext ω; simp [Aj, Bj, sum_image fun _ _ _ _ h => Nat.add_right_cancel h],
      ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    refine ENNReal.ofReal_le_ofReal (le_min hsb.1 ?_)
    have h2 := hsb.2; rw [hcj, sqrt_mul (by positivity), one_div, mul_inv, ← div_eq_mul_inv] at h2
    simpa only [Cp, one_div] using h2
  have hst : ∀ s ∈ Icc 1 (K / r), (exp 1 * (r : ℝ) ^ 2 / s) ^ s * min ρ (Cp / √s) ^ (r - 1) ≤ 1 / (r
    : ℝ) ^ 3 := by
    intro s hs
    have hs1 := (mem_Icc.mp hs).1; have hsp' : (0 : ℝ) < s := by positivity
    have hse : (s : ℝ) ≤ (1 / 2 - ε) * r := le_of_mul_le_mul_right
      (((by exact_mod_cast Nat.mul_le_of_le_div r s K (mem_Icc.mp hs).2 : (s : ℝ) * r ≤ K)).trans
        (hKl.trans_eq (by ring))) hrp
    have htg : ∀ L ≤ -3 * log (r : ℝ), exp L ≤ 1 / (r : ℝ) ^ 3 := fun L hL =>
      (exp_le_exp.mpr hL).trans_eq (by
        rw [show -3 * log (r : ℝ) = -log ((r : ℝ) ^ 3) by rw [log_pow]; push_cast; ring,
          exp_neg, exp_log (by positivity), one_div])
    have hbl : ∀ t : ℕ, (exp 1 * (r : ℝ) ^ 2 / s) ^ t ≤ exp (t * (1 + 2 * log r)) := fun t =>
      (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) (by exact_mod_cast hs1))
        t).trans_eq
        (by rw [mul_comm (t : ℝ), exp_mul, exp_add, show 2 * log (r : ℝ) = log ((r : ℝ) ^ 2) by
          rw [log_pow]; norm_num, exp_log (by positivity), rpow_natCast])
    have hrm1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hmn : 0 ≤ min ρ (Cp / √s) := le_min hρ0.le (by positivity)
    by_cases hc1 : s ≤ s₀
    · refine ((mul_le_mul ((hbl s).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hc1) (by positivity))))
        ((pow_le_pow_left₀ hmn (min_le_left _ _) _).trans_eq
          (by rw [← rpow_natCast, rpow_def_of_pos hρ0, hrm1, mul_comm]))
        (by positivity) (by positivity)).trans_eq (exp_add _ _).symm).trans (htg _ ?_)
      have h1 := (div_lt_iff₀ hrp).mp (hldr'.trans_le (min_le_right _ _))
      have h2 : (2 * (s₀ : ℝ) + 3) * log r < -log ρ / 2 * r := by
        have := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < 2 * s₀ + 3 by positivity)
        rwa [← mul_assoc, mul_div_cancel₀ _ (by positivity)] at this
      have h3 : 2 * ((s₀ : ℝ) - log ρ) ≤ r * -log ρ := (div_le_iff₀ hlρ).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
      linarith
    · by_cases hc2 : (s : ℝ) ≤ r / (16 * log r)
      · have hhf : Cp / √s ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by
          have : 4 * Cp ^ 2 ≤ s := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
          linarith [le_sqrt_of_sq_le (show (2 * Cp) ^ 2 ≤ s by linarith)])
        refine ((mul_le_mul ((hbl s).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc2
          (by positivity)))) ((pow_le_pow_left₀ hmn ((min_le_right _ _).trans hhf) _).trans_eq
          (by rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div,
            log_inv, hrm1, neg_mul, mul_comm, ← neg_mul]))
          (by positivity) (by positivity)).trans_eq (exp_add _ _).symm).trans (htg _ ?_)
        have hf : r / (16 * log r) * (1 + 2 * log r) ≤ 5 / 32 * r :=
          (mul_le_mul_of_nonneg_left (show 1 + 2 * log r ≤ 5 / 2 * log r by linarith)
            (by positivity)).trans_eq (by field_simp; ring)
        have : (64 : ℝ) ≤ r := by exact_mod_cast (show 64 ≤ r by omega)
        linarith [mul_le_mul_of_nonneg_left w_l2.le (show (0 : ℝ) ≤ r - 1 by linarith)]
      · refine ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmn (min_le_right _ _) _)
          (by positivity)).trans_eq (show _ = exp (s * (1 + 2 * log r - log s) +
            (r - 1) * (log Cp - 1 / 2 * log s)) by
          rw [exp_add, ← rpow_natCast _ s, rpow_def_of_pos (by positivity),
            log_div (by positivity) hsp'.ne', log_mul (exp_pos 1).ne' (by positivity), log_exp,
            log_pow, ← rpow_natCast _ (r - 1), rpow_def_of_pos (by positivity),
            log_div hCp.ne' (by positivity), log_sqrt hsp'.le, hrm1]
          congr 1 <;> (congr 1; push_cast; ring))).trans (htg _ ?_)
        have hMl : 8 * Mc + 8 < ε * log r := by
          rw [mul_comm ε]; exact (div_lt_iff₀ hε0).mp ((le_max_right _ _).trans_lt hlrg)
        have hl16 : 0 < log 16 := log_pos (by norm_num)
        have hrg : (64 : ℝ) ≤ r := by exact_mod_cast (show 64 ≤ r by omega)
        have := le_abs_self (log Cp); have := abs_nonneg (log Cp)
        by_cases hc3 : (s : ℝ) ≤ r / 16
        · have hls : 1 / 2 * log r < log s := by
            have h1 := pow_le_pow_left₀ (by positivity) ((show 1 / 4 * log (r : ℝ) ≤
                exp (1 / 4 * log r) by linarith [add_one_le_exp (1 / 4 * log (r : ℝ))]).trans_eq
              (by rw [mul_comm, ← rpow_def_of_pos hrp])) 2
            rw [← rpow_natCast ((r : ℝ) ^ _), ← rpow_mul hrp.le,
              show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by
              norm_num, ← sqrt_eq_rpow] at h1
            have h2 : √r < r / (16 * log r) := (lt_div_iff₀ (by positivity)).mpr (by
              linarith [mul_lt_mul_of_pos_left (h1.trans_lt' (show 16 * log (r : ℝ) <
                (1 / 4 * log r) ^ 2 by
                linarith [mul_lt_mul_of_pos_right hlr16 hlrp]))
                (sqrt_pos.mpr hrp), sq_sqrt hrp.le])
            have := log_lt_log (sqrt_pos.mpr hrp) (h2.trans (lt_of_not_ge hc2))
            rw [log_sqrt hrp.le] at this; linarith
          have h1 : s * (1 + 2 * log r - log s) ≤ r / 16 * (3 / 2 * log r + 1) :=
            (mul_le_mul_of_nonneg_left (by linarith) hsp'.le).trans
              (mul_le_mul_of_nonneg_right hc3 (by positivity))
          have h2 : (r - 1) * (log Cp - 1 / 2 * log s) ≤ -(1 / 4) * (r * log r) + r * |log Cp| + log
            r := by
            linarith [mul_le_mul_of_nonneg_left (show log Cp - 1 / 2 * log s ≤
              -(1 / 4) * log r + |log Cp| by linarith) (show (0 : ℝ) ≤ r - 1 by linarith)]
          have hMc : r * (1 + |log Cp|) ≤ 1 / 16 * (r * log r) := by
            have : 1 + |log Cp| ≤ 1 / 16 * log r := by
              have := mul_lt_mul_of_pos_right hε1 hlrp; dsimp only [Mc] at hMl
              have : (1 : ℝ) < log 16 := (log_exp 1).symm.trans_lt
                (log_lt_log (exp_pos 1) (w_e1.trans_lt (by norm_num)))
              linarith
            linarith [mul_le_mul_of_nonneg_left this hrp.le]
          linarith [mul_nonneg hrp.le (abs_nonneg (log Cp)),
            mul_le_mul_of_nonneg_right hrg hlrp.le]
        · have hls : log r - log 16 < log s := by
            simpa [log_div hrp.ne' (by norm_num : (16 : ℝ) ≠ 0)] using
              log_lt_log (by positivity) (lt_of_not_ge hc3)
          have hsr : (s : ℝ) ≤ r := hse.trans (mul_le_of_le_one_left hrp.le (by linarith))
          have h1 := mul_le_mul_of_nonneg_left (show 1 + 2 * log r - log s ≤ log r + (1 + log 16) by
            linarith) hsp'.le
          have h2 := mul_le_mul_of_nonneg_left (show log Cp - 1 / 2 * log s ≤
            -(1 / 2) * log r + |log Cp| + 1 / 2 * log 16 by linarith) (show (0 : ℝ) ≤ r - 1 by
                linarith)
          have h3 := mul_le_mul_of_nonneg_left (show Mc + 8 ≤ ε * log r by
            dsimp only [Mc] at hMl ⊢; linarith) hrp.le
          dsimp only [Mc] at h3
          linarith [mul_le_mul_of_nonneg_right hse hlrp.le,
            mul_le_mul_of_nonneg_right hsr (by positivity : 0 ≤ 1 + log 16),
            mul_nonneg hrp.le hl16.le, mul_nonneg hrp.le (abs_nonneg (log Cp))]
  refine ((measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans (sum_le_sum fun s _ =>
    (measure_biUnion_finset_le _ _).trans (sum_le_sum fun _ _ => measure_biUnion_finset_le _
      _)))).trans
    ((sum_le_sum (g := fun _ => ENNReal.ofReal (1 / (r : ℝ) ^ 3)) fun s hs => ?_).trans (by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hKr : K / r ≤ r := Nat.div_le_of_le_mul (by
        exact_mod_cast (show (K : ℝ) ≤ r * r by
          linarith [mul_nonneg hε0.le (sq_nonneg (r : ℝ)), sq_nonneg (r : ℝ)]))
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr
        (show K / r + 1 - 1 ≤ r by omega)) (by positivity)).trans_eq (by field_simp)))
  refine ((sum_le_sum fun U hU => (sum_le_sum fun A hA => hsp s hs U hU A hA).trans_eq (by
    rw [sum_const, card_powerset, (mem_powersetCard.mp (mem_filter.mp hU).1).2])).trans_eq
    (show _ = ENNReal.ofReal (((fam s).card : ℝ) * 2 ^ s * min ρ (Cp / √s) ^ (r - 1)) by
      rw [sum_const, smul_smul, nsmul_eq_mul, ← ENNReal.ofReal_natCast ((fam s).card * 2 ^ s),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; push_cast; rfl)).trans
    (le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (pow_nonneg (le_min hρ0.le (by positivity)) _)))
      (ENNReal.ofReal_le_ofReal (hst s hs)))
  have hfc : ((fam s).card : ℝ) ≤ (exp 1 * K / s) ^ s :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (by
      rw [card_powersetCard, card_range]
      have h1 : (K.choose s : ℝ) ≤ (K : ℝ) ^ s / s.factorial := (le_div_iff₀ (by positivity)).mpr
        (by exact_mod_cast (show K.choose s * s.factorial ≤ K ^ s by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow K s))
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < s.factorial)).mp
        ((single_le_sum (f := fun k => (s : ℝ) ^ k / k.factorial) (fun _ _ => by positivity)
          (mem_range.mpr (Nat.lt_succ_self s))).trans (sum_le_exp_of_nonneg (Nat.cast_nonneg s) _))
      rw [show exp (s : ℝ) = exp 1 ^ s by rw [← exp_nat_mul, mul_one]] at h2
      have hsp : (0 : ℝ) < s := by exact_mod_cast (mem_Icc.mp hs).1
      exact h1.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
        (show (s : ℝ) ^ s / exp 1 ^ s ≤ s.factorial from
          (div_le_iff₀ (pow_pos (exp_pos 1) s)).mpr (by linarith))).trans_eq
        (by rw [div_pow, mul_pow]; field_simp)))
  exact ((mul_le_mul_of_nonneg_right hfc (by positivity)).trans_eq
    (show _ = (exp 1 * (2 * K) / s) ^ s by rw [← mul_pow]; congr 1; ring)).trans
    (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [mul_nonneg hε0.le (sq_nonneg (r : ℝ))]) (exp_nonneg 1)) (Nat.cast_nonneg s)) s)
private theorem wA {v : ℕ → ℕ} (hv : IsBinarySeq v) {r q S : ℕ} (hr : 2 ≤ r) (hq : 1 ≤ q)
    (hS : 1 ≤ S) {α β : Fin q → Fin S} {τ : Fin q → Bool}
    (hdig : ∀ j, j + 1 < r → ∑ i : Fin q, (if τ i then (1 : ℤ) else -1) *
      ((v (2 * i.1 * (S + r - 1) + (α i).1 + j) : ℤ) -
        (v ((2 * i.1 + 1) * (S + r - 1) + (β i).1 + j) : ℤ)) = 0) :
    2 ^ r ≤ maxAPLength v (2 ^ (2 * q * (S + r - 1) + 1)) := by
  set B := S + r - 1
  let sl (b : Bool) (i : Fin q) := if τ i == b then 2 * i.1 else 2 * i.1 + 1
  let ps (b : Bool) (i : Fin q) :=
    if τ i == b then 2 * i.1 * B + (α i).1 else (2 * i.1 + 1) * B + (β i).1
  have hrg : ∀ b i, sl b i * B ≤ ps b i ∧ ps b i + r ≤ (sl b i + 1) * B := fun b i => by
    have := (α i).2; have := (β i).2
    cases h : (τ i == b) <;> simp only [ps, sl, h, ↓reduceIte, Bool.false_eq_true, Nat.add_mul,
      one_mul] <;> exact ⟨Nat.le_add_right _ _, by omega⟩
  have hsp : ∀ {s₁ s₂ x₁ x₂}, s₁ ≠ s₂ → s₁ * B ≤ x₁ → x₁ + r ≤ (s₁ + 1) * B → s₂ * B ≤ x₂ → x₂ + r ≤
    (s₂ + 1) * B → x₁ + r ≤ x₂ ∨ x₂ + r ≤ x₁ := fun hne a1 a2 b1 b2 => (lt_or_gt_of_ne hne).imp (fun
    h => a2.trans ((Nat.mul_le_mul_right B h).trans b1)) (fun h => b2.trans ((Nat.mul_le_mul_right B
    h).trans a1))
  have hsi : ∀ {b₁ b₂ i₁ i₂}, sl b₁ i₁ = sl b₂ i₂ → b₁ = b₂ ∧ i₁ = i₂ := fun {b₁ b₂ i₁ i₂} h => by
    have hpar : (τ i₁ == b₁) = (τ i₂ == b₂) ∧ i₁.1 = i₂.1 := by
      dsimp only [sl] at h
      cases c1 : (τ i₁ == b₁) <;> cases c2 : (τ i₂ == b₂) <;> rw [c1, c2] at h <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact ⟨rfl, by omega⟩
      · omega
      · omega
      · exact ⟨rfl, by omega⟩
    refine ⟨?_, Fin.ext hpar.2⟩
    have hp := hpar.1; rw [congr_arg τ (Fin.ext hpar.2)] at hp
    cases τ i₂ <;> cases b₁ <;> cases b₂ <;> simp at hp ⊢
  have hpi : ∀ b, Function.Injective (ps b) := fun b i₁ i₂ e => by
    by_contra hn
    rcases hsp (fun h => hn (hsi h).2) (hrg b i₁).1 (hrg b i₁).2 (hrg b i₂).1 (hrg b i₂).2 with h |
      h <;> omega
  have hmem : ∀ {x}, x ∈ univ.image (ps true) ∪ univ.image (ps false) → ∃ b i, x = ps b i := by
    intro x hx; rcases mem_union.mp hx with h | h <;> rcases mem_image.mp h with ⟨i, _, rfl⟩
    exacts [⟨true, i, rfl⟩, ⟨false, i, rfl⟩]
  have hne : ∀ b, (univ.image (ps b)).Nonempty := fun b => ⟨_, mem_image_of_mem _ (mem_univ ⟨0,
    hq⟩)⟩
  refine (disjointBlockSwitch_maxAPLength hv (by omega)
    (A := univ.image (ps true)) (B := univ.image (ps false))
    ⟨disjoint_left.mpr fun _ h1 h2 => ?_, by have := card_pos.mpr (hne true); omega,
     fun x hx => ?_, fun x hx y hy hxy => ?_, fun j hj => ?_⟩).1 ⟨hne true, hne false⟩
  · rcases mem_image.mp h1 with ⟨i₁, _, rfl⟩; rcases mem_image.mp h2 with ⟨i₂, _, e⟩
    rcases hsp (fun h => by cases (hsi h).1) (hrg true i₁).1 (hrg true i₁).2
      (hrg false i₂).1 (hrg false i₂).2 with h | h <;> omega
  · rcases hmem hx with ⟨b, i, rfl⟩
    exact (hrg b i).2.trans (Nat.mul_le_mul_right B (by dsimp [sl]; split_ifs <;> omega))
  · rcases hmem hx with ⟨b₁, i₁, rfl⟩; rcases hmem hy with ⟨b₂, i₂, rfl⟩
    exact hsp (fun h => hxy (by rcases hsi h with ⟨rfl, rfl⟩; rfl))
      (hrg _ i₁).1 (hrg _ i₁).2 (hrg _ i₂).1 (hrg _ i₂).2
  · rw [sum_image fun _ _ _ _ h => hpi _ h, sum_image fun _ _ _ _ h => hpi _ h]
    refine Int.ofNat.inj (sub_eq_zero.mp (show ((∑ i, v (ps true i + j) : ℕ) : ℤ) -
      ((∑ i, v (ps false i + j) : ℕ) : ℤ) = 0 by
      rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib, ← hdig j hj]
      exact sum_congr rfl fun i _ => by cases h : τ i <;> simp [ps, B, h]))

/-- For `p in [0, 1]` and `0 < c < sqrt(2 log 2)`, a.s. `maxAPLength >= exp(c sqrt(log N))`. -/
theorem allBias_maxAPLength_every_lt_sqrt_two_log_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {u : ℕ → Ω → ℕ} (hu : IsIIDBernoulliSeq μ p u)
    (c : ℝ) (hc0 : 0 < c) (hc : c < Real.sqrt (2 * Real.log 2)) :
    ∀ᵐ ω ∂μ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * Real.sqrt (Real.log (N : ℝ))) ≤ (maxAPLength (fun n => u n ω) N : ℝ) := by
  have hl2 := w_l2p
  have hbin := wr ⟨hu.1, hu.2.1, fun n => ⟨hp.1, hp.2, (hu.2.2 n).1, (hu.2.2 n).2⟩⟩
  have hdeg : ∀ {a B : ℝ}, 0 < a → ∃ N₁ : ℕ, ∀ N ≥ N₁, c * √(log N) + B ≤ a * log N :=
    fun {a B} ha => by
      set M := max ((c + 1) / a) (|B| + 1)
      rcases eventually_atTop.mp ((tendsto_sqrt_atTop.comp
        (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop M) with ⟨N₁, hN⟩
      refine ⟨max N₁ 1, fun N h => ?_⟩
      set y := √(log (N : ℝ))
      have hy : M ≤ y := hN N ((le_max_left _ _).trans h)
      have h1 : c + 1 ≤ y * a := (div_le_iff₀ ha).mp ((le_max_left _ _).trans hy)
      have h2 : |B| + 1 ≤ y := (le_max_right _ _).trans hy
      have h3 : y ≤ y * (a * y - c) :=
        le_mul_of_one_le_right (by linarith [abs_nonneg B]) (by linarith)
      have hsq : log (N : ℝ) = y ^ 2 :=
        (sq_sqrt (log_nonneg (Nat.one_le_cast.mpr ((le_max_right _ _).trans h)))).symm
      rw [hsq]; linarith [le_abs_self B, show a * y ^ 2 - c * y = y * (a * y - c) by ring]
  have hae_val : ∀ k, (∀ n, μ {ω | u n ω = k} = 1) → ∀ᵐ ω ∂μ, ∀ n, u n ω = k := fun k hk =>
    ae_all_iff.mpr fun n => ae_iff.mpr (by
      have hm : MeasurableSet {ω | u n ω = k} := hu.1 n (measurableSet_singleton k)
      exact (measure_compl hm (measure_ne_top μ _)).trans (by rw [measure_univ, hk n, tsub_self]))
  by_cases hp0 : p = 0
  · subst hp0
    rcases hdeg (a := 1) (B := 0) zero_lt_one with ⟨N₁, hN₁⟩
    filter_upwards [hbin, hae_val 0 fun n => by simpa using (hu.2.2 n).1] with ω hb h0
    refine ⟨max N₁ 1, fun N hN => ?_⟩
    have h1 : 1 ≤ N := (le_max_right _ _).trans hN
    rw [(maxAPLength_eq_self_iff hb).mpr h0 N h1, ← exp_log (by exact_mod_cast h1 : (0 : ℝ) < N)]
    exact exp_le_exp.mpr (by simpa using hN₁ N ((le_max_left _ _).trans hN))
  · by_cases hp1 : p = 1
    · subst hp1
      rcases hdeg (a := 1 / 2) (B := log (2 * √2)) (by norm_num) with ⟨N₁, hN₁⟩
      filter_upwards [hae_val 1 fun n => by simpa using (hu.2.2 n).2] with ω h1
      refine ⟨max N₁ 1, fun N hN => ?_⟩
      have hN' : 1 ≤ N := (le_max_right _ _).trans hN
      have hNp : (0 : ℝ) < N := by exact_mod_cast hN'
      refine ((exp_le_exp.mpr (show c * √(log N) ≤ 1 / 2 * log N - log (2 * √2) by
        linarith [hN₁ N ((le_max_left _ _).trans hN)])).trans_eq ?_).trans
        (allOnes_maxAPLength_lower h1 N hN')
      rw [exp_sub, exp_log (by positivity),
        show 1 / 2 * log (N : ℝ) = log (√N) by rw [log_sqrt hNp.le]; ring,
        exp_log (sqrt_pos.mpr hNp)]
    · have hpp : 0 < p := lt_of_le_of_ne hp.1 (Ne.symm hp0)
      have hpl : p < 1 := lt_of_le_of_ne hp.2 hp1
      have hc2 : c ^ 2 < 2 * log 2 := by
        have := mul_self_lt_mul_self hc0.le hc; rwa [← sq, ← sq, sq_sqrt (by positivity)] at this
      set lam := (2 * log 2 / c ^ 2) ^ ((1 : ℝ) / 5)
      have hlam : 1 < lam := one_lt_rpow ((one_lt_div (by positivity)).mpr hc2) (by norm_num)
      set ε := min (1 / 4) ((lam - 1) / 4)
      have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
      have hε1 : ε ≤ 1 / 4 := min_le_left _ _
      have h14 : 1 + 4 * ε ≤ lam := by linarith [min_le_right (1 / 4) ((lam - 1) / 4)]
      set Ac := 2 * (1 / 4 + ε) * (1 + ε) * (1 + ε) ^ 2
      have hgp : 0 < log 2 - c ^ 2 * Ac := sub_pos.mpr (by
        have h1 : (1 + 4 * ε) * (1 + ε) * (1 + ε) ^ 2 ≤ lam ^ 4 := by
          have := mul_le_mul h14 (show 1 + ε ≤ lam by linarith) (by positivity) (by positivity)
          have := mul_le_mul this (pow_le_pow_left₀ (by positivity) (show 1 + ε ≤ lam by linarith)
            2)
            (by positivity) (by positivity)
          linarith [show lam * lam * lam ^ 2 = lam ^ 4 by ring]
        have h2 : lam ^ 4 < 2 * log 2 / c ^ 2 := (lt_mul_of_one_lt_right (by positivity)
          hlam).trans_eq
          (by rw [← pow_succ, ← rpow_natCast, ← rpow_mul (by positivity)]; norm_num)
        have := mul_lt_mul_of_pos_left (h1.trans_lt h2) (show 0 < c ^ 2 / 2 by positivity)
        rw [show c ^ 2 / 2 * (2 * log 2 / c ^ 2) = log 2 by field_simp] at this
        linarith [show c ^ 2 * Ac = c ^ 2 / 2 * ((1 + 4 * ε) * (1 + ε) * (1 + ε) ^ 2) by
          dsimp only [Ac]; ring])
      rcases gs_pairedSlot_fail_prob_bound p ε ε hpp hpl hε0 hε1 hε0 (by linarith)
        with ⟨C₀, hC₀, R₀, hR₀, hpr⟩
      let rS (k : ℕ) := ⌈(1 + ε) ^ k⌉₊
      let qF (r : ℕ) := ⌈(1 / 4 + ε) * (r : ℝ)⌉₊
      let SF (r : ℕ) := ⌈ε * (r : ℝ)⌉₊
      let BF (r : ℕ) := SF r + r - 1
      let KF (r : ℕ) := 2 * qF r * BF r + 1
      let qg := (1 + ε) ^ (-(1 : ℝ) / 8)
      have hrT : Tendsto rS atTop atTop := tendsto_atTop.mpr fun M =>
        ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1 + ε)).eventually_ge_atTop
          (M : ℝ)).mono fun _ h => Nat.cast_le.mp (h.trans (Nat.le_ceil _))
      rcases eventually_atTop.mp (hrT.eventually_ge_atTop
        (max R₀ (⌈64 * c ^ 2 / (log 2 - c ^ 2 * Ac)⌉₊ + 4))) with ⟨kb, hkb⟩
      have hbc := wu (E := fun k => {ω | ¬ ∃ (α β : Fin (qF (rS k)) → Fin (SF (rS k)))
          (τ : Fin (qF (rS k)) → Bool), ∀ j, j + 1 < rS k →
          ∑ i : Fin (qF (rS k)), (if τ i then (1 : ℤ) else -1) *
            ((u (2 * i.1 * BF (rS k) + (α i).1 + j) ω : ℤ) -
              (u ((2 * i.1 + 1) * BF (rS k) + (β i).1 + j) ω : ℤ)) = 0})
        (f := fun k => C₀ * qg ^ k) (fun _ => by positivity)
        ((summable_geometric_of_lt_one (by positivity)
          (rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num))).mul_left C₀)
        ⟨kb, fun k hk => (hpr (rS k) ((le_max_left _ _).trans (hkb k hk)) μ u hu.1 hu.2.1
          hu.2.2).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
          rw [show (-(1 : ℝ) / 8) = -(1 / 8) by ring, rpow_neg (by positivity),
            ← rpow_natCast qg, ← rpow_mul (by positivity), mul_comm (-(1 : ℝ) / 8),
            rpow_mul (by positivity), rpow_natCast, show (-(1 : ℝ) / 8) = -(1 / 8) by ring,
            rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (rpow_le_rpow (by positivity) (Nat.le_ceil _) (by
            norm_num)))
          hC₀.le))⟩
      filter_upwards [hbin, hbc] with ω hb ⟨k₀, hk₀⟩
      refine ⟨2 ^ KF (rS (max k₀ kb)), fun N hN => ?_⟩
      rcases w_step (K := fun k => KF (rS k)) hN (by
        rcases eventually_atTop.mp (hrT.eventually_gt_atTop N) with ⟨kN, hkN⟩
        refine ⟨max (max k₀ kb) kN, le_max_left _ _, ?_⟩
        set r' := rS (max (max k₀ kb) kN + 1)
        have hr' : N < r' := hkN _ (by linarith [le_max_right (max k₀ kb) kN])
        have hr'p : (0 : ℝ) < r' := Nat.cast_pos.mpr (by omega)
        have hq1 : 1 ≤ qF r' := Nat.ceil_pos.mpr (by positivity)
        have hS1 : 1 ≤ SF r' := Nat.ceil_pos.mpr (by positivity)
        have hK' : r' ≤ KF r' := by
          have hB : r' ≤ BF r' := by dsimp only [BF]; omega
          have := Nat.mul_le_mul (show 1 ≤ 2 * qF r' by omega) hB; dsimp only [KF]; omega
        exact (hr'.trans_le hK').trans Nat.lt_two_pow_self)
        with ⟨k, hk, hge, _, h1, hlN⟩
      have ⟨α, β, τ, hdg⟩ := not_not.mp (hk₀ k ((le_max_left _ _).trans hk))
      have hrb := hkb k ((le_max_right _ _).trans hk)
      have hr4 : 4 ≤ rS k := hR₀.trans ((le_max_left _ _).trans hrb)
      have hrp : (0 : ℝ) < rS k := by exact_mod_cast (by omega : 0 < rS k)
      have hap : 2 ^ rS k ≤ maxAPLength (fun n => u n ω) N :=
        (wA hb (by omega) (Nat.ceil_pos.mpr (by positivity)) (Nat.ceil_pos.mpr (by positivity))
          hdg).trans (we _ hge)
      set rk : ℝ := (rS k : ℝ); set rk1 : ℝ := (rS (k + 1) : ℝ)
      have hr1p : 1 ≤ rS (k + 1) := Nat.one_le_cast.mp
        ((one_le_pow₀ (by linarith : 1 ≤ 1 + ε)).trans (Nat.le_ceil _))
      have hr1l : rk1 ≤ (1 + ε) * rk + 1 := (Nat.ceil_lt_add_one (by positivity)).le.trans (by
        have hm := mul_le_mul_of_nonneg_left (Nat.le_ceil ((1 + ε) ^ k)) (show 0 ≤ 1 + ε by
          linarith)
        rw [pow_succ, mul_comm]; linarith)
      have hKl : (KF (rS (k + 1)) : ℝ) ≤ Ac * rk ^ 2 + 64 * rk := by
        have hql : (qF (rS (k + 1)) : ℝ) ≤ (1 / 4 + ε) * rk1 + 1 := (Nat.ceil_lt_add_one (by
          positivity)).le
        have hBl : (BF (rS (k + 1)) : ℝ) ≤ (1 + ε) * rk1 + 1 := by
          have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ε * rk1)).le
          simp only [BF, Nat.cast_sub (by omega : 1 ≤ SF (rS (k + 1)) + rS (k + 1)), Nat.cast_add,
            Nat.cast_one]
          linarith
        have hm := mul_le_mul hql hBl (Nat.cast_nonneg _) (by positivity)
        have hr4' : (4 : ℝ) ≤ rk := Nat.ofNat_le_cast.mpr hr4
        have h3r : rk1 ≤ 3 * rk := by linarith [mul_le_mul_of_nonneg_right hε1 hrp.le]
        have hsq : rk1 ^ 2 ≤ (1 + ε) ^ 2 * rk ^ 2 + 8 * rk := by
          linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hr1l 2, mul_le_mul_of_nonneg_right hε1
            hrp.le]
        have hcl : 2 * (1 / 4 + ε) * (1 + ε) ≤ 2 := by
          linarith [mul_le_mul (show 1 / 4 + ε ≤ 1 / 2 by linarith) (show 1 + ε ≤ 2 by linarith)
            (by positivity) (by norm_num)]
        have hK : (KF (rS (k + 1)) : ℝ) = 2 * qF (rS (k + 1)) * BF (rS (k + 1)) + 1 := by simp [KF]
        have hsA := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * (1 / 4 + ε) * (1 + ε))
        have hsB := mul_le_mul_of_nonneg_right hcl hrp.le
        have hsC := mul_le_mul_of_nonneg_right (show 2 * (1 / 4 + ε + (1 + ε)) ≤ 5 by linarith)
          (Nat.cast_nonneg (rS (k + 1)))
        have hsD : 2 * (1 / 4 + ε) * (1 + ε) * ((1 + ε) ^ 2 * rk ^ 2) = Ac * rk ^ 2 := by
          dsimp only [Ac]; ring
        linarith
      have hgr : 64 * c ^ 2 ≤ (log 2 - c ^ 2 * Ac) * rk := by
        have : 64 * c ^ 2 / (log 2 - c ^ 2 * Ac) ≤ rk := (Nat.le_ceil _).trans
          (Nat.cast_le.mpr (by have := (le_max_right _ _).trans hrb; omega))
        linarith [(div_le_iff₀ hgp).mp this, mul_comm rk (log 2 - c ^ 2 * Ac)]
      have hcK : c ^ 2 * KF (rS (k + 1)) ≤ rk ^ 2 * log 2 := by
        linarith [mul_le_mul_of_nonneg_left hKl (sq_nonneg c), mul_le_mul_of_nonneg_right hgr
          hrp.le]
      refine ((exp_le_exp.mpr (le_of_sq_le_sq ?_ (by positivity))).trans_eq (w_2r (rS k))).trans
        (by exact_mod_cast hap)
      rw [mul_pow, sq_sqrt (log_nonneg (by exact_mod_cast h1))]
      linarith [mul_le_mul_of_nonneg_left hlN (sq_nonneg c), mul_le_mul_of_nonneg_right hcK hl2.le]

/-- Almost-sure `liminf log(maxAPLength) / sqrt(log N) >= sqrt(2 log 2)` for `p in [0, 1]`. -/
theorem allBias_maxAPLength_liminf {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {u : ℕ → Ω → ℕ} (hu : IsIIDBernoulliSeq μ p u) :
    ∀ᵐ ω ∂μ,
      ((Real.sqrt (2 * Real.log 2) : ℝ) : EReal) ≤
        Filter.liminf (fun N : ℕ =>
          ((Real.log (maxAPLength (fun n => u n ω) N : ℝ) /
            Real.sqrt (Real.log (N : ℝ)) : ℝ) : EReal))
          Filter.atTop := by
  set cs := √(2 * log 2)
  have hcs : 0 < cs := by have := w_l2p; positivity
  let cS (m : ℕ) := cs * (m + 1) / (m + 2)
  filter_upwards [ae_all_iff.mpr fun m => allBias_maxAPLength_every_lt_sqrt_two_log_two μ hp hu
    (cS m) (by positivity) ((div_lt_iff₀ (by positivity)).mpr
      (mul_lt_mul_of_pos_left (show (m : ℝ) + 1 < m + 2 by linarith) hcs))] with ω hω
  let rE (N : ℕ) : EReal := ((log (maxAPLength (fun n => u n ω) N : ℝ) / √(log N) : ℝ) : EReal)
  have hge : ∀ m, (cS m : EReal) ≤ liminf rE atTop := fun m => by
    rcases hω m with ⟨N₀, hN₀⟩
    refine le_liminf_of_le ⟨⊤, fun _ _ => le_top⟩ (eventually_atTop.mpr ⟨max N₀ 2, fun N hN =>
      EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (sqrt_pos.mpr (log_pos (by
        exact_mod_cast (show 1 < N by have := (le_max_right N₀ 2).trans hN; omega))))).mpr ?_)⟩)
    simpa using log_le_log (exp_pos _) (hN₀ N ((le_max_left _ _).trans hN))
  generalize liminf rE atTop = L at hge ⊢
  induction L using EReal.rec with
  | bot => exact absurd (hge 0) (EReal.bot_lt_coe _).not_ge
  | top => exact le_top
  | coe y =>
    refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h => ?_)
    set m := ⌈cs / (cs - y)⌉₊
    have h1 := (div_lt_iff₀ (sub_pos.mpr h)).mp
      ((Nat.le_ceil (cs / (cs - y))).trans_lt (show (m : ℝ) < m + 2 by linarith))
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < m + 2)).mp
      (show cs * (m + 1) / (m + 2) ≤ y from EReal.coe_le_coe_iff.mp (hge m))
    linarith
private theorem wC {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : ℕ → Ω → ℕ}
    (hm : ∀ n, Measurable (u n)) (hi : iIndepFun u μ)
    (hf : ∀ n, μ {ω | u n ω = 0} = 1 / 2 ∧ μ {ω | u n ω = 1} = 1 / 2) :
    IsIIDBernoulliSeq μ (1 / 2) u :=
  ⟨hm, hi, fun n => by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat, ← one_div]; exact hf n⟩

/-- Fair `Bernoulli(1/2)` explicit `c = 1` lower bound and `sqrt(2 log 2)` liminf bound. -/
theorem fairBits_maxAPLength_unit_constant {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (u : ℕ → Ω → ℕ) (hmeas : ∀ n : ℕ, Measurable (u n))
    (hind : ProbabilityTheory.iIndepFun u μ)
    (hfair : ∀ n : ℕ, μ {ω : Ω | u n ω = 0} = 1 / 2 ∧ μ {ω : Ω | u n ω = 1} = 1 / 2) :
    (∀ᵐ ω ∂μ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        Real.exp (Real.sqrt (Real.log (N : ℝ))) ≤ (maxAPLength (fun n => u n ω) N : ℝ)) ∧
      (∀ᵐ ω ∂μ,
        ((Real.sqrt (2 * Real.log 2) : ℝ) : EReal) ≤
          Filter.liminf (fun N : ℕ =>
            ((Real.log (maxAPLength (fun n => u n ω) N : ℝ) /
              Real.sqrt (Real.log (N : ℝ)) : ℝ) : EReal))
            Filter.atTop) := by
  have hm : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨?_, allBias_maxAPLength_liminf μ hm (wC hmeas hind hfair)⟩
  simpa using allBias_maxAPLength_every_lt_sqrt_two_log_two μ hm (wC hmeas hind hfair)
    1 zero_lt_one (lt_sqrt_of_sq_lt (by linarith [w_l2]))

/-- Almost-sure `exp(c sqrt(log N))` lower bound for fair bits (Hegyvari-Pham-Xue Eq. (22)). -/
theorem fairBits_maxAPLength_lower :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure μ] (u : ℕ → Ω → ℕ),
        (∀ n : ℕ, Measurable (u n)) →
        ProbabilityTheory.iIndepFun u μ →
        (∀ n : ℕ,
          μ {ω : Ω | u n ω = 0} = 1 / 2 ∧ μ {ω : Ω | u n ω = 1} = 1 / 2) →
        ∀ᵐ ω ∂μ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          Real.exp (c * Real.sqrt (Real.log (N : ℝ))) ≤
            (maxAPLength (fun n => u n ω) N : ℝ) := by
  exact ⟨1, zero_lt_one, fun _ _ μ _ u hm hi hf => by
    simpa using (fairBits_maxAPLength_unit_constant μ u hm hi hf).1⟩

/-- Canonical fair-coin realization of the `c = 1`, `sqrt(2 log 2)`, and switch-barrier bounds. -/
theorem canonicalFairBits_maxAPLength_sharp :
    MeasureTheory.IsProbabilityMeasure fairCoinMeasure ∧
      (∀ n : ℕ, Measurable (canonicalFairBit n)) ∧
      ProbabilityTheory.iIndepFun canonicalFairBit fairCoinMeasure ∧
      (∀ n : ℕ,
        fairCoinMeasure {ω : ℕ → Bool | canonicalFairBit n ω = 0} = 1 / 2 ∧
          fairCoinMeasure {ω : ℕ → Bool | canonicalFairBit n ω = 1} = 1 / 2) ∧
      (∀ᵐ ω ∂fairCoinMeasure, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        Real.exp (Real.sqrt (Real.log (N : ℝ))) ≤
          (maxAPLength (fun n => canonicalFairBit n ω) N : ℝ)) ∧
      (∀ᵐ ω ∂fairCoinMeasure,
        ((Real.sqrt (2 * Real.log 2) : ℝ) : EReal) ≤
          Filter.liminf (fun N : ℕ =>
            ((Real.log (maxAPLength (fun n => canonicalFairBit n ω) N : ℝ) /
              Real.sqrt (Real.log (N : ℝ)) : ℝ) : EReal)) Filter.atTop) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        ∀ᵐ ω ∂fairCoinMeasure, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
          ∀ A B : Finset ℕ,
            ¬ IsDisjointBlockSwitch (fun n => canonicalFairBit n ω) r
              (Nat.floor ((1 / 2 - ε) * (r : ℝ) ^ 2)) A B) := by
  let ν : ℕ → Measure Bool := fun _ =>
    ((1 : ENNReal) / 2) • Measure.dirac false + ((1 : ENNReal) / 2) • Measure.dirac true
  have hν : ∀ n, IsProbabilityMeasure (ν n) := fun _ =>
    ⟨by simp [ν, ← two_mul, ENNReal.mul_inv_cancel]⟩
  have hx : ∀ (f : ℕ → Measure Bool) [∀ n, IsProbabilityMeasure (f n)], IsProbabilityMeasure
    (Measure.infinitePi f) ∧ iIndepFun (fun n (ω : ℕ → Bool) => ω n) (Measure.infinitePi f) ∧ ∀ n,
    (Measure.infinitePi f).map (fun ω => ω n) = f n := fun f _ => ⟨inferInstance,
    iIndepFun_infinitePi fun _ => measurable_id, Measure.infinitePi_map_eval f⟩
  rcases @hx ν hν with ⟨hpr, hci, hmp⟩
  have hm : ∀ n, Measurable (canonicalFairBit n) := fun n =>
    (measurable_of_countable fun b : Bool => if b then 1 else 0).comp (measurable_pi_apply n)
  have hi : iIndepFun canonicalFairBit fairCoinMeasure :=
    hci.comp (fun _ b => if b then 1 else 0) fun _ => measurable_of_countable _
  have hf : ∀ n, fairCoinMeasure {ω | canonicalFairBit n ω = 0} = 1 / 2 ∧
      fairCoinMeasure {ω | canonicalFairBit n ω = 1} = 1 / 2 := fun n => by
    have h1 : ∀ b k, (∀ c : Bool, (if c then 1 else 0) = k ↔ c = b) →
        fairCoinMeasure {ω | canonicalFairBit n ω = k} = 1 / 2 := fun b k hbk => by
      rw [show {ω : ℕ → Bool | canonicalFairBit n ω = k} = (fun ω => ω n) ⁻¹' {b} by
        ext ω; simp [canonicalFairBit, hbk],
        ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton b),
        show fairCoinMeasure.map _ = ν n from hmp n]
      cases b <;> simp [ν]
    exact ⟨h1 false 0 fun c => by cases c <;> simp, h1 true 1 fun c => by cases c <;> simp⟩
  have hmn := @fairBits_maxAPLength_unit_constant _ _ fairCoinMeasure hpr _ hm hi hf
  exact ⟨hpr, hm, hi, hf, hmn.1, hmn.2, fun ε h0 h1 =>
    @disjointBlockSwitch_barrier_allBias _ _ fairCoinMeasure hpr (1 / 2) ε
      (by norm_num) (by norm_num) h0 h1 _ (wC hm hi hf)⟩

end Probabilistic

end Arxiv260933067

end
