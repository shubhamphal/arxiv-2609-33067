module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

set_option maxSynthPendingDepth 3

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
/-- For binary `u`, `subsetSumSet u` equals `{m | 1 <= m}` iff `u = 0`. -/
theorem subsetSumSet_eq_pos_iff {u : ℕ → ℕ} (hu : IsBinarySeq u) :
    subsetSumSet u = {m : ℕ | 1 ≤ m} ↔ ∀ n : ℕ, u n = 0 := by
  sorry

/-- For binary `u`, `maxAPLength u N = N` for all `N >= 1` iff `u = 0`. -/
theorem maxAPLength_eq_self_iff {u : ℕ → ℕ} (hu : IsBinarySeq u) :
    (∀ N : ℕ, 1 ≤ N → maxAPLength u N = N) ↔ ∀ n : ℕ, u n = 0 := by
  sorry

/-- Disjoint `r`-block switch yields `2^r <= maxAPLength u` at `2^(K + 1)` and `2^(K + 2)`. -/
theorem disjointBlockSwitch_maxAPLength {u : ℕ → ℕ} (hu : IsBinarySeq u) {r K : ℕ}
    (hr : 1 ≤ r) {A B : Finset ℕ} (hsw : IsDisjointBlockSwitch u r K A B) :
    (A.Nonempty ∧ B.Nonempty → 2 ^ r ≤ maxAPLength u (2 ^ (K + 1))) ∧
      2 ^ r ≤ maxAPLength u (2 ^ (K + 2)) := by
  sorry

/-- For `u = 1`, `maxAPLength u N >= sqrt N / (2 sqrt 2)` for all `N >= 1`. -/
theorem allOnes_maxAPLength_lower {u : ℕ → ℕ} (hu : ∀ n : ℕ, u n = 1) (N : ℕ) (hN : 1 ≤ N) :
    Real.sqrt (N : ℝ) / (2 * Real.sqrt 2) ≤ (maxAPLength u N : ℝ) := by
  sorry

/-- Every eventually periodic binary `u` achieves `c sqrt N <= maxAPLength u N`. -/
theorem eventuallyPeriodic_maxAPLength_lower {u : ℕ → ℕ} (hu : IsBinarySeq u) {n₀ q : ℕ}
    (hq : 1 ≤ q) (hper : ∀ n : ℕ, n₀ ≤ n → u (n + q) = u n) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → c * Real.sqrt (N : ℝ) ≤ (maxAPLength u N : ℝ) := by
  sorry

/-- Complexity `alpha r` yields `exp(c sqrt(log N)) <= maxAPLength` for `c < sqrt(log 2/alpha)`. -/
theorem linearFactorComplexity_maxAPLength_lower {u : ℕ → ℕ} (hu : IsBinarySeq u) {α : ℝ}
    (hα : 0 < α) (hcomp : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → (factorComplexity u (r - 1) : ℝ) ≤ α * r)
    (c : ℝ) (hc0 : 0 < c) (hc : c < Real.sqrt (Real.log 2 / α)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * Real.sqrt (Real.log (N : ℝ))) ≤ (maxAPLength u N : ℝ) := by
  sorry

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
  sorry

/-- Complexity `C r^beta` forces `exp(c (log N)^(1/(beta + 1))) <= maxAPLength u N`. -/
theorem polyFactorComplexity_maxAPLength_lower {u : ℕ → ℕ} (hu : IsBinarySeq u) {C β : ℝ}
    (hC : 0 < C) (hβ : 1 ≤ β)
    (hcomp : ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      (factorComplexity u (r - 1) : ℝ) ≤ C * (r : ℝ) ^ β) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * (Real.log (N : ℝ)) ^ (1 / (β + 1))) ≤ (maxAPLength u N : ℝ) := by
  sorry

/-- Uniform `exp(c sqrt(log N / log(log N)))` AP lower bound for all binary `u`. -/
theorem universal_maxAPLength_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ u : ℕ → ℕ, IsBinarySeq u → ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * Real.sqrt (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))) ≤
        (maxAPLength u N : ℝ) := by
  sorry

end Deterministic
section Probabilistic
open Finset Filter MeasureTheory ProbabilityTheory Real
/-- Summable inhomogeneous bias yields almost-sure linear `maxAPLength`. -/
theorem summableBias_linear_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {p : ℕ → ℝ} {u : ℕ → Ω → ℕ} (hu : IsIndepBernoulliSeq μ p u) (hsum : Summable p) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ≤ (maxAPLength (fun n => u n ω) N : ℝ) := by
  sorry

/-- Bias `O(n^(-alpha))` yields a.s. `exp(c (log N)^alpha)` APs for `c < (log 2)^(1 - alpha)`. -/
theorem decayingBias_stretchedExp_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {p : ℕ → ℝ} {u : ℕ → Ω → ℕ} (hu : IsIndepBernoulliSeq μ p u)
    (hp : ∀ n : ℕ, n₀ ≤ n → p n ≤ (n : ℝ) ^ (-α))
    (c : ℝ) (hc0 : 0 < c) (hc : c < (Real.log 2) ^ (1 - α)) :
    ∀ᵐ ω ∂μ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * (Real.log (N : ℝ)) ^ α) ≤ (maxAPLength (fun n => u n ω) N : ℝ) := by
  sorry

/-- Disjoint `r`-block switches fail below `(1/2 - eps) r^2` a.s. for `p in (0, 1)`. -/
theorem disjointBlockSwitch_barrier_allBias {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {u : ℕ → Ω → ℕ} (hu : IsIIDBernoulliSeq μ p u) :
    ∀ᵐ ω ∂μ, ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∀ A B : Finset ℕ,
        ¬ IsDisjointBlockSwitch (fun n => u n ω) r
          (Nat.floor ((1 / 2 - ε) * (r : ℝ) ^ 2)) A B := by
  sorry

/-- For `p in [0, 1]` and `0 < c < sqrt(2 log 2)`, a.s. `maxAPLength >= exp(c sqrt(log N))`. -/
theorem allBias_maxAPLength_every_lt_sqrt_two_log_two {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {u : ℕ → Ω → ℕ} (hu : IsIIDBernoulliSeq μ p u)
    (c : ℝ) (hc0 : 0 < c) (hc : c < Real.sqrt (2 * Real.log 2)) :
    ∀ᵐ ω ∂μ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      Real.exp (c * Real.sqrt (Real.log (N : ℝ))) ≤ (maxAPLength (fun n => u n ω) N : ℝ) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Probabilistic
end Arxiv260933067

end
