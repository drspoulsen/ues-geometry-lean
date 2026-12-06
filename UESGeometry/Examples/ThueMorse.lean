/-
Copyright (c) 2026 Dylan Poulsen, John M. Davis, and Ian A. Gravagne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen, John M. Davis, Ian A. Gravagne
-/
import UESGeometry.Examples.DiscreteSeq

/-!
# Example 5.1.4: The Mean-Stationary, Non-Periodic Thue–Morse Time Scale

Formalization of Section 5.1.4 of Poulsen's dissertation (and Poulsen, Davis, & Gravagne,
*DCDIS Series A*, 25(3), 159–173, 2018):

The discrete time scale `T_TM = {0, t_1, t_2, ...}` whose graininess sequence is the
Thue–Morse sequence on `{1, 2}`:
`μ(t_0) = 1`, `μ(t_{2n}) = μ(t_n)`, `μ(t_{2n+1}) = 3 - μ(t_n)`.

## Main results

* `UESGeometry.not_isPeriodic_thueMorse`: `T_TM` is not periodic for any `P > 0`.
* `UESGeometry.avgGraininess_thueMorse`: `δ(T_TM) = 5 / 3`.
* `UESGeometry.isMeanStationary_thueMorse`: `T_TM` is mean-stationary with respect to `5 / 3`
  with exact uniform bound `K = 4 / 3` (establishing that mean-stationary time scales strictly
  generalize periodic time scales, and hence `H_{5/3} ∩ ℛ ⊆ US(T_TM)` by Theorem 5.3).
-/

namespace UESGeometry

open Complex Real Set Filter MeasureTheory Topology TimeScale

/-- The Thue–Morse sequence on `{1, 2}`: `a(0) = 1`, `a(2n) = a(n)`, `a(2n + 1) = 3 - a(n)`. -/
def thueMorseVal : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
      if (n + 1) % 2 = 0 then thueMorseVal ((n + 1) / 2)
      else 3 - thueMorseVal ((n + 1) / 2)

@[simp] lemma thueMorseVal_zero : thueMorseVal 0 = 1 := by rw [thueMorseVal]

lemma thueMorseVal_two_mul (n : ℕ) : thueMorseVal (2 * n) = thueMorseVal n := by
  cases n with
  | zero => simp
  | succ k =>
    have hpos : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hpos, thueMorseVal]
    have heven : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
    rw [ite_eq_left heven, hdiv]

lemma thueMorseVal_two_mul_add_one (n : ℕ) :
    thueMorseVal (2 * n + 1) = 3 - thueMorseVal n := by
  rw [thueMorseVal]
  have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [ite_eq_right hodd, hdiv]

lemma thueMorseVal_eq_one_or_two (n : ℕ) : thueMorseVal n = 1 ∨ thueMorseVal n = 2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact Or.inl thueMorseVal_zero
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by norm_num)
      have hsub := ih ((m + 1) / 2) hlt
      rw [thueMorseVal]
      split_ifs
      · exact hsub
      · rcases hsub with h1 | h2
        · right; omega
        · left; omega

/-- Real-valued Thue–Morse graininess sequence in `{1, 2}`. -/
def thueMorseGraininess (n : ℕ) : ℝ := (thueMorseVal n : ℝ)

lemma one_le_thueMorseGraininess (n : ℕ) : (1 : ℝ) ≤ thueMorseGraininess n := by
  unfold thueMorseGraininess
  rcases thueMorseVal_eq_one_or_two n with h | h <;> simp [h]

lemma thueMorseGraininess_le_two (n : ℕ) : thueMorseGraininess n ≤ 2 := by
  unfold thueMorseGraininess
  rcases thueMorseVal_eq_one_or_two n with h | h <;> simp [h]

/-- The Thue–Morse discrete time scale from Section 5.1.4. -/
def thueMorseTimeScale : TimeScale :=
  seqTimeScale thueMorseGraininess 1 one_pos one_le_thueMorseGraininess

lemma zero_mem_thueMorseTimeScale : (0 : ℝ) ∈ (thueMorseTimeScale : Set ℝ) :=
  zero_mem_seqTimeScale one_pos one_le_thueMorseGraininess

lemma thueMorseTimeScale_unbounded :
    ∀ a : ℝ, ∃ t, t ∈ (thueMorseTimeScale : Set ℝ) ∧ a ≤ t :=
  seqTimeScale_unbounded one_pos one_le_thueMorseGraininess

lemma thueMorseTimeScale_mu_le :
    ∀ t ∈ (thueMorseTimeScale : Set ℝ), thueMorseTimeScale.μ t ≤ 2 :=
  seqTimeScale_mu_le one_pos one_le_thueMorseGraininess thueMorseGraininess_le_two

/-- The Thue–Morse sequence is not periodic for any positive integer period `p > 0`. -/
lemma thueMorseVal_not_periodic (p : ℕ) (hp : 0 < p) :
    ¬ ∀ n : ℕ, thueMorseVal (n + p) = thueMorseVal n := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hper
    by_cases heven : p % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, p = 2 * k := ⟨p / 2, by omega⟩
      have hk_pos : 0 < k := by omega
      have hk_lt : k < 2 * k := by omega
      refine ih k hk_lt hk_pos fun n ↦ ?_
      have h := hper (2 * n)
      rw [show 2 * n + 2 * k = 2 * (n + k) by omega,
        thueMorseVal_two_mul, thueMorseVal_two_mul] at h
      exact h
    · obtain ⟨r, rfl⟩ : ∃ r, p = 2 * r + 1 := ⟨p / 2, by omega⟩
      have h1 : ∀ n, thueMorseVal (n + r) = 3 - thueMorseVal n := by
        intro n
        have h := hper (2 * n)
        rw [show 2 * n + (2 * r + 1) = 2 * (n + r) + 1 by omega,
          thueMorseVal_two_mul_add_one, thueMorseVal_two_mul] at h
        have hbounds := thueMorseVal_eq_one_or_two (n + r)
        have hbounds' := thueMorseVal_eq_one_or_two n
        omega
      have h2 : ∀ n, thueMorseVal (n + r + 1) = 3 - thueMorseVal n := by
        intro n
        have h := hper (2 * n + 1)
        rw [show 2 * n + 1 + (2 * r + 1) = 2 * (n + r + 1) by omega,
          thueMorseVal_two_mul, thueMorseVal_two_mul_add_one] at h
        exact h
      have heq : thueMorseVal (2 * r) = thueMorseVal (2 * r + 1) := by
        have a := h1 r
        have b := h2 r
        rw [show r + r = 2 * r by omega] at a
        rw [show r + r + 1 = 2 * r + 1 by omega] at b
        omega
      rw [thueMorseVal_two_mul, thueMorseVal_two_mul_add_one] at heq
      have hb := thueMorseVal_eq_one_or_two r
      omega

/-- **Section 5.1.4 (Aperiodicity)**: The Thue–Morse time scale is not periodic for any `P > 0`. -/
theorem not_isPeriodic_thueMorse (P : ℝ) : ¬ IsPeriodic thueMorseTimeScale P := by
  intro hper
  obtain ⟨p, hp, hseq⟩ :=
    seqTimeScale_periodic_implies_seq_periodic one_pos one_le_thueMorseGraininess hper
  refine thueMorseVal_not_periodic p hp fun n ↦ ?_
  have h := hseq n
  unfold thueMorseGraininess at h
  exact Nat.cast_injective h

private lemma thueMorse_pair_sums (k : ℕ) :
    thueMorseGraininess (2 * k) + thueMorseGraininess (2 * k + 1) = 3 ∧
    (thueMorseGraininess (2 * k)) ^ 2 + (thueMorseGraininess (2 * k + 1)) ^ 2 = 5 := by
  unfold thueMorseGraininess
  rw [thueMorseVal_two_mul, thueMorseVal_two_mul_add_one]
  rcases thueMorseVal_eq_one_or_two k with h | h <;> (rw [h]; norm_num)

private lemma thueMorse_even_sums (k : ℕ) :
    seqPos thueMorseGraininess (2 * k) = 3 * (k : ℝ) ∧
    ∑ i ∈ Finset.range (2 * k), (thueMorseGraininess i) ^ 2 = 5 * (k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ⟨hp1, hp2⟩ := thueMorse_pair_sums k
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, seqPos_succ, seqPos_succ, ih.1]
      push_cast
      linarith
    · rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih.2]
      push_cast
      linarith

/-- The cumulative excess `∑_{i < n} (g_i² - (5/3) g_i)` takes values only in `[-2/3, 2/3]`. -/
private lemma thueMorse_excess_bounds (n : ℕ) :
    -(2 / 3 : ℝ) ≤
        (∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) -
          (5 / 3 : ℝ) * seqPos thueMorseGraininess n ∧
      (∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) -
          (5 / 3 : ℝ) * seqPos thueMorseGraininess n ≤ 2 / 3 := by
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have ⟨h1, h2⟩ := thueMorse_even_sums k
    rw [show k + k = 2 * k by omega, h1, h2]
    constructor <;> linarith
  · have ⟨h1, h2⟩ := thueMorse_even_sums k
    rw [Finset.sum_range_succ, seqPos_succ, h1, h2]
    unfold thueMorseGraininess
    rcases thueMorseVal_eq_one_or_two (2 * k) with h | h <;>
      (rw [h]; push_cast; constructor <;> linarith)

/-- **Section 5.1.4 (Average Graininess)**: The Thue–Morse time scale has average graininess
`δ(T_TM) = 5 / 3`. -/
theorem avgGraininess_thueMorse :
    avgGraininess thueMorseTimeScale 0 = 5 / 3 := by
  unfold thueMorseTimeScale
  rw [avgGraininess_seqTimeScale_eq_nat_limsup one_pos one_le_thueMorseGraininess]
  have hrecip : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have herr : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) / seqPos thueMorseGraininess n - 5 / 3)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrecip.neg hrecip ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpos : (n : ℝ) ≤ seqPos thueMorseGraininess n := by
        simpa using seqPos_ge_mul one_le_thueMorseGraininess n
      have hspos : 0 < seqPos thueMorseGraininess n := lt_of_lt_of_le hn' hpos
      have ⟨hlo, _⟩ := thueMorse_excess_bounds n
      have hEq :
          (∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) / seqPos thueMorseGraininess n -
              5 / 3 =
            ((∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) -
              (5 / 3 : ℝ) * seqPos thueMorseGraininess n) / seqPos thueMorseGraininess n := by
        field_simp [hspos.ne']
      rw [hEq]
      have h1 : -(2 / 3 : ℝ) / (n : ℝ) ≤ -(2 / 3 : ℝ) / seqPos thueMorseGraininess n := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by norm_num) hn' hpos
      have h2 : -(2 / 3 : ℝ) / seqPos thueMorseGraininess n ≤
          ((∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) -
            (5 / 3 : ℝ) * seqPos thueMorseGraininess n) / seqPos thueMorseGraininess n :=
        div_le_div_of_nonneg_right hlo hspos.le
      rw [← neg_div]
      exact h1.trans h2
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hpos : (n : ℝ) ≤ seqPos thueMorseGraininess n := by
        simpa using seqPos_ge_mul one_le_thueMorseGraininess n
      have hspos : 0 < seqPos thueMorseGraininess n := lt_of_lt_of_le hn' hpos
      have ⟨_, hhi⟩ := thueMorse_excess_bounds n
      have hEq :
          (∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) / seqPos thueMorseGraininess n -
              5 / 3 =
            ((∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) -
              (5 / 3 : ℝ) * seqPos thueMorseGraininess n) / seqPos thueMorseGraininess n := by
        field_simp [hspos.ne']
      rw [hEq]
      have h1 :
          ((∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) -
            (5 / 3 : ℝ) * seqPos thueMorseGraininess n) / seqPos thueMorseGraininess n ≤
            (2 / 3 : ℝ) / seqPos thueMorseGraininess n :=
        div_le_div_of_nonneg_right hhi hspos.le
      have h2 : (2 / 3 : ℝ) / seqPos thueMorseGraininess n ≤ (2 / 3 : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) hn' hpos
      exact h1.trans h2
  have htend : Tendsto (fun n : ℕ ↦
      (∑ i ∈ Finset.range n, (thueMorseGraininess i) ^ 2) / seqPos thueMorseGraininess n)
      atTop (𝓝 (5 / 3 : ℝ)) := by
    simpa using herr.add_const (5 / 3 : ℝ)
  exact htend.limsup_eq

/-- **Section 5.1.4 (Mean-Stationarity)**: The Thue–Morse time scale is mean-stationary with
respect to `δ = 5 / 3` with exact constant `K = 4 / 3`:
`∫_u^v (μ(t) - 5 / 3) Δt ≤ 4 / 3` for all `u ≤ v` in `T_TM`. -/
theorem isMeanStationary_thueMorse :
    IsMeanStationary thueMorseTimeScale (5 / 3) := by
  rw [meanStationary_iff]
  refine ⟨4 / 3, by norm_num, ?_⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ huv
  have hmono := seqPos_strictMono (fun k ↦ lt_of_lt_of_le one_pos (one_le_thueMorseGraininess k))
  have hmn : m ≤ n := hmono.le_iff_le.mp huv
  have hI := seqTimeScale_deltaIntegral_mu one_pos one_le_thueMorseGraininess hmn
  change thueMorseTimeScale.deltaIntegral thueMorseTimeScale.μ
      (seqPos thueMorseGraininess m) (seqPos thueMorseGraininess n) -
    5 / 3 * (seqPos thueMorseGraininess n - seqPos thueMorseGraininess m) ≤ 4 / 3
  rw [show thueMorseTimeScale.deltaIntegral thueMorseTimeScale.μ
      (seqPos thueMorseGraininess m) (seqPos thueMorseGraininess n) =
      ∑ k ∈ Finset.Ico m n, (thueMorseGraininess k) ^ 2 from hI]
  rw [Finset.sum_Ico_eq_sub _ hmn]
  have ⟨hmlo, _⟩ := thueMorse_excess_bounds m
  have ⟨_, hnhi⟩ := thueMorse_excess_bounds n
  linarith

/-- Corollary of Theorem 5.3 + Section 5.1.4: `H_{5/3} ∩ ℛ ⊆ US(T_TM)`, even though `T_TM` is
not periodic. -/
theorem hilgerDisc_subset_US_thueMorse :
    Hδ thueMorseTimeScale 0 ∩ {z | thueMorseTimeScale.IsRegressive (fun _ ↦ z)} ⊆
      US thueMorseTimeScale := by
  apply hilgerDisc_inter_regressive_subset_US zero_mem_thueMorseTimeScale
    thueMorseTimeScale_unbounded
  rw [avgGraininess_thueMorse]
  exact isMeanStationary_thueMorse

end UESGeometry
