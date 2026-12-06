/-
Copyright (c) 2026 Dylan Poulsen, John M. Davis, and Ian A. Gravagne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen, John M. Davis, Ian A. Gravagne
-/
import UESGeometry.Examples.DiscreteSeq

/-!
# Examples 5.1.2.2 and 5.1.3 (Example 1): The Non-Periodic Scale `T_{1,2}^{n.p.}`

Formalization of Sections 5.1.2.2 and 5.1.3 (Example 1) of Poulsen's dissertation (and Poulsen,
Davis, & Gravagne, *DCDIS Series A*, 25(3), 159–173, 2018).

The discrete time scale `T_{1,2}^{n.p.}` has `t_0 = 0` and graininess sequence
`{1, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, ...}`
consisting of block `j` (`j = 0, 1, 2, ...`) with `j + 1` copies of `1` followed by `j + 1` copies
of `2`.

## Main results

* `UESGeometry.not_isPeriodic_nonPeriodic12`: `T_{1,2}^{n.p.}` is not periodic for any `P > 0`.
* `UESGeometry.avgGraininess_nonPeriodic12`: `δ(T_{1,2}^{n.p.}) = 5 / 3`.
* `UESGeometry.neg_eleven_tenths_mem_Hδ_nonPeriodic12`: `-11 / 10 ∈ H_{5/3}`.
* `UESGeometry.neg_eleven_tenths_not_mem_US_nonPeriodic12`: `-11 / 10 ∉ US(T_{1,2}^{n.p.})`,
  proving `H_δ ⊈ US` in general (even for regressive eigenvalues).
-/

namespace UESGeometry

open Complex Real Set Filter MeasureTheory Topology TimeScale

/-- Block index `j` such that `j * (j + 1) ≤ n < (j + 1) * (j + 2)`. -/
def npBlock (n : ℕ) : ℕ :=
  (Nat.sqrt (4 * n + 1) - 1) / 2

lemma npBlock_bounds (n : ℕ) :
    npBlock n * (npBlock n + 1) ≤ n ∧ n < (npBlock n + 1) * (npBlock n + 2) := by
  set s := Nat.sqrt (4 * n + 1) with hs
  have hs1 : 1 ≤ s := by
    rw [hs]
    exact Nat.le_sqrt.mpr (by omega)
  have hlo : s * s ≤ 4 * n + 1 := Nat.sqrt_le (4 * n + 1)
  have hhi : 4 * n + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (4 * n + 1)
  have hj : npBlock n = (s - 1) / 2 := rfl
  rw [hj]
  set j := (s - 1) / 2
  have hs_lo : 2 * j + 1 ≤ s := by omega
  have hs_hi : s + 1 ≤ 2 * j + 3 := by omega
  have h1 : (2 * j + 1) * (2 * j + 1) ≤ s * s := Nat.mul_le_mul hs_lo hs_lo
  have h2 : (s + 1) * (s + 1) ≤ (2 * j + 3) * (2 * j + 3) := Nat.mul_le_mul hs_hi hs_hi
  have hlo' : (2 * j + 1) * (2 * j + 1) ≤ 4 * n + 1 := h1.trans hlo
  have hhi' : 4 * n + 1 < (2 * j + 3) * (2 * j + 3) := hhi.trans_le h2
  constructor
  · nlinarith
  · nlinarith

lemma npBlock_eq_of_bounds {j n : ℕ}
    (h1 : j * (j + 1) ≤ n) (h2 : n < (j + 1) * (j + 2)) :
    npBlock n = j := by
  have ⟨hb1, hb2⟩ := npBlock_bounds n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : npBlock n + 1 ≤ j := hlt
    have hmul : (npBlock n + 1) * (npBlock n + 2) ≤ j * (j + 1) :=
      Nat.mul_le_mul hstep (by omega)
    omega
  · have hstep : j + 1 ≤ npBlock n := hgt
    have hmul : (j + 1) * (j + 2) ≤ npBlock n * (npBlock n + 1) :=
      Nat.mul_le_mul hstep (by omega)
    omega

/-- Graininess sequence `{1, 2, 1, 1, 2, 2, 1, 1, 1, 2, 2, 2, ...}` of `T_{1,2}^{n.p.}`. -/
def npGraininess (n : ℕ) : ℝ :=
  if n < (npBlock n + 1) ^ 2 then 1 else 2

lemma npGraininess_eq_one {j n : ℕ}
    (h1 : j * (j + 1) ≤ n) (h2 : n < (j + 1) ^ 2) :
    npGraininess n = 1 := by
  have hlt : n < (j + 1) * (j + 2) := by nlinarith
  rw [npGraininess, npBlock_eq_of_bounds h1 hlt, ite_eq_left h2]

lemma npGraininess_eq_two {j n : ℕ}
    (h1 : (j + 1) ^ 2 ≤ n) (h2 : n < (j + 1) * (j + 2)) :
    npGraininess n = 2 := by
  have hge : j * (j + 1) ≤ n := by nlinarith
  rw [npGraininess, npBlock_eq_of_bounds hge h2, ite_eq_right (not_lt.mpr h1)]

lemma one_le_npGraininess (n : ℕ) : (1 : ℝ) ≤ npGraininess n := by
  unfold npGraininess
  split_ifs <;> norm_num

lemma npGraininess_le_two (n : ℕ) : npGraininess n ≤ 2 := by
  unfold npGraininess
  split_ifs <;> norm_num

/-- The non-periodic discrete time scale `T_{1,2}^{n.p.}` from Sections 5.1.2.2 and 5.1.3. -/
def nonPeriodic12 : TimeScale :=
  seqTimeScale npGraininess 1 one_pos one_le_npGraininess

lemma zero_mem_nonPeriodic12 : (0 : ℝ) ∈ (nonPeriodic12 : Set ℝ) :=
  zero_mem_seqTimeScale one_pos one_le_npGraininess

lemma nonPeriodic12_unbounded :
    ∀ a : ℝ, ∃ t, t ∈ (nonPeriodic12 : Set ℝ) ∧ a ≤ t :=
  seqTimeScale_unbounded one_pos one_le_npGraininess

/-- `T_{1,2}^{n.p.}` is not periodic for any period `P > 0`. -/
theorem not_isPeriodic_nonPeriodic12 (P : ℝ) : ¬ IsPeriodic nonPeriodic12 P := by
  intro hper
  obtain ⟨p, hp, hseq⟩ :=
    seqTimeScale_periodic_implies_seq_periodic one_pos one_le_npGraininess hper
  let n := p * (p + 1) + 1
  have h1 : npGraininess n = 1 := by
    apply npGraininess_eq_one (j := p)
    · dsimp [n]; omega
    · dsimp [n]; nlinarith
  have h2 : npGraininess (n + p) = 2 := by
    apply npGraininess_eq_two (j := p)
    · dsimp [n]; nlinarith
    · dsimp [n]; nlinarith
  have heq := hseq n
  rw [h1, h2] at heq
  norm_num at heq

private lemma np_block_sums (j : ℕ) :
    (∑ k ∈ Finset.Ico (j * (j + 1)) ((j + 1) * (j + 2)), npGraininess k = 3 * ((j + 1 : ℕ) : ℝ)) ∧
    (∑ k ∈ Finset.Ico (j * (j + 1)) ((j + 1) * (j + 2)), (npGraininess k) ^ 2 =
      5 * ((j + 1 : ℕ) : ℝ)) := by
  have hle1 : j * (j + 1) ≤ (j + 1) ^ 2 := by nlinarith
  have hle2 : (j + 1) ^ 2 ≤ (j + 1) * (j + 2) := by nlinarith
  have hcard1 : ((j + 1) ^ 2 - j * (j + 1)) = j + 1 := by
    have : (j + 1) ^ 2 = j * (j + 1) + (j + 1) := by ring
    omega
  have hcard2 : ((j + 1) * (j + 2) - (j + 1) ^ 2) = j + 1 := by
    have : (j + 1) * (j + 2) = (j + 1) ^ 2 + (j + 1) := by ring
    omega
  constructor
  · rw [← Finset.sum_Ico_consecutive npGraininess hle1 hle2]
    have s1 : ∑ k ∈ Finset.Ico (j * (j + 1)) ((j + 1) ^ 2), npGraininess k = ((j + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk ↦
        npGraininess_eq_one (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
      simp [hcard1]
    have s2 : ∑ k ∈ Finset.Ico ((j + 1) ^ 2) ((j + 1) * (j + 2)), npGraininess k =
        2 * ((j + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk ↦
        npGraininess_eq_two (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
      simp [hcard2, mul_comm]
    rw [s1, s2]
    ring
  · rw [← Finset.sum_Ico_consecutive (fun k ↦ (npGraininess k) ^ 2) hle1 hle2]
    have s1 : ∑ k ∈ Finset.Ico (j * (j + 1)) ((j + 1) ^ 2), (npGraininess k) ^ 2 =
        ((j + 1 : ℕ) : ℝ) := by
      have hcongr : ∑ k ∈ Finset.Ico (j * (j + 1)) ((j + 1) ^ 2), (npGraininess k) ^ 2 =
          ∑ _k ∈ Finset.Ico (j * (j + 1)) ((j + 1) ^ 2), (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [npGraininess_eq_one (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
          norm_num
      rw [hcongr]
      simp [hcard1]
    have s2 : ∑ k ∈ Finset.Ico ((j + 1) ^ 2) ((j + 1) * (j + 2)), (npGraininess k) ^ 2 =
        4 * ((j + 1 : ℕ) : ℝ) := by
      have hcongr : ∑ k ∈ Finset.Ico ((j + 1) ^ 2) ((j + 1) * (j + 2)), (npGraininess k) ^ 2 =
          ∑ _k ∈ Finset.Ico ((j + 1) ^ 2) ((j + 1) * (j + 2)), (4 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [npGraininess_eq_two (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
          norm_num
      rw [hcongr]
      simp [hcard2, mul_comm]
    rw [s1, s2]
    ring

private lemma np_prefix_at_block (j : ℕ) :
    seqPos npGraininess (j * (j + 1)) = (3 / 2 : ℝ) * (j : ℝ) * ((j : ℝ) + 1) ∧
    ∑ k ∈ Finset.range (j * (j + 1)), (npGraininess k) ^ 2 =
      (5 / 2 : ℝ) * (j : ℝ) * ((j : ℝ) + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hle : j * (j + 1) ≤ (j + 1) * (j + 2) := by nlinarith
    have ⟨hb1, hb2⟩ := np_block_sums j
    constructor
    · rw [seqPos_eq_sum, ← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive npGraininess (Nat.zero_le _) hle,
        Nat.Ico_zero_eq_range, ← seqPos_eq_sum, ih.1, hb1]
      push_cast
      ring
    · rw [← Nat.Ico_zero_eq_range,
        ← Finset.sum_Ico_consecutive (fun k ↦ (npGraininess k) ^ 2) (Nat.zero_le _) hle,
        Nat.Ico_zero_eq_range, ih.2, hb2]
      push_cast
      ring

private lemma np_ratio_le_five_thirds (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ Finset.range n, (npGraininess k) ^ 2) / seqPos npGraininess n ≤ 5 / 3 := by
  have hpos : 0 < seqPos npGraininess n := by
    have h := seqPos_ge_mul one_le_npGraininess n
    have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    linarith
  rw [div_le_iff₀ hpos]
  set j := npBlock n
  have ⟨hlo, hhi⟩ := npBlock_bounds n
  have ⟨hpref1, hpref2⟩ := np_prefix_at_block j
  have hsplit1 : seqPos npGraininess n =
      seqPos npGraininess (j * (j + 1)) + ∑ k ∈ Finset.Ico (j * (j + 1)) n, npGraininess k := by
    rw [seqPos_eq_sum, seqPos_eq_sum, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive npGraininess (Nat.zero_le _) hlo, Nat.Ico_zero_eq_range]
  have hsplit2 : ∑ k ∈ Finset.range n, (npGraininess k) ^ 2 =
      ∑ k ∈ Finset.range (j * (j + 1)), (npGraininess k) ^ 2 +
        ∑ k ∈ Finset.Ico (j * (j + 1)) n, (npGraininess k) ^ 2 := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive (fun k ↦ (npGraininess k) ^ 2) (Nat.zero_le _) hlo,
      Nat.Ico_zero_eq_range]
  rw [hsplit1, hsplit2, hpref1, hpref2]
  by_cases hmid : n ≤ (j + 1) ^ 2
  · have hr1 : ∑ k ∈ Finset.Ico (j * (j + 1)) n, npGraininess k = ((n - j * (j + 1) : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk ↦
        npGraininess_eq_one (Finset.mem_Ico.mp hk).1 (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hmid)]
      simp [j]
    have hr2 : ∑ k ∈ Finset.Ico (j * (j + 1)) n, (npGraininess k) ^ 2 =
        ((n - j * (j + 1) : ℕ) : ℝ) := by
      have hcongr : ∑ k ∈ Finset.Ico (j * (j + 1)) n, (npGraininess k) ^ 2 =
          ∑ _k ∈ Finset.Ico (j * (j + 1)) n, (1 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [npGraininess_eq_one (Finset.mem_Ico.mp hk).1
            (lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hmid)]
          norm_num
      rw [hcongr]
      simp [j]
    rw [hr1, hr2]
    have hnn : (0 : ℝ) ≤ ((n - j * (j + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · have hmid' : (j + 1) ^ 2 ≤ n := le_of_not_ge hmid
    have hle1 : j * (j + 1) ≤ (j + 1) ^ 2 := by nlinarith
    have hcard1 : ((j + 1) ^ 2 - j * (j + 1)) = j + 1 := by
      have : (j + 1) ^ 2 = j * (j + 1) + (j + 1) := by ring
      omega
    have hr1 : ∑ k ∈ Finset.Ico (j * (j + 1)) n, npGraininess k =
        ((j + 1 : ℕ) : ℝ) + 2 * ((n - (j + 1) ^ 2 : ℕ) : ℝ) := by
      rw [← Finset.sum_Ico_consecutive npGraininess hle1 hmid']
      have s1 : ∑ k ∈ Finset.Ico (j * (j + 1)) ((j + 1) ^ 2), npGraininess k =
          ((j + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun k hk ↦
          npGraininess_eq_one (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
        simp [hcard1]
      have s2 : ∑ k ∈ Finset.Ico ((j + 1) ^ 2) n, npGraininess k =
          2 * ((n - (j + 1) ^ 2 : ℕ) : ℝ) := by
        rw [Finset.sum_congr rfl fun k hk ↦
          npGraininess_eq_two (Finset.mem_Ico.mp hk).1 (lt_trans (Finset.mem_Ico.mp hk).2 hhi)]
        simp [mul_comm, j]
      rw [s1, s2]
    have hr2 : ∑ k ∈ Finset.Ico (j * (j + 1)) n, (npGraininess k) ^ 2 =
        ((j + 1 : ℕ) : ℝ) + 4 * ((n - (j + 1) ^ 2 : ℕ) : ℝ) := by
      rw [← Finset.sum_Ico_consecutive (fun k ↦ (npGraininess k) ^ 2) hle1 hmid']
      have s1 : ∑ k ∈ Finset.Ico (j * (j + 1)) ((j + 1) ^ 2), (npGraininess k) ^ 2 =
          ((j + 1 : ℕ) : ℝ) := by
        have hcongr : ∑ k ∈ Finset.Ico (j * (j + 1)) ((j + 1) ^ 2), (npGraininess k) ^ 2 =
            ∑ _k ∈ Finset.Ico (j * (j + 1)) ((j + 1) ^ 2), (1 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [npGraininess_eq_one (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2]
            norm_num
        rw [hcongr]
        simp [hcard1]
      have s2 : ∑ k ∈ Finset.Ico ((j + 1) ^ 2) n, (npGraininess k) ^ 2 =
          4 * ((n - (j + 1) ^ 2 : ℕ) : ℝ) := by
        have hcongr : ∑ k ∈ Finset.Ico ((j + 1) ^ 2) n, (npGraininess k) ^ 2 =
            ∑ _k ∈ Finset.Ico ((j + 1) ^ 2) n, (4 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [npGraininess_eq_two (Finset.mem_Ico.mp hk).1
              (lt_trans (Finset.mem_Ico.mp hk).2 hhi)]
            norm_num
        rw [hcongr]
        simp [mul_comm, j]
      rw [s1, s2]
    rw [hr1, hr2]
    have hhi' : n < (j + 1) * (j + 2) := hhi
    have hrem_le : n - (j + 1) ^ 2 ≤ j + 1 := by
      have : (j + 1) * (j + 2) = (j + 1) ^ 2 + (j + 1) := by ring
      omega
    have hrem_le' : ((n - (j + 1) ^ 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hrem_le
    linarith

/-- **Section 5.1.2.2**: The average graininess of `T_{1,2}^{n.p.}` is `δ = 5 / 3`. -/
theorem avgGraininess_nonPeriodic12 :
    avgGraininess nonPeriodic12 0 = 5 / 3 := by
  unfold nonPeriodic12
  rw [avgGraininess_seqTimeScale_eq_nat_limsup one_pos one_le_npGraininess]
  let f : ℕ → ℝ := fun n ↦ (∑ k ∈ Finset.range n, (npGraininess k) ^ 2) / seqPos npGraininess n
  have hupper : ∀ᶠ n : ℕ in atTop, f n ≤ 5 / 3 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact np_ratio_le_five_thirds n hn
  have hlower_nonneg : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ f n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_
    have h := seqPos_ge_mul one_le_npGraininess n
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfreq : ∃ᶠ n : ℕ in atTop, (5 / 3 : ℝ) ≤ f n := by
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨(N + 1) * (N + 2), by nlinarith, ?_⟩
    have ⟨h1, h2⟩ := np_prefix_at_block (N + 1)
    dsimp [f]
    rw [h1, h2]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) := by positivity
    have hne : ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) ≠ 0 := hpos.ne'
    have heq : (5 / 2 : ℝ) * ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1) /
        ((3 / 2 : ℝ) * ((N + 1 : ℕ) : ℝ) * (((N + 1 : ℕ) : ℝ) + 1)) = 5 / 3 := by
      field_simp [hne]
    exact heq.ge
  exact le_antisymm
    (limsup_le_of_le (IsCoboundedUnder.of_frequently_ge hlower_nonneg.frequently) hupper)
    (le_limsup_of_frequently_le hfreq ⟨5 / 3, hupper⟩)

/-- `-11 / 10` belongs to `H_{δ(T_{1,2}^{n.p.})} = H_{5/3}`. -/
theorem neg_eleven_tenths_mem_Hδ_nonPeriodic12 :
    ((-11 / 10 : ℝ) : ℂ) ∈ Hδ nonPeriodic12 0 := by
  unfold Hδ
  rw [avgGraininess_nonPeriodic12, mem_hilgerDisc_iff (by norm_num : (0 : ℝ) < 5 / 3)]
  simp only [Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- `-11 / 10` is regressive on `T_{1,2}^{n.p.}` (since `1 + 1·(-11/10) = -1/10 ≠ 0` and
`1 + 2·(-11/10) = -6/5 ≠ 0`). -/
theorem neg_eleven_tenths_isRegressive_nonPeriodic12 :
    nonPeriodic12.IsRegressive (fun _ ↦ ((-11 / 10 : ℝ) : ℂ)) := by
  apply seqTimeScale_isRegressive_const one_pos one_le_npGraininess
  intro n
  unfold npGraininess
  split_ifs <;> norm_num

/-- **Section 5.1.3 (Example 1)**: `-11 / 10 ∈ H_{5/3} ∩ ℛ`, yet `-11 / 10 ∉ US(T_{1,2}^{n.p.})`.
Hence `H_δ ⊈ US` in general without a mean-stationarity hypothesis. -/
theorem neg_eleven_tenths_not_mem_US_nonPeriodic12 :
    ((-11 / 10 : ℝ) : ℂ) ∉ US nonPeriodic12 := by
  rintro ⟨M, α, hM, hα, hbound⟩
  have htend : Tendsto (fun N : ℕ ↦ ((6 / 5 : ℝ) ^ N)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htend (M + 1)).exists
  let m := (N + 1) ^ 2
  have hm_mem : seqPos npGraininess m ∈ (nonPeriodic12 : Set ℝ) :=
    seqPos_mem_seqTimeScale one_pos one_le_npGraininess m
  have hmn_mem : seqPos npGraininess (m + N) ∈ (nonPeriodic12 : Set ℝ) :=
    seqPos_mem_seqTimeScale one_pos one_le_npGraininess (m + N)
  have hle : seqPos npGraininess m ≤ seqPos npGraininess (m + N) :=
    (seqPos_strictMono (fun k ↦ lt_of_lt_of_le one_pos (one_le_npGraininess k))).monotone
      (Nat.le_add_right m N)
  have hreg_all : ∀ k, 1 + (npGraininess k : ℂ) * ((-11 / 10 : ℝ) : ℂ) ≠ 0 := by
    intro k
    unfold npGraininess
    split_ifs <;> norm_num
  have hexp_eq :
      nonPeriodic12.deltaExp (fun _ ↦ ((-11 / 10 : ℝ) : ℂ))
          (seqPos npGraininess (m + N)) (seqPos npGraininess m) =
        ∏ k ∈ Finset.Ico m (m + N), (1 + (npGraininess k : ℂ) * ((-11 / 10 : ℝ) : ℂ)) :=
    seqTimeScale_deltaExp_const one_pos one_le_npGraininess hreg_all (Nat.le_add_right m N)
  have hterm : ∀ k ∈ Finset.Ico m (m + N),
      1 + (npGraininess k : ℂ) * ((-11 / 10 : ℝ) : ℂ) = ((-6 / 5 : ℝ) : ℂ) := by
    intro k hk
    have hk1 : (N + 1) ^ 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk2 : k < (N + 1) * (N + 2) := by
      have h := (Finset.mem_Ico.mp hk).2
      dsimp [m] at h
      nlinarith
    rw [npGraininess_eq_two hk1 hk2]
    norm_num
  have hnorm_eq :
      ‖nonPeriodic12.deltaExp (fun _ ↦ ((-11 / 10 : ℝ) : ℂ))
          (seqPos npGraininess (m + N)) (seqPos npGraininess m)‖ = (6 / 5 : ℝ) ^ N := by
    rw [hexp_eq, Finset.prod_congr rfl hterm, Finset.prod_const, Nat.card_Ico,
      Nat.add_sub_cancel_left, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hupper := hbound (seqPos npGraininess m) (seqPos npGraininess (m + N)) hm_mem hmn_mem hle
  rw [hnorm_eq] at hupper
  have hexp_le_one :
      Real.exp (-α * (seqPos npGraininess (m + N) - seqPos npGraininess m)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hM_bound :
      M * Real.exp (-α * (seqPos npGraininess (m + N) - seqPos npGraininess m)) ≤ M := by
    nlinarith
  linarith

end UESGeometry
