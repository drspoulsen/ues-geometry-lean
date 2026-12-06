/-
Copyright (c) 2026 Dylan Poulsen, John M. Davis, and Ian A. Gravagne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen, John M. Davis, Ian A. Gravagne
-/
import Mathlib.Topology.Instances.CantorSet
import UESGeometry.MeanStationary

/-!
# Example 5.1.2.3: Repeated Cantor Ternary Set (Doan et al. Conjecture)

Formalization of Section 5.1.2.3 of Poulsen's dissertation (and Poulsen, Davis, & Gravagne,
*DCDIS Series A*, 25(3), 159–173, 2018):

Let `T` be the 1-periodic time scale formed by repeating Mathlib's ternary Cantor set `cantorSet`:
`T = ⋃ k : ℤ, (· + k) '' cantorSet`.

Doan et al. (2009) conjectured that the osculating circle at the origin of the region of
exponential stability for the repeated Cantor set has radius `7` (curvature `1 / 7`). Using the
self-similarity identity `C = (C / 3) ∪ ((2 + C) / 3)` and the exact right-scattered atomic
representation of `∫_a^b μ(t) Δt`, we prove:

* `UESGeometry.deltaIntegral_mu_eq_tsum_sq`: for any time scale `T` and `a ≤ b` in `T`,
  `∫_a^b μ(t) Δt = ∑'_{r ∈ RS(T)} if r ∈ [a, b) then μ(r)² else 0`.
* `UESGeometry.isPeriodic_repeatedCantor`: the repeated Cantor set is periodic of period `1`.
* `UESGeometry.deltaIntegral_mu_repeatedCantor_unit`: `∫_0^1 μ(t) Δt = 1 / 7`.
* `UESGeometry.avgGraininess_repeatedCantor`: `δ(T) = 1 / 7`.
* `UESGeometry.osculatingRadius_repeatedCantor`: `(δ(T))⁻¹ = 7`, settling the conjecture of
  Doan et al.
-/

namespace UESGeometry

open Complex Real Set Filter MeasureTheory Topology TimeScale

/-! ### General atomic formula for `∫_a^b μ(t) Δt` -/

/-- For any time scale `T` and any `a ≤ b` in `T`, the `Δ`-integral of graininess `μ` over
`[a, b]` equals the sum of squared graininesses over all right-scattered points in `[a, b)`:
`∫_a^b μ(t) Δt = ∑'_{r ∈ RS(T)} (if r ∈ [a, b) then μ(r)² else 0)`. -/
theorem deltaIntegral_mu_eq_tsum_sq (T : TimeScale) {a b : ℝ}
    (ha : a ∈ (T : Set ℝ)) (hb : b ∈ (T : Set ℝ)) (hab : a ≤ b) :
    T.deltaIntegral T.μ a b =
      ∑' r : T.rightScatteredSet, if (r : ℝ) ∈ Ico a b then (T.μ (r : ℝ)) ^ 2 else 0 := by
  rw [T.deltaIntegral_of_le T.μ hab]
  let ν : Measure ℝ :=
    Measure.sum fun r : T.rightScatteredSet ↦ ENNReal.ofReal (T.μ (r : ℝ)) • Measure.dirac (r : ℝ)
  have hint : IntegrableOn T.μ (Ico a b) T.deltaMeasure :=
    T.isRdContinuous_mu.integrableOn_Ico ha hb
  have hdelta : T.deltaMeasure = volume.restrict (T : Set ℝ) + ν := rfl
  have hrestrict : T.deltaMeasure.restrict (Ico a b) =
      (volume.restrict (T : Set ℝ)).restrict (Ico a b) + ν.restrict (Ico a b) := by
    rw [hdelta, Measure.restrict_add]
  have hint_both : Integrable T.μ ((volume.restrict (T : Set ℝ)).restrict (Ico a b) +
      ν.restrict (Ico a b)) := by
    rwa [← hrestrict]
  have hint_vol : Integrable T.μ ((volume.restrict (T : Set ℝ)).restrict (Ico a b)) :=
    hint_both.left_of_add_measure
  have hint_nu : Integrable T.μ (ν.restrict (Ico a b)) :=
    hint_both.right_of_add_measure
  have hadd : ∫ t in Ico a b, T.μ t ∂T.deltaMeasure =
      (∫ t, T.μ t ∂(volume.restrict (T : Set ℝ)).restrict (Ico a b)) +
        (∫ t, T.μ t ∂ν.restrict (Ico a b)) := by
    rw [hrestrict]
    exact MeasureTheory.integral_add_measure hint_vol hint_nu
  have hvol_zero : ∫ t, T.μ t ∂(volume.restrict (T : Set ℝ)).restrict (Ico a b) = 0 := by
    have hae_compl : ∀ᵐ t ∂volume, t ∉ T.rightScatteredSet := by
      rw [ae_iff]
      simpa using T.countable_rightScatteredSet.measure_zero volume
    have hae_T : T.μ =ᵐ[volume.restrict (T : Set ℝ)] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' T.isClosed.measurableSet]
      filter_upwards [hae_compl] with t hnotRS htT
      change T.μ t = 0
      by_contra hne
      have hpos : 0 < T.μ t := lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hne)
      exact hnotRS ((T.isRightScattered_iff_mu_pos htT).mpr hpos)
    have hae_Ico : T.μ =ᵐ[(volume.restrict (T : Set ℝ)).restrict (Ico a b)] 0 :=
      ae_restrict_of_ae hae_T
    simpa using MeasureTheory.integral_congr_ae hae_Ico
  have hnu_restrict : ν.restrict (Ico a b) =
      Measure.sum fun r : T.rightScatteredSet ↦
        (ENNReal.ofReal (T.μ (r : ℝ)) • Measure.dirac (r : ℝ)).restrict (Ico a b) := by
    dsimp [ν]
    exact Measure.restrict_sum _ measurableSet_Ico
  have hnu_eq : ∫ t, T.μ t ∂ν.restrict (Ico a b) =
      ∑' r : T.rightScatteredSet, if (r : ℝ) ∈ Ico a b then (T.μ (r : ℝ)) ^ 2 else 0 := by
    rw [hnu_restrict] at hint_nu ⊢
    rw [MeasureTheory.integral_sum_measure hint_nu]
    refine tsum_congr fun r ↦ ?_
    rw [Measure.restrict_smul, MeasureTheory.integral_smul_measure,
      ENNReal.toReal_ofReal (T.mu_nonneg _), smul_eq_mul]
    by_cases hr : (r : ℝ) ∈ Ico a b
    · rw [ite_eq_left hr]
      have hdirac : (Measure.dirac (r : ℝ)).restrict (Ico a b) = Measure.dirac (r : ℝ) := by
        ext s hs
        rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter measurableSet_Ico),
          Measure.dirac_apply' _ hs]
        by_cases hrs : (r : ℝ) ∈ s <;> simp [hrs, hr]
      rw [hdirac, MeasureTheory.integral_dirac, sq]
    · rw [ite_eq_right hr]
      have hdirac : (Measure.dirac (r : ℝ)).restrict (Ico a b) = 0 := by
        ext s hs
        rw [Measure.restrict_apply hs, Measure.dirac_apply' _ (hs.inter measurableSet_Ico)]
        simp [hr]
      rw [hdirac, MeasureTheory.integral_zero_measure, mul_zero]
  rw [hadd, hvol_zero, zero_add, hnu_eq]

/-! ### Construction and periodicity of the repeated Cantor set -/

lemma one_mem_preCantorSet (n : ℕ) : (1 : ℝ) ∈ preCantorSet n := by
  induction n with
  | zero => simp [preCantorSet]
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  Set.mem_iInter.mpr one_mem_preCantorSet

lemma one_third_mem_cantorSet : (1 / 3 : ℝ) ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inl ⟨1, one_mem_cantorSet, by norm_num⟩

lemma two_thirds_mem_cantorSet : (2 / 3 : ℝ) ∈ cantorSet := by
  rw [cantorSet_eq_union_halves]
  exact Or.inr ⟨0, zero_mem_cantorSet, by norm_num⟩

lemma not_mem_cantorSet_of_mem_middle_third {x : ℝ} (h1 : 1 / 3 < x) (h2 : x < 2 / 3) :
    x ∉ cantorSet := by
  intro hx
  rw [cantorSet_eq_union_halves] at hx
  rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · have hy1 := (cantorSet_subset_unitInterval hy).2
    linarith
  · have hy0 := (cantorSet_subset_unitInterval hy).1
    linarith

/-- Carrier of the 1-periodic repeated Cantor ternary set `⋃ k : ℤ, (· + k) '' cantorSet`. -/
noncomputable def repeatedCantorCarrier : Set ℝ :=
  ⋃ k : ℤ, (fun x : ℝ ↦ x + (k : ℝ)) '' cantorSet

lemma isClosed_repeatedCantorCarrier : IsClosed repeatedCantorCarrier := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  let k : ℤ := ⌊x⌋
  let S : Set ℝ :=
    ((fun y : ℝ ↦ y + ((k - 1 : ℤ) : ℝ)) '' cantorSet) ∪
    ((fun y : ℝ ↦ y + (k : ℝ)) '' cantorSet) ∪
    ((fun y : ℝ ↦ y + ((k + 1 : ℤ) : ℝ)) '' cantorSet)
  have hS_closed : IsClosed S := by
    have hshift : ∀ m : ℤ, IsClosed ((fun y : ℝ ↦ y + (m : ℝ)) '' cantorSet) := fun m ↦
      (Homeomorph.addRight (m : ℝ)).isClosedMap _ isClosed_cantorSet
    exact ((hshift (k - 1)).union (hshift k)).union (hshift (k + 1))
  have hxnotS : x ∉ S := by
    intro hxS
    apply hx
    rcases hxS with (h | h) | h
    · exact mem_iUnion.mpr ⟨k - 1, h⟩
    · exact mem_iUnion.mpr ⟨k, h⟩
    · exact mem_iUnion.mpr ⟨k + 1, h⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_closed.isOpen_compl x hxnotS
  refine ⟨min r (1 / 2), lt_min hr (by norm_num), ?_⟩
  intro y hy hyT
  rw [Metric.mem_ball, Real.dist_eq] at hy
  obtain ⟨m, z, hz, rfl⟩ := mem_iUnion.mp hyT
  have hzI := cantorSet_subset_unitInterval hz
  have hklo : (k : ℝ) ≤ x := Int.floor_le x
  have hkhi : x < (k : ℝ) + 1 := Int.lt_floor_add_one x
  have hy_close : |z + (m : ℝ) - x| < 1 / 2 := lt_of_lt_of_le hy (min_le_right _ _)
  have hm_lo : (k : ℝ) - 3 / 2 < (m : ℝ) := by linarith [(abs_lt.mp hy_close).1, hzI.2]
  have hm_hi : (m : ℝ) < (k : ℝ) + 3 / 2 := by linarith [(abs_lt.mp hy_close).2, hzI.1]
  have hm_ge : k - 1 ≤ m := by
    have : ((k - 2 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
    have : k - 2 < m := Int.cast_lt.mp this
    omega
  have hm_le : m ≤ k + 1 := by
    have : (m : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    have : m < k + 2 := Int.cast_lt.mp this
    omega
  have hyS : z + (m : ℝ) ∈ S := by
    have hcases : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨z, hz, rfl⟩)
    · exact Or.inl (Or.inr ⟨z, hz, rfl⟩)
    · exact Or.inr ⟨z, hz, rfl⟩
  have hy_ball : z + (m : ℝ) ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_lt_of_le hy (min_le_left _ _)
  exact hball hy_ball hyS

/-- The 1-periodic repeated Cantor ternary set time scale (Section 5.1.2.3). -/
noncomputable def repeatedCantorTimeScale : TimeScale where
  carrier := repeatedCantorCarrier
  isClosed' := isClosed_repeatedCantorCarrier
  nonempty' := ⟨0, mem_iUnion.mpr ⟨0, 0, zero_mem_cantorSet, by simp⟩⟩

lemma mem_repeatedCantor_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    x ∈ (repeatedCantorTimeScale : Set ℝ) :=
  mem_iUnion.mpr ⟨0, x, hx, by simp⟩

lemma mem_repeatedCantor_Icc_iff {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    x ∈ (repeatedCantorTimeScale : Set ℝ) ↔ x ∈ cantorSet := by
  constructor
  · intro hx
    obtain ⟨m, z, hz, rfl⟩ := mem_iUnion.mp hx
    have hzI := cantorSet_subset_unitInterval hz
    have hm_ge : -1 ≤ m := by
      have : ((-2 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith [hzI.2]
      have : (-2 : ℤ) < m := Int.cast_lt.mp this
      omega
    have hm_le : m ≤ 1 := by
      have : (m : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [hzI.1]
      have : m < 2 := Int.cast_lt.mp this
      omega
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hz1 : z = 1 := by push_cast at h0; linarith [hzI.2]
      subst hz1
      simpa using zero_mem_cantorSet
    · simpa using hz
    · have hz0 : z = 0 := by push_cast at h1; linarith [hzI.1]
      subst hz0
      simpa using one_mem_cantorSet
  · exact mem_repeatedCantor_of_mem_cantorSet

lemma zero_mem_repeatedCantor : (0 : ℝ) ∈ (repeatedCantorTimeScale : Set ℝ) :=
  mem_repeatedCantor_of_mem_cantorSet zero_mem_cantorSet

lemma one_mem_repeatedCantor : (1 : ℝ) ∈ (repeatedCantorTimeScale : Set ℝ) :=
  mem_repeatedCantor_of_mem_cantorSet one_mem_cantorSet

lemma one_third_mem_repeatedCantor : (1 / 3 : ℝ) ∈ (repeatedCantorTimeScale : Set ℝ) :=
  mem_repeatedCantor_of_mem_cantorSet one_third_mem_cantorSet

lemma two_thirds_mem_repeatedCantor : (2 / 3 : ℝ) ∈ (repeatedCantorTimeScale : Set ℝ) :=
  mem_repeatedCantor_of_mem_cantorSet two_thirds_mem_cantorSet

private lemma mem_repeatedCantor_add_one_iff (t : ℝ) :
    t + 1 ∈ (repeatedCantorTimeScale : Set ℝ) ↔ t ∈ (repeatedCantorTimeScale : Set ℝ) := by
  constructor
  · intro h
    obtain ⟨m, z, hz, hEq⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨m - 1, z, hz, ?_⟩
    push_cast
    linarith
  · intro h
    obtain ⟨m, z, hz, hEq⟩ := mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨m + 1, z, hz, ?_⟩
    push_cast
    linarith

/-- The repeated Cantor ternary set is periodic of period `1`. -/
theorem isPeriodic_repeatedCantor : IsPeriodic repeatedCantorTimeScale 1 := by
  let T := repeatedCantorTimeScale
  refine ⟨one_pos, fun t ht ↦ (mem_repeatedCantor_add_one_iff t).mpr ht, ?_⟩
  intro t ht
  have ht1 : t + 1 ∈ (T : Set ℝ) := (mem_repeatedCantor_add_one_iff t).mpr ht
  have ht2 : t + 2 ∈ (T : Set ℝ) := by
    rw [show t + 2 = (t + 1) + 1 by ring]
    exact (mem_repeatedCantor_add_one_iff (t + 1)).mpr ht1
  have hex1 : ∃ s ∈ T, t < s := ⟨t + 1, ht1, by linarith⟩
  have hex2 : ∃ s ∈ T, t + 1 < s := ⟨t + 2, ht2, by linarith⟩
  have hσ : T.σ (t + 1) = T.σ t + 1 := by
    rw [T.sigma_eq_sInf hex1, T.sigma_eq_sInf hex2]
    refine le_antisymm ?_ ?_
    · have hle : sInf {s : ℝ | s ∈ T ∧ t + 1 < s} - 1 ≤ sInf {s : ℝ | s ∈ T ∧ t < s} := by
        refine le_csInf hex1 fun s ⟨hsT, hts⟩ ↦ ?_
        have hmem : s + 1 ∈ {u : ℝ | u ∈ T ∧ t + 1 < u} :=
          ⟨(mem_repeatedCantor_add_one_iff s).mpr hsT, by linarith⟩
        have hcs : sInf {u : ℝ | u ∈ T ∧ t + 1 < u} ≤ s + 1 :=
          csInf_le ⟨t + 1, fun _ hu ↦ hu.2.le⟩ hmem
        linarith
      linarith
    · refine le_csInf hex2 fun u ⟨huT, htu⟩ ↦ ?_
      have hmem : u - 1 ∈ {s : ℝ | s ∈ T ∧ t < s} := by
        refine ⟨?_, by linarith⟩
        have h := (mem_repeatedCantor_add_one_iff (u - 1)).mp (by simpa using huT)
        exact h
      have hcs : sInf {s : ℝ | s ∈ T ∧ t < s} ≤ u - 1 :=
        csInf_le ⟨t, fun _ hs ↦ hs.2.le⟩ hmem
      linarith
  change T.σ (t + 1) - (t + 1) = T.σ t - t
  rw [hσ]
  ring

/-! ### Self-similarity of `σ` and `μ` on `[0, 1/3)` and `[2/3, 1)` -/

private lemma repeatedCantor_sigma_one_third :
    repeatedCantorTimeScale.σ (1 / 3) = 2 / 3 := by
  let T := repeatedCantorTimeScale
  have hex : ∃ s ∈ T, (1 / 3 : ℝ) < s := ⟨2 / 3, two_thirds_mem_repeatedCantor, by norm_num⟩
  rw [T.sigma_eq_sInf hex]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨1 / 3, fun _ hs ↦ hs.2.le⟩ ⟨two_thirds_mem_repeatedCantor, by norm_num⟩
  · refine le_csInf hex fun s ⟨hsT, hsgt⟩ ↦ ?_
    by_contra hlt
    have hslt : s < 2 / 3 := not_le.mp hlt
    have hsC : s ∈ cantorSet :=
      (mem_repeatedCantor_Icc_iff (by linarith) (by linarith)).mp hsT
    exact not_mem_cantorSet_of_mem_middle_third hsgt hslt hsC

private lemma repeatedCantor_mu_one_third :
    repeatedCantorTimeScale.μ (1 / 3) = 1 / 3 := by
  change repeatedCantorTimeScale.σ (1 / 3) - 1 / 3 = 1 / 3
  rw [repeatedCantor_sigma_one_third]
  norm_num

private lemma mem_repeatedCantor_left_third_iff {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    x ∈ (repeatedCantorTimeScale : Set ℝ) ↔ 3 * x ∈ (repeatedCantorTimeScale : Set ℝ) := by
  rw [mem_repeatedCantor_Icc_iff h0 (by linarith),
    mem_repeatedCantor_Icc_iff (by linarith) (by linarith)]
  constructor
  · intro hx
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y, hy, hEq⟩ | ⟨y, hy, hEq⟩
    · have hy_eq : y = 3 * x := by linarith
      rwa [← hy_eq]
    · have hy0 := (cantorSet_subset_unitInterval hy).1
      linarith
  · intro hx
    rw [cantorSet_eq_union_halves]
    exact Or.inl ⟨3 * x, hx, by ring⟩

private lemma mem_repeatedCantor_right_third_iff {x : ℝ} (h0 : 2 / 3 ≤ x) (h1 : x ≤ 1) :
    x ∈ (repeatedCantorTimeScale : Set ℝ) ↔ 3 * x - 2 ∈ (repeatedCantorTimeScale : Set ℝ) := by
  rw [mem_repeatedCantor_Icc_iff (by linarith) h1,
    mem_repeatedCantor_Icc_iff (by linarith) (by linarith)]
  constructor
  · intro hx
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y, hy, hEq⟩ | ⟨y, hy, hEq⟩
    · have hy1 := (cantorSet_subset_unitInterval hy).2
      linarith
    · have hy_eq : y = 3 * x - 2 := by linarith
      rwa [← hy_eq]
  · intro hx
    rw [cantorSet_eq_union_halves]
    exact Or.inr ⟨3 * x - 2, hx, by ring⟩

private lemma repeatedCantor_sigma_left_third {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 3)) :
    repeatedCantorTimeScale.σ x = repeatedCantorTimeScale.σ (3 * x) / 3 := by
  let T := repeatedCantorTimeScale
  have hex1 : ∃ s ∈ T, x < s := ⟨1 / 3, one_third_mem_repeatedCantor, hx.2⟩
  have hex2 : ∃ u ∈ T, 3 * x < u := ⟨1, one_mem_repeatedCantor, by linarith [hx.2]⟩
  rw [T.sigma_eq_sInf hex1, T.sigma_eq_sInf hex2]
  refine le_antisymm ?_ ?_
  · have hle : 3 * sInf {s : ℝ | s ∈ T ∧ x < s} ≤ sInf {u : ℝ | u ∈ T ∧ 3 * x < u} := by
      refine le_csInf hex2 fun u ⟨huT, hu3⟩ ↦ ?_
      by_cases hu1 : u ≤ 1
      · have hmem : u / 3 ∈ {s : ℝ | s ∈ T ∧ x < s} := by
          refine ⟨(mem_repeatedCantor_left_third_iff (by linarith [hx.1]) (by linarith)).mpr
            (by simpa [mul_div_cancel₀] using huT), by linarith⟩
        have hcs : sInf {s : ℝ | s ∈ T ∧ x < s} ≤ u / 3 :=
          csInf_le ⟨x, fun _ hs ↦ hs.2.le⟩ hmem
        linarith
      · have hcs : sInf {s : ℝ | s ∈ T ∧ x < s} ≤ 1 / 3 :=
          csInf_le ⟨x, fun _ hs ↦ hs.2.le⟩ ⟨one_third_mem_repeatedCantor, hx.2⟩
        linarith
    linarith
  · refine le_csInf hex1 fun s ⟨hsT, hsx⟩ ↦ ?_
    by_cases hs1 : s ≤ 1 / 3
    · have hmem : 3 * s ∈ {u : ℝ | u ∈ T ∧ 3 * x < u} :=
        ⟨(mem_repeatedCantor_left_third_iff (by linarith [hx.1]) hs1).mp hsT, by linarith⟩
      have hcs : sInf {u : ℝ | u ∈ T ∧ 3 * x < u} ≤ 3 * s :=
        csInf_le ⟨3 * x, fun _ hu ↦ hu.2.le⟩ hmem
      linarith
    · have hcs : sInf {u : ℝ | u ∈ T ∧ 3 * x < u} ≤ 1 :=
        csInf_le ⟨3 * x, fun _ hu ↦ hu.2.le⟩ ⟨one_mem_repeatedCantor, by linarith [hx.2]⟩
      linarith

private lemma repeatedCantor_mu_left_third {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (1 / 3)) :
    repeatedCantorTimeScale.μ x = repeatedCantorTimeScale.μ (3 * x) / 3 := by
  change repeatedCantorTimeScale.σ x - x = (repeatedCantorTimeScale.σ (3 * x) - 3 * x) / 3
  rw [repeatedCantor_sigma_left_third hx]
  ring

private lemma repeatedCantor_sigma_right_third {x : ℝ} (hx : x ∈ Ico (2 / 3 : ℝ) 1) :
    repeatedCantorTimeScale.σ x = (2 + repeatedCantorTimeScale.σ (3 * x - 2)) / 3 := by
  let T := repeatedCantorTimeScale
  have hex1 : ∃ s ∈ T, x < s := ⟨1, one_mem_repeatedCantor, hx.2⟩
  have hex2 : ∃ u ∈ T, 3 * x - 2 < u := ⟨1, one_mem_repeatedCantor, by linarith [hx.2]⟩
  rw [T.sigma_eq_sInf hex1, T.sigma_eq_sInf hex2]
  refine le_antisymm ?_ ?_
  · have hle : 3 * sInf {s : ℝ | s ∈ T ∧ x < s} - 2 ≤ sInf {u : ℝ | u ∈ T ∧ 3 * x - 2 < u} := by
      refine le_csInf hex2 fun u ⟨huT, hu3⟩ ↦ ?_
      by_cases hu1 : u ≤ 1
      · have hmem : (2 + u) / 3 ∈ {s : ℝ | s ∈ T ∧ x < s} := by
          have hu' : 3 * ((2 + u) / 3) - 2 = u := by ring
          refine ⟨(mem_repeatedCantor_right_third_iff (by linarith [hx.1]) (by linarith)).mpr
            (by rw [hu']; exact huT), by linarith⟩
        have hcs : sInf {s : ℝ | s ∈ T ∧ x < s} ≤ (2 + u) / 3 :=
          csInf_le ⟨x, fun _ hs ↦ hs.2.le⟩ hmem
        linarith
      · have hcs : sInf {s : ℝ | s ∈ T ∧ x < s} ≤ 1 :=
          csInf_le ⟨x, fun _ hs ↦ hs.2.le⟩ ⟨one_mem_repeatedCantor, hx.2⟩
        linarith
    linarith
  · refine le_csInf hex1 fun s ⟨hsT, hsx⟩ ↦ ?_
    by_cases hs1 : s ≤ 1
    · have hmem : 3 * s - 2 ∈ {u : ℝ | u ∈ T ∧ 3 * x - 2 < u} :=
        ⟨(mem_repeatedCantor_right_third_iff (by linarith [hx.1]) hs1).mp hsT, by linarith⟩
      have hcs : sInf {u : ℝ | u ∈ T ∧ 3 * x - 2 < u} ≤ 3 * s - 2 :=
        csInf_le ⟨3 * x - 2, fun _ hu ↦ hu.2.le⟩ hmem
      linarith
    · have hcs : sInf {u : ℝ | u ∈ T ∧ 3 * x - 2 < u} ≤ 1 :=
        csInf_le ⟨3 * x - 2, fun _ hu ↦ hu.2.le⟩
          ⟨one_mem_repeatedCantor, by linarith [hx.2]⟩
      linarith

private lemma repeatedCantor_mu_right_third {x : ℝ} (hx : x ∈ Ico (2 / 3 : ℝ) 1) :
    repeatedCantorTimeScale.μ x = repeatedCantorTimeScale.μ (3 * x - 2) / 3 := by
  change repeatedCantorTimeScale.σ x - x =
    (repeatedCantorTimeScale.σ (3 * x - 2) - (3 * x - 2)) / 3
  rw [repeatedCantor_sigma_right_third hx]
  ring

private lemma repeatedCantor_integral_left_third :
    repeatedCantorTimeScale.deltaIntegral repeatedCantorTimeScale.μ 0 (1 / 3) =
      (1 / 9 : ℝ) * repeatedCantorTimeScale.deltaIntegral repeatedCantorTimeScale.μ 0 1 := by
  let T := repeatedCantorTimeScale
  rw [deltaIntegral_mu_eq_tsum_sq T zero_mem_repeatedCantor
        one_third_mem_repeatedCantor (by norm_num),
    deltaIntegral_mu_eq_tsum_sq T zero_mem_repeatedCantor one_mem_repeatedCantor (by norm_num)]
  let S1 := {r : T.rightScatteredSet | (r : ℝ) ∈ Ico (0 : ℝ) (1 / 3)}
  let S0 := {r : T.rightScatteredSet | (r : ℝ) ∈ Ico (0 : ℝ) 1}
  have h1 :
      (∑' r : T.rightScatteredSet,
        if (r : ℝ) ∈ Ico (0 : ℝ) (1 / 3) then (T.μ (r : ℝ)) ^ 2 else 0) =
      ∑' r : S1, (T.μ (r.1 : ℝ)) ^ 2 := by
    rw [tsum_subtype S1 (fun r : T.rightScatteredSet ↦ (T.μ (r : ℝ)) ^ 2)]
    exact tsum_congr fun r ↦ by simp [Set.indicator, S1]
  have h0 :
      (∑' r : T.rightScatteredSet, if (r : ℝ) ∈ Ico (0 : ℝ) 1 then (T.μ (r : ℝ)) ^ 2 else 0) =
      ∑' r : S0, (T.μ (r.1 : ℝ)) ^ 2 := by
    rw [tsum_subtype S0 (fun r : T.rightScatteredSet ↦ (T.μ (r : ℝ)) ^ 2)]
    exact tsum_congr fun r ↦ by simp [Set.indicator, S0]
  rw [h1, h0]
  let e : S1 ≃ S0 :=
    { toFun := fun r ↦
        have hI : (r.1 : ℝ) ∈ Ico (0 : ℝ) (1 / 3) := r.2
        have hmem3 : 3 * (r.1 : ℝ) ∈ (T : Set ℝ) :=
          (mem_repeatedCantor_left_third_iff hI.1 hI.2.le).mp r.1.2.1
        have hpos3 : 0 < T.μ (3 * (r.1 : ℝ)) := by
          have hμ := repeatedCantor_mu_left_third hI
          have hpos : 0 < T.μ (r.1 : ℝ) := r.1.2.mu_pos
          linarith
        ⟨⟨3 * (r.1 : ℝ), (T.isRightScattered_iff_mu_pos hmem3).mpr hpos3⟩,
          ⟨by linarith [hI.1], by linarith [hI.2]⟩⟩
      invFun := fun u ↦
        have hI : (u.1 : ℝ) ∈ Ico (0 : ℝ) 1 := u.2
        have hI3 : (u.1 : ℝ) / 3 ∈ Ico (0 : ℝ) (1 / 3) := ⟨by linarith [hI.1], by linarith [hI.2]⟩
        have hmem : (u.1 : ℝ) / 3 ∈ (T : Set ℝ) := by
          have h3 : 3 * ((u.1 : ℝ) / 3) = (u.1 : ℝ) := by ring
          exact (mem_repeatedCantor_left_third_iff hI3.1 hI3.2.le).mpr (by rw [h3]; exact u.1.2.1)
        have hpos : 0 < T.μ ((u.1 : ℝ) / 3) := by
          have hμ := repeatedCantor_mu_left_third hI3
          have h3 : 3 * ((u.1 : ℝ) / 3) = (u.1 : ℝ) := by ring
          rw [h3] at hμ
          have hupos : 0 < T.μ (u.1 : ℝ) := u.1.2.mu_pos
          linarith
        ⟨⟨(u.1 : ℝ) / 3, (T.isRightScattered_iff_mu_pos hmem).mpr hpos⟩, hI3⟩
      left_inv := fun r ↦ by ext; dsimp; ring
      right_inv := fun u ↦ by ext; dsimp; ring }
  rw [← tsum_mul_left, ← e.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  have hμ := repeatedCantor_mu_left_third r.2
  change (T.μ (r.1 : ℝ)) ^ 2 = (1 / 9 : ℝ) * (T.μ (3 * (r.1 : ℝ))) ^ 2
  rw [hμ]
  ring

private lemma repeatedCantor_integral_right_third :
    repeatedCantorTimeScale.deltaIntegral repeatedCantorTimeScale.μ (2 / 3) 1 =
      (1 / 9 : ℝ) * repeatedCantorTimeScale.deltaIntegral repeatedCantorTimeScale.μ 0 1 := by
  let T := repeatedCantorTimeScale
  rw [deltaIntegral_mu_eq_tsum_sq T two_thirds_mem_repeatedCantor
        one_mem_repeatedCantor (by norm_num),
    deltaIntegral_mu_eq_tsum_sq T zero_mem_repeatedCantor one_mem_repeatedCantor (by norm_num)]
  let S2 := {r : T.rightScatteredSet | (r : ℝ) ∈ Ico (2 / 3 : ℝ) 1}
  let S0 := {r : T.rightScatteredSet | (r : ℝ) ∈ Ico (0 : ℝ) 1}
  have h2 :
      (∑' r : T.rightScatteredSet,
        if (r : ℝ) ∈ Ico (2 / 3 : ℝ) 1 then (T.μ (r : ℝ)) ^ 2 else 0) =
      ∑' r : S2, (T.μ (r.1 : ℝ)) ^ 2 := by
    rw [tsum_subtype S2 (fun r : T.rightScatteredSet ↦ (T.μ (r : ℝ)) ^ 2)]
    exact tsum_congr fun r ↦ by simp [Set.indicator, S2]
  have h0 :
      (∑' r : T.rightScatteredSet, if (r : ℝ) ∈ Ico (0 : ℝ) 1 then (T.μ (r : ℝ)) ^ 2 else 0) =
      ∑' r : S0, (T.μ (r.1 : ℝ)) ^ 2 := by
    rw [tsum_subtype S0 (fun r : T.rightScatteredSet ↦ (T.μ (r : ℝ)) ^ 2)]
    exact tsum_congr fun r ↦ by simp [Set.indicator, S0]
  rw [h2, h0]
  let e : S2 ≃ S0 :=
    { toFun := fun r ↦
        have hI : (r.1 : ℝ) ∈ Ico (2 / 3 : ℝ) 1 := r.2
        have hmem3 : 3 * (r.1 : ℝ) - 2 ∈ (T : Set ℝ) :=
          (mem_repeatedCantor_right_third_iff hI.1 hI.2.le).mp r.1.2.1
        have hpos3 : 0 < T.μ (3 * (r.1 : ℝ) - 2) := by
          have hμ := repeatedCantor_mu_right_third hI
          have hpos : 0 < T.μ (r.1 : ℝ) := r.1.2.mu_pos
          linarith
        ⟨⟨3 * (r.1 : ℝ) - 2, (T.isRightScattered_iff_mu_pos hmem3).mpr hpos3⟩,
          ⟨by linarith [hI.1], by linarith [hI.2]⟩⟩
      invFun := fun u ↦
        have hI : (u.1 : ℝ) ∈ Ico (0 : ℝ) 1 := u.2
        have hI3 : (2 + (u.1 : ℝ)) / 3 ∈ Ico (2 / 3 : ℝ) 1 :=
          ⟨by linarith [hI.1], by linarith [hI.2]⟩
        have hmem : (2 + (u.1 : ℝ)) / 3 ∈ (T : Set ℝ) := by
          have h3 : 3 * ((2 + (u.1 : ℝ)) / 3) - 2 = (u.1 : ℝ) := by ring
          exact (mem_repeatedCantor_right_third_iff hI3.1 hI3.2.le).mpr (by rw [h3]; exact u.1.2.1)
        have hpos : 0 < T.μ ((2 + (u.1 : ℝ)) / 3) := by
          have hμ := repeatedCantor_mu_right_third hI3
          have h3 : 3 * ((2 + (u.1 : ℝ)) / 3) - 2 = (u.1 : ℝ) := by ring
          rw [h3] at hμ
          have hupos : 0 < T.μ (u.1 : ℝ) := u.1.2.mu_pos
          linarith
        ⟨⟨(2 + (u.1 : ℝ)) / 3, (T.isRightScattered_iff_mu_pos hmem).mpr hpos⟩, hI3⟩
      left_inv := fun r ↦ by ext; dsimp; ring
      right_inv := fun u ↦ by ext; dsimp; ring }
  rw [← tsum_mul_left, ← e.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  have hμ := repeatedCantor_mu_right_third r.2
  change (T.μ (r.1 : ℝ)) ^ 2 = (1 / 9 : ℝ) * (T.μ (3 * (r.1 : ℝ) - 2)) ^ 2
  rw [hμ]
  ring

/-- Over one unit period `[0, 1]`, the repeated Cantor set satisfies `∫_0^1 μ(t) Δt = 1 / 7`. -/
theorem deltaIntegral_mu_repeatedCantor_unit :
    repeatedCantorTimeScale.deltaIntegral repeatedCantorTimeScale.μ 0 1 = 1 / 7 := by
  let T := repeatedCantorTimeScale
  have hsplit1 := T.deltaIntegral_add_adjacent T.isRdContinuous_mu
    zero_mem_repeatedCantor one_third_mem_repeatedCantor one_mem_repeatedCantor
  have hsplit2 := T.deltaIntegral_add_adjacent T.isRdContinuous_mu
    one_third_mem_repeatedCantor two_thirds_mem_repeatedCantor one_mem_repeatedCantor
  have hmid : T.deltaIntegral T.μ (1 / 3) (2 / 3) = 1 / 9 := by
    have hσ : T.σ (1 / 3) = 2 / 3 := repeatedCantor_sigma_one_third
    rw [← hσ, T.deltaIntegral_sigma T.μ one_third_mem_repeatedCantor,
      repeatedCantor_mu_one_third, smul_eq_mul]
    norm_num
  have hleft := repeatedCantor_integral_left_third
  have hright := repeatedCantor_integral_right_third
  linarith

/-- **Section 5.1.2.3 (Doan et al. Conjecture)**: The average graininess (curvature of the
osculating circle at the origin) of the repeated Cantor ternary set is `δ = 1 / 7`. -/
theorem avgGraininess_repeatedCantor :
    avgGraininess repeatedCantorTimeScale 0 = 1 / 7 := by
  rw [avgGraininess_eq_period_average isPeriodic_repeatedCantor zero_mem_repeatedCantor,
    zero_add, deltaIntegral_mu_repeatedCantor_unit, div_one]

/-- The osculating Hilger circle of the repeated Cantor ternary set has radius `1 / δ = 7`. -/
theorem osculatingRadius_repeatedCantor :
    (avgGraininess repeatedCantorTimeScale 0)⁻¹ = 7 := by
  rw [avgGraininess_repeatedCantor]
  norm_num

/-- The repeated Cantor ternary set is mean-stationary with respect to `δ = 1 / 7`. -/
theorem isMeanStationary_repeatedCantor :
    IsMeanStationary repeatedCantorTimeScale (1 / 7) := by
  rw [← avgGraininess_repeatedCantor]
  exact isMeanStationary_of_periodic zero_mem_repeatedCantor isPeriodic_repeatedCantor

end UESGeometry
