/-
Copyright (c) 2026 Dylan Poulsen, John M. Davis, and Ian A. Gravagne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen, John M. Davis, Ian A. Gravagne
-/
import UESGeometry.MeanStationary

/-!
# Example 5.1.2.1: The Pulse Time Scale `P[a, b]`

Formalization of Section 5.1.2.1 of Poulsen's dissertation (and Poulsen, Davis, & Gravagne,
*DCDIS Series A*, 25(3), 159–173, 2018):

For `a > 0` and `b > 0`, the pulse time scale
`P[a, b] = ⋃ k : ℤ, [k(a + b), k(a + b) + a]`
consists of alternating continuous pulses of length `a` and discrete gaps of length `b`.

## Main results

* `UESGeometry.isPeriodic_pulseTimeScale`: `P[a, b]` is periodic of period `a + b`.
* `UESGeometry.avgGraininess_pulseTimeScale`: `δ(P[a, b]) = b² / (a + b)`.
* `UESGeometry.isMeanStationary_pulseTimeScale`: `P[a, b]` is mean-stationary with respect to
  `b² / (a + b)`, so `H_{b²/(a+b)} ∩ ℛ ⊆ US(P[a, b])` and `H_{b²/(a+b)}` is the osculating circle
  of `US(P[a, b])` at the origin.
-/

namespace UESGeometry

open Complex Real Set Filter MeasureTheory Topology TimeScale

/-- Carrier of the pulse time scale `P[a, b] = ⋃ k : ℤ, [k(a + b), k(a + b) + a]`. -/
def pulseCarrier (a b : ℝ) : Set ℝ :=
  ⋃ k : ℤ, Icc ((k : ℝ) * (a + b)) ((k : ℝ) * (a + b) + a)

lemma compl_pulseCarrier {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (pulseCarrier a b)ᶜ = ⋃ k : ℤ, Ioo ((k : ℝ) * (a + b) + a) (((k + 1 : ℤ) : ℝ) * (a + b)) := by
  ext x
  simp only [mem_compl_iff, pulseCarrier, mem_iUnion, mem_Icc, mem_Ioo, not_exists, not_and,
    not_le]
  have hab : 0 < a + b := by linarith
  constructor
  · intro hx
    let k : ℤ := ⌊x / (a + b)⌋
    have hk1 : (k : ℝ) ≤ x / (a + b) := Int.floor_le (x / (a + b))
    have hk2 : x / (a + b) < (k : ℝ) + 1 := Int.lt_floor_add_one (x / (a + b))
    have hlo : (k : ℝ) * (a + b) ≤ x := (le_div_iff₀ hab).mp hk1
    have hhi : x < ((k + 1 : ℤ) : ℝ) * (a + b) := by
      push_cast
      exact (div_lt_iff₀ hab).mp hk2
    exact ⟨k, hx k hlo, hhi⟩
  · rintro ⟨k, h1, h2⟩ m hm
    rcases le_or_gt m k with hmk | hkm
    · have hmk' : (m : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hmk
      have hmul : (m : ℝ) * (a + b) ≤ (k : ℝ) * (a + b) :=
        mul_le_mul_of_nonneg_right hmk' hab.le
      linarith
    · have hkm' : ((k + 1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr (Int.add_one_le_iff.mpr hkm)
      have hmul : ((k + 1 : ℤ) : ℝ) * (a + b) ≤ (m : ℝ) * (a + b) :=
        mul_le_mul_of_nonneg_right hkm' hab.le
      linarith

/-- The pulse time scale `P[a, b]` for `a > 0, b > 0`. -/
def pulseTimeScale (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : TimeScale where
  carrier := pulseCarrier a b
  isClosed' := by
    rw [← isOpen_compl_iff, compl_pulseCarrier ha hb]
    exact isOpen_iUnion fun _ ↦ isOpen_Ioo
  nonempty' := ⟨0, mem_iUnion.mpr ⟨0, by simp [ha.le]⟩⟩

section PulseProps

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)

lemma mem_pulseTimeScale_of_mem_Icc (k : ℤ) {x : ℝ}
    (h1 : (k : ℝ) * (a + b) ≤ x) (h2 : x ≤ (k : ℝ) * (a + b) + a) :
    x ∈ (pulseTimeScale a b ha hb : Set ℝ) :=
  mem_iUnion.mpr ⟨k, h1, h2⟩

lemma zero_mem_pulseTimeScale : (0 : ℝ) ∈ (pulseTimeScale a b ha hb : Set ℝ) :=
  mem_pulseTimeScale_of_mem_Icc ha hb 0 (by simp) (by simp [ha.le])

lemma a_mem_pulseTimeScale : a ∈ (pulseTimeScale a b ha hb : Set ℝ) :=
  mem_pulseTimeScale_of_mem_Icc ha hb 0 (by simp [ha.le]) (by simp)

lemma add_mem_pulseTimeScale : a + b ∈ (pulseTimeScale a b ha hb : Set ℝ) :=
  mem_pulseTimeScale_of_mem_Icc ha hb 1 (by simp) (by simp [ha.le])

lemma pulseTimeScale_sigma_interior (k : ℤ) {x : ℝ}
    (h1 : (k : ℝ) * (a + b) ≤ x) (h2 : x < (k : ℝ) * (a + b) + a) :
    (pulseTimeScale a b ha hb).σ x = x := by
  let T := pulseTimeScale a b ha hb
  have hex : ∃ s ∈ T, x < s :=
    ⟨(k : ℝ) * (a + b) + a, mem_pulseTimeScale_of_mem_Icc ha hb k (by linarith) le_rfl, h2⟩
  rw [T.sigma_eq_sInf hex]
  refine le_antisymm ?_ (le_csInf hex fun _ hs ↦ hs.2.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := min ε (((k : ℝ) * (a + b) + a) - x)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr h2)
  have hmem : x + δ ∈ (T : Set ℝ) :=
    mem_pulseTimeScale_of_mem_Icc ha hb k (by linarith)
      (by linarith [min_le_right ε (((k : ℝ) * (a + b) + a) - x)])
  have hle : sInf {s : ℝ | s ∈ T ∧ x < s} ≤ x + δ :=
    csInf_le ⟨x, fun _ hs ↦ hs.2.le⟩ ⟨hmem, by linarith⟩
  linarith [min_le_left ε (((k : ℝ) * (a + b) + a) - x)]

lemma pulseTimeScale_mu_interior (k : ℤ) {x : ℝ}
    (h1 : (k : ℝ) * (a + b) ≤ x) (h2 : x < (k : ℝ) * (a + b) + a) :
    (pulseTimeScale a b ha hb).μ x = 0 := by
  change (pulseTimeScale a b ha hb).σ x - x = 0
  rw [pulseTimeScale_sigma_interior ha hb k h1 h2, sub_self]

lemma pulseTimeScale_sigma_endpoint (k : ℤ) :
    (pulseTimeScale a b ha hb).σ ((k : ℝ) * (a + b) + a) = ((k + 1 : ℤ) : ℝ) * (a + b) := by
  let T := pulseTimeScale a b ha hb
  have hab : 0 < a + b := by linarith
  have hnext_eq : ((k + 1 : ℤ) : ℝ) * (a + b) = (k : ℝ) * (a + b) + a + b := by
    push_cast; ring
  have hlt : (k : ℝ) * (a + b) + a < ((k + 1 : ℤ) : ℝ) * (a + b) := by linarith
  have hnext_mem : ((k + 1 : ℤ) : ℝ) * (a + b) ∈ (T : Set ℝ) :=
    mem_pulseTimeScale_of_mem_Icc ha hb (k + 1) le_rfl (by linarith)
  have hex : ∃ s ∈ T, (k : ℝ) * (a + b) + a < s := ⟨_, hnext_mem, hlt⟩
  rw [T.sigma_eq_sInf hex]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨(k : ℝ) * (a + b) + a, fun _ hs ↦ hs.2.le⟩ ⟨hnext_mem, hlt⟩
  · refine le_csInf hex ?_
    rintro s ⟨hsT, hsgt⟩
    by_contra hlt'
    have hmem_compl : s ∈ (pulseCarrier a b)ᶜ := by
      rw [compl_pulseCarrier ha hb]
      exact mem_iUnion.mpr ⟨k, hsgt, not_le.mp hlt'⟩
    exact hmem_compl hsT

lemma pulseTimeScale_mu_endpoint (k : ℤ) :
    (pulseTimeScale a b ha hb).μ ((k : ℝ) * (a + b) + a) = b := by
  change (pulseTimeScale a b ha hb).σ ((k : ℝ) * (a + b) + a) - ((k : ℝ) * (a + b) + a) = b
  rw [pulseTimeScale_sigma_endpoint ha hb k]
  push_cast
  ring

lemma pulseTimeScale_mu_le :
    ∀ t ∈ (pulseTimeScale a b ha hb : Set ℝ), (pulseTimeScale a b ha hb).μ t ≤ b := by
  intro t ht
  obtain ⟨k, h1, h2⟩ := mem_iUnion.mp ht
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · rw [pulseTimeScale_mu_endpoint ha hb k]
  · rw [pulseTimeScale_mu_interior ha hb k h1 hlt]
    exact hb.le

/-- `P[a, b]` is periodic of period `a + b`. -/
theorem isPeriodic_pulseTimeScale :
    IsPeriodic (pulseTimeScale a b ha hb) (a + b) := by
  refine ⟨by linarith, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, h1, h2⟩ := mem_iUnion.mp ht
    refine mem_pulseTimeScale_of_mem_Icc ha hb (k + 1) ?_ ?_ <;> (push_cast; linarith)
  · intro t ht
    obtain ⟨k, h1, h2⟩ := mem_iUnion.mp ht
    rcases eq_or_lt_of_le h2 with rfl | hlt
    · have heq : (k : ℝ) * (a + b) + a + (a + b) = ((k + 1 : ℤ) : ℝ) * (a + b) + a := by
        push_cast; ring
      rw [heq, pulseTimeScale_mu_endpoint ha hb (k + 1), pulseTimeScale_mu_endpoint ha hb k]
    · have h1' : ((k + 1 : ℤ) : ℝ) * (a + b) ≤ t + (a + b) := by push_cast; linarith
      have h2' : t + (a + b) < ((k + 1 : ℤ) : ℝ) * (a + b) + a := by push_cast; linarith
      rw [pulseTimeScale_mu_interior ha hb (k + 1) h1' h2',
        pulseTimeScale_mu_interior ha hb k h1 hlt]

/-- Over one period `[0, a + b]`, `∫_0^{a+b} μ(t) Δt = b²`. -/
lemma deltaIntegral_mu_pulseTimeScale_period :
    (pulseTimeScale a b ha hb).deltaIntegral (pulseTimeScale a b ha hb).μ 0 (a + b) = b ^ 2 := by
  let T := pulseTimeScale a b ha hb
  have hadd := T.deltaIntegral_add_adjacent T.isRdContinuous_mu
    (zero_mem_pulseTimeScale ha hb) (a_mem_pulseTimeScale ha hb) (add_mem_pulseTimeScale ha hb)
  have hfirst : T.deltaIntegral T.μ 0 a = 0 := by
    rw [T.deltaIntegral_of_le T.μ ha.le]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact pulseTimeScale_mu_interior ha hb 0 (by simpa using hx.1) (by simpa using hx.2)
  have hsecond : T.deltaIntegral T.μ a (a + b) = b ^ 2 := by
    have hσ : T.σ a = a + b := by
      simpa using pulseTimeScale_sigma_endpoint ha hb 0
    have hμ : T.μ a = b := by
      simpa using pulseTimeScale_mu_endpoint ha hb 0
    rw [← hσ, T.deltaIntegral_sigma T.μ (a_mem_pulseTimeScale ha hb), hμ, smul_eq_mul, sq]
  rw [← hadd, hfirst, hsecond, zero_add]

/-- **Section 5.1.2.1**: The average graininess of the pulse time scale `P[a, b]` is
`δ(P[a, b]) = b² / (a + b)`. -/
theorem avgGraininess_pulseTimeScale :
    avgGraininess (pulseTimeScale a b ha hb) 0 = b ^ 2 / (a + b) := by
  rw [avgGraininess_eq_period_average (isPeriodic_pulseTimeScale ha hb)
    (zero_mem_pulseTimeScale ha hb), zero_add, deltaIntegral_mu_pulseTimeScale_period ha hb]

/-- `P[a, b]` is mean-stationary with respect to `δ = b² / (a + b)`. -/
theorem isMeanStationary_pulseTimeScale :
    IsMeanStationary (pulseTimeScale a b ha hb) (b ^ 2 / (a + b)) := by
  rw [← avgGraininess_pulseTimeScale ha hb]
  exact isMeanStationary_of_periodic (zero_mem_pulseTimeScale ha hb)
    (isPeriodic_pulseTimeScale ha hb)

end PulseProps

end UESGeometry
