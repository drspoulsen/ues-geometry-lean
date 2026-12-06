/-
Copyright (c) 2026 Dylan Poulsen, John M. Davis, and Ian A. Gravagne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen, John M. Davis, Ian A. Gravagne
-/
import UESGeometry.OsculatingCircle

/-!
# Example 5.1.2.4: Necessity of the Bounded Graininess Assumption

Formalization of Section 5.1.2.4 of Poulsen's dissertation (and Poulsen, Davis, & Gravagne,
*DCDIS Series A*, 25(3), 159–173, 2018):

Define the time scale
`T = ⋃ n : ℕ, [a_n, b_n]`
where `a_n = n(n + 1)(2n + 1) / 6 = ∑_{k=1}^n k²` and `b_n = a_n + n(n + 1)`.
Then the `n`-th gap `(b_n, a_{n+1})` has length `n + 1` (so the graininess is unbounded).

## Main results

* `UESGeometry.avgGraininess_unboundedGraininess`: `δ(T) = 1`.
* `UESGeometry.mem_expStability_unboundedGraininess_of_re_neg`: every regressive `z ∈ ℂ` with
  `Re(z) < 0` lies in `S(T)` (in particular every non-real `z` in the open left half-plane `ℂ⁻`
  lies in `S(T)`).
* `UESGeometry.osculatingCircle_fails_unboundedGraininess`: for every `0 < γ < 1 = δ(T)`, the
  entire non-real portion of `∂H_γ` lies inside `S(T)`, proving that `H_δ` is *not* the osculating
  circle of `S(T)` at `0` when the bounded-graininess assumption of Theorem 5.2 is dropped.
-/

namespace UESGeometry

open Complex Real Set Filter MeasureTheory Topology TimeScale

/-- Left endpoint `a_n = n(n + 1)(2n + 1) / 6 = ∑_{k=1}^n k²`. -/
noncomputable def ubA (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6

/-- Right endpoint `b_n = a_n + n(n + 1)`. -/
noncomputable def ubB (n : ℕ) : ℝ :=
  ubA n + (n : ℝ) * ((n : ℝ) + 1)

@[simp] lemma ubA_zero : ubA 0 = 0 := by unfold ubA; norm_num
@[simp] lemma ubB_zero : ubB 0 = 0 := by unfold ubB; simp

lemma ubA_succ (n : ℕ) : ubA (n + 1) = ubA n + ((n + 1 : ℕ) : ℝ) ^ 2 := by
  unfold ubA
  push_cast
  ring

lemma ubA_succ_sub_ubB (n : ℕ) : ubA (n + 1) - ubB n = ((n + 1 : ℕ) : ℝ) := by
  unfold ubB
  rw [ubA_succ]
  push_cast
  ring

lemma ubA_le_ubB (n : ℕ) : ubA n ≤ ubB n := by
  unfold ubB
  have h : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
  linarith

lemma ubB_lt_ubA_succ (n : ℕ) : ubB n < ubA (n + 1) := by
  have h := ubA_succ_sub_ubB n
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  linarith

lemma ubA_strictMono : StrictMono ubA := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  exact lt_of_le_of_lt (ubA_le_ubB n) (ubB_lt_ubA_succ n)

lemma ubA_nonneg (n : ℕ) : 0 ≤ ubA n := by
  unfold ubA
  positivity

lemma ubA_ge_cube (n : ℕ) : (n : ℝ) ^ 3 / 3 ≤ ubA n := by
  unfold ubA
  have h : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

lemma tendsto_ubA_atTop : Tendsto ubA atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨N, hN⟩ := exists_nat_gt (max M 0 + 1)
  refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
  have h1 : (max M 0 + 1 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have h2 : 1 ≤ (n : ℝ) := by linarith [le_max_right M 0]
  have h3 : (n : ℝ) ≤ ubA n := by
    unfold ubA
    have h4 : 2 ≤ (n : ℝ) + 1 := by linarith
    have h5 : 3 ≤ 2 * (n : ℝ) + 1 := by linarith
    have h6 : 6 ≤ ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) := by nlinarith
    have h7 : (n : ℝ) * 6 ≤ (n : ℝ) * (((n : ℝ) + 1) * (2 * (n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg n)
    linarith
  have hM : M ≤ max M 0 := le_max_left M 0
  linarith

/-- Carrier `⋃ n : ℕ, [a_n, b_n]` of the unbounded-graininess counterexample (§5.1.2.4). -/
noncomputable def unboundedCarrier : Set ℝ :=
  ⋃ n : ℕ, Icc (ubA n) (ubB n)

lemma compl_unboundedCarrier :
    unboundedCarrierᶜ = Iio 0 ∪ ⋃ n : ℕ, Ioo (ubB n) (ubA (n + 1)) := by
  ext x
  simp only [mem_compl_iff, unboundedCarrier, mem_union, mem_Iio, mem_iUnion, mem_Icc, mem_Ioo,
    not_exists, not_and, not_le]
  constructor
  · intro hx
    by_cases hx0 : x < 0
    · exact Or.inl hx0
    · right
      have hge0 : 0 ≤ x := not_lt.mp hx0
      have hex : ∃ n : ℕ, x < ubA (n + 1) := by
        obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp tendsto_ubA_atTop (x + 1)).exists
        exact ⟨N, lt_of_lt_of_le (by linarith) (hN.trans (ubA_strictMono (Nat.lt_succ_self N)).le)⟩
      classical
      let k := Nat.find hex
      have hk_hi : x < ubA (k + 1) := Nat.find_spec hex
      have hk_lo : ubA k ≤ x := by
        rcases eq_or_ne k 0 with hk0 | hk0
        · rw [hk0, ubA_zero]; exact hge0
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hmlt : m < Nat.find hex := by change m < k; omega
          have hnot := Nat.find_min hex hmlt
          rw [hm]
          exact not_lt.mp hnot
      exact ⟨k, hx k hk_lo, hk_hi⟩
  · rintro (hx0 | ⟨k, h1, h2⟩) n hn
    · linarith [ubA_nonneg n]
    · rcases le_or_gt n k with hnk | hkn
      · have hle : ubB n ≤ ubB k := by
          rcases eq_or_lt_of_le hnk with rfl | hlt
          · exact le_rfl
          · have hstep : ubA (n + 1) ≤ ubA k := ubA_strictMono.monotone (Nat.succ_le_of_lt hlt)
            linarith [ubB_lt_ubA_succ n, ubA_le_ubB k]
        linarith
      · have hstep : ubA (k + 1) ≤ ubA n := ubA_strictMono.monotone (Nat.succ_le_of_lt hkn)
        linarith

/-- The unbounded-graininess time scale from Section 5.1.2.4. -/
noncomputable def unboundedGraininess : TimeScale where
  carrier := unboundedCarrier
  isClosed' := by
    rw [← isOpen_compl_iff, compl_unboundedCarrier]
    exact isOpen_Iio.union (isOpen_iUnion fun _ ↦ isOpen_Ioo)
  nonempty' := ⟨0, mem_iUnion.mpr ⟨0, by simp⟩⟩

lemma ubA_mem_unbounded (n : ℕ) : ubA n ∈ (unboundedGraininess : Set ℝ) :=
  mem_iUnion.mpr ⟨n, le_rfl, ubA_le_ubB n⟩

lemma ubB_mem_unbounded (n : ℕ) : ubB n ∈ (unboundedGraininess : Set ℝ) :=
  mem_iUnion.mpr ⟨n, ubA_le_ubB n, le_rfl⟩

lemma zero_mem_unbounded : (0 : ℝ) ∈ (unboundedGraininess : Set ℝ) := by
  simpa using ubA_mem_unbounded 0

lemma unboundedGraininess_unbounded :
    ∀ a : ℝ, ∃ t, t ∈ (unboundedGraininess : Set ℝ) ∧ a ≤ t := by
  intro a
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp tendsto_ubA_atTop a).exists
  exact ⟨ubA N, ubA_mem_unbounded N, hN⟩

lemma unboundedGraininess_sigma_interior (n : ℕ) {x : ℝ}
    (h1 : ubA n ≤ x) (h2 : x < ubB n) :
    unboundedGraininess.σ x = x := by
  let T := unboundedGraininess
  have hex : ∃ s ∈ T, x < s := ⟨ubB n, ubB_mem_unbounded n, h2⟩
  rw [T.sigma_eq_sInf hex]
  refine le_antisymm ?_ (le_csInf hex fun _ hs ↦ hs.2.le)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ := min ε (ubB n - x)
  have hδ : 0 < δ := lt_min hε (sub_pos.mpr h2)
  have hmem : x + δ ∈ (T : Set ℝ) :=
    mem_iUnion.mpr ⟨n, by linarith, by linarith [min_le_right ε (ubB n - x)]⟩
  have hle : sInf {s : ℝ | s ∈ T ∧ x < s} ≤ x + δ :=
    csInf_le ⟨x, fun _ hs ↦ hs.2.le⟩ ⟨hmem, by linarith⟩
  linarith [min_le_left ε (ubB n - x)]

lemma unboundedGraininess_mu_interior (n : ℕ) {x : ℝ}
    (h1 : ubA n ≤ x) (h2 : x < ubB n) :
    unboundedGraininess.μ x = 0 := by
  change unboundedGraininess.σ x - x = 0
  rw [unboundedGraininess_sigma_interior n h1 h2, sub_self]

lemma unboundedGraininess_sigma_endpoint (n : ℕ) :
    unboundedGraininess.σ (ubB n) = ubA (n + 1) := by
  let T := unboundedGraininess
  have hex : ∃ s ∈ T, ubB n < s := ⟨ubA (n + 1), ubA_mem_unbounded (n + 1), ubB_lt_ubA_succ n⟩
  rw [T.sigma_eq_sInf hex]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨ubB n, fun _ hs ↦ hs.2.le⟩ ⟨ubA_mem_unbounded (n + 1), ubB_lt_ubA_succ n⟩
  · refine le_csInf hex fun s ⟨hsT, hsgt⟩ ↦ ?_
    by_contra hlt
    have hmem_compl : s ∈ unboundedCarrierᶜ := by
      rw [compl_unboundedCarrier]
      exact Or.inr (mem_iUnion.mpr ⟨n, hsgt, not_le.mp hlt⟩)
    exact hmem_compl hsT

lemma unboundedGraininess_mu_endpoint (n : ℕ) :
    unboundedGraininess.μ (ubB n) = ((n + 1 : ℕ) : ℝ) := by
  change unboundedGraininess.σ (ubB n) - ubB n = ((n + 1 : ℕ) : ℝ)
  rw [unboundedGraininess_sigma_endpoint n, ubA_succ_sub_ubB n]

/-- `∫_0^{a_n} μ(t) Δt = a_n` for every `n : ℕ`. -/
lemma deltaIntegral_mu_unbounded_ubA (n : ℕ) :
    unboundedGraininess.deltaIntegral unboundedGraininess.μ 0 (ubA n) = ubA n := by
  let T := unboundedGraininess
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := T.deltaIntegral_add_adjacent T.isRdContinuous_mu
      zero_mem_unbounded (ubA_mem_unbounded n) (ubB_mem_unbounded n)
    have h2 := T.deltaIntegral_add_adjacent T.isRdContinuous_mu
      zero_mem_unbounded (ubB_mem_unbounded n) (ubA_mem_unbounded (n + 1))
    have hint_block : T.deltaIntegral T.μ (ubA n) (ubB n) = 0 := by
      rw [T.deltaIntegral_of_le T.μ (ubA_le_ubB n)]
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro x hx
      exact unboundedGraininess_mu_interior n hx.1 hx.2
    have hint_gap : T.deltaIntegral T.μ (ubB n) (ubA (n + 1)) = ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hσ : T.σ (ubB n) = ubA (n + 1) := unboundedGraininess_sigma_endpoint n
      rw [← hσ, T.deltaIntegral_sigma T.μ (ubB_mem_unbounded n),
        unboundedGraininess_mu_endpoint n, smul_eq_mul, sq]
    rw [← h2, ← h1, ih, hint_block, add_zero, hint_gap, ubA_succ]

/-- For every `x ∈ [a_n, b_n]`, `∫_0^x μ(t) Δt = a_n ≤ x`. -/
lemma deltaIntegral_mu_unbounded_le {x : ℝ} (hx : x ∈ (unboundedGraininess : Set ℝ)) :
    unboundedGraininess.deltaIntegral unboundedGraininess.μ 0 x ≤ x := by
  let T := unboundedGraininess
  obtain ⟨n, h1, h2⟩ := mem_iUnion.mp hx
  have hadd := T.deltaIntegral_add_adjacent T.isRdContinuous_mu
    zero_mem_unbounded (ubA_mem_unbounded n) hx
  have hrem : T.deltaIntegral T.μ (ubA n) x = 0 := by
    rw [T.deltaIntegral_of_le T.μ h1]
    apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact unboundedGraininess_mu_interior n hy.1 (lt_of_lt_of_le hy.2 h2)
  rw [← hadd, deltaIntegral_mu_unbounded_ubA n, hrem, add_zero]
  exact h1

set_option linter.style.haveILetI false in
/-- **Section 5.1.2.4 (Average Graininess)**: `δ(T) = 1` for the unbounded-graininess time scale. -/
theorem avgGraininess_unboundedGraininess :
    avgGraininess unboundedGraininess 0 = 1 := by
  let T := unboundedGraininess
  letI : Nonempty T := ⟨⟨0, zero_mem_unbounded⟩⟩
  let A : T → ℝ := fun u ↦ T.deltaIntegral T.μ 0 (u : ℝ) / ((u : ℝ) - 0)
  have huEv : ∀ᶠ u : T in atTop, (0 : ℝ) < (u : ℝ) :=
    (tendsto_coe_atTop unboundedGraininess_unbounded).eventually (eventually_gt_atTop 0)
  have hupper : ∀ᶠ u : T in atTop, A u ≤ 1 := by
    filter_upwards [huEv] with u hu
    dsimp [A]
    rw [sub_zero, div_le_one hu]
    exact deltaIntegral_mu_unbounded_le u.property
  have hnonneg : ∀ᶠ u : T in atTop, (0 : ℝ) ≤ A u := by
    filter_upwards [huEv] with u hu
    dsimp [A]
    rw [sub_zero]
    exact div_nonneg (deltaIntegral_mu_nonneg hu.le) hu.le
  have hfreq : ∃ᶠ u : T in atTop, (1 : ℝ) ≤ A u := by
    rw [Filter.frequently_atTop]
    intro u
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp tendsto_ubA_atTop (max (u : ℝ) 1)).exists
    have hpos : 0 < ubA N := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hN)
    refine ⟨⟨ubA N, ubA_mem_unbounded N⟩,
      show (u : ℝ) ≤ ubA N from (le_max_left _ _).trans hN, ?_⟩
    dsimp [A]
    rw [sub_zero, deltaIntegral_mu_unbounded_ubA N, div_self hpos.ne']
  exact le_antisymm
    (limsup_le_of_le (IsCoboundedUnder.of_frequently_ge hnonneg.frequently) hupper)
    (le_limsup_of_frequently_le hfreq ⟨1, hupper⟩)

/-! ### Stability region `S` contains all regressive `z` with `Re(z) < 0` -/

private lemma deltaIntegral_cyl_unbounded_block {z : ℂ}
    (n : ℕ) {x : ℝ}
    (h1 : ubA n ≤ x) (h2 : x ≤ ubB n) :
    unboundedGraininess.deltaIntegral
        (fun t ↦ (TimeScale.cylinder (unboundedGraininess.μ t) z).re) (ubA n) x =
      z.re * (x - ubA n) := by
  let T := unboundedGraininess
  have hxT : x ∈ (T : Set ℝ) := mem_iUnion.mpr ⟨n, h1, h2⟩
  rw [T.deltaIntegral_of_le _ h1]
  have hcongr : ∀ t ∈ Ico (ubA n) x,
      (TimeScale.cylinder (T.μ t) z).re = z.re := by
    intro t ht
    rw [unboundedGraininess_mu_interior n ht.1 (lt_of_lt_of_le ht.2 h2), TimeScale.cylinder_zero]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico hcongr]
  have hconst := T.deltaIntegral_const (ubA_mem_unbounded n) hxT z.re
  rw [T.deltaIntegral_of_le _ h1, smul_eq_mul, mul_comm] at hconst
  exact hconst

private lemma deltaIntegral_cyl_unbounded_ubA_le {z : ℂ}
    (hreg : unboundedGraininess.IsRegressive (fun _ ↦ z)) (n : ℕ) :
    unboundedGraininess.deltaIntegral
        (fun t ↦ (TimeScale.cylinder (unboundedGraininess.μ t) z).re) 0 (ubA n) ≤
      z.re * (ubA n - (n : ℝ) * ((n : ℝ) + 1) / 2) +
        (n : ℝ) + ‖z‖ * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
  let T := unboundedGraininess
  have hrd : T.IsRdContinuous (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) :=
    (T.isRdContinuous_cylinder hreg.rdContinuous).comp_continuous Complex.continuous_re
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := T.deltaIntegral_add_adjacent hrd zero_mem_unbounded
      (ubA_mem_unbounded n) (ubB_mem_unbounded n)
    have h2 := T.deltaIntegral_add_adjacent hrd zero_mem_unbounded
      (ubB_mem_unbounded n) (ubA_mem_unbounded (n + 1))
    have hblock := deltaIntegral_cyl_unbounded_block (z := z) n (ubA_le_ubB n) le_rfl
    have hgap :
        T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) (ubB n) (ubA (n + 1)) =
          Real.log ‖1 + (((n + 1 : ℕ) : ℝ) : ℂ) * z‖ := by
      have hσ : T.σ (ubB n) = ubA (n + 1) := unboundedGraininess_sigma_endpoint n
      rw [← hσ, T.deltaIntegral_sigma (fun t ↦ (TimeScale.cylinder (T.μ t) z).re)
        (ubB_mem_unbounded n), unboundedGraininess_mu_endpoint n, smul_eq_mul]
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      change ((n + 1 : ℕ) : ℝ) * TimeScale.hilgerGrowthRate ((n + 1 : ℕ) : ℝ) z = _
      rw [TimeScale.hilgerGrowthRate_of_ne_zero hpos.ne' z]
      field_simp [hpos.ne']
    have hgap_le : Real.log ‖1 + (((n + 1 : ℕ) : ℝ) : ℂ) * z‖ ≤
        1 + ‖z‖ * ((n + 1 : ℕ) : ℝ) := by
      have hne : 1 + (((n + 1 : ℕ) : ℝ) : ℂ) * z ≠ 0 := by
        have h := hreg.one_add_mu_smul_ne_zero (ubB_mem_unbounded n)
        rw [unboundedGraininess_mu_endpoint n, Complex.real_smul] at h
        exact h
      have hpos : 0 < ‖1 + (((n + 1 : ℕ) : ℝ) : ℂ) * z‖ := norm_pos_iff.mpr hne
      have hlog : Real.log ‖1 + (((n + 1 : ℕ) : ℝ) : ℂ) * z‖ ≤
          ‖1 + (((n + 1 : ℕ) : ℝ) : ℂ) * z‖ :=
        (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
      have htri : ‖1 + (((n + 1 : ℕ) : ℝ) : ℂ) * z‖ ≤ 1 + ((n + 1 : ℕ) : ℝ) * ‖z‖ := by
        calc
          ‖1 + (((n + 1 : ℕ) : ℝ) : ℂ) * z‖
              ≤ ‖(1 : ℂ)‖ + ‖(((n + 1 : ℕ) : ℝ) : ℂ) * z‖ := norm_add_le _ _
          _ = 1 + ((n + 1 : ℕ) : ℝ) * ‖z‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hlen : ubB n - ubA n = (n : ℝ) * ((n : ℝ) + 1) := by unfold ubB; ring
    have hcont :
        (ubA n - (n : ℝ) * ((n : ℝ) + 1) / 2) + (ubB n - ubA n) =
          ubA (n + 1) - ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2 := by
      rw [hlen, ubA_succ]
      push_cast
      ring
    have hgap_sum :
        ((n : ℝ) + ‖z‖ * ((n : ℝ) * ((n : ℝ) + 1) / 2)) + (1 + ‖z‖ * ((n + 1 : ℕ) : ℝ)) =
          ((n + 1 : ℕ) : ℝ) + ‖z‖ * (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) := by
      push_cast
      ring
    rw [← h2, ← h1, hblock, hgap]
    have hcomb :
        z.re * (ubA n - (n : ℝ) * ((n : ℝ) + 1) / 2) + z.re * (ubB n - ubA n) =
          z.re * (ubA (n + 1) - ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1) / 2) := by
      rw [← mul_add, hcont]
    linarith

set_option linter.style.haveILetI false in
/-- **Section 5.1.2.4**: Every regressive `z ∈ ℂ` with `Re(z) < 0` belongs to the exponential
stability region `S(T)` of the unbounded-graininess time scale `T` (in particular, all of
`ℂ⁻ \ ℝ` lies in `S(T)`). -/
theorem mem_expStability_unboundedGraininess_of_re_neg {z : ℂ}
    (hzre : z.re < 0) (hreg : unboundedGraininess.IsRegressive (fun _ ↦ z)) :
    z ∈ expStability unboundedGraininess 0 := by
  let T := unboundedGraininess
  letI : Nonempty T := ⟨⟨0, zero_mem_unbounded⟩⟩
  have hrd : T.IsRdContinuous (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) :=
    (T.isRdContinuous_cylinder hreg.rdContinuous).comp_continuous Complex.continuous_re
  let C : ℝ := (-z.re + ‖z‖ + 1)
  have hCpos : 0 < C := by dsimp [C]; linarith [norm_nonneg z]
  obtain ⟨N, hN⟩ := exists_nat_gt (12 * C / (-z.re) + 2)
  have hN1 : 1 ≤ N := by
    have : 0 < 12 * C / (-z.re) := div_pos (by linarith) (by linarith)
    have hgt : (2 : ℝ) < (N : ℝ) := by linarith
    have : 2 < N := Nat.cast_lt.mp hgt
    omega
  have hEv : ∀ᶠ u : T in atTop,
      ((T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) 0 (u : ℝ) /
        ((u : ℝ) - 0) : ℝ) : EReal) ≤ ((z.re / 2 : ℝ) : EReal) := by
    filter_upwards [(tendsto_coe_atTop unboundedGraininess_unbounded).eventually
      (eventually_ge_atTop (ubA N))] with u hu
    rw [EReal.coe_le_coe_iff, sub_zero]
    have hu' : ubA N ≤ (u : ℝ) := hu
    obtain ⟨n, h1, h2⟩ := mem_iUnion.mp u.property
    have hn_ge : N ≤ n := by
      by_contra hlt
      have hle : n + 1 ≤ N := not_le.mp hlt
      have hstep : ubA (n + 1) ≤ ubA N := ubA_strictMono.monotone hle
      linarith [ubB_lt_ubA_succ n]
    have hn_real : 12 * C / (-z.re) + 2 < (n : ℝ) :=
      lt_of_lt_of_le hN (Nat.cast_le.mpr hn_ge)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := hN1.trans hn_ge
      exact_mod_cast this
    have hupos : 0 < (u : ℝ) := by
      have hc := ubA_ge_cube n
      have hcube : (0 : ℝ) < (n : ℝ) ^ 3 / 3 := by positivity
      linarith
    have hadd := T.deltaIntegral_add_adjacent hrd zero_mem_unbounded
      (ubA_mem_unbounded n) u.property
    have hblock := deltaIntegral_cyl_unbounded_block (z := z) n h1 h2
    have hpref := deltaIntegral_cyl_unbounded_ubA_le hreg n
    have hI :
        T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) 0 (u : ℝ) ≤
          z.re * (u : ℝ) + C * ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [← hadd, hblock]
      have h1' : (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
      have h2' : (n : ℝ) * ((n : ℝ) + 1) / 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) := by positivity
        linarith
      have h3' : ‖z‖ * ((n : ℝ) * ((n : ℝ) + 1) / 2) ≤ ‖z‖ * ((n : ℝ) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2' (norm_nonneg z)
      have h4' : (-z.re) * ((n : ℝ) * ((n : ℝ) + 1) / 2) ≤ (-z.re) * ((n : ℝ) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h2' (by linarith)
      dsimp [C]
      linarith
    have hErr : C * ((n : ℝ) * ((n : ℝ) + 1)) ≤ (-z.re / 2) * (u : ℝ) := by
      have hquad : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
      have hCbound : 12 * C < (-z.re) * (n : ℝ) := by
        have hpos : 0 < -z.re := by linarith
        have := (div_lt_iff₀ hpos).mp (show 12 * C / (-z.re) < (n : ℝ) by linarith)
        linarith
      have hn_sq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have hstep1 : C * ((n : ℝ) * ((n : ℝ) + 1)) ≤ 2 * C * (n : ℝ) ^ 2 := by nlinarith
      have hstep2 : 2 * C * (n : ℝ) ^ 2 ≤ (-z.re / 2) * ((n : ℝ) ^ 3 / 3) := by
        have hmul := mul_le_mul_of_nonneg_right hCbound.le hn_sq
        have hcube : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ 3 := by ring
        have hmul' : 12 * C * (n : ℝ) ^ 2 ≤ (-z.re) * (n : ℝ) ^ 3 := by
          calc
            12 * C * (n : ℝ) ^ 2 ≤ (-z.re) * (n : ℝ) * (n : ℝ) ^ 2 := hmul
            _ = (-z.re) * ((n : ℝ) * (n : ℝ) ^ 2) := by ring
            _ = (-z.re) * (n : ℝ) ^ 3 := by rw [hcube]
        linarith
      have hstep3 : (-z.re / 2) * ((n : ℝ) ^ 3 / 3) ≤ (-z.re / 2) * (u : ℝ) := by
        have hu_ge : (n : ℝ) ^ 3 / 3 ≤ (u : ℝ) := (ubA_ge_cube n).trans h1
        exact mul_le_mul_of_nonneg_left hu_ge (by linarith)
      linarith
    rw [div_le_iff₀ hupos]
    linarith
  left
  have hlim := limsup_le_of_le (by isBoundedDefault) hEv
  exact lt_of_le_of_lt hlim (by exact_mod_cast (show z.re / 2 < 0 by linarith))

/-- **Section 5.1.2.4 (Failure of Theorem 5.2 without Bounded Graininess)**: Even though
`δ(T) = 1`, for every larger Hilger circle `∂H_γ` (`0 < γ < 1`), every non-real point
`z ∈ ∂H_γ` (in particular, every `z ∈ ∂H_γ \ {0}` with `-2 / γ < Re(z)`) lies *inside* `S(T)`.
Thus `H_δ` is not the osculating circle of `S(T)` at the origin. -/
theorem osculatingCircle_fails_unboundedGraininess {γ : ℝ} (hγ : 0 < γ)
    {z : ℂ} (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0) (hzim : z.im ≠ 0) :
    z ∈ expStability unboundedGraininess 0 := by
  have hzre : z.re < 0 := by
    have hnorm := mem_hilgerCircle_norm_sq hγ hz
    have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
    have hdiv : 0 < 2 / γ := div_pos (by norm_num) hγ
    nlinarith
  exact mem_expStability_unboundedGraininess_of_re_neg hzre
    (isRegressive_const_of_im_ne_zero unboundedGraininess hzim)

end UESGeometry
