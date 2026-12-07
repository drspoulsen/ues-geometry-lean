/-
Copyright (c) 2026 Dylan Poulsen, John M. Davis, and Ian A. Gravagne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen, John M. Davis, Ian A. Gravagne
-/
import TimeScales.HilgerPlane

/-!
# Basic Definitions for Uniform Exponential Stability Geometry

Core definitions and foundational lemmas for *The Geometry of the Region of Uniform Exponential
Stability for Linear Time Invariant Dynamic Equations on Time Scales* (Poulsen, Davis, & Gravagne,
*DCDIS Series A*, 25(3), 159–173, 2018; also Chapter 5.1 of Poulsen's 2015 Baylor Ph.D.
dissertation).

## Main definitions

* `UESGeometry.hilgerDisc`: the open Hilger disc `H_γ` of radius `1 / γ` centered at `-1 / γ`
  (or the open left half-plane `Re z < 0` when `γ = 0`).
* `UESGeometry.hilgerCircle`: the Hilger circle boundary `∂H_γ`.
* `UESGeometry.avgGraininess`: the asymptotic average graininess
  `δ(T) = limsup_{u → ∞} (1 / (u - t₀)) ∫_{t₀}^u μ(t) Δt`.
* `UESGeometry.Hδ`: the candidate osculating Hilger disc `H_{δ(T)}`.
* `UESGeometry.expStabilityComplex`, `UESGeometry.expStabilityReal`, `UESGeometry.expStability`:
  the Pötzsche–Siegmund–Wirth region of exponential stability `S = S_C ∪ S_R` (with `S_C`
  formulated using `EReal`-valued `limsup` so divergence to `-∞` is handled cleanly without
  artificial coboundedness hypotheses).
* `UESGeometry.IsUniformlyExponentiallyStable`, `UESGeometry.US`: the region of uniform
  exponential stability `US(T)`.

## Main results

* `UESGeometry.mem_hilgerDisc_iff`: `z ∈ H_γ ↔ 2 Re(z) + ‖z‖² γ < 0` (Lemma 5.1).
* `UESGeometry.mem_hilgerCircle_norm_sq`: `z ∈ ∂H_γ → ‖z‖² = -(2 / γ) Re(z)` (Lemma 5.3).
* `UESGeometry.hilgerDisc_muMax_subset_Hδ`: `H_{μ_max} ⊆ H_δ` when graininess is bounded by `μ_max`.
-/

namespace UESGeometry

open Complex Real Set Filter MeasureTheory Topology TimeScale

/-! ### Hilger discs and circles -/

/-- The open Hilger disc `H_γ` of radius `1 / γ`, centered at `-1 / γ` (for `γ > 0`),
or the open left half-plane `{z | Re z < 0}` when `γ = 0`. -/
noncomputable def hilgerDisc (γ : ℝ) : Set ℂ :=
  if γ = 0 then {z | z.re < 0} else {z | ‖z + (γ⁻¹ : ℂ)‖ < γ⁻¹}

/-- Equivalent characterization of membership in the Hilger disc (`γ > 0`)
via `2 * Re(z) + ‖z‖² γ < 0` (Lemma 5.1). -/
lemma mem_hilgerDisc_iff {γ : ℝ} (hγ : 0 < γ) (z : ℂ) :
    z ∈ hilgerDisc γ ↔ 2 * z.re + ‖z‖ ^ 2 * γ < 0 := by
  simp only [hilgerDisc, ite_eq_right (ne_of_gt hγ)]
  have hnorm :
      ‖z + (γ⁻¹ : ℂ)‖ ^ 2 =
        ‖z‖ ^ 2 + 2 * z.re / γ + γ⁻¹ ^ 2 := by
    have hcenter : (γ⁻¹ : ℂ) = ((γ⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv]
    rw [hcenter, Complex.sq_norm, Complex.normSq_add, Complex.sq_norm,
      Complex.normSq_ofReal, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    ring
  have hsq :
      ‖z + (γ⁻¹ : ℂ)‖ < γ⁻¹ ↔
        ‖z + (γ⁻¹ : ℂ)‖ ^ 2 < γ⁻¹ ^ 2 := by
    have hn : 0 ≤ ‖z + (γ⁻¹ : ℂ)‖ := norm_nonneg _
    have hp : 0 < γ⁻¹ := inv_pos.mpr hγ
    constructor <;> intro h <;> nlinarith
  change ‖z + (γ⁻¹ : ℂ)‖ < γ⁻¹ ↔ _
  rw [hsq, hnorm]
  field_simp [hγ.ne']
  constructor <;> intro h <;> nlinarith

/-- Monotonicity of Hilger discs: larger curvature `γ₂ ≥ γ₁ ≥ 0` gives a smaller disc
`H_{γ₂} ⊆ H_{γ₁}`. -/
lemma hilgerDisc_subset_of_le {γ₁ γ₂ : ℝ} (h₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) :
    hilgerDisc γ₂ ⊆ hilgerDisc γ₁ := by
  intro z hz
  by_cases hγ₂ : γ₂ = 0
  · have hγ₁ : γ₁ = 0 := le_antisymm (hle.trans_eq hγ₂) h₁
    simpa [hγ₁, hγ₂] using hz
  · have hγ₂pos : 0 < γ₂ := lt_of_le_of_ne (h₁.trans hle) (Ne.symm hγ₂)
    have h2 := (mem_hilgerDisc_iff hγ₂pos z).mp hz
    by_cases hγ₁ : γ₁ = 0
    · simp only [hilgerDisc, hγ₁, ↓reduceIte, mem_ofPred_eq]
      have hsq : 0 ≤ ‖z‖ ^ 2 * γ₂ := mul_nonneg (sq_nonneg _) hγ₂pos.le
      linarith
    · have hγ₁pos : 0 < γ₁ := lt_of_le_of_ne h₁ (Ne.symm hγ₁)
      rw [mem_hilgerDisc_iff hγ₁pos]
      have hmul : ‖z‖ ^ 2 * γ₁ ≤ ‖z‖ ^ 2 * γ₂ :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
      linarith

/-- The Hilger circle boundary `∂H_γ = {z ∈ ℂ | ‖z + 1 / γ‖ = 1 / γ}`. -/
def hilgerCircle (γ : ℝ) : Set ℂ :=
  {z | ‖z + (γ⁻¹ : ℂ)‖ = γ⁻¹}

/-- Equivalent characterization of membership on the Hilger circle (`γ > 0`)
via `2 * Re(z) + ‖z‖² γ = 0`. -/
lemma mem_hilgerCircle_iff {γ : ℝ} (hγ : 0 < γ) {z : ℂ} :
    z ∈ hilgerCircle γ ↔ 2 * z.re + ‖z‖ ^ 2 * γ = 0 := by
  have hnorm :
      ‖z + (γ⁻¹ : ℂ)‖ ^ 2 =
        ‖z‖ ^ 2 + 2 * z.re / γ + γ⁻¹ ^ 2 := by
    have hcenter : (γ⁻¹ : ℂ) = ((γ⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv]
    rw [hcenter, Complex.sq_norm, Complex.normSq_add, Complex.sq_norm,
      Complex.normSq_ofReal, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    ring
  change ‖z + (γ⁻¹ : ℂ)‖ = γ⁻¹ ↔ _
  have hp : 0 < γ⁻¹ := inv_pos.mpr hγ
  constructor
  · intro h
    have hs := congrArg (fun x : ℝ => x ^ 2) h
    rw [hnorm] at hs
    field_simp [hγ.ne'] at *
    nlinarith
  · intro h
    have hs : ‖z + (γ⁻¹ : ℂ)‖ ^ 2 = (γ⁻¹) ^ 2 := by
      rw [hnorm]
      field_simp [hγ.ne']
      nlinarith
    nlinarith [norm_nonneg (z + (γ⁻¹ : ℂ))]

/-- Thales-triangle relation on a Hilger circle: for `z ∈ ∂H_γ` (`γ > 0`),
`‖z‖² = -(2 / γ) * Re(z)` (Lemma 5.3). -/
lemma mem_hilgerCircle_norm_sq {γ : ℝ} (hγ : 0 < γ) {z : ℂ}
    (hz : z ∈ hilgerCircle γ) : ‖z‖ ^ 2 = -(2 / γ) * z.re := by
  rw [mem_hilgerCircle_iff hγ] at hz
  field_simp [hγ.ne'] at hz ⊢
  nlinarith

/-! ### Average graininess and stability regions -/

/-- The asymptotic average graininess `δ(T) = limsup_{u → ∞} (∫_{t₀}^u μ(t) Δt) / (u - t₀)`. -/
noncomputable def avgGraininess (T : TimeScale) (t₀ : ℝ) : ℝ :=
  limsup (fun u : T ↦
    (T.deltaIntegral T.μ t₀ (u : ℝ)) / ((u : ℝ) - t₀)) atTop

/-- The Hilger disc `H_{δ(T)}` of curvature equal to the average graininess `δ(T)`. -/
noncomputable def Hδ (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  hilgerDisc (avgGraininess T t₀)

/-- The complex exponential-stability region `S_C` (Definition 2.12 of Pötzsche–Siegmund–Wirth),
expressed with `EReal`-valued `limsup` of the average real cylinder transform. -/
noncomputable def expStabilityComplex (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  {z | limsup (fun u : T ↦ ((T.deltaIntegral
    (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
    ((u : ℝ) - t₀) : ℝ) : EReal)) atTop < 0}

/-- The real exponential-stability set `S_R` of real eigenvalues hitting `1 + μ(u) z = 0`
at arbitrarily large points `u ∈ T`. -/
def expStabilityReal (T : TimeScale) : Set ℝ :=
  {z | ∀ t ∈ (T : Set ℝ), ∃ u ∈ (T : Set ℝ), t < u ∧ 1 + T.μ u * z = 0}

/-- The full region of exponential stability `S = S_C ∪ S_R`. -/
noncomputable def expStability (T : TimeScale) (t₀ : ℝ) : Set ℂ :=
  expStabilityComplex T t₀ ∪ (Complex.ofReal '' expStabilityReal T)

/-- A constant eigenvalue `z ∈ ℂ` is *uniformly exponentially stable* on `T` if there exist
`M > 0` and `α > 0` such that `‖e_z(t, t₀)‖ ≤ M exp(-α (t - t₀))` for all `t₀ ≤ t` in `T`. -/
def IsUniformlyExponentiallyStable (T : TimeScale) (z : ℂ) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧
    ∀ t₀ t : ℝ, t₀ ∈ T → t ∈ T → t₀ ≤ t →
      ‖T.deltaExp (fun _ ↦ z) t t₀‖ ≤ M * Real.exp (-α * (t - t₀))

/-- The region of uniform exponential stability `US(T)`. -/
noncomputable def US (T : TimeScale) : Set ℂ :=
  {z | IsUniformlyExponentiallyStable T z}

/-! ### Helper lemmas on unbounded time scales, regressivity, and graininess integrals -/

/-- Every non-real constant `z ∈ ℂ` (`z.im ≠ 0`) is automatically regressive on any time scale. -/
lemma isRegressive_const_of_im_ne_zero (T : TimeScale) {z : ℂ} (hz : z.im ≠ 0) :
    T.IsRegressive (fun _ ↦ z) where
  rdContinuous := isRdContinuous_const T z
  regressive := by
    intro t _ hzero
    by_cases hμ : T.μ t = 0
    · simp [hμ] at hzero
    · have him := congrArg Complex.im hzero
      simp only [Complex.add_im, Complex.one_im, Complex.real_smul, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add, Complex.zero_im] at him
      exact mul_ne_zero hμ hz him

set_option linter.style.haveILetI false in
/-- Coercion from an unbounded-above time scale `T` to `ℝ` tends to `+∞`. -/
lemma tendsto_coe_atTop {T : TimeScale}
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t) :
    Tendsto (fun t : T ↦ (t : ℝ)) atTop atTop := by
  obtain ⟨t, ht, _⟩ := hUnbounded 0
  letI : Nonempty T := ⟨⟨t, ht⟩⟩
  apply Filter.tendsto_atTop.2
  intro b
  obtain ⟨t, ht, hbt⟩ := hUnbounded b
  refine Filter.eventually_atTop.2 ⟨⟨t, ht⟩, ?_⟩
  intro u hu
  exact hbt.trans hu

/-- Monotonicity of `∫_a^x μ(t) Δt` in `x` on a bounded subinterval `[a, b]`. -/
lemma deltaIntegral_mu_mono_bounded {T : TimeScale} {a x y b : ℝ}
    (ha : a ∈ (T : Set ℝ)) (hb : b ∈ (T : Set ℝ))
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    T.deltaIntegral T.μ a x ≤ T.deltaIntegral T.μ a y := by
  have hsubset : Ico a y ⊆ Ico a b := by
    rintro z ⟨haz, hzy⟩
    exact ⟨haz, lt_of_lt_of_le hzy hyb⟩
  have hfi : IntegrableOn T.μ (Ico a y) T.deltaMeasure :=
    (T.isRdContinuous_mu.integrableOn_Ico ha hb).mono_set hsubset
  have hnonneg : 0 ≤ᵐ[T.deltaMeasure.restrict (Ico a y)] T.μ := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure] with z _
    exact T.mu_nonneg z
  have hinterval : Ico a x ≤ᵐ[T.deltaMeasure] Ico a y :=
    (Ico_subset_Ico_right hxy).eventuallySubset
  rw [T.deltaIntegral_of_le T.μ hax, T.deltaIntegral_of_le T.μ (hax.trans hxy)]
  exact setIntegral_mono_set hfi hnonneg hinterval

/-- Nonnegativity of `∫_a^b μ(t) Δt` for `a ≤ b`. -/
lemma deltaIntegral_mu_nonneg {T : TimeScale} {a b : ℝ} (hab : a ≤ b) :
    0 ≤ T.deltaIntegral T.μ a b := by
  rw [T.deltaIntegral_of_le T.μ hab]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure] with t _
  exact T.mu_nonneg t

set_option linter.style.haveILetI false in
/-- Whenever the graininess averages are eventually bounded above, `0 ≤ δ(T)`. -/
lemma avgGraininess_nonneg {T : TimeScale} {t₀ : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (havgBounded : ∃ C : ℝ, ∀ᶠ u : T in atTop,
      T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀) ≤ C) :
    0 ≤ avgGraininess T t₀ := by
  letI : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  have huEventually : ∀ᶠ u : T in atTop, t₀ < (u : ℝ) :=
    (tendsto_coe_atTop hUnbounded).eventually (eventually_gt_atTop t₀)
  have hfreq : ∃ᶠ u : T in atTop,
      (0 : ℝ) ≤ T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀) := by
    refine huEventually.frequently.mono fun u hu ↦ ?_
    exact div_nonneg (deltaIntegral_mu_nonneg hu.le) (sub_pos.mpr hu).le
  exact le_limsup_of_frequently_le hfreq havgBounded

set_option linter.style.haveILetI false in
/-- If `μ(t) ≤ μ_max` on `T`, then the graininess averages are eventually bounded by `μ_max`,
and `0 ≤ δ(T) ≤ μ_max`. -/
lemma avgGraininess_le_of_mu_le {T : TimeScale} {t₀ μmax : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hμ : ∀ t ∈ (T : Set ℝ), T.μ t ≤ μmax) :
    (∀ᶠ u : T in atTop, T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀) ≤ μmax) ∧
      0 ≤ avgGraininess T t₀ ∧ avgGraininess T t₀ ≤ μmax := by
  letI : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  have huEventually : ∀ᶠ u : T in atTop, t₀ < (u : ℝ) :=
    (tendsto_coe_atTop hUnbounded).eventually (eventually_gt_atTop t₀)
  have hEv : ∀ᶠ u : T in atTop,
      T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀) ≤ μmax := by
    filter_upwards [huEventually] with u hu
    have hden : 0 < (u : ℝ) - t₀ := sub_pos.mpr hu
    have hmono := T.deltaIntegral_mono T.isRdContinuous_mu (isRdContinuous_const T μmax)
      ht₀ u.property hu.le (fun t ht ↦ hμ t ht.1)
    rw [T.deltaIntegral_const ht₀ u.property μmax, smul_eq_mul, mul_comm] at hmono
    exact (div_le_iff₀ hden).2 hmono
  have hnonneg : 0 ≤ avgGraininess T t₀ :=
    avgGraininess_nonneg ht₀ hUnbounded ⟨μmax, hEv⟩
  have hcobdd : (atTop : Filter T).IsCoboundedUnder (· ≤ ·)
      (fun u : T ↦ T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀)) := by
    refine IsCoboundedUnder.of_frequently_ge (a := (0 : ℝ)) ?_
    exact huEventually.frequently.mono fun u hu ↦
      div_nonneg (deltaIntegral_mu_nonneg hu.le) (sub_pos.mpr hu).le
  have hle : avgGraininess T t₀ ≤ μmax := limsup_le_of_le hcobdd hEv
  exact ⟨hEv, hnonneg, hle⟩

/-- Doan et al. comparison: when `μ(t) ≤ μ_max` on `T`, `H_{μ_max} ⊆ H_{δ(T)}`. -/
theorem hilgerDisc_muMax_subset_Hδ {T : TimeScale} {t₀ μmax : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hμ : ∀ t ∈ (T : Set ℝ), T.μ t ≤ μmax) :
    hilgerDisc μmax ⊆ Hδ T t₀ := by
  have ⟨_, hnonneg, hle⟩ := avgGraininess_le_of_mu_le ht₀ hUnbounded hμ
  exact hilgerDisc_subset_of_le hnonneg hle

/-- Every real point hitting `1 + μ(u) z = 0` at arbitrarily large `u ∈ T` belongs to `S`. -/
lemma mem_expStability_of_frequently_nonregressive {T : TimeScale} {t₀ : ℝ} {x : ℝ}
    (hx : ∀ t ∈ (T : Set ℝ), ∃ u ∈ (T : Set ℝ), t < u ∧ 1 + T.μ u * x = 0) :
    (x : ℂ) ∈ expStability T t₀ :=
  Or.inr ⟨x, hx, rfl⟩

end UESGeometry
