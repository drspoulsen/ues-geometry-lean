/-
Copyright (c) 2026 Dylan Poulsen, John M. Davis, and Ian A. Gravagne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen, John M. Davis, Ian A. Gravagne
-/
import UESGeometry.Basic

/-!
# Osculating Hilger Circle of the Exponential Stability Region

This file formalizes Section 5.1.1 of Poulsen's dissertation (and the corresponding results of
Poulsen, Davis, & Gravagne, *DCDIS Series A*, 25(3), 159–173, 2018):

* `UESGeometry.mem_expStability_of_mem_Hδ` (Theorem 5.1): every regressive `z ∈ H_δ` lies in the
  exponential stability region `S`. (Note: non-regressive real points in `H_δ`, which always exist
  whenever `δ > 0`, cannot satisfy a universal regressivity assumption on `H_δ`, so regressivity is
  stated pointwise.)
* `UESGeometry.quadratic_bounds` (Lemma 5.2): extremal bounds on `|1 + z μ|²` for `z ∈ ∂H_γ`.
* `UESGeometry.m_sub_M` (Lemma 5.4): exact identity `m(z) - M(z) = ((2 μ_max - γ)² / (2 γ)) Re(z)`.
* `UESGeometry.not_mem_expStability_of_mem_hilgerCircle` &
  `UESGeometry.osculatingCircle_expStability` (Theorem 5.2): under bounded graininess
  `μ(t) ≤ μ_max`, for every `0 < γ < δ` there exists `ε > 0` such that every
  `z ∈ ∂H_γ \ {0}` with `-ε < Re(z)` satisfies `z ∉ S`, proving that `H_δ` is the osculating
  circle to `S` at the origin.
-/

namespace UESGeometry

open Complex Real Set Filter MeasureTheory Topology TimeScale

/-! ### Quadratic bounds and upper cylinder estimate (Theorem 5.1) -/

/-- The elementary logarithm inequality `log (1 + x) ≤ x` for `x > -1`. -/
lemma log_growth_bound {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + x by linarith)

/-- The quadratic function `μ ↦ ‖1 + μ z‖²` from Lemma 5.2. -/
noncomputable def quadratic (z : ℂ) (μ : ℝ) : ℝ := ‖1 + (μ : ℂ) * z‖ ^ 2

lemma quadratic_eq (z : ℂ) (μ : ℝ) :
    quadratic z μ = 1 + 2 * z.re * μ + ‖z‖ ^ 2 * μ ^ 2 := by
  simp [quadratic, Complex.sq_norm, Complex.normSq_add, Complex.normSq_ofReal,
    Complex.mul_re]
  ring

lemma quadratic_nonneg (z : ℂ) (μ : ℝ) : 0 ≤ quadratic z μ :=
  sq_nonneg ‖1 + (μ : ℂ) * z‖

/-- Pointwise upper bound on the real part of the cylinder transformation:
`Re(ξ_{μ(t)}(z)) ≤ Re(z) + ‖z‖² μ(t) / 2` for regressive `z`. -/
lemma cylinder_real_le_quadratic {T : TimeScale} {z : ℂ} {t : ℝ}
    (hreg : T.IsRegressive (fun _ ↦ z)) (ht : t ∈ T) :
    (TimeScale.cylinder (T.μ t) z).re ≤
      z.re + ‖z‖ ^ 2 * T.μ t / 2 := by
  by_cases hμ : T.μ t = 0
  · simp [hμ]
  · have hμpos : 0 < T.μ t :=
      lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμ)
    have hne : 1 + (T.μ t : ℂ) * z ≠ 0 := by
      simpa only [Complex.real_smul] using hreg.one_add_mu_smul_ne_zero ht
    have hnormpos : 0 < ‖1 + (T.μ t : ℂ) * z‖ :=
      norm_pos_iff.mpr hne
    let q := 2 * z.re * T.μ t + ‖z‖ ^ 2 * T.μ t ^ 2
    have hquad :
        ‖1 + (T.μ t : ℂ) * z‖ ^ 2 =
          1 + 2 * z.re * T.μ t + ‖z‖ ^ 2 * T.μ t ^ 2 := by
      simpa [quadratic] using quadratic_eq z (T.μ t)
    have hnorm_sq : 1 + q = ‖1 + (T.μ t : ℂ) * z‖ ^ 2 := by
      rw [hquad]
      dsimp [q]
      ring
    have hq : -1 < q := by
      have h := sq_pos_of_pos hnormpos
      rw [← hnorm_sq] at h
      dsimp [q]
      linarith
    have hlog := log_growth_bound hq
    have hlog_eq : Real.log (1 + q) =
        2 * Real.log ‖1 + (T.μ t : ℂ) * z‖ := by
      rw [hnorm_sq, Real.log_pow]
      norm_num
    have hlog_bound :
        2 * Real.log ‖1 + (T.μ t : ℂ) * z‖ ≤ q := by
      calc
        2 * Real.log ‖1 + (T.μ t : ℂ) * z‖ = Real.log (1 + q) :=
          hlog_eq.symm
        _ ≤ q := hlog
    have hdiv :
        Real.log ‖1 + (T.μ t : ℂ) * z‖ / T.μ t ≤ q / (2 * T.μ t) := by
      apply (div_le_div_iff₀ hμpos (mul_pos (by norm_num) hμpos)).2
      nlinarith [hlog_bound]
    calc
      (TimeScale.cylinder (T.μ t) z).re =
          TimeScale.hilgerGrowthRate (T.μ t) z := rfl
      _ = Real.log ‖1 + (T.μ t : ℂ) * z‖ / T.μ t :=
        TimeScale.hilgerGrowthRate_of_ne_zero hμ z
      _ ≤ q / (2 * T.μ t) := hdiv
      _ = z.re + ‖z‖ ^ 2 * T.μ t / 2 := by
        dsimp [q]
        field_simp [hμpos.ne']

/-- Integrated upper bound on the real cylinder transform over `[u, v] ∩ T`. -/
lemma deltaIntegral_cylinder_le {T : TimeScale} {z : ℂ}
    (hreg : T.IsRegressive (fun _ ↦ z)) {u v : ℝ}
    (hu : u ∈ (T : Set ℝ)) (hv : v ∈ (T : Set ℝ)) (huv : u ≤ v) :
    T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v ≤
      z.re * (v - u) + (‖z‖ ^ 2 / 2) * T.deltaIntegral T.μ u v := by
  have hcyl : T.IsRdContinuous (fun s ↦ TimeScale.cylinder (T.μ s) z) :=
    T.isRdContinuous_cylinder hreg.rdContinuous
  have hreal : T.IsRdContinuous (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) :=
    hcyl.comp_continuous Complex.continuous_re
  have hscale : T.IsRdContinuous
      (fun s ↦ (‖z‖ ^ 2 / 2) * T.μ s) :=
    (isRdContinuous_const T _).mul T.isRdContinuous_mu
  have hlinear : T.IsRdContinuous
      (fun s ↦ z.re + (‖z‖ ^ 2 / 2) * T.μ s) :=
    (isRdContinuous_const T _).add hscale
  have hmono := T.deltaIntegral_mono hreal hlinear hu hv huv (by
    intro s ⟨hsT, _⟩
    have hs := cylinder_real_le_quadratic hreg hsT
    nlinarith)
  have hsplit :
      T.deltaIntegral (fun s ↦ z.re + (‖z‖ ^ 2 / 2) * T.μ s) u v =
        z.re * (v - u) + (‖z‖ ^ 2 / 2) * T.deltaIntegral T.μ u v := by
    rw [T.deltaIntegral_add (isRdContinuous_const T _) hscale hu hv,
      T.deltaIntegral_const hu hv z.re,
      T.deltaIntegral_const_mul (‖z‖ ^ 2 / 2) T.μ u v]
    simp only [smul_eq_mul]
    ring
  rw [hsplit] at hmono
  exact hmono

set_option linter.style.haveILetI false in
/-- **Theorem 5.1**: Every regressive `z ∈ H_{δ(T)}` lies in the region of exponential stability
`S(T)` (in fact in `S_C(T)`), provided the graininess averages are eventually bounded above. -/
theorem mem_expStability_of_mem_Hδ {T : TimeScale} {t₀ : ℝ} {z : ℂ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (havgBounded : ∃ C : ℝ, ∀ᶠ u : T in atTop,
      T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀) ≤ C)
    (hz : z ∈ Hδ T t₀)
    (hreg : T.IsRegressive (fun _ ↦ z)) :
    z ∈ expStability T t₀ := by
  letI : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  have hδ : 0 ≤ avgGraininess T t₀ := avgGraininess_nonneg ht₀ hUnbounded havgBounded
  have hdisc : z ∈ hilgerDisc (avgGraininess T t₀) := hz
  let c := ‖z‖ ^ 2 / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let r := z.re + c * avgGraininess T t₀
  have hr : r < 0 := by
    by_cases hpos : 0 < avgGraininess T t₀
    · have h := (mem_hilgerDisc_iff hpos z).mp hdisc
      dsimp [r, c]
      nlinarith
    · have hzero : avgGraininess T t₀ = 0 :=
        le_antisymm (le_of_not_gt hpos) hδ
      simp only [hilgerDisc, hzero, ↓reduceIte, mem_ofPred_eq] at hdisc
      simpa only [r, c, hzero, mul_zero, add_zero] using hdisc
  let ε := -r / (2 * (c + 1))
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (neg_pos.mpr hr) (by positivity)
  have hfrac : c / (2 * (c + 1)) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [hc]
  have hεrate : r + c * ε < 0 := by
    have hmul := mul_lt_mul_of_pos_left hfrac (neg_pos.mpr hr)
    have hidentity : c * ε = (-r) * (c / (2 * (c + 1))) := by
      dsimp [ε]
      ring
    rw [hidentity]
    nlinarith
  obtain ⟨C, hC⟩ := havgBounded
  let A : T → ℝ := fun u ↦
    T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀)
  have hAupper : (atTop : Filter T).IsBoundedUnder (· ≤ ·) A :=
    ⟨C, by simpa [A] using hC⟩
  have hAeventually : ∀ᶠ u : T in atTop, A u < avgGraininess T t₀ + ε := by
    apply eventually_lt_of_limsup_lt _ hAupper
    exact lt_add_of_pos_right _ hε
  have hcoe := tendsto_coe_atTop hUnbounded
  let G : T → ℝ := fun u ↦
    T.deltaIntegral
      (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
        ((u : ℝ) - t₀)
  have hGeventually : ∀ᶠ u : T in atTop, ((G u : ℝ) : EReal) ≤ ((r + c * ε : ℝ) : EReal) := by
    filter_upwards [hcoe.eventually (eventually_gt_atTop t₀), hAeventually] with u hu hAu
    rw [EReal.coe_le_coe_iff]
    have hgap : 0 < (u : ℝ) - t₀ := sub_pos.mpr hu
    have hI := deltaIntegral_cylinder_le hreg ht₀ u.property hu.le
    have hAeq :
        T.deltaIntegral T.μ t₀ (u : ℝ) = A u * ((u : ℝ) - t₀) := by
      dsimp [A]
      field_simp [hgap.ne']
    have hIupper :
        T.deltaIntegral
          (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) ≤
          (z.re + c * (avgGraininess T t₀ + ε)) * ((u : ℝ) - t₀) := by
      calc
        _ ≤ z.re * ((u : ℝ) - t₀) +
            c * T.deltaIntegral T.μ t₀ (u : ℝ) := by
              simpa [c, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hI
        _ = (z.re + c * A u) * ((u : ℝ) - t₀) := by rw [hAeq]; ring
        _ ≤ (z.re + c * (avgGraininess T t₀ + ε)) * ((u : ℝ) - t₀) := by
              apply mul_le_mul_of_nonneg_right _ hgap.le
              nlinarith [mul_le_mul_of_nonneg_left hAu.le hc]
    change T.deltaIntegral
      (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) / ((u : ℝ) - t₀) ≤ _
    rw [div_le_iff₀ hgap]
    have hrate : z.re + c * (avgGraininess T t₀ + ε) = r + c * ε := by
      dsimp [r]
      ring
    simpa [hrate] using hIupper
  have hlim : limsup (fun u : T ↦ ((G u : ℝ) : EReal)) atTop ≤ ((r + c * ε : ℝ) : EReal) :=
    limsup_le_of_le (by isBoundedDefault) hGeventually
  left
  change limsup (fun u : T ↦ ((G u : ℝ) : EReal)) atTop < 0
  exact lt_of_le_of_lt hlim (by exact_mod_cast hεrate)

/-- Subset formulation of **Theorem 5.1**: `H_δ ∩ {z | T.IsRegressive (fun _ ↦ z)} ⊆ S`. -/
theorem hilgerDisc_inter_regressive_subset_expStability {T : TimeScale} {t₀ : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (havgBounded : ∃ C : ℝ, ∀ᶠ u : T in atTop,
      T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀) ≤ C) :
    Hδ T t₀ ∩ {z | T.IsRegressive (fun _ ↦ z)} ⊆ expStability T t₀ := by
  rintro z ⟨hz, hreg⟩
  exact mem_expStability_of_mem_Hδ ht₀ hUnbounded havgBounded hz hreg

/-! ### Lemmas 5.2 and 5.4 and Theorem 5.2 (Osculating Circle of `S`) -/

/-- **Lemma 5.2**: For `0 ≤ μ ≤ μ_max` and `z ∈ ∂H_γ` with `0 < γ < μ_max`,
`1 - (Re(z) / ‖z‖)² ≤ ‖1 + z μ‖² ≤ ‖1 + z μ_max‖²`. -/
lemma quadratic_bounds {μ μmax γ : ℝ}
    (hμ0 : 0 ≤ μ) (hmax : μ ≤ μmax)
    (hγ : 0 < γ) {z : ℂ} (hz : z ∈ hilgerCircle γ)
    (habove : γ < μmax) :
    (1 - (z.re / ‖z‖) ^ 2) ≤ quadratic z μ ∧
      quadratic z μ ≤ quadratic z μmax := by
  have hnorm := mem_hilgerCircle_norm_sq hγ hz
  have hrel : 2 * z.re = -‖z‖ ^ 2 * γ := by
    field_simp [hγ.ne'] at hnorm ⊢
    nlinarith
  by_cases hz0 : ‖z‖ = 0
  · have hz' : z = 0 := norm_eq_zero.mp hz0
    subst z
    simp [quadratic]
  · constructor
    · rw [quadratic_eq]
      field_simp [hz0]
      nlinarith [sq_nonneg (z.re + ‖z‖ ^ 2 * μ)]
    · rw [quadratic_eq, quadratic_eq]
      have hfactor : 0 ≤ μmax + μ - γ := by linarith
      have hprod : 0 ≤ ‖z‖ ^ 2 * (μmax - μ) * (μmax + μ - γ) :=
        mul_nonneg (mul_nonneg (sq_nonneg ‖z‖) (sub_nonneg.mpr hmax)) hfactor
      nlinarith [hprod, hrel]

/-- **Lemma 5.4**: For `z ∈ ∂H_γ` (`γ > 0`),
`m(z) - M(z) = ((2 μ_max - γ)² / (2 γ)) * Re(z)`. -/
lemma m_sub_M {γ μmax : ℝ} {z : ℂ}
    (hγ : 0 < γ) (hz : z ∈ hilgerCircle γ) :
    (1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax =
      ((2 * μmax - γ) ^ 2 / (2 * γ)) * z.re := by
  have hnorm := mem_hilgerCircle_norm_sq hγ hz
  by_cases hz0 : ‖z‖ = 0
  · have hz' : z = 0 := norm_eq_zero.mp hz0
    subst z
    simp [quadratic]
  · have hnorm' : ‖z‖ ^ 2 = -(2 * z.re) / γ := by
      field_simp [hγ.ne'] at hnorm ⊢
      nlinarith
    have hnorm_re := congrArg (fun r : ℝ ↦ r * z.re) hnorm
    have hratio : (z.re / ‖z‖) ^ 2 = -(z.re * γ) / 2 := by
      field_simp [hz0, hγ.ne']
      field_simp [hγ.ne'] at hnorm_re
      nlinarith [hnorm_re]
    rw [quadratic_eq, hratio, hnorm']
    field_simp [hγ.ne']
    ring

/-- The denominator factor `2 μ_max (1 - δ/γ) + (2 μ_max - γ)² / (2γ)` in equation (5.6) is
always strictly positive (in fact `≥ γ / 2 > 0`) whenever `0 < γ < δ ≤ μ_max`. -/
lemma osculating_denom_pos {γ δ μmax : ℝ}
    (hγ : 0 < γ) (hγδ : γ < δ) (hδmax : δ ≤ μmax) :
    0 < 2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ) := by
  have hform :
      2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ) =
        γ / 2 + 2 * μmax * (μmax - δ) / γ := by
    field_simp [hγ.ne']
    ring
  rw [hform]
  have hμmaxpos : 0 < μmax := hγ.trans (hγδ.trans_le hδmax)
  have hterm : 0 ≤ 2 * μmax * (μmax - δ) / γ :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hδmax)) hγ.le
  linarith

/-- The explicit threshold `ε₀(γ, δ, μ_max)` from equation (5.6) of Theorem 5.2. -/
noncomputable def osculatingThreshold (γ δ μmax : ℝ) : ℝ :=
  (δ / γ - 1) /
    ((μmax / γ - 1) *
      (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)))

lemma osculatingThreshold_pos {γ δ μmax : ℝ}
    (hγ : 0 < γ) (hγδ : γ < δ) (hδmax : δ ≤ μmax) :
    0 < osculatingThreshold γ δ μmax := by
  unfold osculatingThreshold
  have hγmax : γ < μmax := hγδ.trans_le hδmax
  have hnum : 0 < δ / γ - 1 := sub_pos.mpr ((one_lt_div hγ).mpr hγδ)
  have hq : 0 < μmax / γ - 1 := sub_pos.mpr ((one_lt_div hγ).mpr hγmax)
  have hd := osculating_denom_pos hγ hγδ hδmax
  exact div_pos hnum (mul_pos hq hd)

/-- The strict growth numerator in the quantitative local-exclusion argument (5.7)–(5.8)
for circles with curvature `γ < δ`. -/
theorem hilgerCircle_local_exclusion_numerator
    {γ δ μmax ε : ℝ} {z : ℂ}
    (hγ : 0 < γ) (hδ : γ < δ) (hmax : δ ≤ μmax)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0)
    (hεsmall : ε < osculatingThreshold γ δ μmax)
    (hx : -ε < z.re) :
    0 < quadratic z μmax * (2 * z.re + ‖z‖ ^ 2 * δ) +
      ((1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax) *
        (2 * z.re + ‖z‖ ^ 2 * μmax) := by
  have hd := osculating_denom_pos hγ hδ hmax
  have hnorm := mem_hilgerCircle_norm_sq hγ hz
  have hzNorm : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hxneg : z.re < 0 := by
    rw [mem_hilgerCircle_iff hγ] at hz
    nlinarith [sq_pos_of_pos hzNorm]
  have hγmax : 1 < μmax / γ := by
    have hδmax : γ < μmax := hδ.trans_le hmax
    rw [lt_div_iff₀ hγ]
    linarith
  have hnorm' : ‖z‖ ^ 2 = -2 * z.re / γ := by
    rw [hnorm]
    ring
  have hM :
      quadratic z μmax =
        1 + 2 * z.re * μmax * (1 - μmax / γ) := by
    rw [quadratic_eq, hnorm']
    field_simp [hγ.ne']
    ring
  have hdiff := m_sub_M (μmax := μmax) hγ hz
  have hnum :
      quadratic z μmax * (2 * z.re + ‖z‖ ^ 2 * δ) +
          ((1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax) *
            (2 * z.re + ‖z‖ ^ 2 * μmax) =
        2 * z.re *
          ((1 - δ / γ) + z.re * (1 - μmax / γ) *
            (2 * μmax * (1 - δ / γ) +
              (2 * μmax - γ) ^ 2 / (2 * γ))) := by
    rw [hnorm', hdiff, hM]
    ring
  rw [hnum]
  have hden : 0 <
      (μmax / γ - 1) *
        (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) :=
    mul_pos (sub_pos.mpr hγmax) hd
  have hsmall :
      ε * ((μmax / γ - 1) *
        (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))) <
        δ / γ - 1 := by
    simpa [osculatingThreshold] using (lt_div_iff₀ hden).mp hεsmall
  have hxsmall : -z.re < ε := by linarith
  have hratio :
      (-z.re) * (μmax / γ - 1) *
        (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) <
          δ / γ - 1 := by
    calc
      (-z.re) * (μmax / γ - 1) *
          (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))
          < ε * ((μmax / γ - 1) *
            (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ))) := by
              simpa [mul_assoc] using
                mul_lt_mul_of_pos_right
                  (mul_lt_mul_of_pos_right hxsmall (sub_pos.mpr hγmax)) hd
      _ < δ / γ - 1 := hsmall
  have hbracket :
      (1 - δ / γ) + z.re * (1 - μmax / γ) *
        (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) < 0 := by
    have hfactor :
        z.re * (1 - μmax / γ) *
            (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) =
          (-z.re) * (μmax / γ - 1) *
            (2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)) := by ring
    rw [hfactor]
    linarith
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by norm_num) hxneg) hbracket

private lemma local_quadratic_ratio_lower {m M q a b : ℝ}
    (hm : 0 < m) (hM : 0 < M) (hmq : m ≤ q) (hqM : q ≤ M)
    (hmM : m ≤ M) (hab : a ≤ b) (hb : 0 ≤ b) :
    a / q ≥ a / m + ((m - M) / (m * M)) * b := by
  have hq : 0 < q := lt_of_lt_of_le hm hmq
  have hk : (m - M) / (m * M) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hmM) (mul_nonneg hm.le hM.le)
  by_cases ha : 0 ≤ a
  · have hdiv : a / M ≤ a / q :=
      (div_le_div_iff₀ hM hq).2 (mul_le_mul_of_nonneg_left hqM ha)
    have hidentity :
        a / M = a / m + ((m - M) / (m * M)) * a := by
      field_simp [hm.ne', hM.ne']
      ring
    have hreplace : ((m - M) / (m * M)) * b ≤
        ((m - M) / (m * M)) * a :=
      mul_le_mul_of_nonpos_left hab hk
    linarith
  · have hdiv : a / m ≤ a / q :=
      (div_le_div_iff₀ hm hq).2
        (mul_le_mul_of_nonpos_left hmq (le_of_lt (lt_of_not_ge ha)))
    have hcorrection : ((m - M) / (m * M)) * b ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hk hb
    linarith

private lemma hilgerCircle_radius_positive
    {γ δ μmax ε : ℝ} {z : ℂ}
    (hγ : 0 < γ) (hγδ : γ < δ) (hδmax : δ ≤ μmax)
    (hεsmall : ε < osculatingThreshold γ δ μmax)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0) (hx : -ε < z.re) :
    ε < 2 / γ ∧ 0 < 1 - (z.re / ‖z‖) ^ 2 := by
  have hd := osculating_denom_pos hγ hγδ hδmax
  let D := 2 * μmax * (1 - δ / γ) + (2 * μmax - γ) ^ 2 / (2 * γ)
  let q := μmax / γ - 1
  have hγmax : γ < μmax := hγδ.trans_le hδmax
  have hDform : D = γ / 2 + 2 * μmax * (μmax - δ) / γ := by
    dsimp [D]
    field_simp [hγ.ne']
    ring
  have hDlower : γ / 2 ≤ D := by
    rw [hDform]
    have hμmaxpos : 0 < μmax := hγ.trans hγmax
    have hterm : 0 ≤ 2 * μmax * (μmax - δ) / γ :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hδmax)) hγ.le
    linarith
  have hqpos : 0 < q := by
    dsimp [q]
    exact sub_pos.mpr ((one_lt_div hγ).mpr hγmax)
  have hpq : δ / γ - 1 ≤ q := by
    dsimp [q]
    have hdiv : δ / γ ≤ μmax / γ :=
      (div_le_div_iff₀ hγ hγ).2 (mul_le_mul_of_nonneg_right hδmax hγ.le)
    linarith
  have hqD : q * γ ≤ 2 * q * D := by
    have hmul := mul_le_mul_of_nonneg_left hDlower hqpos.le
    nlinarith [hmul]
  have hqbound : q ≤ (2 / γ) * (q * D) := by
    rw [show (2 / γ) * (q * D) = (2 * q * D) / γ by ring]
    exact (le_div_iff₀ hγ).2 (by simpa [mul_assoc] using hqD)
  have hthreshold : (δ / γ - 1) / (q * D) ≤ 2 / γ := by
    apply (div_le_iff₀ (mul_pos hqpos hd)).2
    exact hpq.trans hqbound
  have hεradius : ε < 2 / γ := by
    have h := lt_of_lt_of_le hεsmall hthreshold
    simpa [q, D, osculatingThreshold] using h
  have hnormpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hratio : (z.re / ‖z‖) ^ 2 = -(z.re * γ) / 2 := by
    have hnorm := mem_hilgerCircle_norm_sq hγ hz
    have hnormRe := congrArg (fun r : ℝ ↦ r * z.re) hnorm
    field_simp [hnormpos.ne', hγ.ne']
    field_simp [hγ.ne'] at hnormRe
    nlinarith [hnormRe]
  have hmform : 1 - (z.re / ‖z‖) ^ 2 = 1 + z.re * γ / 2 := by
    rw [hratio]
    ring
  have hxlower : -(2 / γ) < z.re := (neg_lt_neg hεradius).trans hx
  have hmul : -2 < z.re * γ := by
    calc
      -2 = -(2 / γ) * γ := by field_simp [hγ.ne']
      _ < z.re * γ := mul_lt_mul_of_pos_right hxlower hγ
  rw [hmform]
  exact ⟨hεradius, by nlinarith⟩

private lemma hilgerCircle_nonreal
    {z : ℂ} (hz0 : z ≠ 0) (hm : 0 < 1 - (z.re / ‖z‖) ^ 2) : z.im ≠ 0 := by
  intro him
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply, him] at hs
  have hnormReal : ‖z‖ ^ 2 = z.re ^ 2 := by nlinarith [hs]
  have hnormsqne : ‖z‖ ^ 2 ≠ 0 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hz0)).ne'
  have hratio : (z.re / ‖z‖) ^ 2 = 1 := by
    rw [div_pow, ← hnormReal, div_self hnormsqne]
  linarith

private lemma cylinder_real_local_lower_bound {T : TimeScale} {z : ℂ} {t γ μmax : ℝ}
    (hreg : T.IsRegressive (fun _ ↦ z)) (ht : t ∈ (T : Set ℝ))
    (hγ : 0 < γ) (hγmax : γ < μmax)
    (hμ : T.μ t ≤ μmax)
    (hz : z ∈ hilgerCircle γ)
    (hm : 0 < 1 - (z.re / ‖z‖) ^ 2) :
    2 * (TimeScale.cylinder (T.μ t) z).re ≥
      (2 * z.re + ‖z‖ ^ 2 * T.μ t) / (1 - (z.re / ‖z‖) ^ 2) +
        (((1 - (z.re / ‖z‖) ^ 2) - quadratic z μmax) /
          ((1 - (z.re / ‖z‖) ^ 2) * quadratic z μmax)) *
          (2 * z.re + ‖z‖ ^ 2 * μmax) := by
  let m := 1 - (z.re / ‖z‖) ^ 2
  let M := quadratic z μmax
  let q := quadratic z (T.μ t)
  let a := 2 * z.re + ‖z‖ ^ 2 * T.μ t
  let b := 2 * z.re + ‖z‖ ^ 2 * μmax
  let k := (m - M) / (m * M)
  have hquadmax := quadratic_bounds (le_of_lt (hγ.trans hγmax)) le_rfl hγ hz hγmax
  have hM : 0 < M := lt_of_lt_of_le hm hquadmax.1
  have hmb : m ≤ M := hquadmax.1
  have hqbounds : m ≤ q ∧ q ≤ M := by
    simpa [m, M, q] using quadratic_bounds (T.mu_nonneg t) hμ hγ hz hγmax
  have hγcircle := (mem_hilgerCircle_iff hγ).mp hz
  have hbEq : b = ‖z‖ ^ 2 * (μmax - γ) := by
    dsimp [b]
    nlinarith [hγcircle]
  have hb : 0 ≤ b := by
    rw [hbEq]
    exact mul_nonneg (sq_nonneg ‖z‖) (le_of_lt (sub_pos.mpr hγmax))
  have hμprod := mul_le_mul_of_nonneg_left hμ (sq_nonneg ‖z‖)
  have hab : a ≤ b := by
    dsimp [a, b]
    nlinarith [hμprod]
  have hratio : a / q ≥ a / m + k * b :=
    local_quadratic_ratio_lower hm hM hqbounds.1 hqbounds.2 hmb hab hb
  by_cases hμzero : T.μ t = 0
  · have hqzero : q = 1 := by simp [q, quadratic, hμzero]
    have hazero : a = 2 * z.re := by simp [a, hμzero]
    have hczero : (TimeScale.cylinder (T.μ t) z).re = z.re := by
      simp [TimeScale.cylinder, hμzero]
    rw [hqzero, hazero] at hratio
    simpa [m, M, k, b, hczero, hμzero] using hratio
  · have hμpos : 0 < T.μ t :=
      lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμzero)
    have hne : 1 + (T.μ t : ℂ) * z ≠ 0 := by
      simpa only [Complex.real_smul] using hreg.one_add_mu_smul_ne_zero ht
    have hqpos : 0 < q := lt_of_lt_of_le hm hqbounds.1
    have hqnorm : q = ‖1 + (T.μ t : ℂ) * z‖ ^ 2 := by simp [q, quadratic]
    have hqexp : 1 + T.μ t * a = q := by
      calc
        1 + T.μ t * a =
            1 + 2 * z.re * T.μ t + ‖z‖ ^ 2 * (T.μ t) ^ 2 := by
              dsimp [a]
              ring
        _ = quadratic z (T.μ t) := (quadratic_eq z (T.μ t)).symm
        _ = q := rfl
    have hinv := log_growth_bound
      (x := q⁻¹ - 1) (by have := inv_pos.mpr hqpos; linarith)
    have hlog : 1 - q⁻¹ ≤ Real.log q := by
      rw [show 1 + (q⁻¹ - 1) = q⁻¹ by ring, Real.log_inv] at hinv
      linarith
    have hlogmul : q - 1 ≤ q * Real.log q := by
      have h := mul_le_mul_of_nonneg_left hlog hqpos.le
      have hcancel : q * q⁻¹ = 1 := mul_inv_cancel₀ hqpos.ne'
      nlinarith
    have hlograte : a / q ≤ Real.log q / T.μ t := by
      apply (div_le_div_iff₀ hqpos hμpos).2
      nlinarith [hlogmul, hqexp]
    have hlognorm : Real.log q = 2 * Real.log ‖1 + (T.μ t : ℂ) * z‖ := by
      rw [hqnorm, Real.log_pow]
      norm_num
    have hcyl :
        (TimeScale.cylinder (T.μ t) z).re =
          Real.log ‖1 + (T.μ t : ℂ) * z‖ / T.μ t := by
      calc
        _ = TimeScale.hilgerGrowthRate (T.μ t) z := rfl
        _ = _ := TimeScale.hilgerGrowthRate_of_ne_zero hμzero z
    have hraw : a / q ≤ 2 * (TimeScale.cylinder (T.μ t) z).re := by
      calc
        a / q ≤ Real.log q / T.μ t := hlograte
        _ = 2 * (TimeScale.cylinder (T.μ t) z).re := by
          rw [hlognorm, hcyl]
          ring
    exact hratio.trans hraw

private lemma deltaIntegral_cylinder_local_lower
    {T : TimeScale} {t₀ u γ μmax : ℝ} {z : ℂ}
    (ht₀ : t₀ ∈ (T : Set ℝ)) (hu : u ∈ (T : Set ℝ)) (htu : t₀ ≤ u)
    (hreg : T.IsRegressive (fun _ ↦ z))
    (hγ : 0 < γ) (hγmax : γ < μmax)
    (hμ : ∀ t ∈ (T : Set ℝ), T.μ t ≤ μmax)
    (hz : z ∈ hilgerCircle γ)
    (hm : 0 < 1 - (z.re / ‖z‖) ^ 2) :
    let m := 1 - (z.re / ‖z‖) ^ 2
    let M := quadratic z μmax
    let b := 2 * z.re + ‖z‖ ^ 2 * μmax
    2 * T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ u ≥
      (2 * z.re / m + ((m - M) / (m * M)) * b) * (u - t₀) +
        (‖z‖ ^ 2 / m) * T.deltaIntegral T.μ t₀ u := by
  dsimp only
  let m := 1 - (z.re / ‖z‖) ^ 2
  let M := quadratic z μmax
  let b := 2 * z.re + ‖z‖ ^ 2 * μmax
  let c := 2 * z.re / m + ((m - M) / (m * M)) * b
  let d := ‖z‖ ^ 2 / m
  have hcyl : T.IsRdContinuous (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) :=
    (T.isRdContinuous_cylinder hreg.rdContinuous).comp_continuous Complex.continuous_re
  have hdouble : T.IsRdContinuous (fun t ↦ 2 * (TimeScale.cylinder (T.μ t) z).re) :=
    (isRdContinuous_const T _).mul hcyl
  have hscale : T.IsRdContinuous (fun t ↦ d * T.μ t) :=
    (isRdContinuous_const T _).mul T.isRdContinuous_mu
  have hlinear : T.IsRdContinuous (fun t ↦ c + d * T.μ t) :=
    (isRdContinuous_const T _).add hscale
  have hmono := T.deltaIntegral_mono hlinear hdouble ht₀ hu htu (by
    intro t ht
    have hpoint := cylinder_real_local_lower_bound hreg ht.1 hγ hγmax (hμ t ht.1) hz hm
    have hsplit :
        (2 * z.re + ‖z‖ ^ 2 * T.μ t) / (1 - (z.re / ‖z‖) ^ 2) =
          2 * z.re / (1 - (z.re / ‖z‖) ^ 2) +
            (‖z‖ ^ 2 / (1 - (z.re / ‖z‖) ^ 2)) * T.μ t := by
      field_simp [hm.ne']
    rw [hsplit] at hpoint
    dsimp [c, d, m, M, b]
    nlinarith [hpoint])
  have hlinear_integral :
      T.deltaIntegral (fun t ↦ c + d * T.μ t) t₀ u =
        c * (u - t₀) + d * T.deltaIntegral T.μ t₀ u := by
    rw [T.deltaIntegral_add (isRdContinuous_const T _) hscale ht₀ hu,
      T.deltaIntegral_const ht₀ hu c,
      T.deltaIntegral_const_mul d T.μ t₀ u]
    simp only [smul_eq_mul]
    ring
  have hdouble_integral :
      T.deltaIntegral (fun t ↦ 2 * (TimeScale.cylinder (T.μ t) z).re) t₀ u =
        2 * T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ u :=
    T.deltaIntegral_const_mul 2 (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ u
  rw [hlinear_integral, hdouble_integral] at hmono
  simpa [c, d, m, M, b] using hmono

set_option linter.style.haveILetI false in
/-- **Theorem 5.2 (Quantitative Form)**: Under bounded graininess `μ(t) ≤ μ_max`, for any
`0 < γ < δ(T)` and any `ε < osculatingThreshold γ δ μ_max`, every point `z ∈ ∂H_γ \ {0}`
with `-ε < Re(z)` has nonnegative cylinder-integral `limsup` and lies outside `S(T)`. -/
theorem not_mem_expStability_of_mem_hilgerCircle
    {T : TimeScale} {t₀ γ μmax ε : ℝ} {z : ℂ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hμ : ∀ t ∈ (T : Set ℝ), T.μ t ≤ μmax)
    (hγ : 0 < γ) (hγδ : γ < avgGraininess T t₀)
    (hz : z ∈ hilgerCircle γ) (hz0 : z ≠ 0)
    (hεsmall : ε < osculatingThreshold γ (avgGraininess T t₀) μmax)
    (hx : -ε < z.re) :
    (0 : EReal) ≤ limsup (fun u : T ↦ ((T.deltaIntegral
      (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
      ((u : ℝ) - t₀) : ℝ) : EReal)) atTop ∧
      z ∉ expStability T t₀ := by
  letI : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  set δ := avgGraininess T t₀ with hδdef
  have hδmax : δ ≤ μmax := (avgGraininess_le_of_mu_le ht₀ hUnbounded hμ).2.2
  have hγmax : γ < μmax := hγδ.trans_le hδmax
  have hnormpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let m := 1 - (z.re / ‖z‖) ^ 2
  let M := quadratic z μmax
  let b := 2 * z.re + ‖z‖ ^ 2 * μmax
  let k := (m - M) / (m * M)
  let c := 2 * z.re / m + k * b
  let d := ‖z‖ ^ 2 / m
  let P := M * (2 * z.re + ‖z‖ ^ 2 * δ) + (m - M) * b
  let η := P / (2 * M * ‖z‖ ^ 2)
  have hradius := hilgerCircle_radius_positive hγ hγδ hδmax hεsmall hz hz0 hx
  have hm : 0 < m := by simpa [m] using hradius.2
  have hz_nonreal : z.im ≠ 0 := hilgerCircle_nonreal hz0 (by simpa [m] using hm)
  have hreg : T.IsRegressive (fun _ ↦ z) := isRegressive_const_of_im_ne_zero T hz_nonreal
  have hquadmax := quadratic_bounds (le_of_lt (hγ.trans hγmax)) le_rfl hγ hz hγmax
  have hM : 0 < M := lt_of_lt_of_le hm hquadmax.1
  have hP : 0 < P :=
    hilgerCircle_local_exclusion_numerator hγ hγδ hδmax hz hz0 hεsmall hx
  have hnormsq : 0 < ‖z‖ ^ 2 := sq_pos_of_pos hnormpos
  have hdpos : 0 < d := div_pos hnormsq hm
  have hηden : 0 < 2 * M * ‖z‖ ^ 2 := mul_pos (mul_pos (by norm_num) hM) hnormsq
  have hη : 0 < η := div_pos hP hηden
  have hFδ : c + d * δ = P / (m * M) := by
    dsimp [c, d, k, P]
    field_simp [hm.ne', hM.ne']
    ring
  have hdη : d * η = P / (2 * m * M) := by
    dsimp [d, η]
    field_simp [hm.ne', hM.ne', hnormsq.ne']
  let A : T → ℝ := fun u ↦ T.deltaIntegral T.μ t₀ (u : ℝ) / ((u : ℝ) - t₀)
  let G : T → ℝ := fun u ↦
    T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) / ((u : ℝ) - t₀)
  have hcoe := tendsto_coe_atTop hUnbounded
  have huEventually : ∀ᶠ u : T in atTop, t₀ < (u : ℝ) :=
    hcoe.eventually (eventually_gt_atTop t₀)
  have hA_nonneg : ∀ᶠ u : T in atTop, 0 ≤ A u := by
    filter_upwards [huEventually] with u hu
    exact div_nonneg (deltaIntegral_mu_nonneg hu.le) (sub_pos.mpr hu).le
  have hAunder : (atTop : Filter T).IsCoboundedUnder (· ≤ ·) A :=
    IsCoboundedUnder.of_frequently_ge hA_nonneg.frequently
  have hAlimsup : limsup A atTop = δ := hδdef.symm
  have hAfrequent : ∃ᶠ u : T in atTop, δ - η < A u :=
    frequently_lt_of_lt_limsup hAunder (by rw [hAlimsup]; linarith)
  have hmarginDen : 0 < 2 * m * M := mul_pos (mul_pos (by norm_num) hm) hM
  have hmargin : 0 < P / (2 * m * M) := div_pos hP hmarginDen
  have hFnear : ∀ {u : T}, δ - η < A u → P / (2 * m * M) < c + d * A u := by
    intro u hAu
    have hmul := mul_lt_mul_of_pos_left hAu hdpos
    rw [mul_sub] at hmul
    have hdδ : d * δ = P / (m * M) - c := by linarith [hFδ]
    rw [hdδ, hdη] at hmul
    have hsplit : P / (m * M) - P / (2 * m * M) = P / (2 * m * M) := by
      field_simp [hm.ne', hM.ne']
      ring
    linarith [hmul, hsplit]
  have hGfrequent : ∃ᶠ u : T in atTop, (0 : EReal) ≤ ((G u : ℝ) : EReal) := by
    apply (hAfrequent.and_eventually huEventually).mono
    intro u ⟨hAu, hu⟩
    rw [EReal.coe_nonneg]
    have hden : 0 < (u : ℝ) - t₀ := sub_pos.mpr hu
    have hAeq : T.deltaIntegral T.μ t₀ (u : ℝ) = A u * ((u : ℝ) - t₀) := by
      dsimp [A]
      field_simp [hden.ne']
    have hI := deltaIntegral_cylinder_local_lower ht₀ u.property hu.le hreg
      hγ hγmax hμ hz hm
    rw [hAeq] at hI
    have hIalign :
        (2 * z.re / m + ((m - M) / (m * M)) * b) * ((u : ℝ) - t₀) +
          (‖z‖ ^ 2 / m) * (A u * ((u : ℝ) - t₀)) =
        (c + d * A u) * ((u : ℝ) - t₀) := by
      dsimp [c, d, k, m, M, b]
      ring
    have hI' :
        (c + d * A u) * ((u : ℝ) - t₀) ≤
          2 * T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) := by
      rw [← hIalign]
      exact hI
    have hlower := hFnear hAu
    have hintegral :
        P / (2 * m * M) * ((u : ℝ) - t₀) <
          2 * T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) :=
      (mul_lt_mul_of_pos_right hlower hden).trans_le hI'
    have hmarginpos := mul_pos hmargin hden
    have hIpos : 0 < T.deltaIntegral
        (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) := by
      linarith [hmarginpos, hintegral]
    exact le_of_lt (div_pos hIpos hden)
  have hlim : (0 : EReal) ≤ limsup (fun u : T ↦ ((G u : ℝ) : EReal)) atTop :=
    le_limsup_of_frequently_le hGfrequent (by isBoundedDefault)
  have hnotComplex : z ∉ expStabilityComplex T t₀ := by
    change ¬ limsup (fun u : T ↦ ((G u : ℝ) : EReal)) atTop < 0
    exact not_lt.mpr hlim
  have hnotReal : z ∉ Complex.ofReal '' expStabilityReal T := by
    rintro ⟨r, _, hr⟩
    exact hz_nonreal (by rw [← hr]; simp)
  refine ⟨hlim, ?_⟩
  rintro (h | h)
  · exact hnotComplex h
  · exact hnotReal h

/-- **Theorem 5.2 (Osculating Circle Formulation)**: If `T` is unbounded above with bounded
graininess `μ(t) ≤ μ_max`, then for every larger Hilger circle `∂H_γ` (`0 < γ < δ(T)`), there
exists `ε > 0` such that the entire arc `(∂H_γ \ {0}) ∩ {z | -ε < Re(z)}` lies outside `S(T)`.
Together with Theorem 5.1 (`H_δ ∩ ℛ ⊆ S`), this shows `H_δ` is the osculating circle of `S` at
the origin. -/
theorem osculatingCircle_expStability {T : TimeScale} {t₀ γ μmax : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hμ : ∀ t ∈ (T : Set ℝ), T.μ t ≤ μmax)
    (hγ : 0 < γ) (hγδ : γ < avgGraininess T t₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ hilgerCircle γ, z ≠ 0 → -ε < z.re → z ∉ expStability T t₀ := by
  have hδmax : avgGraininess T t₀ ≤ μmax :=
    (avgGraininess_le_of_mu_le ht₀ hUnbounded hμ).2.2
  have hpos := osculatingThreshold_pos hγ hγδ hδmax
  refine ⟨osculatingThreshold γ (avgGraininess T t₀) μmax / 2, half_pos hpos, ?_⟩
  intro z hz hz0 hx
  exact (not_mem_expStability_of_mem_hilgerCircle ht₀ hUnbounded hμ hγ hγδ hz hz0
    (half_lt_self hpos) hx).2

end UESGeometry
