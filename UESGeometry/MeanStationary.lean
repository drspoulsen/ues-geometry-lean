/-
Copyright (c) 2026 Dylan Poulsen, John M. Davis, and Ian A. Gravagne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan Poulsen, John M. Davis, Ian A. Gravagne
-/
import UESGeometry.OsculatingCircle

/-!
# Mean-Stationarity and Uniform Exponential Stability

This file formalizes Section 5.1.3 of Poulsen's dissertation (and the corresponding results of
Poulsen, Davis, & Gravagne, *DCDIS Series A*, 25(3), 159–173, 2018):

* `UESGeometry.IsMeanStationary` (Definition 5.1): uniform upper bound on `∫_u^v (μ(t) - δ) Δt`.
* `UESGeometry.meanStationary_iff_rate` (Lemma 5.5): equivalence with the uniform convergence-rate
  bound `(1 / (v - u)) ∫_u^v μ(t) Δt - δ ≤ K / (v - u)`.
* `UESGeometry.IsPeriodic`, `UESGeometry.avgGraininess_eq_period_average`, and
  `UESGeometry.isMeanStationary_of_periodic` (Lemma 5.6): every periodic time scale is
  mean-stationary, with average graininess equal to its period average.
* `UESGeometry.mem_expStability_of_mem_US`: every regressive uniformly exponentially stable
  eigenvalue lies in `S` (`US ∩ ℛ ⊆ S`).
* `UESGeometry.mem_US_of_mem_Hδ`, `UESGeometry.hilgerDisc_inter_regressive_subset_US`, and
  `UESGeometry.osculatingCircle_US` (Theorem 5.3): for a mean-stationary time scale,
  `H_δ ∩ ℛ ⊆ US`, and under bounded graininess `H_δ` is the osculating circle to `US` at `0`.
-/

namespace UESGeometry

open Complex Real Set Filter MeasureTheory Topology TimeScale

/-! ### Mean-stationarity (Definition 5.1 & Lemma 5.5) -/

/-- **Definition 5.1**: A time scale `T` is *mean-stationary* with respect to `δ` if there exists
`K ≥ 0` such that `∫_u^v (μ(t) - δ) Δt ≤ K` for all `u, v ∈ T` with `u ≤ v`. -/
noncomputable def IsMeanStationary (T : TimeScale) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
    T.deltaIntegral (fun t ↦ T.μ t - δ) u v ≤ K

lemma deltaIntegral_mu_sub_const {T : TimeScale} {δ u v : ℝ}
    (hu : u ∈ (T : Set ℝ)) (hv : v ∈ (T : Set ℝ)) :
    T.deltaIntegral (fun t ↦ T.μ t - δ) u v =
      T.deltaIntegral T.μ u v - δ * (v - u) := by
  rw [T.deltaIntegral_sub T.isRdContinuous_mu (isRdContinuous_const T δ) hu hv,
    T.deltaIntegral_const hu hv δ]
  simp only [smul_eq_mul]
  ring

lemma meanStationary_iff {T : TimeScale} {δ : ℝ} :
    IsMeanStationary T δ ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
        T.deltaIntegral T.μ u v - δ * (v - u) ≤ K := by
  constructor
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, fun u hu v hv huv ↦ ?_⟩
    rw [← deltaIntegral_mu_sub_const hu hv]
    exact hbound u hu v hv huv
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, fun u hu v hv huv ↦ ?_⟩
    rw [deltaIntegral_mu_sub_const hu hv]
    exact hbound u hu v hv huv

/-- **Lemma 5.5**: Mean-stationarity is equivalently a uniform `O(1 / (v - u))` upper convergence
rate for the window-averaged graininess across all pairs `u < v` in `T`. -/
lemma meanStationary_iff_rate {T : TimeScale} {δ : ℝ} :
    IsMeanStationary T δ ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u < v →
        (1 / (v - u)) * T.deltaIntegral T.μ u v - δ ≤ K / (v - u) := by
  rw [meanStationary_iff]
  constructor
  · rintro ⟨K, hK, hbound⟩
    refine ⟨K, hK, fun u hu v hv huv ↦ ?_⟩
    have hpos : 0 < v - u := sub_pos.mpr huv
    have hrate :
        (1 / (v - u)) * T.deltaIntegral T.μ u v - δ =
          (T.deltaIntegral T.μ u v - δ * (v - u)) / (v - u) := by
      field_simp [hpos.ne']
    rw [hrate]
    exact div_le_div_of_nonneg_right (hbound u hu v hv huv.le) hpos.le
  · rintro ⟨K, hK, hrate⟩
    refine ⟨K, hK, fun u hu v hv huv ↦ ?_⟩
    by_cases huv' : u < v
    · have hpos : 0 < v - u := sub_pos.mpr huv'
      have hrate' := hrate u hu v hv huv'
      have hrate_eq :
          (1 / (v - u)) * T.deltaIntegral T.μ u v - δ =
            (T.deltaIntegral T.μ u v - δ * (v - u)) / (v - u) := by
        field_simp [hpos.ne']
      rw [hrate_eq] at hrate'
      have hmul := (div_le_iff₀ hpos).1 hrate'
      have hcancel : K / (v - u) * (v - u) = K := by field_simp [hpos.ne']
      rwa [hcancel] at hmul
    · have huv_eq : u = v := le_antisymm huv (le_of_not_gt huv')
      subst v
      simpa using hK

/-! ### Periodic time scales are mean-stationary (Lemma 5.6) -/

/-- A time scale `T` is *periodic* of period `P > 0` if `T` is closed under `+ P` and
`μ(t + P) = μ(t)` for all `t ∈ T`. -/
def IsPeriodic (T : TimeScale) (P : ℝ) : Prop :=
  0 < P ∧ (∀ t ∈ (T : Set ℝ), t + P ∈ (T : Set ℝ)) ∧
    ∀ t ∈ (T : Set ℝ), T.μ (t + P) = T.μ t

private lemma hasDeltaDerivAt_shift_period {T : TimeScale} {P t : ℝ}
    (hper : IsPeriodic T P) (ht : t ∈ (T : Set ℝ)) {f f' : ℝ → ℝ}
    (hderiv : T.HasDeltaDerivAt f (f' (t + P)) (t + P))
    (hperiodic : f' (t + P) = f' t) :
    T.HasDeltaDerivAt (fun s ↦ f (s + P)) (f' t) t := by
  have hσ : T.σ (t + P) = T.σ t + P := by
    have hμ := hper.2.2 t ht
    change T.σ (t + P) - (t + P) = T.σ t - t at hμ
    linarith
  have hshift : Tendsto (fun s : ℝ ↦ s + P)
      (𝓝[(T : Set ℝ)] t) (𝓝[(T : Set ℝ)] (t + P)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · exact (continuousAt_id.add
        (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ P) t)).tendsto.mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hper.2.1 s hs
  intro ε hε
  have hderiv' := hderiv ε hε
  filter_upwards [hshift.eventually hderiv'] with s hs
  have hgap : T.σ (t + P) - (s + P) = T.σ t - s := by
    rw [hσ]
    ring
  simpa [hσ, hgap, hperiodic] using hs

private lemma deltaIntegral_period_eq {T : TimeScale} {P t₀ : ℝ}
    (hper : IsPeriodic T P) (ht₀ : t₀ ∈ (T : Set ℝ))
    {a b : ℝ} (ha : a ∈ (T : Set ℝ)) (hb : b ∈ (T : Set ℝ)) :
    T.deltaIntegral T.μ a (a + P) = T.deltaIntegral T.μ b (b + P) := by
  let F : ℝ → ℝ := fun s ↦ T.deltaIntegral T.μ t₀ s
  have hF : ∀ t ∈ T.kappa, T.HasDeltaDerivAt F (T.μ t) t := fun t ht ↦
    T.hasDeltaDerivAt_deltaIntegral T.isRdContinuous_mu ht₀ (T.kappa_subset ht)
  have hzero : ∀ t ∈ T.kappa,
      T.HasDeltaDerivAt (fun s ↦ F (s + P) - F s) 0 t := by
    intro t ht
    have htT := T.kappa_subset ht
    have htP := hper.2.1 t htT
    have ht2P := hper.2.1 (t + P) htP
    have htPk : t + P ∈ T.kappa :=
      T.mem_kappa_of_lt htP ht2P (by linarith [hper.1])
    have hshift := hasDeltaDerivAt_shift_period hper htT
      (hF (t + P) htPk) (hper.2.2 t htT)
    simpa using hshift.sub (hF t ht)
  have hconst := T.eq_of_hasDeltaDerivAt_zero
    (f := fun s ↦ F (s + P) - F s) ha hb hzero
  have hFa : T.deltaIntegral T.μ a (a + P) = F (a + P) - F a :=
    T.deltaIntegral_eq_sub_of_hasDeltaDerivAt T.isRdContinuous_mu hF ha (hper.2.1 a ha)
  have hFb : T.deltaIntegral T.μ b (b + P) = F (b + P) - F b :=
    T.deltaIntegral_eq_sub_of_hasDeltaDerivAt T.isRdContinuous_mu hF hb (hper.2.1 b hb)
  rw [hFa, hFb]
  exact hconst

lemma mem_add_nat_period {T : TimeScale} {P u : ℝ}
    (hper : IsPeriodic T P) (hu : u ∈ (T : Set ℝ)) (n : ℕ) :
    u + (n : ℝ) * P ∈ (T : Set ℝ) := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
      have hnext := hper.2.1 (u + (n : ℝ) * P) ih
      convert hnext using 1
      push_cast
      ring

lemma unbounded_of_periodic {T : TimeScale} {P t₀ : ℝ}
    (hper : IsPeriodic T P) (ht₀ : t₀ ∈ (T : Set ℝ)) :
    ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t := by
  intro a
  obtain ⟨n, hn⟩ := exists_nat_gt ((a - t₀) / P)
  have hle : a ≤ t₀ + (n : ℝ) * P := by
    have h := (div_lt_iff₀ hper.1).mp hn
    linarith
  exact ⟨t₀ + (n : ℝ) * P, mem_add_nat_period hper ht₀ n, hle⟩

private lemma deltaIntegral_mu_period_sum {T : TimeScale} {P t₀ u : ℝ}
    (hper : IsPeriodic T P) (ht₀ : t₀ ∈ (T : Set ℝ))
    (hu : u ∈ (T : Set ℝ)) (n : ℕ) :
    T.deltaIntegral T.μ u (u + (n : ℝ) * P) =
      (n : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) := by
  let a : ℕ → ℝ := fun n ↦ u + (n : ℝ) * P
  have ha_succ (n : ℕ) : a (n + 1) = a n + P := by dsimp [a]; push_cast; ring
  have ha_mem : ∀ n : ℕ, a n ∈ (T : Set ℝ) := fun n ↦ mem_add_nat_period hper hu n
  have hchunk (n : ℕ) :
      T.deltaIntegral T.μ (a n) (a (n + 1)) = T.deltaIntegral T.μ t₀ (t₀ + P) := by
    rw [ha_succ]
    exact deltaIntegral_period_eq hper ht₀ (ha_mem n) ht₀
  have hsum (n : ℕ) :
      T.deltaIntegral T.μ u (a n) = (n : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
        have hadd := T.deltaIntegral_add_adjacent T.isRdContinuous_mu
          hu (ha_mem n) (ha_mem (n + 1))
        calc
          T.deltaIntegral T.μ u (a (n + 1)) =
              T.deltaIntegral T.μ u (a n) + T.deltaIntegral T.μ (a n) (a (n + 1)) := hadd.symm
          _ = (n : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) +
                T.deltaIntegral T.μ t₀ (t₀ + P) := by rw [ih, hchunk]
          _ = ((n + 1 : ℕ) : ℝ) * T.deltaIntegral T.μ t₀ (t₀ + P) := by push_cast; ring
  simpa [a] using hsum n

set_option linter.style.haveILetI false in
/-- On a periodic time scale of period `P > 0`, the average graininess `δ(T)` equals the
single-period average `(1 / P) ∫_{t₀}^{t₀ + P} μ(t) Δt`. -/
theorem avgGraininess_eq_period_average {T : TimeScale} {P t₀ : ℝ}
    (hper : IsPeriodic T P) (ht₀ : t₀ ∈ (T : Set ℝ)) :
    avgGraininess T t₀ = T.deltaIntegral T.μ t₀ (t₀ + P) / P := by
  let C := T.deltaIntegral T.μ t₀ (t₀ + P)
  have hpoint (n : ℕ) : t₀ + (n : ℝ) * P ∈ (T : Set ℝ) := mem_add_nat_period hper ht₀ n
  have hsum (n : ℕ) : T.deltaIntegral T.μ t₀ (t₀ + (n : ℝ) * P) = (n : ℝ) * C :=
    deltaIntegral_mu_period_sum hper ht₀ ht₀ n
  have hC : 0 ≤ C := deltaIntegral_mu_nonneg (by linarith [hper.1])
  have hrecip : Tendsto (fun x : ℝ ↦ C / (x - t₀)) atTop (𝓝 0) := by
    have hden : Tendsto (fun x : ℝ ↦ x - t₀) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [eventually_gt_atTop (b + t₀)] with x hx
      linarith
    exact tendsto_const_nhds.div_atTop hden
  have hratio_bound (x : ℝ) (hx : t₀ < x) :
      |T.deltaIntegral T.μ t₀ x / (x - t₀) - C / P| ≤ C / (x - t₀) := by
    let n : ℕ := ⌊(x - t₀) / P⌋₊
    have hD : 0 < x - t₀ := sub_pos.mpr hx
    have hDover : 0 ≤ (x - t₀) / P := div_nonneg hD.le hper.1.le
    have hnlo : (n : ℝ) ≤ (x - t₀) / P := Nat.floor_le hDover
    have hnhi : (x - t₀) / P < (n : ℝ) + 1 := Nat.lt_floor_add_one ((x - t₀) / P)
    have hDlo : (n : ℝ) * P ≤ x - t₀ := by
      calc
        (n : ℝ) * P ≤ ((x - t₀) / P) * P := mul_le_mul_of_nonneg_right hnlo hper.1.le
        _ = x - t₀ := by field_simp [hper.1.ne']
    have hDhi : x - t₀ < ((n : ℝ) + 1) * P := (div_lt_iff₀ hper.1).mp hnhi
    let a := t₀ + (n : ℝ) * P
    let b := t₀ + ((n + 1 : ℕ) : ℝ) * P
    have hb : b ∈ (T : Set ℝ) := hpoint (n + 1)
    have hta : t₀ ≤ a := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hper.1.le)
    have hax : a ≤ x := by dsimp [a]; linarith
    have hxb : x ≤ b := by
      dsimp [b]
      have hbound := sub_le_iff_le_add.mp hDhi.le
      push_cast at hbound ⊢
      linarith
    have hIlo := deltaIntegral_mu_mono_bounded ht₀ hb hta hax hxb
    have hIhi := deltaIntegral_mu_mono_bounded ht₀ hb hx.le hxb le_rfl
    rw [hsum n] at hIlo
    rw [hsum (n + 1)] at hIhi
    have hcoef : 0 ≤ C / P := div_nonneg hC hper.1.le
    have hcenter_lo : (n : ℝ) * C ≤ C / P * (x - t₀) := by
      have hmul := mul_le_mul_of_nonneg_left hDlo hcoef
      have heq : C / P * ((n : ℝ) * P) = (n : ℝ) * C := by field_simp [hper.1.ne']
      rwa [heq] at hmul
    have hcenter_hi : C / P * (x - t₀) ≤ ((n + 1 : ℕ) : ℝ) * C := by
      have hmul := mul_le_mul_of_nonneg_left hDhi.le hcoef
      have heq : C / P * (((n : ℝ) + 1) * P) = ((n + 1 : ℕ) : ℝ) * C := by
        field_simp [hper.1.ne']
        push_cast
        rfl
      rwa [heq] at hmul
    have hdiff : |T.deltaIntegral T.μ t₀ x - C / P * (x - t₀)| ≤ C := by
      rw [abs_le]
      constructor
      · push_cast at hcenter_hi; nlinarith [hIlo, hcenter_hi]
      · push_cast at hIhi; nlinarith [hIhi, hcenter_lo]
    have hEq :
        T.deltaIntegral T.μ t₀ x / (x - t₀) - C / P =
          (T.deltaIntegral T.μ t₀ x - C / P * (x - t₀)) / (x - t₀) := by
      field_simp [hD.ne']
    rw [hEq, abs_div, abs_of_pos hD]
    exact div_le_div_of_nonneg_right hdiff hD.le
  have herror : Tendsto (fun x : ℝ ↦ T.deltaIntegral T.μ t₀ x / (x - t₀) - C / P)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrecip.neg hrecip ?_ ?_
    · filter_upwards [eventually_gt_atTop t₀] with x hx
      exact (abs_le.mp (hratio_bound x hx)).1
    · filter_upwards [eventually_gt_atTop t₀] with x hx
      exact (abs_le.mp (hratio_bound x hx)).2
  have haverage : Tendsto (fun x : ℝ ↦ T.deltaIntegral T.μ t₀ x / (x - t₀))
      atTop (𝓝 (C / P)) := by
    simpa using herror.add_const (C / P)
  letI : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  have haverage' := haverage.comp (tendsto_coe_atTop (unbounded_of_periodic hper ht₀))
  exact haverage'.limsup_eq

/-- **Lemma 5.6**: Every periodic time scale is mean-stationary (with respect to `δ(T)`). -/
theorem isMeanStationary_of_periodic {T : TimeScale} {P t₀ : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ)) (hper : IsPeriodic T P) :
    IsMeanStationary T (avgGraininess T t₀) := by
  have havg := avgGraininess_eq_period_average hper ht₀
  let C := T.deltaIntegral T.μ t₀ (t₀ + P)
  have hC : 0 ≤ C := deltaIntegral_mu_nonneg (by linarith [hper.1])
  rw [meanStationary_iff]
  refine ⟨C, hC, ?_⟩
  intro u hu v hv huv
  let n : ℕ := ⌊(v - u) / P⌋₊
  let a := u + (n : ℝ) * P
  have ha : a ∈ (T : Set ℝ) := mem_add_nat_period hper hu n
  have hnP : (n : ℝ) * P ≤ v - u := by
    have hn := Nat.floor_le (div_nonneg (sub_nonneg.mpr huv) hper.1.le)
    rw [le_div_iff₀ hper.1] at hn
    nlinarith
  have hnhi : (v - u) / P < (n : ℝ) + 1 := Nat.lt_floor_add_one ((v - u) / P)
  have hDhi : v - u < ((n : ℝ) + 1) * P := (div_lt_iff₀ hper.1).mp hnhi
  have hav : a ≤ v := by dsimp [a]; linarith
  have hvb : v ≤ a + P := by
    dsimp [a]
    have hbound := sub_le_iff_le_add.mp hDhi.le
    linarith
  have hb : a + P ∈ (T : Set ℝ) := by
    change u + (n : ℝ) * P + P ∈ (T : Set ℝ)
    convert mem_add_nat_period hper hu (n + 1) using 1
    push_cast
    ring
  have hperiod : T.deltaIntegral T.μ a (a + P) = C :=
    deltaIntegral_period_eq hper ht₀ ha ht₀
  have hrem : T.deltaIntegral T.μ a v ≤ C := by
    have hmono := deltaIntegral_mu_mono_bounded ha hb hav hvb le_rfl
    rwa [hperiod] at hmono
  have hsum : T.deltaIntegral T.μ u a = (n : ℝ) * C :=
    deltaIntegral_mu_period_sum hper ht₀ hu n
  have hsplit : T.deltaIntegral T.μ u v = (n : ℝ) * C + T.deltaIntegral T.μ a v := by
    calc
      T.deltaIntegral T.μ u v =
          T.deltaIntegral T.μ u a + T.deltaIntegral T.μ a v :=
        (T.deltaIntegral_add_adjacent T.isRdContinuous_mu hu ha hv).symm
      _ = (n : ℝ) * C + T.deltaIntegral T.μ a v := by rw [hsum]
  have hδr : 0 ≤ (C / P) * (v - u - (n : ℝ) * P) :=
    mul_nonneg (div_nonneg hC hper.1.le) (sub_nonneg.mpr hnP)
  have hcancel : (n : ℝ) * C = C / P * ((n : ℝ) * P) := by field_simp [hper.1.ne']
  rw [havg, hsplit, hcancel]
  have halgebra :
      C / P * ((n : ℝ) * P) + T.deltaIntegral T.μ a v - C / P * (v - u) =
        T.deltaIntegral T.μ a v - C / P * (v - u - (n : ℝ) * P) := by ring
  rw [halgebra]
  exact (sub_le_self _ hδr).trans hrem

/-! ### Exponential norm estimate, `US ∩ ℛ ⊆ S`, and Theorem 5.3 -/

lemma norm_deltaExp_eq_exp_integral_re {T : TimeScale} {z : ℂ} {u v : ℝ}
    (hreg : T.IsRegressive (fun _ ↦ z))
    (hu : u ∈ (T : Set ℝ)) (hv : v ∈ (T : Set ℝ)) (huv : u ≤ v) :
    ‖T.deltaExp (fun _ ↦ z) v u‖ =
      Real.exp (T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v) := by
  have hcyl : T.IsRdContinuous (fun s ↦ TimeScale.cylinder (T.μ s) z) :=
    T.isRdContinuous_cylinder hreg.rdContinuous
  have hRe :
      (T.deltaIntegral (fun s ↦ TimeScale.cylinder (T.μ s) z) u v).re =
        T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v := by
    rw [T.deltaIntegral_of_le _ huv, T.deltaIntegral_of_le _ huv]
    exact (Complex.reCLM.integral_comp_comm (hcyl.integrableOn_Ico hu hv)).symm
  unfold TimeScale.deltaExp
  rw [Complex.norm_exp, hRe]

private lemma deltaExp_norm_le_mean_stationary {T : TimeScale} {u v δ K : ℝ}
    {z : ℂ} (hreg : T.IsRegressive (fun _ ↦ z))
    (hmeanBound : ∀ u ∈ (T : Set ℝ), ∀ v ∈ (T : Set ℝ), u ≤ v →
      T.deltaIntegral (fun s ↦ T.μ s - δ) u v ≤ K)
    (hu : u ∈ (T : Set ℝ)) (hv : v ∈ (T : Set ℝ)) (huv : u ≤ v) :
    ‖T.deltaExp (fun _ ↦ z) v u‖ ≤
      Real.exp ((z.re + ‖z‖ ^ 2 * δ / 2) * (v - u) + (‖z‖ ^ 2 / 2) * K) := by
  have hmu : T.deltaIntegral T.μ u v ≤ δ * (v - u) + K := by
    have h := hmeanBound u hu v hv huv
    rw [deltaIntegral_mu_sub_const hu hv] at h
    linarith
  have hgrowth := deltaIntegral_cylinder_le hreg hu hv huv
  have hgrowth' :
      T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v ≤
        (z.re + ‖z‖ ^ 2 * δ / 2) * (v - u) + (‖z‖ ^ 2 / 2) * K := by
    have hq : 0 ≤ ‖z‖ ^ 2 / 2 := by positivity
    calc
      T.deltaIntegral (fun s ↦ (TimeScale.cylinder (T.μ s) z).re) u v
          ≤ z.re * (v - u) + (‖z‖ ^ 2 / 2) * T.deltaIntegral T.μ u v := hgrowth
      _ ≤ z.re * (v - u) + (‖z‖ ^ 2 / 2) * (δ * (v - u) + K) := by
            simpa [add_comm] using
              add_le_add_left (mul_le_mul_of_nonneg_left hmu hq) (z.re * (v - u))
      _ = (z.re + ‖z‖ ^ 2 * δ / 2) * (v - u) + (‖z‖ ^ 2 / 2) * K := by ring
  rw [norm_deltaExp_eq_exp_integral_re hreg hu hv huv]
  exact Real.exp_le_exp.mpr hgrowth'

set_option linter.style.haveILetI false in
/-- Every regressive uniformly exponentially stable eigenvalue lies in `S(T)`
(`US ∩ ℛ ⊆ S_C ⊆ S`). -/
theorem mem_expStability_of_mem_US {T : TimeScale} {t₀ : ℝ} {z : ℂ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hz : z ∈ US T) (hreg : T.IsRegressive (fun _ ↦ z)) :
    z ∈ expStability T t₀ := by
  letI : Nonempty T := ⟨⟨t₀, ht₀⟩⟩
  obtain ⟨M, α, hM, hα, hbound⟩ := hz
  have hcoe := tendsto_coe_atTop hUnbounded
  let R := max (t₀ + 1) (t₀ + 2 * |Real.log M| / α + 1)
  have hEv : ∀ᶠ u : T in atTop,
      ((T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) /
        ((u : ℝ) - t₀) : ℝ) : EReal) ≤ ((-(α / 2) : ℝ) : EReal) := by
    filter_upwards [hcoe.eventually (eventually_gt_atTop R)] with u hu
    rw [EReal.coe_le_coe_iff]
    have ht₀u : t₀ < (u : ℝ) := by
      have h1 : t₀ + 1 ≤ R := le_max_left _ _
      linarith
    have hgap : 0 < (u : ℝ) - t₀ := sub_pos.mpr ht₀u
    have hexp := hbound t₀ (u : ℝ) ht₀ u.property ht₀u.le
    rw [norm_deltaExp_eq_exp_integral_re hreg ht₀ u.property ht₀u.le] at hexp
    have hlog : T.deltaIntegral (fun t ↦ (TimeScale.cylinder (T.μ t) z).re) t₀ (u : ℝ) ≤
        Real.log M - α * ((u : ℝ) - t₀) := by
      have hpos : 0 < M * Real.exp (-α * ((u : ℝ) - t₀)) := mul_pos hM (Real.exp_pos _)
      have h1 := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp, Real.log_mul hM.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
      linarith
    have hlarge : 2 * |Real.log M| / α < (u : ℝ) - t₀ := by
      have h2 := le_max_right (t₀ + 1) (t₀ + 2 * |Real.log M| / α + 1)
      linarith
    have hlog_bound : Real.log M ≤ (α / 2) * ((u : ℝ) - t₀) := by
      have h1 : 2 * |Real.log M| < ((u : ℝ) - t₀) * α := (div_lt_iff₀ hα).mp hlarge
      linarith [le_abs_self (Real.log M)]
    rw [div_le_iff₀ hgap]
    nlinarith [hlog, hlog_bound]
  left
  have hlim := limsup_le_of_le (by isBoundedDefault) hEv
  exact lt_of_le_of_lt hlim (by exact_mod_cast (show -(α / 2) < 0 by linarith))

/-- **Theorem 5.3 (Part 1)**: If `T` is unbounded above and mean-stationary with respect to `δ(T)`,
then every regressive `z ∈ H_{δ(T)}` is uniformly exponentially stable (`z ∈ US(T)`). -/
theorem mem_US_of_mem_Hδ {T : TimeScale} {t₀ : ℝ} {z : ℂ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hmean : IsMeanStationary T (avgGraininess T t₀))
    (hz : z ∈ Hδ T t₀)
    (hreg : T.IsRegressive (fun _ ↦ z)) :
    z ∈ US T := by
  have hδ : 0 ≤ avgGraininess T t₀ := by
    by_contra hδ'
    have hδneg : avgGraininess T t₀ < 0 := lt_of_not_ge hδ'
    obtain ⟨K, hK, hmeanBound⟩ := hmean
    obtain ⟨u, huT, huLarge⟩ :=
      hUnbounded (t₀ + K / (-avgGraininess T t₀) + 1)
    have hgap : K / (-avgGraininess T t₀) < u - t₀ := by linarith
    have hKdiv : 0 ≤ K / (-avgGraininess T t₀) :=
      div_nonneg hK (neg_pos.mpr hδneg).le
    have hu_gt : t₀ < u := by linarith
    have hneg : avgGraininess T t₀ * (u - t₀) + K < 0 := by
      have hmul := mul_lt_mul_of_neg_left hgap hδneg
      have hcancel : avgGraininess T t₀ * (K / (-avgGraininess T t₀)) = -K := by
        field_simp [hδneg.ne]
      linarith
    have hI : 0 ≤ T.deltaIntegral T.μ t₀ u := deltaIntegral_mu_nonneg hu_gt.le
    have hmeanI : T.deltaIntegral T.μ t₀ u ≤ avgGraininess T t₀ * (u - t₀) + K := by
      have h := hmeanBound t₀ ht₀ u huT hu_gt.le
      rw [deltaIntegral_mu_sub_const ht₀ huT] at h
      linarith
    linarith
  have hdisc : z ∈ hilgerDisc (avgGraininess T t₀) := hz
  have hrate : z.re + ‖z‖ ^ 2 * avgGraininess T t₀ / 2 < 0 := by
    by_cases hpos : 0 < avgGraininess T t₀
    · have h := (mem_hilgerDisc_iff hpos z).mp hdisc
      nlinarith
    · have hzero : avgGraininess T t₀ = 0 := le_antisymm (le_of_not_gt hpos) hδ
      simp [hilgerDisc, hzero] at hdisc
      rw [hzero]
      linarith
  obtain ⟨K, _, hmeanBound⟩ := hmean
  let α := -(z.re + ‖z‖ ^ 2 * avgGraininess T t₀ / 2)
  let M := Real.exp ((‖z‖ ^ 2 / 2) * K)
  refine ⟨M, α, by positivity, by dsimp [α]; linarith, ?_⟩
  intro u v hu hv huv
  have hest := deltaExp_norm_le_mean_stationary hreg hmeanBound hu hv huv
  have hα : z.re + ‖z‖ ^ 2 * avgGraininess T t₀ / 2 = -α := by simp [α]
  calc
    ‖T.deltaExp (fun _ ↦ z) v u‖ ≤
        Real.exp ((z.re + ‖z‖ ^ 2 * avgGraininess T t₀ / 2) * (v - u) +
          (‖z‖ ^ 2 / 2) * K) := hest
    _ = M * Real.exp (-α * (v - u)) := by
        rw [hα, Real.exp_add]
        dsimp [M]
        ring

/-- Subset formulation of **Theorem 5.3 (Part 1)**:
`H_δ ∩ {z | T.IsRegressive (fun _ ↦ z)} ⊆ US(T)` for mean-stationary `T`. -/
theorem hilgerDisc_inter_regressive_subset_US {T : TimeScale} {t₀ : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hmean : IsMeanStationary T (avgGraininess T t₀)) :
    Hδ T t₀ ∩ {z | T.IsRegressive (fun _ ↦ z)} ⊆ US T := by
  rintro z ⟨hz, hreg⟩
  exact mem_US_of_mem_Hδ ht₀ hUnbounded hmean hz hreg

/-- **Theorem 5.3 (Part 2 — Osculating Circle of `US`)**: Under bounded graininess
`μ(t) ≤ μ_max`, for every larger Hilger circle `∂H_γ` (`0 < γ < δ(T)`), there exists `ε > 0`
such that every `z ∈ ∂H_γ \ {0}` with `-ε < Re(z)` satisfies `z ∉ US(T)`. Combined with
`mem_US_of_mem_Hδ` (for mean-stationary `T`), `H_δ` is the osculating circle to `US(T)` at `0`. -/
theorem osculatingCircle_US {T : TimeScale} {t₀ γ μmax : ℝ}
    (ht₀ : t₀ ∈ (T : Set ℝ))
    (hUnbounded : ∀ a : ℝ, ∃ t, t ∈ (T : Set ℝ) ∧ a ≤ t)
    (hμ : ∀ t ∈ (T : Set ℝ), T.μ t ≤ μmax)
    (hγ : 0 < γ) (hγδ : γ < avgGraininess T t₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ hilgerCircle γ, z ≠ 0 → -ε < z.re → z ∉ US T := by
  have hδmax : avgGraininess T t₀ ≤ μmax :=
    (avgGraininess_le_of_mu_le ht₀ hUnbounded hμ).2.2
  have hpos := osculatingThreshold_pos hγ hγδ hδmax
  let ε := min (osculatingThreshold γ (avgGraininess T t₀) μmax / 2) (1 / γ)
  have hε : 0 < ε := lt_min (half_pos hpos) (one_div_pos.mpr hγ)
  refine ⟨ε, hε, ?_⟩
  intro z hz hz0 hx hzUS
  have hnotS := (not_mem_expStability_of_mem_hilgerCircle ht₀ hUnbounded hμ hγ hγδ hz hz0
    (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hpos)) hx).2
  have hxgt : -(1 / γ) < z.re := by
    have hεle : ε ≤ 1 / γ := min_le_right _ _
    linarith
  have hzim : z.im ≠ 0 := by
    intro him
    have hnorm := mem_hilgerCircle_norm_sq hγ hz
    have hsq := Complex.sq_norm z
    rw [Complex.normSq_apply, him] at hsq
    have hre : z.re ^ 2 = -(2 / γ) * z.re := by linarith
    have hzne : z.re ≠ 0 := fun h0 ↦ hz0 (Complex.ext h0 him)
    have hre_eq : z.re = -(2 / γ) := by
      apply mul_right_cancel₀ hzne
      linarith
    have htwo : (2 : ℝ) / γ = 2 * (1 / γ) := by ring
    linarith [one_div_pos.mpr hγ, htwo]
  have hreg := isRegressive_const_of_im_ne_zero T hzim
  exact hnotS (mem_expStability_of_mem_US ht₀ hUnbounded hzUS hreg)

end UESGeometry
