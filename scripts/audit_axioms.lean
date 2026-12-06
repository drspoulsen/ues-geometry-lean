/-
Axiom audit for `UESGeometry` (AFTS-2026-002).
Run via: `lake env lean scripts/audit_axioms.lean`
-/
import UESGeometry

-- Basic definitions & Lemma 5.1, Lemma 5.3, Doan et al. comparison
#print axioms UESGeometry.mem_hilgerDisc_iff
#print axioms UESGeometry.hilgerDisc_subset_of_le
#print axioms UESGeometry.mem_hilgerCircle_iff
#print axioms UESGeometry.mem_hilgerCircle_norm_sq
#print axioms UESGeometry.avgGraininess_nonneg
#print axioms UESGeometry.hilgerDisc_muMax_subset_Hδ

-- Theorem 5.1, Lemmas 5.2 & 5.4, Theorem 5.2 (Osculating circle of S)
#print axioms UESGeometry.mem_expStability_of_mem_Hδ
#print axioms UESGeometry.hilgerDisc_inter_regressive_subset_expStability
#print axioms UESGeometry.quadratic_bounds
#print axioms UESGeometry.m_sub_M
#print axioms UESGeometry.osculating_denom_pos
#print axioms UESGeometry.hilgerCircle_local_exclusion_numerator
#print axioms UESGeometry.not_mem_expStability_of_mem_hilgerCircle
#print axioms UESGeometry.osculatingCircle_expStability

-- Definition 5.1, Lemmas 5.5 & 5.6, US ⊆ S, Theorem 5.3 (Osculating circle of US)
#print axioms UESGeometry.meanStationary_iff
#print axioms UESGeometry.meanStationary_iff_rate
#print axioms UESGeometry.avgGraininess_eq_period_average
#print axioms UESGeometry.isMeanStationary_of_periodic
#print axioms UESGeometry.mem_expStability_of_mem_US
#print axioms UESGeometry.mem_US_of_mem_Hδ
#print axioms UESGeometry.hilgerDisc_inter_regressive_subset_US
#print axioms UESGeometry.osculatingCircle_US

-- Section 5.1.2.1: Pulse time scale P[a, b]
#print axioms UESGeometry.isPeriodic_pulseTimeScale
#print axioms UESGeometry.avgGraininess_pulseTimeScale
#print axioms UESGeometry.isMeanStationary_pulseTimeScale

-- Section 5.1.2.2 & Section 5.1.3 Example 1: Non-periodic scale T_{1,2}^{n.p.}
#print axioms UESGeometry.not_isPeriodic_nonPeriodic12
#print axioms UESGeometry.avgGraininess_nonPeriodic12
#print axioms UESGeometry.neg_eleven_tenths_mem_Hδ_nonPeriodic12
#print axioms UESGeometry.neg_eleven_tenths_isRegressive_nonPeriodic12
#print axioms UESGeometry.neg_eleven_tenths_not_mem_US_nonPeriodic12

-- Section 5.1.2.3: Repeated Cantor ternary set (Doan et al. conjecture)
#print axioms UESGeometry.deltaIntegral_mu_eq_tsum_sq
#print axioms UESGeometry.isPeriodic_repeatedCantor
#print axioms UESGeometry.deltaIntegral_mu_repeatedCantor_unit
#print axioms UESGeometry.avgGraininess_repeatedCantor
#print axioms UESGeometry.osculatingRadius_repeatedCantor
#print axioms UESGeometry.isMeanStationary_repeatedCantor

-- Section 5.1.2.4: Unbounded graininess counterexample
#print axioms UESGeometry.avgGraininess_unboundedGraininess
#print axioms UESGeometry.mem_expStability_unboundedGraininess_of_re_neg
#print axioms UESGeometry.osculatingCircle_fails_unboundedGraininess

-- Section 5.1.4: Mean-stationary, non-periodic Thue-Morse time scale
#print axioms UESGeometry.not_isPeriodic_thueMorse
#print axioms UESGeometry.avgGraininess_thueMorse
#print axioms UESGeometry.isMeanStationary_thueMorse
#print axioms UESGeometry.hilgerDisc_subset_US_thueMorse
