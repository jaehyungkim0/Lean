import SubexponentialFiltration

-- Theorem 1 (Recovery of scalar Ring-LWE, unified and explicit 3-branch corollaries)
#check SubexponentialFiltration.subexpRLWE_theorem1
#check SubexponentialFiltration.subexpRLWE_theorem1_pow2
#check SubexponentialFiltration.subexpRLWE_theorem1_full
#check SubexponentialFiltration.subexpRLWE_theorem1_subfield
#check SubexponentialFiltration.subexpRLWE_instance_recovery

-- Theorem 2 (Exact canonical filtration at fixed rank)
#check SubexponentialFiltration.exactCanonicalFiltration
#check SubexponentialFiltration.theorem2_exactCanonicalFiltration

-- Theorem 3 & Propositions 1–2 (Promised form routine, gain step, complete plane oracle)
#check SubexponentialFiltration.theorem3_formRoutine
#check SubexponentialFiltration.scheduledPlaneEvents_tradeoff
#check SubexponentialFiltration.scheduledPlaneFactor_poly
#check SubexponentialFiltration.proposition1_gainStep
#check SubexponentialFiltration.proposition2_packedPlaneOracle
#check SubexponentialFiltration.proposition2_fullPlaneOracle

-- Lemma 1 (Mean-square coefficient bounds & specified integral basis existence)
#check SubexponentialFiltration.exists_specifiedBasis
#check SubexponentialFiltration.lemma1_full_pow2
#check SubexponentialFiltration.lemma1_full_general
#check SubexponentialFiltration.lemma1_subfield
#check SubexponentialFiltration.lemma1_errorEnergy
#check SubexponentialFiltration.scalarLine_plantedRatio_le_of_meanSquare

-- Lemma 12 (Sharp separation in a random graph lattice & good-event bounds)
#check SubexponentialFiltration.lemma12_separation
#check SubexponentialFiltration.cyclotomic_pow2_rootDiscr_le
#check SubexponentialFiltration.cyclotomic_subexpDiscrCap_ge
#check SubexponentialFiltration.gammaD_separation_prob_lt
#check SubexponentialFiltration.subexp_good_event_bounds

-- Axiom checks (all must be strictly [propext, Classical.choice, Quot.sound])
#print axioms SubexponentialFiltration.subexpRLWE_theorem1
#print axioms SubexponentialFiltration.subexpRLWE_theorem1_pow2
#print axioms SubexponentialFiltration.subexpRLWE_theorem1_full
#print axioms SubexponentialFiltration.subexpRLWE_theorem1_subfield
#print axioms SubexponentialFiltration.subexpRLWE_instance_recovery
#print axioms SubexponentialFiltration.exactCanonicalFiltration
#print axioms SubexponentialFiltration.theorem3_formRoutine
#print axioms SubexponentialFiltration.proposition1_gainStep
#print axioms SubexponentialFiltration.proposition2_packedPlaneOracle
#print axioms SubexponentialFiltration.proposition2_fullPlaneOracle
#print axioms SubexponentialFiltration.exists_specifiedBasis
#print axioms SubexponentialFiltration.lemma1_errorEnergy
#print axioms SubexponentialFiltration.lemma12_separation
#print axioms SubexponentialFiltration.subexp_good_event_bounds
