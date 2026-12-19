import PrimeFiltration.PeriodTowerCanonicalReply
import PrimeFiltration.PeriodTowerPlaneLaw

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.RankTwo Module NumberField

variable {k : ℕ} (q : PeriodTowerQuery (k+1))

set_option quotPrecheck false

local notation "w" => (q.1)
local notation "V" => (q.2.1)
local notation "c" => (periodTowerChildFieldData q.1)
local notation "C" => (periodTowerChildFieldData_valid q.2.1 (periodTowerProper_degree q))
local notation "O" => (periodTowerCanonicalInput q)

theorem periodTowerProperCore_rank : (O).1 = (w).1.minFac :=
  (periodTowerCanonicalReply_exists q).1

theorem periodTowerProperCoreOk : ParOk (periodCalibration (w).conductor (c).1, 2*(O).1, 1) :=
  (periodTowerCanonicalReply_exists q).2.choose

noncomputable def periodTowerProperCoreLat : LatData ((c).field C) (Fin (2*(O).1)) :=
  (periodTowerCanonicalReply_exists q).2.choose_spec.choose

theorem periodTowerProperCoreEnc :
    IsEncodingOf ((c).basis C) (O).2.2.2 (periodTowerProperCoreLat q).lat :=
  (periodTowerCanonicalReply_exists q).2.choose_spec.choose_spec.choose

noncomputable def periodTowerProperCoreTheta : ℕ :=
  periodSchedulerCallTheta (w).conductor (c).1 (2*(O).1) 1

noncomputable def periodTowerProperCoreD : ℕ :=
  periodSchedulerSamplingRank (c).1 (2*(O).1) (periodSchedulerSetting (periodTowerProperCoreOk q)).D

abbrev periodTowerProperCoreQuality : ℕ :=
  periodTowerQuality (w).conductor (periodTowerPrimeBound (w).conductor)

theorem periodTowerProperCoreQuality_pos : 1 ≤ periodTowerProperCoreQuality q :=
  (Nat.succ_le_iff.2 (V).prime.pos).trans (periodTowerQuality_ge (V).prime.pos)

theorem periodTowerProperCoreQuality_le : periodTowerProperCoreQuality q ≤ periodTowerProperCoreTheta q :=
  periodTowerQuality_le_callTheta (V).prime.pos (C).degree_pos (periodTowerProperCoreOk q)

noncomputable def periodTowerProperCoreLaw : Laws (writtenPlaneSig (c).1) :=
  .on (periodTowerPlaneAllowed c C (periodTowerProperCoreTheta q)
    (periodSchedulerCallTheta_pow (periodTowerProperCoreOk q)))

noncomputable def periodTowerProperCore : Alg (WrittenImprovementSig (c).1) (Option (WrittenPlaneReply (w).1)) :=
  periodTowerChildReply (periodTowerProperCoreOk q) (periodTowerProperCoreLat q) (O).2.2.2
    (periodTowerProperCoreEnc q) ((c).cells C) (fun i => ((w).cells V i).image ZMod.val)
    (writtenImprovementPlaneRead ((w).basis V) (w).scale (V).dyadic (w).shear).x
    (O).2.1 (O).2.2.1 (periodTowerProperCoreQuality q : ℚ)

set_option maxHeartbeats 1600000 in
theorem periodTowerProperCore_abides (ans : AllowedAnswers (WrittenImprovementSig (c).1)) :
    (periodTowerProperCore q).Abides ans
      (WrittenImprovementCalls (w).conductor (periodTowerProperCoreTheta q) (periodTowerProperCoreD q))
      (fun o => ∃ a, o = some a ∧ periodTowerDataCorrect w V a) := by
  apply (periodTowerCanonicalReply_exists q).2.choose_spec.choose_spec.choose_spec
    (quality := (periodTowerProperCoreQuality q : ℚ))
    (by exact_mod_cast periodTowerProperCoreQuality_pos q)
    (by exact_mod_cast periodTowerProperCoreQuality_le q)
    (periodTowerProperCoreLaw q) 0
  · intro s μ mem
    exact periodTowerPlaneAllowed_failure c C (periodTowerProperCoreTheta q)
      (periodSchedulerCallTheta_pow (periodTowerProperCoreOk q)) s μ mem
  · norm_num

end PrimeFiltration.OneField
