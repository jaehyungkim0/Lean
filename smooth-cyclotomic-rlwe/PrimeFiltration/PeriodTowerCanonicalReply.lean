import PrimeFiltration.PeriodTowerCanonicalInput

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot QL.RankTwo Module NumberField

variable {k : ℕ} (q : PeriodTowerQuery (k+1))

set_option quotPrecheck false

local notation "w" => (q.1)
local notation "V" => q.2.1
local notation "c" => periodTowerChildFieldData q.1
local notation "C" => periodTowerChildFieldData_valid q.2.1 (periodTowerProper_degree q)
local notation "O" => periodTowerCanonicalInput q

set_option maxRecDepth 1200 in
set_option maxHeartbeats 3600000 in
theorem periodTowerCanonicalReply_exists :
    letI : Fact (w).conductor.Prime := periodTowerDataPrime V
    let F := (c).field C
    (O).1 = (w).1.minFac ∧ ∃ (h : ParOk (periodCalibration (w).conductor (c).1, 2*(O).1, 1))
      (U : LatData F (Fin (2*(O).1))) (enc : IsEncodingOf ((c).basis C) (O).2.2.2 U.lat),
      ∀ {quality : ℚ}, 1 ≤ quality →
      quality ≤ periodSchedulerCallTheta (w).conductor (c).1 (2*(O).1) 1 →
      ∀ (laws : Laws (writtenPlaneSig (c).1)) (failure : ℝ),
      (∀ s, ∀ μ ∈ laws (writtenImprovementPlaneQuery (periodSchedulerCallTheta (w).conductor (c).1 (2*(O).1) 1) s),
        μ.prob {a | ¬WrittenPlaneReply.Correct ((c).basis C)
          (periodSchedulerCallTheta (w).conductor (c).1 (2*(O).1) 1)
          (periodSchedulerCallTheta_pow h) quality s a} ≤ failure) →
      failure ≤ 1/32 → ∀ answers : AllowedAnswers (WrittenImprovementSig (c).1),
      (periodTowerChildReply h U (O).2.2.2 enc ((c).cells C) (fun i => ((w).cells V i).image ZMod.val)
        ((writtenImprovementPlaneRead ((w).basis V) (w).scale (V).dyadic (w).shear).x)
        (O).2.1 (O).2.2.1 quality).Abides answers
        (WrittenImprovementCalls (w).conductor (periodSchedulerCallTheta (w).conductor (c).1 (2*(O).1) 1)
          (periodSchedulerSamplingRank (c).1 (2*(O).1) (periodSchedulerSetting h).D))
        (fun o => ∃ a, o = some a ∧ periodTowerDataCorrect w V a) := by
  let : Fact (w).conductor.Prime := periodTowerDataPrime V
  let : NeZero (w).conductor := ⟨(V).prime.ne_zero⟩
  let : NeZero (w).1 := ⟨(V).degree_pos.ne'⟩
  let : IsTotallyReal ((w).field V) := periodTowerDataReal V
  let : IsTotallyReal ((c).field C) := periodTowerDataReal C
  let ζ := IsCyclotomicExtension.zeta (w).conductor ℚ (CyclotomicField (w).conductor ℚ)
  let hz := IsCyclotomicExtension.zeta_spec (w).conductor ℚ (CyclotomicField (w).conductor ℚ)
  let inc := periodTowerChildFieldData_incl V (periodTowerProper_degree q)
  let v : Place ((c).field C) := Classical.choice inferInstance
  have res := @periodTowerProperInput_reply (w).conductor (periodTowerChildIndex (w).1) (w).1
    (periodTowerDataPrime V) (CyclotomicField (w).conductor ℚ) inferInstance
    (CyclotomicField.instNumberField (w).conductor ℚ) (periodCyclotomicField_rat (w).conductor)
    ζ ((c).field C) ((w).field V) (periodTowerDataReal C) (periodTowerDataReal V)
    ⟨(V).degree_pos.ne'⟩ ((c).basis C) ((w).basis V) ((c).cells C) ((w).cells V)
    inferInstance inferInstance inferInstance hz (V).odd inc
    (periodTowerData_presentation C) (periodTowerData_presentation V)
    (periodTowerData_size C) (periodTowerData_size V)
    (fun u => @periodTowerRealEmbeddings _ _ (periodTowerDataReal C) u) v (w).scale (V).dyadic (w).shear
  dsimp only at res
  change _ ∧ ∃ _, ∃ _, ∃ _, _ at res
  have he := periodTowerChildFieldData_relative V (periodTowerProper_degree q)
  obtain ⟨deg,h,U,enc,body⟩ := res
  have ord : (O).1 = (w).1.minFac := deg.trans he
  refine ⟨ord,h,U,enc,?_⟩
  intro quality lo hi laws failure plane accurate answers
  have cap := (ord.le.trans (periodTowerChildFieldData_relative_bound V (periodTowerProper_degree q)))
  exact body cap lo hi laws failure plane accurate answers

end PrimeFiltration.OneField
