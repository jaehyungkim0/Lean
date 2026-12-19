import SubexponentialFiltration.ScheduledPlaneCost
import SubexponentialFiltration.FullInstanceRun
import SubexponentialFiltration.SeedAsks
import SubexponentialFiltration.TowerLeafTime
import PrimeFiltration.ReachedQueryFeas

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

def weakTowerOriginData (o : SmoothTowerOrigin) : UnaryNumber × List ℕ :=
  (⟨o.conductor⟩,o.exponents)

instance weakTowerOriginEnc : Enc SmoothTowerOrigin := ⟨fun o => enc (weakTowerOriginData o)⟩

abbrev weakTowerStage (o : SmoothTowerOrigin) := Nat.log 2 o.conductor

noncomputable abbrev weakTowerDegree (o : SmoothTowerOrigin) := o.index (weakTowerStage o) + 1

abbrev WeakTowerData :=
  Σ i : SmoothTowerOrigin, ℕ × GeneralPlaneRequest (weakTowerDegree i)

noncomputable def weakInstanceBlock (i : SmoothTowerOrigin) : ℕ :=
  chooseBlock i.conductor.totient

noncomputable def weakInstanceDepth (i : SmoothTowerOrigin) : ℕ :=
  weakQualityDepth i.conductor.totient (weakTowerDegree i) i.conductor (weakInstanceBlock i) weakGainExponent

noncomputable def weakInstanceQuality (i : SmoothTowerOrigin) (j : ℕ) : ℕ :=
  weakQualityAt i.conductor.totient (weakTowerDegree i) i.conductor (weakInstanceBlock i) j

def WeakTowerData.Valid (q : WeakTowerData) : Prop :=
  q.2.1 ≤ weakInstanceDepth q.1 ∧
    ValidGeneralPlane (q.1.rationalBasis (weakTowerStage q.1)) q.2.2

abbrev WeakTowerQuery (j : ℕ) :=
  {q : WeakTowerData // q.Valid ∧ q.2.1 = j}

@[reducible] def weakTowerSig (j : ℕ) : Interface :=
  ⟨WeakTowerQuery j,fun q => Option (WrittenPlaneForm (weakTowerDegree q.1.1))⟩

noncomputable instance (j : ℕ) : InterfaceCode (weakTowerSig j) :=
  ⟨fun q => enc (q.1 : WeakTowerData),fun _ => inferInstance⟩

noncomputable def weakTowerCorrect (j : ℕ) : AllowedAnswers (weakTowerSig j) :=
  fun q => certifiedPlaneAnswers (q.1.1.rationalBasis (weakTowerStage q.1.1))
    (q.1.1.multiplication (weakTowerStage q.1.1)) (weakInstanceQuality q.1.1 j) q.1.2.2

noncomputable def weakTowerBase (q : WeakTowerQuery 0) :
    Alg SamplingAndCoins (Option (WrittenPlaneForm (weakTowerDegree q.1.1))) :=
  let i := q.1.1
  classicalPlaneSeed i.conductor (weakInstanceBlock i) 6 (i.multiplication (weakTowerStage i))
    (i.unit (weakTowerStage i)) (weakInstanceQuality i 0) q.1.2.2

noncomputable def weakTowerForward (j : ℕ) (i : SmoothTowerOrigin) :
    (q : (PlaneBodySig (weakTowerDegree i)).Query) → Alg (SamplingAndCoins ⊞ weakTowerSig j) ((PlaneBodySig (weakTowerDegree i)).Answer q)
  | .inl s => Alg.ask (S := SamplingAndCoins ⊞ weakTowerSig j) (.inl s)
  | .inr r => by
    classical
    exact if h : WeakTowerData.Valid ⟨i,j,r⟩
      then Alg.ask (S := SamplingAndCoins ⊞ weakTowerSig j) (.inr ⟨⟨i,j,r⟩,h,rfl⟩)
      else Alg.pure none

theorem weakTowerForward_inr (j : ℕ) (i : SmoothTowerOrigin) (r : GeneralPlaneRequest (weakTowerDegree i))
    (h : WeakTowerData.Valid ⟨i,j,r⟩) :
    weakTowerForward j i (.inr r) = Alg.ask (S := SamplingAndCoins ⊞ weakTowerSig j) (.inr ⟨⟨i,j,r⟩,h,rfl⟩) := by
  unfold weakTowerForward
  exact dite_eq_left h

noncomputable def weakTowerLocalBody (j : ℕ) (q : WeakTowerQuery (j+1)) :
    Alg (PlaneBodySig (weakTowerDegree q.1.1)) (Option (WrittenPlaneForm (weakTowerDegree q.1.1))) :=
  let i := q.1.1
  let N := i.conductor.totient
  weakPlaneBody i.conductor (gainLastIndex N weakGainExponent) (gainDyadicBase N^weakGainExponent)
    (weakInstanceQuality i) (i.coordinates (weakTowerStage i)) (i.multiplication (weakTowerStage i))
    (i.unit (weakTowerStage i)) j q.1.2.2

noncomputable def weakTowerBody (j : ℕ) (q : WeakTowerQuery (j+1)) :
    Alg (SamplingAndCoins ⊞ weakTowerSig j) (Option (WrittenPlaneForm (weakTowerDegree q.1.1))) :=
  (weakTowerLocalBody j q).subst (weakTowerForward j q.1.1)

noncomputable def weakTowerProgram : TowerProgram weakTowerSig :=
  ⟨weakTowerBase,weakTowerBody⟩

theorem weakTowerBase_sure_for (sample : AllowedAnswers SamplingAndCoins) (q : WeakTowerQuery 0) :
    (weakTowerBase q).Sure sample (weakTowerCorrect 0 q) := by
  intro a trace H hH
  have pass := classicalPlaneSeed_sound _ _ _ _ _ _ q.1.2.2 sample a trace H hH
  obtain ⟨U,enc,_⟩ := q.2.1.2.2
  exact ⟨pass,U,enc⟩

theorem weakTowerForward_sure_for (sample : AllowedAnswers SamplingAndCoins) (j : ℕ) (i : SmoothTowerOrigin)
    (r : (PlaneBodySig (weakTowerDegree i)).Query) :
    (weakTowerForward j i r).Sure (sample.add (weakTowerCorrect j))
      ((sample.add (certifiedPlaneAnswers (i.rationalBasis (weakTowerStage i))
        (i.multiplication (weakTowerStage i)) (weakInstanceQuality i j))) r) := by
  cases r with
  | inl r => exact .ask (fun _ h => h)
  | inr r =>
    by_cases h : WeakTowerData.Valid ⟨i,j,r⟩
    · rw [weakTowerForward_inr j i r h]
      exact .ask (fun _ h => h)
    · simp only [weakTowerForward,dite_eq_right h]
      exact .pure (by simp [AllowedAnswers.add,certifiedPlaneAnswers])

theorem weakTowerBody_sure_for (sample : AllowedAnswers SamplingAndCoins) (j : ℕ) (q : WeakTowerQuery (j+1)) :
    (weakTowerBody j q).Sure (sample.add (weakTowerCorrect j)) (weakTowerCorrect (j+1) q) := by
  let i := q.1.1
  let ans := sample.add (certifiedPlaneAnswers (i.rationalBasis (weakTowerStage i))
    (i.multiplication (weakTowerStage i)) (weakInstanceQuality i j))
  have localSure : (weakTowerLocalBody j q).Sure ans (weakTowerCorrect (j+1) q) := by
    intro a o H hH
    have eq : a = some H := hH
    subst a
    have trace := Alg.out_tries o
    have pass := weakPlaneStage_sound _ _ _ _ _ _ _ _ q.1.2.2 ans _ trace H rfl
    obtain ⟨U,enc,_⟩ := q.2.1.2.2
    exact ⟨pass,U,enc⟩
  exact localSure.subst (weakTowerForward_sure_for sample j i)

theorem weakTowerBase_sure (cs : ℕ) (q : WeakTowerQuery 0) :
    (weakTowerBase q).Sure (baseAns cs) (weakTowerCorrect 0 q) :=
  weakTowerBase_sure_for (baseAns cs) q

theorem weakTowerForward_sure (cs j : ℕ) (i : SmoothTowerOrigin)
    (r : (PlaneBodySig (weakTowerDegree i)).Query) :
    (weakTowerForward j i r).Sure ((baseAns cs).add (weakTowerCorrect j))
      (((baseAns cs).add (certifiedPlaneAnswers (i.rationalBasis (weakTowerStage i))
        (i.multiplication (weakTowerStage i)) (weakInstanceQuality i j))) r) :=
  weakTowerForward_sure_for (baseAns cs) j i r

theorem weakTowerBody_sure (cs j : ℕ) (q : WeakTowerQuery (j+1)) :
    (weakTowerBody j q).Sure ((baseAns cs).add (weakTowerCorrect j)) (weakTowerCorrect (j+1) q) :=
  weakTowerBody_sure_for (baseAns cs) j q

theorem weakTowerLocalBody_child {j : ℕ} (q : WeakTowerQuery (j+1))
    (answers : AllowedAnswers (PlaneBodySig (weakTowerDegree q.1.1))) :
    (weakTowerLocalBody j q).Asks answers (Sum.elim (fun _ => True)
      (WeakPlaneChild q.1.1.conductor (gainLastIndex q.1.1.conductor.totient weakGainExponent)
        (weakInstanceQuality q.1.1 j) (q.1.1.multiplication (weakTowerStage q.1.1))
        (q.1.1.unit (weakTowerStage q.1.1)) q.1.2.2)) := by
  unfold weakTowerLocalBody weakPlaneBody
  exact (weakPlaneStage_childAsks (by unfold weakInstanceQuality weakQualityAt; positivity)
    _ _ _ _ _ answers).tries

theorem weakTowerLocalBody_validChild {j : ℕ} (q : WeakTowerQuery (j+1))
    {answers : AllowedAnswers (PlaneBodySig (weakTowerDegree q.1.1))}
    {r : GeneralPlaneRequest (weakTowerDegree q.1.1)}
    (asked : (weakTowerLocalBody j q).Asked answers (.inr r)) :
    WeakTowerData.Valid ⟨q.1.1,j,r⟩ := by
  have level := q.2.1.1
  have eq := q.2.2
  rw [eq] at level
  have asm := weakTowerLocalBody_child q answers (.inr r) asked
  have pow := weakQualityAt_pow q.1.1.conductor.totient (weakTowerDegree q.1.1)
    q.1.1.conductor (weakInstanceBlock q.1.1) j
  refine ⟨?_, weakPlaneChild_valid (q.1.1.basis_product _) (q.1.1.basis _)
    (q.1.1.basis_value _) _ (q.1.1.basis_unit _) (NeZero.pos _) (Nat.succ_pos _) pow q.2.1.2 asm⟩
  change j ≤ weakInstanceDepth q.1.1
  omega

end SubexponentialFiltration
