import PrimeFiltration.SmoothTotientTowerMachinePack
import PrimeFiltration.SmoothTotientTowerBaseVegas

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Matrix Module NumberField OneField

namespace SmoothTowerOrigin

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

noncomputable def basis (x : SmoothTowerOrigin) := x.existsBasis.choose

noncomputable def rationalBasis (x : SmoothTowerOrigin) (j : ℕ) :=
  (x.basis j).localizationLocalization ℚ (nonZeroDivisors ℤ) (x.field j)

theorem basis_value (x : SmoothTowerOrigin) (j : ℕ) (i : Fin (x.index j+1)) :
    (x.basis j i : x.field j) = x.rationalBasis j i :=
  (Basis.localizationLocalization_apply ..).symm

theorem basis_product (x : SmoothTowerOrigin) (j : ℕ) :
    IsMultiplicationTable (x.rationalBasis j) (x.multiplication j) :=
  x.existsBasis.choose_spec.2.2.1 j

theorem basis_unit (x : SmoothTowerOrigin) (j : ℕ) :
    (x.rationalBasis j).equivFun.symm (x.unit j) = 1 :=
  x.existsBasis.choose_spec.2.2.2.1 j

theorem basis_short (x : SmoothTowerOrigin) (j : ℕ) (v : Place (x.field j)) (i : Fin (x.index j+1)) :
    |v (x.rationalBasis j i)| ≤ x.conductor :=
  x.existsBasis.choose_spec.2.1 j v i

theorem basis_coordinates (x : SmoothTowerOrigin) (j : ℕ) (i : Fin (x.index j+1)) :
    (x.coordinates j).col i = (x.primitive.powerBasis ℚ).basis.equivFun ((x.basis j i : x.field j) : x.Ambient) :=
  x.existsBasis.choose_spec.1 j i

theorem basis_inclusion (x : SmoothTowerOrigin) (j : ℕ) (i : Fin (x.index (j+1)+1)) (k : Fin (x.index j+1)) :
    x.inclusion j i k = (x.rationalBasis (j+1)).repr
      (IntermediateField.inclusion (x.included j) (x.rationalBasis j k)) i :=
  x.existsBasis.choose_spec.2.2.2.2 j i k

end SmoothTowerOrigin

namespace SmoothTowerMachineQuery

variable {j : ℕ}

def origin (q : SmoothTowerMachineQuery j) : SmoothTowerOrigin := q.1.origin q.2.1

theorem rank (q : SmoothTowerMachineQuery j) : q.1.1 = q.origin.dimension j := by
  have h := q.2.1.dimension
  exact h.trans (congrArg (q.origin.dimension) q.2.2)

theorem index (q : SmoothTowerMachineQuery j) : q.origin.index j+1 = q.1.1 :=
  (q.origin.index_succ j).trans q.rank.symm

instance (q : SmoothTowerMachineQuery j) : NeZero q.1.1 :=
  ⟨by have h := q.index; omega⟩

def read (q : SmoothTowerMachineQuery j) : SmoothPlaneQuery q.origin.conductor q.origin.cap q.1.1 :=
  ⟨(q.1.scale,q.1.shear),q.2.1.dyadic,q.2.1.quality,q.2.1.reset⟩

noncomputable def multiplication (q : SmoothTowerMachineQuery j) (a b c : Fin q.1.1) : ℚ :=
  (q.origin.data j).1.2.1 (Fin.cast q.rank a) (Fin.cast q.rank b) (Fin.cast q.rank c)

noncomputable def unit (q : SmoothTowerMachineQuery j) (a : Fin q.1.1) : ℚ :=
  (q.origin.data j).1.2.2 (Fin.cast q.rank a)

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

noncomputable def basis (q : SmoothTowerMachineQuery j) : Basis (Fin q.1.1) ℤ (𝓞 (q.origin.field j)) :=
  (q.origin.basis j).reindex (finCongr q.index)

noncomputable def rationalBasis (q : SmoothTowerMachineQuery j) : Basis (Fin q.1.1) ℚ (q.origin.field j) :=
  (q.origin.rationalBasis j).reindex (finCongr q.index)

theorem products (q : SmoothTowerMachineQuery j) :
    IsMultiplicationTable q.rationalBasis q.multiplication := by
  intro a b c
  have h := q.origin.basis_product j ((finCongr q.index).symm a) ((finCongr q.index).symm b) ((finCongr q.index).symm c)
  simpa only [rationalBasis, Basis.reindex_apply, Basis.repr_reindex_apply, finCongr_symm,
    finCongr_apply, SmoothTowerOrigin.multiplication, multiplication, Fin.cast_cast] using h

theorem unit_eq (q : SmoothTowerMachineQuery j) : q.rationalBasis.equivFun.symm q.unit = 1 := by
  apply q.rationalBasis.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  have h := congrFun ((q.origin.rationalBasis j).equivFun.apply_symm_apply (q.origin.unit j) |>.symm.trans
    (congrArg (q.origin.rationalBasis j).equivFun (q.origin.basis_unit j))) (Fin.cast q.index.symm i)
  simpa only [rationalBasis, Basis.equivFun_apply, Basis.repr_reindex_apply, finCongr_symm,
    finCongr_apply, SmoothTowerOrigin.unit, unit, Fin.cast_cast] using h

noncomputable def correct {j : ℕ} : AllowedAnswers (smoothTowerMachineSig j) :=
  fun q a => smoothPlaneCorrect q.rationalBasis q.read a

end SmoothTowerMachineQuery

set_option maxHeartbeats 2000000 in
theorem smoothTowerMachineStage_poly {Γ : Ctx} {j : Γ.ι → ℕ} {q : ∀ i, SmoothTowerMachineQuery (j i)}
    (hq : Poly Γ fun i => (q i).1) :
    (Poly Γ fun i => (q i).multiplication) ∧ (Poly Γ fun i => (q i).unit) := by
  have pj : Poly Γ j := hq.sigma_snd.snd.snd.fst.congr fun i => (q i).2.2
  have hp := smoothTowerMachineData_conductor_poly hq
  have hn := smoothTowerMachineData_dimension_poly hq
  let : ∀ i, NeZero (q i).1.conductor := fun i => inferInstanceAs (NeZero (q i).origin.conductor)
  have tab := writtenTowerTables_poly hp pj hq.sigma_snd.snd.fst
  refine ⟨?_,?_⟩
  · apply Poly.lam (PolyEnum.fin hn)
    apply Poly.lam (PolyEnum.fin hn.weaken)
    apply Poly.lam (PolyEnum.fin hn.weaken.weaken)
    exact ((tab.fst.snd.fst.weaken.weaken.weaken.app (Poly.fin_cast Poly.var.weaken.weaken)).app
      (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  · apply Poly.lam (PolyEnum.fin hn)
    exact tab.fst.snd.snd.weaken.app (Poly.fin_cast Poly.var)

noncomputable def smoothTowerMachineBase (q : SmoothTowerMachineQuery 0) :
    Alg SamplingAndCoins (WrittenPlaneReply q.1.1) :=
  smoothTowerBase q.multiplication q.unit (writtenImprovementPlaneQuery q.1.scale q.1.shear)

set_option maxHeartbeats 2000000 in
theorem smoothTowerMachineBase_vegas [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (cs : ℕ) :
    Vegas ⟨(smoothTowerMachineSig 0).Query, InterfaceCode.q, fun q => leafCount (q.1 : SmoothTowerMachineData)⟩
      (fun _ => QL.gaussian cs) smoothTowerMachineBase (SmoothTowerMachineQuery.correct (j := 0)) 1 := by
  let Γ : Ctx := ⟨(smoothTowerMachineSig 0).Query, InterfaceCode.q, fun q => leafCount (q.1 : SmoothTowerMachineData)⟩
  have hq : Poly Γ fun q => (q.1 : SmoothTowerMachineData) := Poly.given
  obtain ⟨hT,ho⟩ := smoothTowerMachineStage_poly hq
  let : ∀ q : Γ.ι, NeZero q.origin.conductor := fun _ => inferInstance
  let : ∀ q : Γ.ι, IsTotallyReal (q.origin.field 0) := fun _ => inferInstance
  exact smoothTowerBase_vegas (Γ := Γ) (q := fun q => q.read) cs (smoothTowerMachineData_dimension_poly hq)
    hT ho (hq.sigma_snd.snd.snd.snd) (fun q => q.products) (fun q => q.unit_eq) (fun q => q.origin.bottom)

end PrimeFiltration
