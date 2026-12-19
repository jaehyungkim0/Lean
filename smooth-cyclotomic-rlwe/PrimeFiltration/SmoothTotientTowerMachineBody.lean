import PrimeFiltration.SmoothTotientTowerMachineForward
import PrimeFiltration.SmoothTotientTowerBodyVegas

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Matrix Module NumberField OneField
open scoped ENNReal

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

namespace SmoothTowerMachineQuery

variable {j : ℕ}

noncomputable def childEmbedding (q : SmoothTowerMachineQuery (j+1)) :
    Matrix (Fin q.1.1) (Fin (q.origin.index j+1)) ℚ :=
  fun i k => q.origin.inclusion j (Fin.cast q.index.symm i) k

theorem childEmbedding_correct (q : SmoothTowerMachineQuery (j+1))
    (i : Fin q.1.1) (k : Fin (q.origin.index j+1)) :
    q.childEmbedding i k = q.rationalBasis.repr
      (IntermediateField.inclusion (q.origin.included j) (q.origin.rationalBasis j k)) i := by
  unfold childEmbedding rationalBasis
  rw [Basis.repr_reindex_apply]
  exact q.origin.basis_inclusion j _ k

theorem short_basis (q : SmoothTowerMachineQuery j) (i : Fin q.1.1) (v : Place (q.origin.field j)) :
    |v (q.rationalBasis i)| ≤ q.origin.conductor := by
  rw [rationalBasis, Basis.reindex_apply]
  apply q.origin.basis_short

theorem basis_localizes (q : SmoothTowerMachineQuery j) (i : Fin q.1.1) :
    (q.basis i : q.origin.field j) = q.rationalBasis i := by
  simp only [basis, rationalBasis, Basis.reindex_apply, SmoothTowerOrigin.basis_value]

/-- The local body runs the exact child algorithm with its lower plane
queries sent to the preceding encoded stage. -/
noncomputable def localBody (q : SmoothTowerMachineQuery (j+1)) :=
  smoothTowerBody (α := q.origin.rationalBasis j) q.multiplication
    (q.origin.multiplication j) q.childEmbedding (q.origin.coordinates j)
    q.unit (q.origin.unit j) q.read

omit [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] in
theorem childLevel (q : SmoothTowerMachineQuery (j+1)) : j ≤ Nat.log 2 q.origin.conductor := by
  have h := q.2.1.level_le
  rw [q.2.2] at h
  exact (Nat.le_succ j).trans h

noncomputable def body (q : SmoothTowerMachineQuery (j+1)) :
    Alg (SamplingAndCoins ⊞ smoothTowerMachineSig j) (WrittenPlaneReply q.1.1) :=
  (q.localBody).subst (smoothTowerMachineForward q.origin j q.childLevel)

noncomputable def lattice (q : SmoothTowerMachineQuery (j+1)) :=
  smoothTowerInput q.multiplication (q.origin.multiplication j) q.childEmbedding
    q.unit (q.origin.unit j) q.1.scale q.1.shear

theorem lattice_degree (q : SmoothTowerMachineQuery (j+1)) :
    letI : Algebra (q.origin.field j) (q.origin.field (j+1)) :=
      (IntermediateField.inclusion (q.origin.included j)).toRingHom.toAlgebra
    q.lattice.1 = finrank (q.origin.field j) (q.origin.field (j+1)) := by
  let : Algebra (q.origin.field j) (q.origin.field (j+1)) :=
    (IntermediateField.inclusion (q.origin.included j)).toRingHom.toAlgebra
  exact (smoothTowerInput_spec (q.origin.included j) q.products (q.origin.basis_product j)
    q.childEmbedding_correct (q.origin.basis j) (q.origin.basis_value j) q.basis q.basis_localizes
    q.unit q.unit_eq (q.origin.unit j) (q.origin.basis_unit j) q.1.scale q.2.1.dyadic q.1.shear).1

theorem parOk (q : SmoothTowerMachineQuery (j+1)) :
    ParOk (primePowerCalibration q.origin.cap q.origin.conductor (q.origin.index j+1), 2*q.lattice.1, 1) := by
  let : Algebra (q.origin.field j) (q.origin.field (j+1)) :=
    (IntermediateField.inclusion (q.origin.included j)).toRingHom.toAlgebra
  have pos : 0 < q.lattice.1 := q.lattice_degree.symm ▸ finrank_pos
  exact ⟨primePowerCalibration_pos (NeZero.pos _) (Nat.succ_pos _),
    Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt pos), by norm_num, le_rfl⟩

theorem localBody_sure (q : SmoothTowerMachineQuery (j+1)) (cs : ℕ) :
    (q.localBody).Sure ((baseAns cs).add (smoothPlaneCorrect (q.origin.rationalBasis j)))
      (SmoothTowerMachineQuery.correct q) := by
  exact smoothTowerBody_sure q.origin.primitive q.origin.large (q.origin.included j)
    (q.origin.basis j) (q.origin.basis_value j) q.basis q.basis_localizes
    (q.origin.basis_short j) ((q.origin.index_succ j).trans_le (q.origin.dimensions j).2)
    q.short_basis (q.origin.coordinates j) (q.origin.basis_coordinates j)
    q.unit q.unit_eq (q.origin.unit j) (q.origin.basis_unit j) q.products (q.origin.basis_product j)
    q.childEmbedding_correct (Classical.choice inferInstance) q.read (baseAns cs) (q.origin.relative j)

theorem body_sure (q : SmoothTowerMachineQuery (j+1)) (cs : ℕ) :
    (q.body).Sure ((baseAns cs).add SmoothTowerMachineQuery.correct) (SmoothTowerMachineQuery.correct q) :=
  (q.localBody_sure cs).subst_asked fun a _ => smoothTowerMachineForward_sure cs q.origin j q.childLevel a

end SmoothTowerMachineQuery

theorem smoothTowerMachineReply_uniform :
    ∃ power, ∀ (x : SmoothTowerOrigin) (j : ℕ)
      (q : SmoothPlaneQuery x.conductor x.cap (x.index j+1)) a,
      smoothPlaneCorrect (x.rationalBasis j) q a →
        writtenPlaneAnswers (x.index j+1) power (writtenImprovementPlaneQuery q.1.1 q.1.2) a := by
  let I := SmoothTowerOrigin × ℕ
  let : ∀ i : I, IsTotallyReal (i.1.field i.2) := fun _ => inferInstance
  obtain ⟨power,cert⟩ := smoothTowerCorrect_uniform (ι := I) (p := fun i => i.1.conductor) (cap := fun i => i.1.cap)
    (F := fun i => i.1.field i.2) (fun i => i.1.basis i.2)
    (fun i v k => (i.1.basis_value i.2 k).symm ▸ i.1.basis_short i.2 v k)
    (fun i => (i.1.index_succ i.2).trans_le (i.1.dimensions i.2).2)
  exact ⟨power,fun x j => cert (x,j)⟩

end PrimeFiltration
