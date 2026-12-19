import SubexponentialFiltration.RootTower
import PrimeFiltration.TableModificationCarrier

namespace SubexponentialFiltration

open QL QL.P01 Matrix Module NumberField PrimeFiltration OneField

/-- Lift the normalized residue line using the same basis selected at
the first digit. Add the deep ideal multiple to take its full preimage. -/
noncomputable def writtenLiftedModification {n : ℕ}
    (Q₁ Qe : Submodule ℤ (Fin 2 → Fin n → ℚ)) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) (chart : Bool) (digit : ℕ) :
    Submodule ℤ (Fin 2 → Fin n → ℚ) :=
  let basis := writtenResidueBasisFromLattice Q₁ x
  let y : Fin 2 → Fin n → ℚ :=
    if chart then digit • basis 0 + basis 1 else basis 0 + digit • basis 1
  Submodule.span ℤ (Set.range fun i : Fin n => fun j =>
    periodProduct T (Pi.single i 1) (y j)) ⊔ Qe

set_option maxHeartbeats 2200000 in
theorem writtenLiftedModification_map {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F))
    (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n 2) (U : Submodule (𝓞 F) (Fin 2 → F))
    (I : Ideal (𝓞 F)) (Q₁ Qe : Submodule ℤ (Fin 2 → Fin n → ℚ))
    (hq : Qe.map (periodReadTableau θ (Equiv.refl (Fin 2))) = (I • U).restrictScalars ℤ)
    (chart : Bool) (digit : ℕ) :
    let read := periodReadTableau θ (Equiv.refl (Fin 2))
    let b i := read (writtenResidueBasisFromLattice Q₁ x i)
    let v := if chart then digit • b 0 + b 1 else b 0 + digit • b 1
    (writtenLiftedModification Q₁ Qe T x chart digit).map read =
      ((Submodule.span (𝓞 F) {v}) ⊔ I • U).restrictScalars ℤ := by
  classical
  intro read b v
  let basis := writtenResidueBasisFromLattice Q₁ x
  let w : Fin 2 → Fin n → ℚ :=
    if chart then digit • basis 0 + basis 1 else basis 0 + digit • basis 1
  have eq : read w = v := by
    have e (i : Fin 2) : read (digit • basis i) = digit • b i := map_nsmul read _ _
    cases chart <;>
      simp only [w,v,Bool.false_eq_true,ite_true,ite_false,map_add,e,b,basis]
  have one : Submodule.span ℤ (Set.range θ) =
      (1 : Submodule (𝓞 F) F).restrictScalars ℤ := by
    let incl := (Algebra.linearMap (𝓞 F) F).restrictScalars ℤ
    have eq : (⇑θ : Fin n → F) = incl ∘ B := funext (fun i => (hB i).symm)
    rw [eq, Set.range_comp, ← Submodule.map_span, B.span_eq]
    ext z
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, Submodule.restrictScalars_mem,
      Submodule.mem_one]
    rfl
  have product : Submodule.span ℤ (Set.range fun i : Fin n => θ i • v) =
      (Submodule.span (𝓞 F) {v}).restrictScalars ℤ := by
    let e : Fin n × Unit → Fin 2 → F := fun i => θ i.1 • v
    have hunit : Set.range (fun _ : Unit => v) = {v} := by simp
    have er : Set.range e = Set.range (fun i : Fin n => θ i • v) := by
      ext y
      exact ⟨fun ⟨z,r⟩ => ⟨z.1,r⟩,fun ⟨i,r⟩ => ⟨(i,()),r⟩⟩
    rw [← er]
    have prod := span_smul_eq_of_one (v := fun _ : Unit => v) one
      (show Submodule.span (𝓞 F) (Set.range (fun _ : Unit => v)) = Submodule.span (𝓞 F) {v} by rw [hunit])
    exact prod
  change (Submodule.span ℤ (Set.range fun i : Fin n => fun j =>
    periodProduct T (Pi.single i 1) (w j)) ⊔ Qe).map read = _
  rw [Submodule.map_sup,hq,Submodule.restrictScalars_sup,Submodule.map_span,← product,← Set.range_comp]
  apply congrArg (fun W : Set (Fin 2 → F) => Submodule.span ℤ W ⊔ (I • U).restrictScalars ℤ)
  apply congrArg Set.range
  funext i j
  have dst := decode_periodProduct_of_table hT (Pi.single i 1) (w j)
  rw [Basis.equivFun_symm_single] at dst
  change θ.equivFun.symm (periodProduct T (Pi.single i 1) (w j)) = θ i*(v j)
  rw [← eq]
  change θ.equivFun.symm (periodProduct T (Pi.single i 1) (w j)) = θ i * θ.equivFun.symm (w j)
  simpa only [one_smul] using dst

end SubexponentialFiltration
