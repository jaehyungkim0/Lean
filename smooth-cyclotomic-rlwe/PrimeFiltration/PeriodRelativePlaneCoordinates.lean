import PrimeFiltration.PeriodRelativeCoordinates
import PrimeFiltration.PeriodRelativeRestriction
import PrimeFiltration.PeriodWrittenCarrier

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

variable {F L : Type} [Field F] [Field L] [Algebra F L] {d : ℕ}

/-- The relative basis for a plane consists of two copies of the selected
basis of the upper field. -/
noncomputable def periodRelativePlaneBasis (b : Basis (Fin d) F L) : Basis (Fin (2*d)) F (Fin 2 → L) :=
  Basis.ofEquivFun ((LinearEquiv.piCongrRight fun _ : Fin 2 => b.equivFun).trans
    { toFun := fun x j => x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
      invFun := fun x i j => x (finProdFinEquiv (i,j))
      left_inv := fun x => by funext i j; dsimp only; rw [Equiv.symm_apply_apply]
      right_inv := fun x => by funext j; dsimp only; rw [Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

theorem periodRelativePlaneBasis_coord (b : Basis (Fin d) F L) (x : Fin 2 → L)
    (i : Fin 2) (j : Fin d) :
    (periodRelativePlaneBasis b).equivFun x (finProdFinEquiv (i,j)) = b.repr (x i) j := by
  unfold periodRelativePlaneBasis
  rw [Basis.equivFun_ofEquivFun]
  change b.equivFun (x (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem periodRelativePlaneBasis_apply (b : Basis (Fin d) F L) (i : Fin 2) (j : Fin d) :
    periodRelativePlaneBasis b (finProdFinEquiv (i,j)) = Pi.single i (b j) := by
  classical
  apply (periodRelativePlaneBasis b).equivFun.injective
  funext q
  obtain ⟨⟨k,u⟩,rfl⟩ := finProdFinEquiv.surjective q
  have first : (periodRelativePlaneBasis b).equivFun
      (periodRelativePlaneBasis b (finProdFinEquiv (i,j))) (finProdFinEquiv (k,u)) =
      if (i,j) = (k,u) then 1 else 0 := by
    simp only [Basis.equivFun_apply, Basis.repr_self, Finsupp.single_apply, Equiv.apply_eq_iff_eq]
  rw [first, periodRelativePlaneBasis_coord]
  by_cases hk : k = i
  · subst k
    by_cases hu : j = u <;> simp [hu]
  · have e : (i,j) ≠ (k,u) := fun p => hk (congrArg Prod.fst p).symm
    simp [Pi.single_eq_of_ne hk, e]

variable {n m : ℕ}

/-- Written lower rational coordinates of a whole upper-field plane vector. -/
def periodRelativePlaneWrite (P : Matrix (Fin (d*n)) (Fin m) ℚ)
    (x : Fin 2 → Fin m → ℚ) : Fin (2*d) → Fin n → ℚ :=
  fun j a =>
    let k := finProdFinEquiv.symm j
    (P *ᵥ x k.1) (finProdFinEquiv (k.2,a))

theorem periodRelativePlaneWrite_poly {Γ : Ctx} {d n m : Γ.ι → ℕ}
    {P : ∀ i, Matrix (Fin (d i*n i)) (Fin (m i)) ℚ}
    {x : ∀ i, Fin 2 → Fin (m i) → ℚ}
    (hd : PolyU Γ d) (hn : PolyU Γ n) (hP : Poly Γ P) (hx : Poly Γ x) :
    Poly Γ fun i => periodRelativePlaneWrite (P i) (x i) := by
  let Γ' := Γ.all fun i => Fin (2*d i)
  let Ω := Γ'.all fun q => Fin (n q.1)
  have pair : Poly Γ' fun q => finProdFinEquiv.symm q.2.1 :=
    hd.toPoly.weaken.fin_prodEquiv_symm Poly.var
  have prod := Poly.mulVec (Poly.const (1 : ℚ)) hP.weaken (hx.weaken.app pair.fst)
  have id : Poly Ω fun q => finProdFinEquiv ((finProdFinEquiv.symm q.1.2.1).2,q.2.1) :=
    hn.toPoly.weaken.weaken.fin_prodEquiv (pair.snd.weaken.mk Poly.var)
  exact Poly.lam (PolyEnum.fin ((Poly.un_const 2).un_mul hd)) (Poly.lam (PolyEnum.fin hn).weaken
    (prod.weaken.app id))

variable [Algebra ℚ F] [Algebra ℚ L] [IsScalarTower ℚ F L]

theorem periodRelativePlaneWrite_spec
    (α : Basis (Fin n) ℚ F) (β : Basis (Fin m) ℚ L) (b : Basis (Fin d) F L)
    (rows : Fin (m*n) → Fin m → ℚ) (ids : Fin d → Fin m)
    (idSpec : ∀ j, b j = β (ids j))
    (rowSpec : ∀ j a, β.equivFun.symm (rows (finProdFinEquiv (j,a))) = (α a) • β j)
    (x : Fin 2 → Fin m → ℚ) :
    (fun j => α.equivFun.symm (periodRelativePlaneWrite (periodRelativeFrameInv rows ids) x j)) =
      (periodRelativePlaneBasis b).equivFun (fun j => β.equivFun.symm (x j)) := by
  funext q
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective q
  rw [periodRelativePlaneBasis_coord]
  apply α.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  funext a
  unfold periodRelativePlaneWrite
  rw [Equiv.symm_apply_apply]
  exact periodRelativeFrameInv_spec α β b rows ids idSpec rowSpec (x i) j a

end PrimeFiltration.OneField
