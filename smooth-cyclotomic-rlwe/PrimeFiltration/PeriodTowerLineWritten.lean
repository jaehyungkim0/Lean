import PrimeFiltration.PeriodTowerHighLine
import PrimeFiltration.PeriodRelativePlaneRead
import PrimeFiltration.PeriodRelativeTraceWritten
import PrimeFiltration.PeriodExactVerticesCost

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix Module NumberField

/-- Read the first HNF basis vector of a written positive-rank subgroup. -/
noncomputable def periodTowerFirstVector {n δ : ℕ} (X : Submodule ℤ (Fin δ → Fin n → ℚ)) :
    Fin δ → Fin n → ℚ := rankBasis 1 X 0

theorem periodTowerFirstVector_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)} (hX : Poly Γ X) :
    Poly Γ fun i => periodTowerFirstVector (X i) := (hX.rankBasis PolyEnum.const).app (Poly.const 0)

theorem periodTowerFirstVector_spec {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {n δ : ℕ} {θ : Basis (Fin n) ℚ F} {U : HermitianLattice F (Fin δ)}
    (Y : WrittenSaturated θ U) (pos : ⊥ < Y.read) :
    let x := periodReadTableau θ (Equiv.refl _) (periodTowerFirstVector Y.1)
    x ∈ Y.read.1 ∧ x ≠ 0 := by
  intro x
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  have inj : Function.Injective read := fun a b eq => funext fun i =>
    θ.equivFun.symm.injective (congrFun eq i)
  have fg' : (Y.1.map read).FG := by
    rw [Y.map_read]
    exact (U.fg_of_le Y.read.2.le).restrictScalars
  have fg : Y.1.FG := Submodule.fg_of_fg_map_injective read inj fg'
  have rpos : 0 < Y.rank := by
    have h := U.degree.rk_strictMono pos
    rw [U.degree.rk_bot] at h
    exact Y.rank_eq.symm ▸ h
  have nz : 0 < finrank ℤ Y.1 := by
    by_contra h
    have zero : finrank ℤ Y.1 = 0 := by omega
    simp only [WrittenSaturated.rank,zero,Nat.zero_div] at rpos
    omega
  have xmem : x ∈ Y.read.1 := by
    change x ∈ Y.read.1.restrictScalars ℤ
    rw [← Y.map_read]
    exact ⟨_,rankBasis_mem fg 0,rfl⟩
  have none : periodTowerFirstVector Y.1 ≠ 0 := by
    unfold periodTowerFirstVector
    rw [rankBasis_of_lt (by exact nz : (0 : Fin 1).val < finrank ℤ Y.1)]
    exact (isBasis_zgen fg).indep.ne_zero _
  exact ⟨xmem,fun zero => none (inj (zero.trans (map_zero read).symm))⟩

/-- The written line uses two field-coordinate maps and one division. -/
noncomputable def periodTowerLineWrite {n m d : ℕ}
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin (d*n)) ℚ) (R : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    (X : Submodule ℤ (Fin (2*d) → Fin n → ℚ)) : Fin m → ℚ :=
  let y := periodRelativePlaneRead E (periodFrameMap U R (periodTowerFirstVector X))
  periodProduct T (y 0) (periodInverse T (y 1))

theorem periodTowerLineWrite_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (d i*n i)) ℚ}
    {R : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    {X : ∀ i, Submodule ℤ (Fin (2*d i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hU : Poly Γ U)
    (hE : Poly Γ E) (hR : Poly Γ R) (hX : Poly Γ X) :
    Poly Γ fun i => periodTowerLineWrite (T i) (U i) (E i) (R i) (X i) := by
  have y := periodRelativePlaneRead_poly hn hd hE
    (periodFrameMap_poly hn ((Poly.un_const 2).un_mul hd) hU hR (periodTowerFirstVector_poly hX))
  exact periodProduct_poly hT (y.app (Poly.const 0)) (periodInverse_poly hT (y.app (Poly.const 1)))

variable {p n m d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

theorem periodTowerLineWrite_spec (hz : IsPrimitiveRoot ζ p) (incl : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (ids : Fin d → Fin m) (R : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    (X : Submodule ℤ (Fin (2*d) → Fin n → ℚ)) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
      let T := periodMultiplicationTable p (fun k => (B k).image ZMod.val)
      let U := periodMultiplicationTable p (fun k => (A k).image ZMod.val)
      let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
      let P := periodRelativeFrame (periodRelativeBlocks T E) ids
      let x := periodReadTableau α (Equiv.refl _) (periodTowerFirstVector X)
      let y := (periodRelativePlaneBasis b).equivFun.symm (R.map α.equivFun.symm *ᵥ x)
      y 1 ≠ 0 → β.equivFun.symm (periodTowerLineWrite T U P R X) = y 0 / y 1 := by
  intro b sel T U E P x y nonzero
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  have rowSpec (j : Fin m) (a : Fin n) :
      β.equivFun.symm (periodRelativeBlocks T E (finProdFinEquiv (j,a))) = (α a) • β j := by
    rw [Algebra.smul_def]
    exact periodRelativeBlocks_spec hz incl hA hB sB j a
  let v := periodFrameMap U R (periodTowerFirstVector X)
  let w := periodRelativePlaneRead P v
  have vSpec : (fun i => α.equivFun.symm (v i)) = R.map α.equivFun.symm *ᵥ x :=
    periodFrameMap_decode hz hA sA R (periodTowerFirstVector X)
  have read := periodRelativePlaneRead_spec α β b (periodRelativeBlocks T E) ids sel rowSpec v
  change (fun j => β.equivFun.symm (w j)) =
    (periodRelativePlaneBasis b).equivFun.symm (fun j => α.equivFun.symm (v j)) at read
  rw [vSpec] at read
  have hn : w 1 ≠ 0 := by
    intro eq
    have h := congrFun read 1
    change β.equivFun.symm (w 1) = y 1 at h
    rw [eq, map_zero] at h
    exact nonzero h.symm
  change β.equivFun.symm (periodProduct T (w 0) (periodInverse T (w 1))) = _
  rw [decode_periodProduct hz hB sB, decode_periodInverse hz hB sB _ hn,
    congrFun read 0, congrFun read 1, div_eq_mul_inv]


end PrimeFiltration.OneField
