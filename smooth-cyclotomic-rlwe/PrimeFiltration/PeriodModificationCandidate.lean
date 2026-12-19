import PrimeFiltration.PeriodModificationTransport

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Express the image of a modified chain term as a saturated candidate
in the original written lattice. -/
noncomputable def periodWrittenCandidate {n δ : ℕ} (m : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (x : WrittenLattice n δ)
    (W : Submodule ℤ (Fin δ → Fin n → ℚ)) : Submodule ℤ (Fin δ → Fin n → ℚ) :=
  writtenLatticeCarrier x ⊓ (W.map (periodFrameMap T B)).comap ((m : ℤ) • LinearMap.id)

set_option maxHeartbeats 1550000 in
theorem periodWrittenCandidate_poly {Γ : Ctx} {n δ m : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    {x : ∀ i, WrittenLattice (n i) (δ i)} {W : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hm : Poly Γ m)
    (hT : Poly Γ T) (hB : Poly Γ B) (hx : Poly Γ x) (hW : Poly Γ W) (fg : ∀ i, (W i).FG) :
    Poly Γ fun i => periodWrittenCandidate (m i) (T i) (B i) (x i) (W i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  have zero : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) :=
    Poly.fun_const ed (Poly.fun_const en (Poly.const (0 : ℚ)))
  let E := Γ.all fun i => Fin (δ i) → Fin (n i) → ℚ
  let mapping (i : Γ.ι) := periodFrameMap (T i) (B i)
  have transform : Poly E fun u => mapping u.1 u.2.1 :=
    periodFrameMap_poly (Γ := E) hn.weaken hδ.weaken hT.weaken hB.weaken Poly.var
  have image : Poly Γ fun i => (W i).map (mapping i) := Poly.zmap (f := mapping) zero hW transform fg zero
  let scale (i : Γ.ι) : (Fin (δ i) → Fin (n i) → ℚ) →ₗ[ℤ] _ := ((m i : ℤ) • LinearMap.id)
  have applyScale : Poly E fun u => scale u.1 u.2.1 := by
    apply Poly.lam ed.weaken
    apply Poly.lam en.weaken.weaken
    let L := (E.all fun u => Fin (δ u.1)).all fun u => Fin (n u.1.1)
    have point : Poly L fun u => u.1.1.2.1 := Poly.var.weaken.weaken
    have k : Poly L fun u => u.1.2.1 := Poly.var.weaken
    have j : Poly L fun u => u.2.1 := Poly.var
    exact (hm.weaken.weaken.weaken.rat_natCast.rat_mul ((point.app k).app j)).congr fun u => by
      simp [scale, Pi.smul_apply, zsmul_eq_mul]
  exact Poly.zinf_comap (f := scale) (writtenLatticeCarrier_poly hn hδ hx) image applyScale
    (fun _ => Submodule.fg_span (Set.finite_range _)) (fun i => (fg i).map _) zero zero

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1800000 in
theorem periodWrittenCandidate_map (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (S : Submodule (𝓞 F ⧸ periodResiduePrime hp hz F) (U.Residue (periodResiduePrime hp hz F)))
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (hB : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let q := periodResiduePrime hp hz F
    let T := periodMultiplicationTable p (fun j => (A j).image ZMod.val)
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    ∃ e : Degree.Iso ((U.modif q S).pull (B.map θ.equivFun.symm) hB).degree (U.modif q S).degree,
      ∀ (W : WrittenSaturated θ ((U.modif q S).pull (B.map θ.equivFun.symm) hB)),
      (periodWrittenCandidate p T B x W.1).map read =
        (U.saturationOf (e W.read).1).1.restrictScalars ℤ := by
  intro q T read
  let N := U.modif q S
  let D := B.map θ.equivFun.symm
  obtain ⟨e,he⟩ := periodFrame_degreeIso N (B := D) hB
  refine ⟨e,?_⟩
  intro W
  let P := periodFrameMap T B
  have hP := periodFrameMap_decode hz pres size B
  have image : (W.1.map P).map read = (e W.read).1.restrictScalars ℤ := by
    have comp : read.comp P = (D.mulVecLin.restrictScalars ℤ).comp read := by
      apply LinearMap.ext
      intro v
      exact hP v
    rw [← Submodule.map_comp, comp, Submodule.map_comp, W.map_read, he]
    rfl
  have hpq : (p : 𝓞 F) ∈ q := by
    change periodResidueMap hp hz F (p : 𝓞 F) = 0
    rw [map_natCast, ZMod.natCast_self]
  have mem {L : Submodule ℤ (Fin δ → Fin n → ℚ)} (v) :
      read v ∈ L.map read ↔ v ∈ L :=
    ⟨fun ⟨w,hw,eq⟩ => periodReadTableau_injective θ (Equiv.refl _) eq ▸ hw,
      fun hv => ⟨v,hv,rfl⟩⟩
  have original := writtenLatticeCarrier_map θ (Equiv.refl _) x U hx.2.1
  ext y : 1
  obtain ⟨v,rfl⟩ : ∃ v, read v = y :=
    ⟨fun i => θ.equivFun (y i), funext fun i => θ.equivFun.symm_apply_apply (y i)⟩
  rw [mem v]
  change v ∈ writtenLatticeCarrier x ∧ (p : ℤ) • v ∈ W.1.map P ↔
    read v ∈ (U.saturationOf (e W.read).1).1
  rw [periodModification_saturation_mem U p (by omega) hpq (e W.read)]
  have eW : (p : 𝓞 F) • read v = read ((p : ℤ) • v) := by
    rw [map_zsmul, Nat.cast_smul_eq_nsmul (𝓞 F), Nat.cast_smul_eq_nsmul ℤ]
  rw [eW]
  have first : v ∈ writtenLatticeCarrier x ↔ read v ∈ U.carrierModule :=
    (mem v).symm.trans (SetLike.ext_iff.1 original (read v))
  have second : (p : ℤ) • v ∈ W.1.map P ↔ read ((p : ℤ) • v) ∈ (e W.read).1 :=
    (mem ((p : ℤ) • v)).symm.trans (SetLike.ext_iff.1 image (read ((p : ℤ) • v)))
  exact and_congr first second

end PrimeFiltration.OneField
