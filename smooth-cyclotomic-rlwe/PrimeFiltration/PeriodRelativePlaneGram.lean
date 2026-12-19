import PrimeFiltration.PeriodRelativePlaneCoordinates
import PrimeFiltration.PeriodRelativeTraceWritten

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField
open scoped PRing

/-- The actual Gram matrix on the child plane coordinates, using normalized
relative trace and the selected periods in the two upper coordinates. -/
def periodRelativePlaneGram {n m d : ℕ}
    (T : Fin m → Fin m → Fin m → ℚ) (E : Matrix (Fin m) (Fin n) ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (ids : Fin d → Fin m)
    (G : Matrix (Fin 2) (Fin 2) (Fin m → ℚ)) : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ) :=
  Matrix.of fun i j =>
    let a := finProdFinEquiv.symm i
    let b := finProdFinEquiv.symm j
    periodRelativeTraceWrite T E D (periodProduct T (Pi.single (ids a.2) 1)
      (periodProduct T (G a.1 b.1) (Pi.single (ids b.2) 1)))

theorem periodRelativePlaneGram_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ} {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    {ids : ∀ i, Fin (d i) → Fin (m i)}
    {G : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (m i) → ℚ)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d) (hT : Poly Γ T) (hE : Poly Γ E)
    (hD : Poly Γ D) (hi : Poly Γ ids) (hG : Poly Γ G) :
    Poly Γ fun i => periodRelativePlaneGram (T i) (E i) (D i) (ids i) (G i) := by
  let e := PolyEnum.fin ((Poly.un_const 2).un_mul hd)
  let Ω := (Γ.all fun i => Fin (2*d i)).all fun q => Fin (2*d q.1)
  have a : Poly Ω fun q => finProdFinEquiv.symm q.1.2.1 :=
    hd.toPoly.weaken.weaken.fin_prodEquiv_symm Poly.var.weaken
  have b : Poly Ω fun q => finProdFinEquiv.symm q.2.1 :=
    hd.toPoly.weaken.weaken.fin_prodEquiv_symm Poly.var
  have coeff {k : ∀ q : Ω.ι, Fin (d q.1.1)} (p : Poly Ω k) :
      Poly Ω fun q => (Pi.single (ids q.1.1 (k q)) (1 : ℚ) : Fin (m q.1.1) → ℚ) :=
    Poly.pi_single (a := fun _ => (1 : ℚ)) (PolyEnum.fin hm).weaken.weaken
      (hi.weaken.weaken.app p) (Poly.const 1) (Poly.const 0)
  have elem := periodProduct_poly hT.weaken.weaken (hG.weaken.weaken.mapp a.fst b.fst) (coeff b.snd)
  exact Poly.lam e (Poly.lam e.weaken (periodRelativeTraceWrite_poly hn.weaken.weaken hm.weaken.weaken
    hT.weaken.weaken hE.weaken.weaken hD.weaken.weaken (periodProduct_poly hT.weaken.weaken (coeff a.snd) elem)))

variable {p n m d : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}
    {F L : IntermediateField ℚ K} {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L}
    {A : Fin n → Finset (ZMod p)} {B : Fin m → Finset (ZMod p)}

/-- Exact field matrix of the computed child metric. -/
theorem periodRelativePlaneGram_spec (hz : IsPrimitiveRoot ζ p) (h : F ≤ L)
    (hA : IsPeriodPresentation ζ F α A) (hB : IsPeriodPresentation ζ L β B)
    (sA : ∀ i, (A i).card = finrank F K) (sB : ∀ i, (B i).card = finrank L K)
    (ids : Fin d → Fin m) (G : Matrix (Fin 2) (Fin 2) (Fin m → ℚ)) :
    letI : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
    let T := periodMultiplicationTable p (fun k => (B k).image ZMod.val)
    let E := periodInclusionMatrix p (fun k => (A k).image ZMod.val) (fun k => (B k).image ZMod.val)
    (periodRelativePlaneGram T E (periodSharpRows p n (writeCells A)) ids G).map α.equivFun.symm =
      periodRelativeTraceGram (periodRelativePlaneBasis b) (G.map β.equivFun.symm) := by
  intro b hb T E
  let : Algebra F L := (IntermediateField.inclusion h).toRingHom.toAlgebra
  classical
  have single (k : Fin m) : β.equivFun.symm (Pi.single k (1 : ℚ)) = β k := by
    rw [Basis.equivFun_symm_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ ne
      simp [Pi.single_eq_of_ne ne]
    · simp
  ext a c
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective c
  simp only [periodRelativePlaneGram, Matrix.map_apply, Matrix.of_apply, Equiv.symm_apply_apply,
    periodRelativeTraceGram, periodRelativePlaneBasis_apply]
  rw [periodRelativeTraceWrite_spec hz h hA hB sA sB, decode_periodProduct hz hB sB,
    decode_periodProduct hz hB sB, single, single, ← hb j, ← hb l]
  rw [single_dotProduct, mulVec_single]
  rfl

end PrimeFiltration.OneField
