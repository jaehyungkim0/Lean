import PrimeFiltration.PeriodModificationRecode

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

set_option maxHeartbeats 1500000 in
theorem periodModificationRecode_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hG : Poly Γ G) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG)
    (inj : ∀ i j, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) j))) :
    Poly Γ fun i => periodModificationRecode (T i) (G i) (X i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  let E := Γ.all fun i => Fin (δ i)
  have pivot : Poly E fun u => u.2.1 := Poly.var
  have vecs : Poly E fun u => periodPrefixVector (T u.1) (X u.1) u.2.1 :=
    periodPrefixVector_poly (Γ := E) (T := fun u => T u.1) (X := fun u => X u.1) hn.weaken hδ.weaken
      hT.weaken pivot hX.weaken (fun u => fg u.1) (fun u => inj u.1 u.2.1)
  let R i := (Matrix.of (fun j => periodPrefixVector (T i) (X i) j))ᵀ
  have rows : Poly Γ (fun i => (Matrix.of (fun j => periodPrefixVector (T i) (X i) j))) :=
    Poly.lam ed vecs
  have hR : Poly Γ R := Poly.transpose ed rows ed
  have hRt : Poly Γ fun i => (R i)ᵀ := Poly.transpose ed hR ed
  have b : Poly E fun u => Matrix.of (periodPrefixIdealRows (X u.1) u.2.1) :=
    (periodPrefixIdealWritten_poly (Γ := E) (X := fun u => X u.1) hn.weaken hδ.weaken pivot
      hX.weaken (fun u => fg u.1)).rankBasis en.weaken
  exact hR.mk ((Poly.lam ed (periodCanonicalIdeal_poly hn.weaken b)).mk
    (periodFieldMatMul_poly hn hδ hT hRt (periodFieldMatMul_poly hn hδ hT hG hR)))

end PrimeFiltration.OneField
