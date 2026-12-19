import PrimeFiltration.SmoothTotientWrittenTower
import PrimeFiltration.SmoothTotientCap

namespace PrimeFiltration

open QL Module NumberField

/-- Recover the subfield degree from its written fixed-field presentation. -/
noncomputable def writtenFieldDegree (m : ℕ) [NeZero m] (gs : List ℕ) : ℕ :=
  (fixedIntegerRows m m.totient gs).length

noncomputable def writtenFieldPrimeCap (m : ℕ) [NeZero m] (gs : List ℕ) : ℕ :=
  degreePrimeCap (writtenFieldDegree m gs)

theorem writtenFieldDegree_eq {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) :
    writtenFieldDegree m (gs.map fun g => g.val.val) = finrank ℚ (cyclotomicFixedField K gs) := by
  have dim := (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)
  unfold writtenFieldDegree
  rw [← dim]
  exact fixedIntegerRows_length root gs

theorem writtenFieldDegree_poly {Γ : Ctx} {m : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {gs : Γ.ι → List ℕ} (hm : PolyU Γ m) (hg : Poly Γ gs) :
    PolyU Γ fun i => writtenFieldDegree (m i) (gs i) :=
  (fixedIntegerRows_poly hm (Poly.un_totient hm) hg).un_length

theorem writtenFieldPrimeCap_poly {Γ : Ctx} {m : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {gs : Γ.ι → List ℕ} (hm : PolyU Γ m) (hg : Poly Γ gs) :
    PolyU Γ fun i => writtenFieldPrimeCap (m i) (gs i) :=
  degreePrimeCap_poly (writtenFieldDegree_poly hm hg)

end PrimeFiltration
