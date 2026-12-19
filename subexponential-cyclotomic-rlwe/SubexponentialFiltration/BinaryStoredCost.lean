import SubexponentialFiltration.BinaryProductsCost
import SubexponentialFiltration.DeterminantTable
import SubexponentialFiltration.BinaryPass

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Maps PrimeFiltration OneField Matrix Module NumberField

private theorem binaryStoredRead_poly {Γ : Ctx} {a : Γ.ι → ℕ} {Z : Γ.ι → ℕ → Type}
    [∀ i j, Enc (Z i j)] {list : ∀ i, List ((j : ℕ) × Z i j)} {zero : ∀ i, Z i (a i)}
    (ha : Poly Γ a) (hl : Poly Γ list) (hz : Poly Γ zero) :
    Poly Γ fun i => ((list i).findSome? (fun w => if eq : w.1 = a i then
      some (eq ▸ w.2) else none)).getD (zero i) := by
  refine (hl.list_findSome? ?_).option_getD hz
  let Δ := Γ.ext (fun i => (j : ℕ) × Z i j) (fun i w => w ∈ list i)
  have w : Poly Δ (fun i => i.2.1) := Poly.var
  have test := w.sigma_fst.eq ha.weaken
  refine Poly.dite (R := fun (i : Δ.ι) => i.2.1.1 = a i.1) test ?_ Poly.none
  apply Poly.some
  exact w.sigma_snd.weakenSub.of_enc fun i => by
    rcases i with ⟨⟨i,⟨⟨j,z⟩,mem⟩⟩,eq⟩
    change j = a i at eq
    subst j
    rfl

theorem binaryRowRead_poly {Γ : Ctx} {n a : Γ.ι → ℕ} {list : ∀ i, BinaryRows (n i)}
    (hn : PolyU Γ n) (ha : Poly Γ a) (hbd : PBd Γ a) (hl : Poly Γ list) :
    Poly Γ fun i => binaryRowRead (list i) (a i) := by
  let d : PolyU Γ (fun i => writtenShapeRank (a i • ω 2 1)) := (binaryFlags ha hbd 1).enum.enumCard
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin d
  let z := Poly.fun_const ed (Poly.fun_const ed (Poly.fun_const en (QL.Poly.const (0:ℚ))))
  exact binaryStoredRead_poly ha hl (z.mk (z.mk (QL.Poly.const (0:ℚ))))

theorem binaryDetRead_poly {Γ : Ctx} {n a : Γ.ι → ℕ} {list : ∀ i, BinaryDets (n i)}
    (hn : PolyU Γ n) (ha : Poly Γ a) (hbd : PBd Γ a) (hl : Poly Γ list) :
    Poly Γ fun i => binaryDetRead (list i) (a i) := by
  let d : PolyU Γ (fun i => writtenShapeRank (a i • ω 2 2)) := (binaryFlags ha hbd 2).enum.enumCard
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin d
  let z := Poly.fun_const ed (Poly.fun_const ed (Poly.fun_const en (QL.Poly.const (0:ℚ))))
  exact binaryStoredRead_poly ha hl (z.mk (z.mk (QL.Poly.const (0:ℚ))))

end SubexponentialFiltration
