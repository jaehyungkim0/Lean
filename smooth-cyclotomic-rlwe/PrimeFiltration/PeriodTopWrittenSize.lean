import PrimeFiltration.PeriodTopHighRuntime
import PrimeFiltration.PeriodTopRankOne
import QL.P01.Zero.Trusted.Written

namespace PrimeFiltration.OneField

open QL QL.P01 NumberField

private theorem flat_lt_leafCount (xs : List (List ℕ)) : xs.flatten.length < leafCount xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [List.flatten_cons,List.length_append,leafCount_cons]
    exact Nat.add_lt_add_of_le_of_lt (length_lt_leafCount a).le ih

/-- The written period partition lists every nonzero residue. The
numeric conductor is therefore bounded by the bit length of the input. -/
theorem periodTopInput_conductor_le_size (x : PeriodTopInstance) :
    x.input.conductor ≤ leafCount x.input := by
  classical
  let p := x.input.conductor
  let C := x.toPeriodTopFieldInput.periodCells
  let rows := writeCells C
  have pub : rows = x.input.cells := x.toPeriodTopFieldInput.periodCells_eq
  let distinct : Finset ℕ := (Finset.univ.erase (0 : ZMod p)).image ZMod.val
  have pres := periodTopPresentation x.odd x.degree_dvd
  have incl : distinct ⊆ rows.flatten.toFinset := by
    intro j hj
    obtain ⟨u,hm,rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨i,hi,_⟩ := pres.2.1 u (Finset.mem_erase.1 hm).1
    refine List.mem_toFinset.2 (List.mem_flatten.2 ⟨(C i |>.image ZMod.val).sort (·≤·),?_,?_⟩)
    · exact List.mem_ofFn.2 ⟨i,rfl⟩
    · exact (Finset.mem_sort _).2 (Finset.mem_image.2 ⟨u,hi,rfl⟩)
  have length : p-1 ≤ rows.flatten.length := by
    have c : distinct.card = p-1 := by
      rw [show distinct = (Finset.univ.erase (0 : ZMod p)).image ZMod.val from rfl,
        Finset.card_image_of_injective _ (ZMod.val_injective p),
        Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)), Finset.card_univ, ZMod.card]
    exact c ▸ (Finset.card_le_card incl).trans (List.toFinset_card_le _)
  have conductorRows : p ≤ leafCount rows := by
    have b := flat_lt_leafCount rows
    have pp := x.prime.pos
    change 0 < p at pp
    omega
  refine conductorRows.trans ?_
  rw [pub]
  change leafCount x.input.cells ≤ leafCount (x.input.conductor,x.input.degreePred+1,x.input.rank,
    x.input.cells,x.input.lattice)
  simp only [leafCount_pair]
  omega

abbrev periodTopGiven : Ctx := Ctx.given (fun x : PeriodTopInstance => x.input)

theorem periodTopGiven_conductor : PolyU periodTopGiven fun x => x.input.conductor := by
  have h : Poly periodTopGiven (fun x => x.input) := Poly.given
  exact PolyU.of_bd (PolyT.hd h) (PBd.sz.of_le periodTopInput_conductor_le_size)

theorem periodTopGiven_degree : PolyU periodTopGiven fun x => x.input.degreePred+1 := by
  have h : Poly periodTopGiven (fun x => x.input) := Poly.given
  exact PolyU.of_bd (PolyT.hd (PolyT.tl h)) (periodTopGiven_conductor.bd.of_le periodTopHigh_degree_le)

theorem periodTopGiven_rank : PolyU periodTopGiven fun x => x.input.rank := by
  have h : Poly periodTopGiven (fun x => x.input) := Poly.given
  have lat : Poly periodTopGiven fun x => x.input.lattice := PolyT.tl (PolyT.tl (PolyT.tl (PolyT.tl h)))
  exact lat.fst.un_dim

end PrimeFiltration.OneField
