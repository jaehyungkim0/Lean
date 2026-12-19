import PrimeFiltration.SmoothTotientInputSize

namespace PrimeFiltration

open QL QL.P01 NumberField Module

/-- The algebraic data that witness the promise on a binary input. -/
structure SmoothTotientWitness where
  m : ℕ
  large : 2 ≤ m
  K : Type
  [field : Field K]
  [number : NumberField K]
  [cycl : IsCyclotomicExtension {m} ℚ K]
  [nonzero : NeZero m]
  ζ : K
  root : IsPrimitiveRoot ζ m
  generators : List (ZMod m)ˣ
  rank : ℕ
  rank_pos : 1 ≤ rank
  count : ℕ
  lattice : HermitianLattice (cyclotomicFixedField K generators) (Fin rank) ℂ
  basis : Basis (Fin count) ℤ (lattice.carrierModule.restrictScalars ℤ)
  gram : Matrix (Fin rank) (Fin rank) (cyclotomicFixedField K generators)
  full : lattice.rank = rank
  gram_over : ∀ v, lattice.metric.gram v = gram.map v

attribute [instance] SmoothTotientWitness.field SmoothTotientWitness.number SmoothTotientWitness.cycl
  SmoothTotientWitness.nonzero

noncomputable def SmoothTotientWitness.input (w : SmoothTotientWitness) : SmoothTotientInput :=
  smoothTotientInput w.root w.generators w.lattice w.basis w.gram

theorem SmoothTotientWitness.input_exponents (w : SmoothTotientWitness) :
    w.input.2.1 = w.generators.map (fun g => g.val.val) := by
  change (w.generators.flatMap (fun g => [g.val])).map ZMod.val = _
  rw [← List.map_eq_flatMap, List.map_map]
  rfl

/-- Only the binary data are fed to the program. The witness is a
proposition, so the input context stays in the universe of written values. -/
structure SmoothTotientInstance where
  input : SmoothTotientInput
  exists_witness : ∃ w : SmoothTotientWitness, w.input = input

noncomputable def SmoothTotientInstance.witness (i : SmoothTotientInstance) := i.exists_witness.choose

theorem SmoothTotientInstance.witness_input (i : SmoothTotientInstance) : i.witness.input = i.input :=
  i.exists_witness.choose_spec

def SmoothTotientInstance.valid (i : SmoothTotientInstance) (out : List (List (List ℤ))) : Prop :=
  ∀ w : SmoothTotientWitness, w.input = i.input → IsFiltrationInBasis w.lattice w.basis out

end PrimeFiltration
