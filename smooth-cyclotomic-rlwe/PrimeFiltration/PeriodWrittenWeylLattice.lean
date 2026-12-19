import PrimeFiltration.PeriodWeylMetric
import PrimeFiltration.PeriodWeylIdeals

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape Matrix Module NumberField Submodule

/-- Present the Weyl lattice in its enumerated semistandard tableau
pseudo-basis using the target's ordinary written data types. -/
noncomputable def writtenWeylLattice {n d r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n d) (ν : Shape d) (e : Fin r ≃ SST ν) : WrittenLattice n r :=
  (fun a => writtenWeightIdeal T x (e a).1.wt, writtenWeylMetric T x.2 ν e)

theorem writtenWeylLattice_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {ν : ∀ i, Shape (d i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (d i)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (frame : Flags Γ ν) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => writtenWeylLattice (T i) (x i) (ν i) (Enumeration.equiv (SST (ν i))) :=
  (writtenWeylIdeals_poly hn hd frame hT hx).mk (writtenWeylMetric_poly hn hd frame hT hx.snd)

variable {p n d r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1200000 in
/-- The written Weyl data encode the exact carrier and the exact metric of
the intrinsic Weyl lattice after reindexing. -/
theorem writtenWeylLattice_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (hd : 0 < d) (v₀ : Place F) (ν : Shape d) (e : Fin r ≃ SST ν) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let y := writtenWeylLattice T x ν e
    let L := (U.weyl ν).lat.reindex e.symm
    (∀ z, z ∈ L.carrierModule ↔ ∀ a, z a ∈ span ℤ (Set.range (idealVector θ y a))) ∧
      L.metric.Over (y.2.map θ.equivFun.symm) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let y := writtenWeylLattice T x ν e
  let L := (U.weyl ν).lat.reindex e.symm
  have ideals (a : Fin r) : span ℤ (Set.range (idealVector θ y a)) =
    ((U.weyl ν).ideal (e a) : Submodule (RingOfIntegers F) F).restrictScalars ℤ :=
    writtenWeightIdeal_eq hz pres size x U hx hd (e a).1.wt
  constructor
  · intro z
    rw [HermitianLattice.mem_reindex]
    change (z ∘ e.symm) ∈ directSumOfIdeals (U.weyl ν).ideal ↔ _
    rw [mem_directSumOfIdeals]
    refine (e.forall_congr fun a => ?_).symm
    change z a ∈ span ℤ (Set.range (idealVector θ y a)) ↔
      z (e.symm (e a)) ∈ (U.weyl ν).ideal (e a)
    rw [Equiv.symm_apply_apply, ideals]
    rfl
  · intro v
    have metric := writtenWeylMetric_eq hz pres size x.2 ν e
    dsimp only at metric
    rw [writtenLatDataMetric_eq x U hx v₀] at metric
    change (((U.weyl ν).T.map v).submatrix e e) = (y.2.map θ.equivFun.symm).map v
    rw [show y.2.map θ.equivFun.symm = _ from metric]
    rfl

end PrimeFiltration.OneField
