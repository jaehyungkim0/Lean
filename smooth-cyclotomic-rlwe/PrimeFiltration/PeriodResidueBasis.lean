import PrimeFiltration.PeriodResidueLatticeCost
import PrimeFiltration.PeriodImprovementEndpointRank
import QL.P01.Exact.Prime

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

/-- Select the first pseudo-basis row in each coordinate that survives
modulo the supplied written residue lattice. -/
noncomputable def writtenResidueBasisFromLattice {n δ : ℕ}
    (Q : Submodule ℤ (Fin δ → Fin n → ℚ)) (x : WrittenLattice n δ) :
    Fin δ → Fin δ → Fin n → ℚ := by
  classical
  exact fun i => ((List.ofFn fun j : Fin n => periodParentRows x (finProdFinEquiv (i,j))).find?
    fun row => decide (row ∉ Q)).getD 0

/-- Select the surviving rows for the prime-conductor residue lattice. -/
noncomputable def writtenPeriodResidueBasis {n δ : ℕ} (p : ℕ) (counts : Fin n → ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ) :
    Fin δ → Fin δ → Fin n → ℚ :=
  writtenResidueBasisFromLattice (writtenPeriodResidueLattice p counts T x) x

set_option maxHeartbeats 2200000 in
/-- When the written group encodes the ideal multiple, selecting
surviving rows computes a basis of the intrinsic residue module. -/
theorem writtenResidueBasisFromLattice_spec {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} (q : Ideal (𝓞 F)) [q.IsMaximal]
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (Q : Submodule ℤ (Fin δ → Fin n → ℚ))
    (rowmap : Q.map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      (q • U.lat.carrierModule).restrictScalars ℤ) :
    IsResidueBasis q U.lat.carrierModule fun i =>
      periodReadTableau θ (Equiv.refl _) (writtenResidueBasisFromLattice Q x i) := by
  classical
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let row (i : Fin δ) (j : Fin n) := periodParentRows x (finProdFinEquiv (i,j))
  let a (i : Fin δ) : Submodule (𝓞 F) F := U.ideal i
  have carrier : U.lat.carrierModule = Submodule.pi Set.univ a := rfl
  have decoded (i : Fin δ) (j : Fin n) : read (row i j) = Pi.single i (idealVector θ x i j) := by
    ext l
    by_cases e : l = i
    · subst l
      simp [read,row,periodParentRows,periodReadTableau,idealVector]
    · simp [read,row,periodParentRows,periodReadTableau,e]
  have mem (z : Fin δ → Fin n → ℚ) : z ∈ Q ↔ read z ∈ q • U.lat.carrierModule := by
    change z ∈ Q ↔ read z ∈ (q • U.lat.carrierModule).restrictScalars ℤ
    rw [← rowmap, Submodule.mem_map]
    exact ⟨fun h => ⟨_,h,rfl⟩, fun ⟨w,hw,e⟩ =>
      (periodReadTableau_injective θ (Equiv.refl (Fin δ)) e) ▸ hw⟩
  have single (i : Fin δ) {z : F} (h : z ∈ a i) : Pi.single i z ∈ U.lat.carrierModule := by
    rw [carrier]
    intro j _
    change (Pi.single i z : Fin δ → F) j ∈ a j
    rcases eq_or_ne j i with rfl|e
    · simpa using h
    · simpa only [Pi.single_eq_of_ne e] using (a j).zero_mem
  have single_q (i : Fin δ) (z : F) : Pi.single i z ∈ q • U.lat.carrierModule ↔ z ∈ q • a i := by
    constructor
    · intro h
      suffices h : (Pi.single i z : Fin δ → F) i ∈ q • a i by simpa only [Pi.single_eq_same] using h
      refine Submodule.smul_induction_on (p := fun (v : Fin δ → F) => v i ∈ q • a i) h ?_ ?_
      · intro k hk v hv
        rw [carrier] at hv
        exact Submodule.smul_mem_smul hk (hv i trivial)
      · exact fun _ _ e f => Submodule.add_mem _ e f
    · intro h
      refine Submodule.smul_induction_on (p := fun v => Pi.single i v ∈ q • U.lat.carrierModule) h ?_ ?_
      · intro k hk v hv
        rw [Pi.single_smul' i k v]
        exact Submodule.smul_mem_smul hk (single i hv)
      · intro v w e f
        rw [Pi.single_add]
        exact Submodule.add_mem _ e f
  have span (i : Fin δ) : Submodule.span ℤ (Set.range (idealVector θ x i)) = (a i).restrictScalars ℤ := by
    ext z
    have equiv := hx.2.1 (Pi.single i z)
    constructor
    · intro h
      have h' := equiv.mpr (fun j => by
        rcases eq_or_ne j i with rfl|e
        · simpa using h
        · simpa only [Pi.single_eq_of_ne e] using (Submodule.zero_mem _))
      rw [carrier] at h'
      simpa using h' i trivial
    · intro h
      have h' := equiv.mp (single i h) i
      simpa using h'
  have selected (i : Fin δ) : ∃ j, writtenResidueBasisFromLattice Q x i = row i j ∧
      idealVector θ x i j ∈ a i ∧ idealVector θ x i j ∉ q • a i := by
    let R : List (Fin δ → Fin n → ℚ) := List.ofFn (row i)
    let test (v : Fin δ → Fin n → ℚ) := decide (v ∉ Q)
    obtain ⟨j, hj⟩ := exists_notMem_smul (p := q) (fg_coe_ideal (U.ideal i))
      (FractionalIdeal.coeToSubmodule_ne_bot.2 (U.ne i)) (span i).ge
    have survives : row i j ∉ Q := fun h =>
      hj ((single_q i _).1 (decoded i j ▸ (mem _).1 h))
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := R) (p := test)).2
      ⟨row i j,List.mem_ofFn.2 ⟨j,rfl⟩,decide_eq_true survives⟩)
    obtain ⟨k,rfl⟩ := List.mem_ofFn.1 (List.mem_of_find?_eq_some hv)
    refine ⟨k, ?_, (span i).le (Submodule.subset_span ⟨k,rfl⟩), ?_⟩
    · change (R.find? test).getD 0 = row i k
      rw [hv]
      rfl
    · intro h
      have good : test (row i k) = true := List.find?_some (p := test) hv
      have good' : row i k ∉ Q := of_decide_eq_true good
      exact good' ((mem _).2 ((decoded i k).symm ▸ (single_q i _).2 h))
  choose j eq hm hn using selected
  have eq' : (fun i => read (writtenResidueBasisFromLattice Q x i)) =
      fun i => Pi.single i (idealVector θ x i (j i)) :=
    funext fun i => (congrArg read (eq i)).trans (decoded i (j i))
  rw [eq',carrier]
  exact isResidueBasis_pi (fun i => fg_coe_ideal (U.ideal i)) hm hn

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 2200000 in
/-- The decoded surviving rows form a basis of the intrinsic residue module. -/
theorem writtenPeriodResidueBasis_spec (hp : 2 < p) (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat) :
    let q := periodResiduePrime hp hz F
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    IsResidueBasis q U.lat.carrierModule fun i =>
      periodReadTableau θ (Equiv.refl _) (writtenPeriodResidueBasis p (fun a => (A a).card) T x i) := by
  intro q T
  let : q.IsMaximal := periodResiduePrime_isMaximal hp hz F
  exact writtenResidueBasisFromLattice_spec q x U hx _ (writtenPeriodResidueLattice_map hp hz pres size hx)

end PrimeFiltration.OneField
