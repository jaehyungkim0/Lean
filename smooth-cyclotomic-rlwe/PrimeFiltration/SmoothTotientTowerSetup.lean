import PrimeFiltration.SmoothTotientComputedTower
import PrimeFiltration.SmoothTotientShortArithmetic
import QL.Algo.Num.AKS.Check

namespace PrimeFiltration

open QL Module NumberField Matrix OneField

/-- From the conductor and the parent exponents, compute the new exponent and
all the arithmetic tables in the two short bases. -/
noncomputable def towerSetup (m : ℕ) [NeZero m] (gs : List ℕ) :=
  let n := m.totient
  (fixedTowerNext m n gs).map fun a =>
    let low := a::gs
    let d := shortFieldDimension m n low
    let r := shortFieldDimension m n gs
    let data := shortFieldTables m n low gs
    (a, d, r, List.ofFn fun i => List.ofFn fun j => List.ofFn (data.1 i j),
      List.ofFn fun i => List.ofFn fun j => List.ofFn (data.2.1 i j),
      List.ofFn fun i => List.ofFn (data.2.2 i))

theorem towerSetup_poly {Γ : Ctx} {m : Γ.ι → ℕ} [∀ i, NeZero (m i)] {gs : Γ.ι → List ℕ}
    (hm : PolyU Γ m) (hg : Poly Γ gs) : Poly Γ fun i => towerSetup (m i) (gs i) := by
  let hn := Poly.un_totient hm
  let next := fixedTowerNext_poly hm hn hg
  apply Poly.option_map next
  let Δ := Γ.ext (fun _ => ℕ) (fun i a => fixedTowerNext (m i) (m i).totient (gs i) = some a)
  have a : Poly Δ fun i => i.2.1 := Poly.var
  let lo := a.cons hg.weaken
  let tab := shortFieldTables_poly hm.weaken hn.weaken lo hg.weaken
  have dim {k : Δ.ι → ℕ} (e : PolyEnum Δ fun i => Fin (k i)) : PolyU Δ k := by
    simpa only [Enumeration.card_eq, Fintype.card_fin] using e.enumCard
  have write {k : Δ.ι → ℕ} {T : ∀ i, Fin (k i) → Fin (k i) → Fin (k i) → ℚ}
      (hT : Poly Δ T) : Poly Δ (fun i => List.ofFn fun x => List.ofFn fun y => List.ofFn (T i x y)) := by
    let hk := dim hT.enum_of_fun
    apply Poly.list_ofFn hk
    apply Poly.list_ofFn hk.weaken
    apply Poly.list_ofFn hk.weaken.weaken
    exact ((hT.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).app Poly.var
  have writeMat {d r : Δ.ι → ℕ} {A : ∀ i, Matrix (Fin (r i)) (Fin (d i)) ℚ}
      (hd : PolyU Δ d) (hr : PolyU Δ r) (hA : Poly Δ A) :
      Poly Δ (fun i => List.ofFn fun x => List.ofFn (A i x)) := by
    apply Poly.list_ofFn hr
    apply Poly.list_ofFn hd.weaken
    exact (hA.weaken.weaken.app Poly.var.weaken).app Poly.var
  let d := dim tab.snd.fst.enum_of_fun
  let r := dim tab.fst.enum_of_fun
  exact a.mk (d.toPoly.mk (r.toPoly.mk ((write tab.fst).mk ((write tab.snd.fst).mk
    (writeMat d r tab.snd.snd)))))

private theorem relative_degree_of_next {K : Type} [Field K] [NumberField K]
    {F L : IntermediateField ℚ K} (incl : F ≤ L) (high : 1 < finrank ℚ L)
    (lower : finrank ℚ F = periodTowerNextDegree (finrank ℚ L)) :
    letI := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    finrank F L = (finrank ℚ L).minFac := by
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ F L
  have mult := finrank_mul_finrank ℚ F L
  apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := ℚ) (M := F))
  exact mult.trans ((congrArg (· * (finrank ℚ L).minFac) lower).trans (periodTowerNextDegree_spec high).2.2.2).symm

/-- The added exponent defines an actual lower field of smooth prime index. -/
theorem fixedTowerNext_edge_degree {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    {b : ℝ} (sm : DegreeSmooth (finrank ℚ (cyclotomicFixedField K gs)) b) (high : 1 < finrank ℚ (cyclotomicFixedField K gs)) :
    let L := cyclotomicFixedField K gs
    ∃ g : (ZMod m)ˣ, fixedTowerNext m m.totient (gs.map fun u => u.val.val) = some g.val.val ∧
      ∃ incl : cyclotomicFixedField K (g::gs) ≤ L,
        let F := cyclotomicFixedField K (g::gs)
        letI := (IntermediateField.inclusion incl).toRingHom.toAlgebra
        (finrank F L).Prime ∧ (finrank F L : ℝ) ≤ b ∧ finrank F L = (finrank ℚ L).minFac := by
  intro L
  obtain ⟨g, step, lower⟩ := fixedTowerNext_spec root gs high
  have dim := (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)
  refine ⟨g, dim ▸ step, ?_⟩
  let F := cyclotomicFixedField K (g::gs)
  have incl : F ≤ L := by
    intro x hx
    have a := (mem_fixedField_iff_ambientAction root (g::gs) x).mp hx
    exact (mem_fixedField_iff_ambientAction root gs x).mpr fun u hu => a u (List.mem_cons_of_mem _ hu)
  refine ⟨incl, ?_⟩
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  have q := periodTowerNextDegree_spec high
  have rel : finrank F L = (finrank ℚ L).minFac := relative_degree_of_next incl high lower
  exact ⟨rel ▸ q.1, rel ▸ sm _ q.1 (Nat.minFac_dvd _), rel⟩

theorem fixedTowerNext_edge {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    {b : ℝ} (sm : TotientSmooth m b) (high : 1 < finrank ℚ (cyclotomicFixedField K gs)) :
    let L := cyclotomicFixedField K gs
    ∃ g : (ZMod m)ˣ, fixedTowerNext m m.totient (gs.map fun u => u.val.val) = some g.val.val ∧
      ∃ incl : cyclotomicFixedField K (g::gs) ≤ L,
        let F := cyclotomicFixedField K (g::gs)
        letI := (IntermediateField.inclusion incl).toRingHom.toAlgebra
        (finrank F L).Prime ∧ (finrank F L : ℝ) ≤ b ∧ finrank F L = (finrank ℚ L).minFac := by
  have ambient := finrank_mul_finrank ℚ (cyclotomicFixedField K gs) K
  rw [IsCyclotomicExtension.Rat.finrank m K] at ambient
  exact fixedTowerNext_edge_degree root gs
    (DegreeSmooth.of_dvd sm ⟨_, ambient.symm⟩) high

end PrimeFiltration
