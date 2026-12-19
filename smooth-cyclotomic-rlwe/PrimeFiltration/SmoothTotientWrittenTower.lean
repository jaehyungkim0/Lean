import PrimeFiltration.SmoothTotientComputedTowerSpec
import PrimeFiltration.SmoothTotientShortFieldStage
import PrimeFiltration.SmoothTotientTowerRun

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Matrix Module NumberField OneField

/-- The written exponents for the (j)th stage, numbered from the rational field. -/
noncomputable def writtenTowerExponents (m j : ℕ) [NeZero m] (gs : List ℕ) : List ℕ :=
  fixedTowerPrefix m m.totient (Nat.log 2 m - j) gs ++ gs

theorem writtenTowerExponents_poly {Γ : Ctx} {m j : Γ.ι → ℕ}
    [∀ i, NeZero (m i)] {gs : Γ.ι → List ℕ}
    (hm : PolyU Γ m) (hj : Poly Γ j) (hg : Poly Γ gs) :
    Poly Γ fun i => writtenTowerExponents (m i) (j i) (gs i) := by
  have log : Poly Γ (fun i => Nat.log 2 (m i)) := by poly
  have k := PolyU.of_bd (log.nat_sub hj) (hm.bd.of_le fun i =>
    (Nat.sub_le ..).trans (Nat.log_le_self _ _))
  exact (fixedTowerPrefix_poly hm (Poly.un_totient hm) k hg).list_append hg

theorem writtenTowerExponents_at_depth (m : ℕ) [NeZero m] (gs : List ℕ) :
    writtenTowerExponents m (Nat.log 2 m) gs = gs := by
  simp [writtenTowerExponents, fixedTowerPrefix]

set_option maxHeartbeats 1800000 in
/-- The numbered written stages agree with a nested tower of real subfields.
Stages beyond the depth repeat the original field. -/
theorem writtenTowerExponents_degree_spec {m cap : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    (smooth : DegreeSmooth (finrank ℚ (cyclotomicFixedField K gs)) cap) (capPos : 1 ≤ cap)
    [IsTotallyReal (cyclotomicFixedField K gs)] :
    ∃ gens : ℕ → List (ZMod m)ˣ,
      (∀ j, (gens j).map (fun g => g.val.val) =
        writtenTowerExponents m j (gs.map fun g => g.val.val)) ∧
      gens (Nat.log 2 m) = gs ∧
      let F (j : ℕ) : IntermediateField ℚ K := cyclotomicFixedField K (gens j)
      (∀ j, IsTotallyReal (F j)) ∧ finrank ℚ (F 0) = 1 ∧
      ∃ incl : ∀ j, F j ≤ F (j+1),
        ∀ j, letI : Algebra (F j) (F (j+1)) := (IntermediateField.inclusion (incl j)).toRingHom.toAlgebra
             finrank (F j) (F (j+1)) ≤ cap := by
  obtain ⟨seq,code,zero,real,bottom,steps⟩ := fixedTowerPrefix_fields_degree root gs smooth capPos
  let last := Nat.log 2 m
  let gens (j : ℕ) := seq (last-j) ++ gs
  let F (j : ℕ) : IntermediateField ℚ K := cyclotomicFixedField K (gens j)
  have gen j : (gens j).map (fun g => g.val.val) =
      writtenTowerExponents m j (gs.map fun g => g.val.val) := by
    rw [show gens j = seq (last-j) ++ gs from rfl, List.map_append, code]
    rfl
  have endG : gens last = gs := by simp [gens,zero]
  have dims : finrank ℚ (F 0) = 1 := by simpa [F,gens,last] using bottom
  have edges (j : ℕ) : ∃ i : F j ≤ F (j+1),
      letI : Algebra (F j) (F (j+1)) := (IntermediateField.inclusion i).toRingHom.toAlgebra
      finrank (F j) (F (j+1)) ≤ cap := by
    by_cases h : j < last
    · let k := last-(j+1)
      have eq : last-j = k+1 := by dsimp [k]; omega
      have left : F j = cyclotomicFixedField K (seq (k+1) ++ gs) := by simp only [F,gens,eq]
      have right : F (j+1) = cyclotomicFixedField K (seq k ++ gs) := rfl
      rw [left,right]
      exact steps k
    · have same : F j = F (j+1) := by
        simp only [F,gens,Nat.sub_eq_zero_of_le (by omega : last ≤ j),
          Nat.sub_eq_zero_of_le (by omega : last ≤ j+1)]
      rw [same]
      exact ⟨le_rfl, (Module.finrank_self (F (j+1))).trans_le capPos⟩
  choose incl step using edges
  exact ⟨gens,gen,endG,fun j => real (last-j),dims,incl,step⟩

theorem writtenTowerExponents_spec {m cap : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    (smooth : TotientSmooth m cap) (capPos : 1 ≤ cap)
    [IsTotallyReal (cyclotomicFixedField K gs)] :
    ∃ gens : ℕ → List (ZMod m)ˣ,
      (∀ j, (gens j).map (fun g => g.val.val) =
        writtenTowerExponents m j (gs.map fun g => g.val.val)) ∧
      gens (Nat.log 2 m) = gs ∧
      let F (j : ℕ) : IntermediateField ℚ K := cyclotomicFixedField K (gens j)
      (∀ j, IsTotallyReal (F j)) ∧ finrank ℚ (F 0) = 1 ∧
      ∃ incl : ∀ j, F j ≤ F (j+1),
        ∀ j, letI : Algebra (F j) (F (j+1)) := (IntermediateField.inclusion (incl j)).toRingHom.toAlgebra
             finrank (F j) (F (j+1)) ≤ cap := by
  have ambient := finrank_mul_finrank ℚ (cyclotomicFixedField K gs) K
  rw [IsCyclotomicExtension.Rat.finrank m K] at ambient
  exact writtenTowerExponents_degree_spec root gs
    (DegreeSmooth.of_dvd smooth ⟨_, ambient.symm⟩) capPos

end PrimeFiltration
