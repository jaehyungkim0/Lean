import PrimeFiltration.SmoothTotientTowerSetup

namespace PrimeFiltration

open QL Module NumberField OneField

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 2300000 in
set_option linter.style.haveILetI false in
/-- The computed sequence of stabilizer prefixes descends through real
subfields and divides their degrees by smooth primes until it reaches ℚ. -/
theorem fixedTowerPrefix_fields_degree {m cap : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    (smooth : DegreeSmooth (finrank ℚ (cyclotomicFixedField K gs)) cap) (capPos : 1 ≤ cap)
    [IsTotallyReal (cyclotomicFixedField K gs)] :
    ∃ seq : ℕ → List (ZMod m)ˣ,
      (∀ j, (seq j).map (fun g => g.val.val) = fixedTowerPrefix m m.totient j (gs.map fun g => g.val.val)) ∧
      seq 0 = [] ∧
      let F (j : ℕ) : IntermediateField ℚ K := cyclotomicFixedField K (seq j ++ gs)
      (∀ j, IsTotallyReal (F j)) ∧
      finrank ℚ (F (Nat.log 2 m)) = 1 ∧
      ∀ j, ∃ incl : F (j+1) ≤ F j,
        letI : Algebra (F (j+1)) (F j) := (IntermediateField.inclusion incl).toRingHom.toAlgebra
        finrank (F (j+1)) (F j) ≤ cap := by
  classical
  let exps (l : List (ZMod m)ˣ) := l.map fun g => g.val.val
  let pref j := fixedTowerPrefix m m.totient j (exps gs)
  have dim : (root.powerBasis ℚ).dim = m.totient :=
    (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)
  have injective : Function.Injective exps :=
    List.map_injective_iff.2 (fun u v e => Units.ext (ZMod.val_injective m e))
  have advance j (s : List (ZMod m)ˣ) (read : exps s = pref j) :
      ∃ next : List (ZMod m)ˣ, exps next = pref (j+1) ∧
        ∃ incl : cyclotomicFixedField K (next ++ gs) ≤ cyclotomicFixedField K (s ++ gs),
          letI : Algebra (cyclotomicFixedField K (next ++ gs)) (cyclotomicFixedField K (s ++ gs)) :=
            (IntermediateField.inclusion incl).toRingHom.toAlgebra
          finrank (cyclotomicFixedField K (next ++ gs)) (cyclotomicFixedField K (s ++ gs)) ≤ cap := by
    let L := cyclotomicFixedField K (s ++ gs)
    have update : pref (j+1) = fixedTowerAdvance m m.totient (exps gs) (exps s) := by
      rw [read]
      exact Function.iterate_succ_apply' _ _ _
    have append : exps s ++ exps gs = exps (s ++ gs) := (List.map_append ..).symm
    have contained : L ≤ cyclotomicFixedField K gs := by
      intro x hx
      have h := (mem_fixedField_iff_ambientAction root (s ++ gs) x).mp hx
      exact (mem_fixedField_iff_ambientAction root gs x).mpr fun u hu =>
        h u (List.mem_append_right s hu)
    have sm : DegreeSmooth (finrank ℚ L) cap :=
      smooth.of_dvd (IntermediateField.finrank_dvd_of_le_right contained)
    by_cases proper : 1 < finrank ℚ L
    · obtain ⟨g, encode, incl, _, bound, _⟩ := fixedTowerNext_edge_degree root (s ++ gs) sm proper
      refine ⟨g::s, ?_, incl, ?_⟩
      · rw [update, fixedTowerAdvance, append, encode]
        rfl
      · exact_mod_cast bound
    · have hpos : 0 < finrank ℚ L := finrank_pos
      have one : finrank ℚ L = 1 := by omega
      have len : (fixedIntegerRows m m.totient (exps (s ++ gs))).length = 1 := by
        rw [← dim]
        exact (fixedIntegerRows_length root (s ++ gs)).trans one
      have same : pref (j+1) = exps s := by
        rw [update, fixedTowerAdvance, append]
        simp [fixedTowerNext, len]
      let incl : L ≤ L := le_rfl
      letI : Algebra L L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
      have r : finrank L L = 1 := Module.finrank_self L
      exact ⟨s,same.symm,incl,r.trans_le capPos⟩
  have witness : ∀ j, ∃ s, exps s = pref j := by
    intro j
    induction j with
    | zero => exact ⟨[],rfl⟩
    | succ j ih =>
      obtain ⟨s,read⟩ := ih
      obtain ⟨t,read',_⟩ := advance j s read
      exact ⟨t,read'⟩
  choose seq read using witness
  have z : seq 0 = [] := injective (read 0)
  let F (j : ℕ) : IntermediateField ℚ K := cyclotomicFixedField K (seq j ++ gs)
  have edges (j : ℕ) : ∃ incl : F (j+1) ≤ F j,
      letI : Algebra (F (j+1)) (F j) := (IntermediateField.inclusion incl).toRingHom.toAlgebra
      finrank (F (j+1)) (F j) ≤ cap := by
    obtain ⟨t,ht,edge⟩ := advance j (seq j) (read j)
    have eq := injective (ht.trans (read (j+1)).symm)
    subst t
    exact edge
  have contained : ∀ j, F j ≤ cyclotomicFixedField K gs := by
    intro j
    induction j with
    | zero => simp [F,z]
    | succ j ih => exact (edges j).choose.trans ih
  have real (j : ℕ) : IsTotallyReal (F j) := by
    letI : Algebra (F j) (cyclotomicFixedField K gs) :=
      (IntermediateField.inclusion (contained j)).toRingHom.toAlgebra
    exact IsTotallyReal.of_algebra (F j) (cyclotomicFixedField K gs)
  obtain ⟨s,code,base⟩ := fixedTowerPrefix_reaches_rationals root gs
  rw [dim] at code
  have same := injective (code.trans (read (Nat.log 2 m)).symm)
  refine ⟨seq,read,z,real,?_,edges⟩
  change finrank ℚ (cyclotomicFixedField K (seq (Nat.log 2 m) ++ gs)) = 1
  rw [← same]
  exact base

theorem fixedTowerPrefix_fields {m cap : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    (smooth : TotientSmooth m cap) (capPos : 1 ≤ cap)
    [IsTotallyReal (cyclotomicFixedField K gs)] :
    ∃ seq : ℕ → List (ZMod m)ˣ,
      (∀ j, (seq j).map (fun g => g.val.val) = fixedTowerPrefix m m.totient j (gs.map fun g => g.val.val)) ∧
      seq 0 = [] ∧
      let F (j : ℕ) : IntermediateField ℚ K := cyclotomicFixedField K (seq j ++ gs)
      (∀ j, IsTotallyReal (F j)) ∧
      finrank ℚ (F (Nat.log 2 m)) = 1 ∧
      ∀ j, ∃ incl : F (j+1) ≤ F j,
        letI : Algebra (F (j+1)) (F j) := (IntermediateField.inclusion incl).toRingHom.toAlgebra
        finrank (F (j+1)) (F j) ≤ cap := by
  have ambient := finrank_mul_finrank ℚ (cyclotomicFixedField K gs) K
  rw [IsCyclotomicExtension.Rat.finrank m K] at ambient
  exact fixedTowerPrefix_fields_degree root gs
    (DegreeSmooth.of_dvd smooth ⟨_, ambient.symm⟩) capPos

end PrimeFiltration
