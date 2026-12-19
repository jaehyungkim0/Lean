import PrimeFiltration.SmoothTotientWrittenTower

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Matrix Module NumberField OneField

/-- Prepare the coordinates, arithmetic and inclusion at two adjacent stages
of the written tower. -/
noncomputable def writtenTowerTables (m j : ℕ) [NeZero m] (gs : List ℕ) :=
  let low := writtenTowerExponents m j gs
  let up := writtenTowerExponents m (j+1) gs
  let data := shortFieldStage m m.totient low
  let into := subfieldInclusion data.1 (shortFieldStage m m.totient up).1
  (data, into)

theorem writtenTowerTables_poly {Γ : Ctx} {m j : Γ.ι → ℕ}
    [∀ i, NeZero (m i)] {gs : Γ.ι → List ℕ}
    (hm : PolyU Γ m) (hj : Poly Γ j) (hg : Poly Γ gs) :
    Poly Γ fun i => writtenTowerTables (m i) (j i) (gs i) := by
  have low := writtenTowerExponents_poly hm hj hg
  have up := writtenTowerExponents_poly hm hj.nat_succ hg
  have n := Poly.un_totient hm
  have A := shortFieldStage_poly hm n low
  have B := shortFieldStage_poly hm n up
  have dl := (shortFieldRows_poly hm n low).enum_of_fun.enumCard
  have du := (shortFieldRows_poly hm n up).enum_of_fun.enumCard
  have hd : PolyU Γ fun i => shortFieldDimension (m i) (m i).totient
      (writtenTowerExponents (m i) (j i) (gs i)) := by
    simpa only [Enumeration.card_eq, Fintype.card_fin] using dl
  have hu : PolyU Γ fun i => shortFieldDimension (m i) (m i).totient
      (writtenTowerExponents (m i) (j i+1) (gs i)) := by
    simpa only [Enumeration.card_eq, Fintype.card_fin] using du
  exact A.mk (subfieldInclusion_poly n hd hu A.fst B.fst)

set_option maxHeartbeats 2300000 in
theorem writtenTowerTables_spec {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List ℕ)
    (gens : ℕ → List (ZMod m)ˣ)
    (read : ∀ j, (gens j).map (fun g => g.val.val) = writtenTowerExponents m j gs)
    (incl : ∀ j, cyclotomicFixedField K (gens j) ≤ cyclotomicFixedField K (gens (j+1))) :
    let F j := cyclotomicFixedField K (gens j)
    let d j := shortFieldDimension m m.totient (writtenTowerExponents m j gs)
    let data j := writtenTowerTables m j gs
    let ambient := (root.powerBasis ℚ).basis.reindex
      (finCongr ((root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)))
    ∃ B : ∀ j, Basis (Fin (d j)) ℤ (𝓞 (F j)),
      let θ j := (B j).localizationLocalization ℚ (nonZeroDivisors ℤ) (F j)
      (∀ j, d j = finrank ℚ (F j)) ∧ (∀ j, d j ≤ m) ∧
      (∀ j k, (data j).1.1.col k = ambient.equivFun ((B j k : F j) : K)) ∧
      (∀ j k (v : Place (F j)), |v (θ j k)| ≤ m) ∧
      (∀ j, IsMultiplicationTable (θ j) (data j).1.2.1) ∧
      (∀ j, (θ j).equivFun.symm (data j).1.2.2 = 1) ∧
      (∀ j i k, (data j).2 i k = (θ (j+1)).repr (IntermediateField.inclusion (incl j) (θ j k)) i) := by
  intro F d data ambient
  let N := (root.powerBasis ℚ).dim
  have eq : N = m.totient := (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)
  have stage (j : ℕ) : ∃ C : Basis (Fin (d j)) ℤ (𝓞 (F j)),
      let c := C.localizationLocalization ℚ (nonZeroDivisors ℤ) (F j)
      (∀ k, (data j).1.1.col k = ambient.equivFun ((C k : F j) : K)) ∧
      (∀ k (w : InfinitePlace (F j)), w (c k) ≤ m) ∧
      IsMultiplicationTable c (data j).1.2.1 ∧ c.equivFun.symm (data j).1.2.2 = 1 ∧
      d j = finrank ℚ (F j) ∧ d j ≤ m := by
    let b := (root.powerBasis ℚ).basis
    have stage' (dim : ℕ) (size : N = dim) (code : List ℕ)
        (wrote : (gens j).map (fun g => g.val.val) = code) :
        let d' := shortFieldDimension m dim code
        let data' := shortFieldStage m dim code
        ∃ C : Basis (Fin d') ℤ (𝓞 (F j)),
          let c := C.localizationLocalization ℚ (nonZeroDivisors ℤ) (F j)
          (∀ k, data'.1.col k = (b.reindex (finCongr size)).equivFun ((C k : F j) : K)) ∧
          (∀ k (w : InfinitePlace (F j)), w (c k) ≤ m) ∧
          IsMultiplicationTable c data'.2.1 ∧ c.equivFun.symm data'.2.2 = 1 ∧
          d' = finrank ℚ (F j) ∧ d' ≤ m := by
      subst dim
      subst code
      simpa only [finCongr_refl, Basis.reindex_refl] using shortFieldStage_spec root (gens j)
    exact stage' m.totient eq _ (read j)
  choose B prop using stage
  let θ j := (B j).localizationLocalization ℚ (nonZeroDivisors ℤ) (F j)
  have coord (j : ℕ) (k : Fin (d j)) : (data j).1.1.col k = ambient.equivFun ((θ j k : F j) : K) := by
    rw [show θ j k = (B j k : F j) from Basis.localizationLocalization_apply ..]
    exact (prop j).1 k
  refine ⟨B,fun j => (prop j).2.2.2.2.1, fun j => (prop j).2.2.2.2.2,
    fun j => (prop j).1,?_,fun j => (prop j).2.2.1,fun j => (prop j).2.2.2.1,?_⟩
  · intro j k v
    let w := InfinitePlace.mk (Complex.ofRealHom.comp v)
    have e : w (θ j k) = |v (θ j k)| := Complex.norm_real _
    exact e ▸ (prop j).2.1 k w
  · intro j i k
    have X := subfieldInclusion_spec (incl j) ambient (θ j) (θ (j+1)) (coord j) (coord (j+1)) k
    exact congrFun X i

end PrimeFiltration
