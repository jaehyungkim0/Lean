import PrimeFiltration.SmoothTotientTowerTables

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Matrix Module NumberField OneField

/-- The dimension and entries used by the recursive plane solver, with each
positive field dimension written as a successor. -/
noncomputable abbrev writtenTowerDimension (m j : ℕ) [NeZero m] (gs : List ℕ) :=
  shortFieldDimension m m.totient (writtenTowerExponents m j gs)

set_option maxHeartbeats 3300000 in
theorem writtenTowerTables_solver {m cap : ℕ} [NeZero m] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (hm : 2 < m) (gs : List ℕ)
    (gens : ℕ → List (ZMod m)ˣ)
    (read : ∀ j, (gens j).map (fun g => g.val.val) = writtenTowerExponents m j gs)
    [∀ j, IsTotallyReal (cyclotomicFixedField K (gens j))]
    (incl : ∀ j, cyclotomicFixedField K (gens j) ≤ cyclotomicFixedField K (gens (j+1)))
    (step : ∀ j, letI : Algebra (cyclotomicFixedField K (gens j)) (cyclotomicFixedField K (gens (j+1))) :=
      (IntermediateField.inclusion (incl j)).toRingHom.toAlgebra
      finrank (cyclotomicFixedField K (gens j)) (cyclotomicFixedField K (gens (j+1))) ≤ cap)
    (bottom : finrank ℚ (cyclotomicFixedField K (gens 0)) = 1)
    (ans : AllowedAnswers SamplingAndCoins) :
    let F j := cyclotomicFixedField K (gens j)
    let d j := writtenTowerDimension m j gs
    let n j := d j - 1
    let data j := writtenTowerTables m j gs
    ∃ (size : ∀ j, n j+1 = d j)
      (B : ∀ j, Basis (Fin (n j+1)) ℤ (𝓞 (F j))),
      let θ j := (B j).localizationLocalization ℚ (nonZeroDivisors ℤ) (F j)
      let T j i k l := (data j).1.2.1 (Fin.cast (size j) i) (Fin.cast (size j) k) (Fin.cast (size j) l)
      let e j i k := (data j).2 (Fin.cast (size (j+1)) i) (Fin.cast (size j) k)
      let unit j i := (data j).1.2.2 (Fin.cast (size j) i)
      let dim := (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)
      let D j : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n j+1)) ℚ :=
        fun i k => (data j).1.1 (Fin.cast dim i) (Fin.cast (size j) k)
      (∀ j i, (D j).col i = (root.powerBasis ℚ).basis.equivFun ((B j i : F j) : K)) ∧
      (∀ j (v : Place (F j)) i, |v (θ j i)| ≤ m) ∧
      (∀ j, IsMultiplicationTable (θ j) (T j)) ∧
      (∀ j, (θ j).equivFun.symm (unit j) = 1) ∧
      (∀ j i k, e j i k = (θ (j+1)).repr (IntermediateField.inclusion (incl j) (θ j k)) i) ∧
      ∀ j q, ((smoothTowerProgram (p := m) (cap := cap) (θ := θ) T unit e D).run j q).Sure
        ans (smoothPlaneCorrect (θ j) q) := by
  intro F d n data
  obtain ⟨C,rank,degree,columns,short,products,units,edges⟩ := writtenTowerTables_spec root gs gens read incl
  have sz (j : ℕ) : n j+1 = d j := by
    have h : 0 < d j := by
      change 0 < writtenTowerDimension m j gs
      rw [show writtenTowerDimension m j gs = finrank ℚ (F j) from rank j]
      exact finrank_pos
    dsimp only [n]
    omega
  let B j := (C j).reindex (finCongr (sz j).symm)
  refine ⟨sz,B,?_⟩
  intro θ T e unit dim D
  let c j := (C j).localizationLocalization ℚ (nonZeroDivisors ℤ) (F j)
  have basis (j : ℕ) (i : Fin (n j+1)) : (B j i : F j) = θ j i :=
    (Basis.localizationLocalization_apply ..).symm
  have reindex (j : ℕ) : θ j = (c j).reindex (finCongr (sz j).symm) := by
    ext i
    rw [← basis]
    simp only [B, c, Basis.reindex_apply, Basis.localizationLocalization_apply]
    rfl
  have lookup (j : ℕ) (i : Fin (n j+1)) : θ j i = c j (Fin.cast (sz j) i) := by
    rw [reindex, Basis.reindex_apply]
    rfl
  have decode (j : ℕ) (x : F j) (i : Fin (n j+1)) :
      (θ j).repr x i = (c j).repr x (Fin.cast (sz j) i) := by
    rw [reindex, Basis.repr_reindex_apply]
    rfl
  have cols (j : ℕ) (k : Fin (n j+1)) :
      (D j).col k = (root.powerBasis ℚ).basis.equivFun ((B j k : F j) : K) := by
    funext i
    have h := congrFun (columns j (Fin.cast (sz j) k)) (Fin.cast dim i)
    change (data j).1.1 (Fin.cast dim i) (Fin.cast (sz j) k) = _
    simpa only [data, Matrix.col_apply, B, Basis.reindex_apply, Basis.equivFun_apply, Basis.repr_reindex_apply,
      finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self] using h
  have small (j : ℕ) (v : Place (F j)) (i : Fin (n j+1)) : |v (θ j i)| ≤ (m : ℝ) := by
    rw [lookup]
    exact short j _ v
  have mul (j : ℕ) : IsMultiplicationTable (θ j) (T j) := by
    intro i k l
    rw [lookup,lookup,decode]
    exact products j _ _ _
  have one (j : ℕ) : (θ j).equivFun.symm (unit j) = 1 := by
    apply (θ j).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext i
    change (unit j) i = (θ j).repr 1 i
    rw [decode]
    exact congrFun ((c j).equivFun.apply_symm_apply (data j).1.2.2 |>.symm.trans
      (congrArg (c j).equivFun (units j))) (Fin.cast (sz j) i)
  have hE (j : ℕ) (i : Fin (n (j+1)+1)) (k : Fin (n j+1)) :
      e j i k = (θ (j+1)).repr (IntermediateField.inclusion (incl j) (θ j k)) i := by
    rw [lookup, decode]
    exact edges j _ _
  let place (j : ℕ) : Place (F j) := Classical.choice inferInstance
  exact ⟨cols,small,mul,one,hE,smoothTowerProgram_sure (θ := θ) ans root hm incl step bottom B basis
    small (fun j => (sz j).trans_le (degree j)) cols mul one hE place⟩

end PrimeFiltration
