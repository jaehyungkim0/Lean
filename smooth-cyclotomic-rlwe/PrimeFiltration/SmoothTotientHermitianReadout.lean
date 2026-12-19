import PrimeFiltration.SmoothTotientHermitianPreprocess
import PrimeFiltration.SmoothTotientBlockBasisCorrect

namespace PrimeFiltration

open QL QL.P01 NumberField Module Matrix

/-- Convert the real solver's three nested output lists back to lists in the original caller's basis. -/
noncomputable def hermitianReadout (k : ℕ) (matrix : List (List ℤ)) (out : List (List (List ℤ))) :=
  let D := matrix.length
  let A : Matrix (Fin D) (Fin k) ℤ := of fun i j => (matrix.get i).getD j.val 0
  out.map fun rows => (descentRows A (rows.map fun row (i : Fin D) => row.getD i.val 0)).map List.ofFn

theorem hermitianReadout_poly {Γ : Ctx} {k : Γ.ι → ℕ} {mat : Γ.ι → List (List ℤ)}
    {out : Γ.ι → List (List (List ℤ))} (hk : PolyU Γ k) (hm : Poly Γ mat) (ho : Poly Γ out) :
    Poly Γ fun i => hermitianReadout (k i) (mat i) (out i) := by
  let D := hm.un_length
  let ed := PolyEnum.fin D
  let ek := PolyEnum.fin hk
  have A : Poly Γ fun i => of fun j (a : Fin (k i)) => ((mat i).get j).getD a.val 0 := by
    apply Poly.lam ed
    apply Poly.lam ek.weaken
    exact (hm.weaken.weaken.list_get_apply Poly.var.weaken).list_getD Poly.var.fin_val (QL.Poly.const 0)
  have input : Poly Γ fun i => (out i).map fun rows => rows.map fun row (j : Fin (mat i).length) => row.getD j.val 0 := by
    apply ho.list_map
    apply Poly.var.list_map
    apply Poly.lam ed.weaken.weaken
    exact Poly.var.weaken.list_getD Poly.var.fin_val (QL.Poly.const 0)
  let chains := descentRows_chain_poly hk D A input
  have write : Poly Γ fun i => (((out i).map fun rows => rows.map fun row (j : Fin (mat i).length) =>
      row.getD j.val 0).map (descentRows (of fun j (a : Fin (k i)) => ((mat i).get j).getD a.val 0))).map
      fun rows => rows.map List.ofFn := by
    apply chains.list_map
    apply Poly.var.list_map
    exact Poly.var.ofFn_fun
  simpa only [List.map_map,Function.comp_def,hermitianReadout] using write

theorem hermitianReadout_ofFn {k D : ℕ} (A : Matrix (Fin D) (Fin k) ℤ) (out : List (List (Fin D → ℤ))) :
    hermitianReadout k (List.ofFn fun i => List.ofFn (A i)) (out.map fun rows => rows.map List.ofFn) =
      out.map fun rows => (descentRows A rows).map List.ofFn := by
  unfold hermitianReadout
  generalize eq : (List.ofFn fun i => List.ofFn (A i)) = mat
  have size : mat.length = D := eq ▸ List.length_ofFn
  subst D
  have back : (of fun i (j : Fin k) => (mat.get i).getD j.val 0) = A := by
    ext i j
    have h := congrArg (fun l : List (List ℤ) => (l.getD i.val []).getD j.val 0) eq.symm
    simpa using h
  dsimp only
  rw [back,List.map_map]
  apply List.map_congr_left
  intro rows _
  change (descentRows A ((rows.map List.ofFn).map (fun l i => l.getD i.val 0))).map List.ofFn = _
  have inv : (fun (l : List ℤ) (i : Fin mat.length) => l.getD i.val 0) ∘ List.ofFn = id := by
    funext z i
    simp
  rw [List.map_map,inv,List.map_id]

set_option maxHeartbeats 2400000 in
/-- For the computed block basis and inclusion, every complete certified real
answer decodes to a complete canonical filtration in the caller's integer basis. -/
theorem hermitianBlockReduction_correct {M r k d : ℕ} [NeZero M] {F L K : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [IsCMField L] [Algebra F L] [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {M} ℚ K] {ξ : K} (root : IsPrimitiveRoot ξ M)
    (f : L →ₐ[ℚ] K) {u : L} (hu : u^2 = -1) (U : HermitianLattice F (Fin r) ℂ)
    (b : Basis (Fin k) ℤ (U.carrierModule.restrictScalars ℤ)) (c : Basis (Fin d) ℤ (𝓞 L))
    (G : Matrix (Fin r) (Fin r) L) (gramOver : ∀ w, (U.extend L).metric.gram w = G.map w) :
    let e := (root.powerBasis ℚ).basis
    let C := fun i => e.equivFun (f (c i : L))
    let data := fun j t => e.equivFun (f (algebraMap F L ((b j).val t)))
    let rows := blockCarrierGenerators M (e.equivFun (f u)) C data
    let D := finrank ℤ (Submodule.span ℤ {y | y ∈ rows})
    let result := blockBasisData M (e.equivFun (f u)) (e.equivFun 1) C data
    let R := cmRealLattice hu (U.extend L) G gramOver
    ∃ v : Basis (Fin D) ℤ (R.carrierModule.restrictScalars ℤ),
      result.1 = List.ofFn (fun j => qcoord.symm (blockCoordinates e f (v j))) ∧
      ∀ (out : List (List (Fin D → ℤ))) (chain : List {W : R.Saturated // R.IsTerm W}),
        chain.Pairwise (· < ·) → (∀ W, W ∈ chain) →
        List.Forall₂ (fun term (W : {V : R.Saturated // R.IsTerm V}) => ∀ z,
          z ∈ Submodule.span ℤ {t | t ∈ term} ↔ (v.equivFun.symm z).val ∈ W.val.val) out chain →
        IsFiltrationInBasis U b (hermitianReadout k result.2 (out.map fun term => term.map List.ofFn)) := by
  intro e C data rows D result R
  obtain ⟨v,write,mat,act⟩ := blockBasisData_correct root f hu U.carrierModule b c
  refine ⟨v,write,fun out chain ord all rep => ?_⟩
  rw [mat,hermitianReadout_ofFn]
  apply hermitianChainReadout hu U G gramOver b _ out chain ord all
  apply rep.imp
  intro term W h z
  exact (h _).trans (iff_of_eq (congrArg (fun x => x ∈ W.val.val) (act z)))

end PrimeFiltration
