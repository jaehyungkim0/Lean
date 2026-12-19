import PrimeFiltration.SmoothTotientRealExact
import PrimeFiltration.SmoothTotientBlockReindex

namespace PrimeFiltration

open QL QL.P01 QL.Approx Matrix Module NumberField OneField

/-- Run the real solver on the computed block carrier and descend its
answer through the computed integer inclusion. -/
noncomputable def hermitianBlockExact {M N n r k d : ℕ} [NeZero M] {I : Interface}
    (u one : Fin N → ℚ) (C : Fin d → Fin N → ℚ) (X : Fin k → Fin r → Fin N → ℚ)
    (G : Matrix (Fin r) (Fin r) (Fin N → ℚ)) (columns : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ)
    (exactSolve : WrittenLattice n (r+r) → Alg I (List (List (List ℤ)))) :
    Alg I (List (List (List ℤ))) :=
  let rows := blockCarrierGenerators M u C X
  let size := finrank ℤ (Submodule.span ℤ {v | v ∈ rows})
  let data := blockBasisData M u one C X
  let x (j : Fin size) := data.1.getD j.val 0
  let gram := (ambientBlockGram M u G).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  (smoothRealExact columns T x gram exactSolve).bind fun out =>
    Alg.step [] (hermitianReadout k data.2 (out.map fun term => term.map List.ofFn))

set_option maxHeartbeats 3800000 in
theorem hermitianBlockExact_abides
    {M n r k d : ℕ} [NeZero M] {F L K : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [IsCMField L] [Algebra F L] [Field K] [NumberField K] [IsCMField K]
    [IsCyclotomicExtension {M} ℚ K] {ξ : K} (root : IsPrimitiveRoot ξ M)
    (f : L →ₐ[ℚ] K) {u : L} (hu : u^2 = -1) (U : HermitianLattice F (Fin r) ℂ) [U.Full]
    (b : Basis (Fin k) ℤ (U.carrierModule.restrictScalars ℤ)) (c : Basis (Fin d) ℤ (𝓞 L))
    (G : Matrix (Fin r) (Fin r) L) (gramOver : ∀ w, (U.extend L).metric.gram w = G.map w)
    (a : Basis (Fin n) ℤ (𝓞 (maximalRealSubfield L)))
    (columns : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℚ)
    (cols : ∀ j, columns.col j = (root.powerBasis ℚ).basis.equivFun (f ((a j : maximalRealSubfield L) : L)))
    (T : Fin n → Fin n → Fin n → ℚ)
    (hT : IsMultiplicationTable (a.localizationLocalization ℚ (nonZeroDivisors ℤ) (maximalRealSubfield L)) T)
    {I : Interface} (ans : AllowedAnswers I) (ok : I.Query → Prop)
    (exactSolve : WrittenLattice n (r+r) → Alg I (List (List (List ℤ)))) :
    let E := maximalRealSubfield L
    let θ := a.localizationLocalization ℚ (nonZeroDivisors ℤ) E
    let e := (root.powerBasis ℚ).basis
    (∀ (V : LatData E (Fin (r+r))) (v : WrittenLattice n (r+r)), IsEncodingOf θ v V.lat →
      (exactSolve v).Abides ans ok (IsFiltrationOver θ v V.lat)) →
    (hermitianBlockExact (M := M)
      (e.equivFun (f u)) (e.equivFun 1)
      (fun i => e.equivFun (f (c i : L)))
      (fun j t => e.equivFun (f (algebraMap F L ((b j).val t))))
      (G.map fun v => e.equivFun (f v)) columns T exactSolve).Abides ans ok (IsFiltrationInBasis U b) := by
  intro E θ e spec
  let R := cmRealLattice hu (U.extend L) G gramOver
  let i : Fin r ⊕ Fin r ≃ Fin (r+r) := finSumFinEquiv
  let H := R.reindex i
  let embed := f.comp (IsScalarTower.toAlgHom ℚ E L)
  obtain ⟨v, basis, finish⟩ := hermitianBlockReduction_correct root f hu U b c G gramOver
  let : R.Full := cmRealLattice_full hu (U.extend L) G gramOver
  let : H.Full := inferInstanceAs (R.reindex i).Full
  let v' := blockReindexBasis R i v
  let D := (cmBlockGram u G).submatrix i.symm i.symm
  have metric : H.metric.Over D := by
    intro w
    rfl
  have solver := smoothRealExact_abides e embed a columns cols T hT H v' D metric ans ok exactSolve spec
  have carrier : ∀ j, (List.ofFn fun j => qcoord.symm (blockCoordinates e f (v j))).getD j.val 0 =
      fun t => e.equivFun (embed ((v' j).val t)) := by
    intro j
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
    funext t
    rw [blockReindexBasis_apply]
    change qcoord.symm (qcoord (fun t : Fin (r+r) => e.equivFun (embed ((v j).val (i.symm t))))) t = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  unfold hermitianBlockExact
  dsimp only
  rw [ambientBlockGram_correct root f u G]
  have blockGram : ((cmBlockGram u G).map (fun x => e.equivFun (f (x : L)))).submatrix i.symm i.symm =
      D.map (fun x => e.equivFun (embed x)) := rfl
  rw [blockGram]
  have coordinates := funext fun j => (congrArg (fun l => l.getD j.val 0) basis).trans (carrier j)
  rw [coordinates]
  refine solver.bind fun out certified => ?_
  apply Alg.Abides.step
  obtain ⟨flat, ordered, complete, rep⟩ := certified
  obtain ⟨chain, ordered', complete', rep'⟩ := blockReindexChain R i v out flat ordered complete rep
  exact finish out chain ordered' complete' rep'


/-- The block input and the integer descent add polynomial work and
space around feasibility of the real exact solver. -/
theorem hermitianBlockExact_feas {Γ : Ctx} {M N n r k d : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {I : Γ.ι → Interface} [∀ i, InterfaceCode (I i)]
    {u one : ∀ i, Fin (N i) → ℚ} {C : ∀ i, Fin (d i) → Fin (N i) → ℚ}
    {X : ∀ i, Fin (k i) → Fin (r i) → Fin (N i) → ℚ}
    {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (N i) → ℚ)}
    {D : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hM : PolyU Γ M) (hN : PolyU Γ N) (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k)
    (hu : Poly Γ u) (ho : Poly Γ one) (hC : Poly Γ C) (hX : Poly Γ X)
    (hG : Poly Γ G) (hD : Poly Γ D) (hT : Poly Γ T)
    (ans : ∀ i, AllowedAnswers (I i))
    (exactSolve : ∀ i, WrittenLattice (n i) (r i+r i) → Alg (I i) (List (List (List ℤ)))) :
    let rows i := blockCarrierGenerators (M i) (u i) (C i) (X i)
    let size i := finrank ℤ (Submodule.span ℤ {v | v ∈ rows i})
    let data i := blockBasisData (M i) (u i) (one i) (C i) (X i)
    let input (i) (j : Fin (size i)) := (data i).1.getD j.val 0
    let gram i := (ambientBlockGram (M i) (u i) (G i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    (∀ i j, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows
      (Submodule.span ℤ (Set.range fun l a => pinv (D i) *ᵥ input i l a)) j))) →
    Feas Γ ans (fun i => exactSolve i (smoothRealInput (D i) (T i) (input i) (gram i)).2) →
    Feas Γ ans (fun i => hermitianBlockExact (M := M i) (u i) (one i) (C i) (X i) (G i) (D i) (T i) (exactSolve i)) := by
  intro rows size data input gram inj feasible
  let hr' := hr.un_add hr
  have written : Poly Γ data := blockBasisData_poly hM hN hr hu ho hC hX
  have hs : PolyU Γ size := by
    apply (written.fst.un_length).congr
    intro i
    exact congrArg UnaryNumber.mk (show (data i).1.length = size i from List.length_ofFn)
  have inp : Poly Γ input := by
    apply Poly.lam (PolyEnum.fin hs)
    let Δ := Γ.all fun i => Fin (size i)
    have zero : Poly Δ (fun i => (0 : Fin (r i.1+r i.1) → Fin (N i.1) → ℚ)) :=
      Poly.pi_zero (PolyEnum.fin hr').weaken
      (Poly.pi_zero (PolyEnum.fin hN).weaken (QL.Poly.const (0 : ℚ)))
    exact written.fst.weaken.list_getD Poly.var.fin_val zero
  have sm := ambientBlockGram_poly hM hN hr hu hG
  have sub : Poly (Γ.all fun i => Fin (r i+r i)) (fun i => finSumFinEquiv.symm i.2.1) :=
    hr.toPoly.weaken.fin_sumEquiv_symm Poly.var
  have hg : Poly Γ gram := Poly.submatrix (e := fun _ => ⇑finSumFinEquiv.symm)
    (e' := fun _ => ⇑finSumFinEquiv.symm) (PolyEnum.fin hr') (PolyEnum.fin hr') sm sub sub
  have work := smoothRealExact_feas hN hn hr' hs hD hT inp hg inj ans exactSolve feasible
  refine work.bind (Feas.step [] (hermitianReadout_poly hk.weaken written.snd.weaken ?_))
  exact Poly.var.list_map (Poly.var.list_map Poly.var.ofFn_fun)

end PrimeFiltration
