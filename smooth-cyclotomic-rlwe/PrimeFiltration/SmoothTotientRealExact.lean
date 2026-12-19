import PrimeFiltration.SmoothTotientRealAssembly

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField OneField

/-- Run an exact written solver in the computed pseudo-basis and return
the answer in the caller's integer basis. -/
noncomputable def smoothRealExact {N n r k : ℕ} {I : Interface} (D : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (X : Fin k → Fin r → Fin N → ℚ)
    (G : Matrix (Fin r) (Fin r) (Fin N → ℚ))
    (exactSolve : WrittenLattice n r → Alg I (List (List (List ℤ)))) :
    Alg I (List (List (Fin k → ℤ))) :=
  let R := smoothRealInput D T X G
  let A := realRecodeReadoutMatrix T R.1 (fun j i => pinv D *ᵥ X j i) R.2
  (exactSolve R.2).bind fun out => Alg.step [] (realRecodeReadout A out)

theorem smoothRealExact_abides {N n r k : ℕ} {I : Interface} {K F : Type}
    [Field K] [NumberField K] [Field F] [NumberField F] [IsTotallyReal F]
    (e : Basis (Fin N) ℚ K) (embed : F →ₐ[ℚ] K)
    (b : Basis (Fin n) ℤ (𝓞 F)) (D : Matrix (Fin N) (Fin n) ℚ)
    (columns : ∀ j, D.col j = e.equivFun (embed (b j : F)))
    (T : Fin n → Fin n → Fin n → ℚ)
    (hT : IsMultiplicationTable (b.localizationLocalization ℚ (nonZeroDivisors ℤ) F) T)
    (U : HermitianLattice F (Fin r)) [U.Full]
    (a : Basis (Fin k) ℤ (U.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) F) (metricOver : U.metric.Over G)
    (ans : AllowedAnswers I) (ok : I.Query → Prop)
    (exactSolve : WrittenLattice n r → Alg I (List (List (List ℤ)))) :
    let θ := b.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    let X := fun j t => e.equivFun (embed ((a j).val t))
    let W := G.map (fun v : F => e.equivFun (embed v))
    (∀ (V : LatData F (Fin r)) (v : WrittenLattice n r), IsEncodingOf θ v V.lat →
      (exactSolve v).Abides ans ok (IsFiltrationOver θ v V.lat)) →
    (smoothRealExact D T X W exactSolve).Abides ans ok
      (fun out => ∃ chain : List {V : U.Saturated // U.IsTerm V},
        chain.Pairwise (· < ·) ∧ (∀ V, V ∈ chain) ∧
        List.Forall₂ (fun rows (V : {W : U.Saturated // U.IsTerm W}) => ∀ z,
          z ∈ Submodule.span ℤ {t | t ∈ rows} ↔ (a.equivFun.symm z).val ∈ V.val.val) out chain) := by
  intro θ X W spec
  let R := smoothRealInput D T X W
  obtain ⟨⟨inj,V,eq,enc⟩, _,coordinates⟩ := smoothRealInput_spec e embed b D columns T hT U a G metricOver
  refine (spec V R.2 enc).bind fun out cert => Alg.Abides.step ?_
  rw [eq] at enc cert
  exact realRecodeReadout_correct hT U a _ coordinates R.1 inj R.2 enc out cert


/-- Composing the pseudo-basis change and coordinate readout adds
polynomial work and space to the supplied exact solver. -/
theorem smoothRealExact_feas {Γ : Ctx} {N n r k : Γ.ι → ℕ}
    {I : Γ.ι → Interface} [∀ i, InterfaceCode (I i)]
    {D : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Fin (k i) → Fin (r i) → Fin (N i) → ℚ}
    {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (N i) → ℚ)}
    (hN : PolyU Γ N) (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k)
    (hD : Poly Γ D) (hT : Poly Γ T) (hX : Poly Γ X) (hG : Poly Γ G)
    (injective : ∀ i j, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows
      (Submodule.span ℤ (Set.range fun l a => pinv (D i) *ᵥ X i l a)) j)))
    (ans : ∀ i, AllowedAnswers (I i))
    (exactSolve : ∀ i, WrittenLattice (n i) (r i) → Alg (I i) (List (List (List ℤ))))
    (solve : Feas Γ ans fun i => exactSolve i (smoothRealInput (D i) (T i) (X i) (G i)).2) :
    Feas Γ ans fun i => smoothRealExact (D i) (T i) (X i) (G i) (exactSolve i) := by
  let R i := smoothRealInput (D i) (T i) (X i) (G i)
  have recode := smoothRealInput_poly hN hn hr hk hD hT hX hG injective
  let flat i := fun j a => pinv (D i) *ᵥ X i j a
  have proj := Poly.pinv (QL.Poly.const (1 : ℚ)) (PolyEnum.fin hn) hD (hκ := PolyEnum.fin hN)
  have hf : Poly Γ flat := by
    apply Poly.lam (PolyEnum.fin hk)
    apply Poly.lam (PolyEnum.fin hr.weaken)
    exact Poly.mulVec (QL.Poly.const (1 : ℚ)) proj.weaken.weaken
      ((hX.weaken.weaken.app Poly.var.weaken).app Poly.var)
  have matrix := realRecodeReadoutMatrix_poly hn hr hk hT recode.fst hf recode.snd
  exact solve.bind (Feas.step [] (realRecodeReadout_poly (hr.un_mul hn).weaken matrix.weaken Poly.var))

end PrimeFiltration
