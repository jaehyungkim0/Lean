import PrimeFiltration.SmoothTotientBlockCarrierSetup

namespace PrimeFiltration

open QL NumberField Module Matrix

/-- Real basis vectors and the integer inclusion of the caller's basis in the real carrier. -/
noncomputable def blockBasisData {n r d k : ℕ} (M : ℕ) [NeZero M] (u one : Fin n → ℚ)
    (C : Fin d → Fin n → ℚ) (X : Fin k → Fin r → Fin n → ℚ) :=
  let rows := blockCarrierGenerators M u C X
  let b := carrierRows rows
  let cols := carrierInclusion rows (fun j => blockCarrierRow M u one (X j))
  (List.ofFn (fun j => (qcoord (V := Fin (r+r) → Fin n → ℚ)).symm (b j)),
    List.ofFn fun i => List.ofFn (cols i))

theorem blockBasisData_poly {Γ : Ctx} {M n r d k : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {u one : ∀ i, Fin (n i) → ℚ} {C : ∀ i, Fin (d i) → Fin (n i) → ℚ}
    {X : ∀ i, Fin (k i) → Fin (r i) → Fin (n i) → ℚ} (hM : PolyU Γ M)
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hu : Poly Γ u) (ho : Poly Γ one) (hC : Poly Γ C) (hX : Poly Γ X) :
    Poly Γ fun i => blockBasisData (M i) (u i) (one i) (C i) (X i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin (hr.un_add hr)
  have zero : Poly Γ fun i => (0 : Fin (r i+r i) → Fin (n i) → ℚ) :=
    Poly.pi_zero er (Poly.pi_zero en (QL.Poly.const 0))
  have dim : PolyU Γ fun i => QCoord.dim (Fin (r i+r i) → Fin (n i) → ℚ) :=
    PolyEnum.un zero.enum_dim
  let rows := blockCarrierGenerators_poly hM hn hu hC hX
  let basis := carrierRows_poly dim rows
  have orig : Poly Γ (fun i j => blockCarrierRow (M i) (u i) (one i) (X i j)) := Poly.lam hX.enum_of_fun (blockCarrierRow_poly hM.weaken hn.weaken hu.weaken ho.weaken (hX.weaken.app Poly.var))
  let cols := carrierInclusion_poly dim rows orig
  apply QL.Poly.mk
  · apply Poly.ofFn_fun
    apply Poly.lam basis.enum_of_fun
    exact zero.weaken.qcoord_symm (basis.weaken.app Poly.var)
  · apply Poly.ofFn_fun
    apply Poly.lam cols.enum_of_fun
    exact (cols.weaken.app Poly.var).ofFn_fun

noncomputable def hermitianBlockInputDims {r k n : ℕ} (m M N : ℕ) [NeZero m] [NeZero M] (gs : List ℕ)
    (X : Fin k → Fin r → Fin n → ℚ) (G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    SmoothTotientInput × List (List ℤ) :=
  let (hs,rs) := hermitianFieldData m M gs
  let C := integerBasisColumns (fixedIntegerRows M N hs)
  let A := conductorMatrix M N n (M/m)
  let u := reducedPower M N (M/4)
  let (basis,cols) := blockBasisData M u (reducedPower M N 0) C.col (fun j a => A *ᵥ X j a)
  let gram := (ambientBlockGram M u (G.map (fun x => A *ᵥ x))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  ((M,rs,r+r,basis.map (fun y => List.ofFn fun j => List.ofFn (y j)),
    List.ofFn fun i => List.ofFn fun j => List.ofFn (gram i j)),cols)

/-- Assemble the real solver input and its integer descent matrix from typed power coordinates. -/
noncomputable def hermitianBlockInput {r k : ℕ} (m M : ℕ) [NeZero m] [NeZero M] (gs : List ℕ)
    (X : Fin k → Fin r → Fin m.totient → ℚ) (G : Matrix (Fin r) (Fin r) (Fin m.totient → ℚ)) :
    SmoothTotientInput × List (List ℤ) :=
  hermitianBlockInputDims m M M.totient gs X G

theorem hermitianBlockInput_poly {Γ : Ctx} {m M r k : Γ.ι → ℕ} [∀ i, NeZero (m i)] [∀ i, NeZero (M i)]
    {gs : Γ.ι → List ℕ} {X : ∀ i, Fin (k i) → Fin (r i) → Fin ((m i).totient) → ℚ}
    {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin ((m i).totient) → ℚ)}
    (hm : PolyU Γ m) (hM : PolyU Γ M) (hr : PolyU Γ r) (hg : Poly Γ gs) (hX : Poly Γ X) (hG : Poly Γ G) :
    Poly Γ fun i => hermitianBlockInput (m i) (M i) (gs i) (X i) (G i) := by
  let N := Poly.un_totient hM
  let A := conductorMatrix_poly hM N (Poly.un_totient hm) (hM.toPoly.nat_div hm.toPoly)
  let data := hermitianFieldData_poly hm hM hg
  let C := integerBasisColumns_poly N (fixedIntegerRows_poly hM N data.fst)
  let u := reducedPower_poly hM N (hM.toPoly.nat_div (QL.Poly.const 4))
  let one := reducedPower_poly hM N (QL.Poly.const 0)
  let er := PolyEnum.fin hr
  let eb := PolyEnum.fin (hr.un_add hr)
  have lift {k' : Γ.ι → ℕ} {Y : ∀ i, Fin (k' i) → Fin (r i) → Fin ((m i).totient) → ℚ}
      (hY : Poly Γ Y) : Poly Γ fun i j a => conductorMatrix (M i) (M i).totient (m i).totient (M i/m i) *ᵥ Y i j a := by
    apply Poly.lam hY.enum_of_fun
    apply Poly.lam er.weaken
    exact Poly.mulVec (QL.Poly.const (1:ℚ)) A.weaken.weaken ((hY.weaken.weaken.app Poly.var.weaken).app Poly.var)
  let basis := blockBasisData_poly hM N hr u one (Poly.transpose (PolyEnum.fin
    (fixedIntegerRows_poly hM N data.fst).un_length) C) (lift hX)
  have gram := ambientBlockGram_poly hM N hr u (lift hG)
  have s : Poly (Γ.all fun i => Fin (r i+r i)) fun p => finSumFinEquiv.symm p.2.1 :=
    hr.toPoly.weaken.fin_sumEquiv_symm Poly.var
  let flat := Poly.submatrix (e := fun _ => ⇑finSumFinEquiv.symm) (e' := fun _ => ⇑finSumFinEquiv.symm) eb eb gram s s
  let write {Δ : Ctx} {a b : Δ.ι → ℕ} {v : ∀ i, Fin (a i) → Fin (b i) → ℚ} (h : Poly Δ v) :
      Poly Δ fun i => List.ofFn fun j => List.ofFn (v i j) := by
    apply Poly.ofFn_fun
    apply Poly.lam h.enum_of_fun
    exact (h.weaken.app Poly.var).ofFn_fun
  apply QL.Poly.mk _ basis.snd
  apply hM.toPoly.mk
  apply data.snd.mk
  apply (hr.un_add hr).toPoly.mk
  apply QL.Poly.mk
  · exact basis.fst.list_map (write Poly.var)
  · apply Poly.ofFn_fun
    apply Poly.lam eb
    exact write (flat.weaken.app Poly.var)

end PrimeFiltration
