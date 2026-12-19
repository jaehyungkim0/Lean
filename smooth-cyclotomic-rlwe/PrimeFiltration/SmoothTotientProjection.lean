import PrimeFiltration.TablePivot
import PrimeFiltration.TableDiagonalization
import PrimeFiltration.SmoothTotientTowerLine
import PrimeFiltration.SmoothTotientPlaceValues
import PrimeFiltration.PeriodProjectionInput

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset OneField

noncomputable def smoothFactors {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :=
  tableRecomputedFactors T (tableScalarInverse T) B (List.finRange r)

theorem smoothFactors_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) : Poly Γ fun i => smoothFactors (T i) (B i) :=
  tableRecomputedFactors_poly (inverse := fun i => tableScalarInverse (T i))
    (tableScalarInverse_poly hn.weaken hT.weaken Poly.var) hn (PolyEnum.fin hr) hT hB hr.list_finRange

noncomputable def smoothProjectionFactors {n r : ℕ} (k : ℕ) (values : Matrix (Fin n) (Fin n) ℚ)
    (factors : List (PeriodFactor n r)) := fun (l : Fin factors.length) (j : Fin r) (w : Fin n) =>
      preparePlaceFactor k (values w) (factors.get l).1 ((factors.get l).2 j)

/-- Signed trial over an arbitrary totally real subfield presented by its ambient basis columns. -/
noncomputable def smoothProjectionTrial {n r N : ℕ} (m t k Q s : ℕ) [NeZero m]
    (C : Matrix (Fin N) (Fin n) ℚ) (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Σ l : ℕ, (Fin s → Fin l → Bool) → Fin s → Fin r → Fin n → ℚ :=
  let factors := smoothFactors T B
  ⟨factors.length,writeEmbeddingTrial Q (smoothDualValues (m := m) t C T)
    (smoothProjectionFactors k (smoothPlaceValues (m := m) t C) factors)⟩

theorem smoothProjectionTrial_poly {Γ : Ctx} {m n r N t k Q s : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {C : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {bits : ∀ i, Fin (s i) → Fin (smoothFactors (T i) (B i)).length → Bool}
    (hm : PolyU Γ m) (hN : PolyU Γ N) (hn : PolyU Γ n) (hr : PolyU Γ r) (ht : PolyU Γ t) (hk : PolyU Γ k)
    (hQ : Poly Γ Q) (hs : PolyU Γ s) (hC : Poly Γ C) (hT : Poly Γ T) (hB : Poly Γ B) (hbits : Poly Γ bits) :
    Poly Γ fun i => (smoothProjectionTrial (m i) (t i) (k i) (Q i) (s i) (C i) (T i) (B i)).2 (bits i) := by
  let fac := smoothFactors_poly hn hr hT hB
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  let el := PolyEnum.fin fac.un_length
  let values := smoothPlaceValues_poly hm hN hn ht hC
  apply writeEmbeddingTrial_poly en er el (PolyEnum.fin hs) hQ (smoothDualValues_poly hm hN hn ht hC hT) _ hbits
  apply Poly.lam el
  apply Poly.lam er.weaken
  apply Poly.lam en.weaken.weaken
  let Δ := ((Γ.all fun i => Fin (smoothFactors (T i) (B i)).length).all fun i => Fin (r i.1)).all fun i => Fin (n i.1.1)
  have l : Poly Δ fun i => i.1.1.2.1 := Poly.var.weaken.weaken
  let row := fac.weaken.weaken.weaken.list_get_apply l
  exact preparePlaceFactor_poly hk.weaken.weaken.weaken (values.weaken.weaken.weaken.app Poly.var) row.fst (row.snd.app Poly.var.weaken)

/-- The decoded factors have the exact requested covariance at every place, including for singular PSD inputs. -/
theorem smoothProjection_covariance {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (v₀ : Place F) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (psd : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef) :
    let factors := smoothFactors T B
    (∀ v : Place F, (∑ l : Fin factors.length, sqf (fun j =>
      √(v (θ.equivFun.symm (factors.get l).1)) * v (θ.equivFun.symm ((factors.get l).2 j)))) =
      (B.map θ.equivFun.symm).map v) ∧ ∀ l : Fin factors.length, ∀ v : Place F, 0 < v (θ.equivFun.symm (factors.get l).1) := by
  intro factors
  have symm : (B.map θ.equivFun.symm).IsSymm := by
    ext i j
    apply v₀.injective
    simpa using (psd v₀).isHermitian.apply i j
  have eq := tableRecomputedFactors_eq hT _ (tableScalarInverse_eq hT) B (List.finRange r) symm
  change factors = _ at eq
  constructor
  · intro v
    let convert (t : PeriodFactor n r) := sqf fun j => √(v (θ.equivFun.symm t.1)) * v (θ.equivFun.symm (t.2 j))
    change (∑ l : Fin factors.length, convert (factors.get l)) = _
    rw [← List.sum_ofFn]
    refine (congrArg List.sum (List.ofFn_getElem_eq_map factors convert)).trans ?_
    rw [eq]
    exact tableDiagonalization_covariance hT _ (tableScalarInverse_eq hT) v₀ B psd v
  · intro l v
    have pos := (tableDiagonalization_sound hT _ (tableScalarInverse_eq hT) v₀ B psd).2.2
    apply pos (θ.equivFun.symm (factors.get l).1, fun j => θ.equivFun.symm ((factors.get l).2 j)) _ v
    exact List.mem_map.mpr ⟨_,eq ▸ factors.get_mem l,rfl⟩

end PrimeFiltration
