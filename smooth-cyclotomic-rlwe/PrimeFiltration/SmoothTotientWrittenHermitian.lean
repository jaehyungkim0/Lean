import PrimeFiltration.SmoothTotientConductorMap
import PrimeFiltration.SmoothTotientFixedTable

namespace PrimeFiltration

open QL Matrix Module NumberField NumberField.IsCMField

/-- Apply the conjugation matrix and average in the ambient rational coordinates. -/
noncomputable def ambientRealPart (M n : ℕ) [NeZero M] (x : Fin n → ℚ) : Fin n → ℚ :=
  fun i => (x i + (conductorMatrix M n n (M-1) *ᵥ x) i) / 2

theorem ambientRealPart_poly {Γ : Ctx} {M n : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {x : ∀ i, Fin (n i) → ℚ} (hM : PolyU Γ M) (hn : PolyU Γ n) (hx : Poly Γ x) :
    Poly Γ fun i => ambientRealPart (M i) (n i) (x i) := by
  have mat := conductorMatrix_poly hM hn hn (hM.toPoly.nat_sub (QL.Poly.const 1))
  have y := Poly.mulVec (QL.Poly.const (1 : ℚ)) mat hx
  exact Poly.lam (PolyEnum.fin hn) (((hx.weaken.app Poly.var).rat_add
    (y.weaken.app Poly.var)).rat_div (QL.Poly.const 2))

theorem ambientRealPart_correct {M : ℕ} [NeZero M] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {M} ℚ K] [IsCMField K] {ξ : K} (root : IsPrimitiveRoot ξ M)
    (x : K) :
    let b := root.powerBasis ℚ
    ambientRealPart M b.dim (b.basis.equivFun x) = b.basis.equivFun (cmRealCoord x : K) := by
  let b := root.powerBasis ℚ
  let f := (complexConj K).restrictScalars ℚ
  have hf : f ξ = ξ^(M-1) := by
    let v : K →+* ℂ := Classical.arbitrary _
    apply v.injective
    change v (complexConj K ξ) = _
    rw [complexEmbedding_complexConj, map_pow]
    have one : (v ξ)^M = 1 := by rw [← map_pow, root.pow_eq_one, map_one]
    have norm := Complex.norm_eq_one_of_pow_eq_one one (NeZero.ne M)
    rw [← RCLike.inv_eq_conj norm]
    have ne : v ξ ≠ 0 := by simpa only [map_zero] using v.injective.ne (root.ne_zero (NeZero.ne M))
    apply (mul_left_injective₀ ne)
    change (v ξ)⁻¹ * v ξ = (v ξ)^(M-1) * v ξ
    rw [inv_mul_cancel₀ ne, ← pow_succ, Nat.sub_add_cancel (NeZero.pos M), one]
  have powers (j : Fin b.dim) : b.basis j = ξ^j.val := by
    rw [b.basis_eq_pow, show b.gen = ξ from root.powerBasis_gen ℚ]
  have mat : conductorMatrix M b.dim b.dim (M-1) = LinearMap.toMatrix b.basis b.basis f.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change reducedPower M b.dim _ i = b.basis.repr (f (b.basis j)) i
    rw [powers, map_pow, hf, ← pow_mul, reducedPower_correct root b.basis powers]
    rfl
  have h : conductorMatrix M b.dim b.dim (M-1) *ᵥ b.basis.equivFun x = b.basis.equivFun (f x) := by
    rw [mat]
    exact f.toLinearMap.toMatrix_mulVec_repr b.basis b.basis x
  have avg : (cmRealCoord x : K) = (1/2 : ℚ) • (x + f x) := by
    change (x + f x)/2 = _
    simp [Algebra.smul_def, div_eq_inv_mul]
  funext i
  change (_ + (conductorMatrix M b.dim b.dim (M-1) *ᵥ b.basis.equivFun x) i)/2 = _
  rw [h, avg, map_smul, map_add]
  change (_ + _)/2 = (1/2 : ℚ) * (_ + _)
  ring

/-- Split an ambient vector into its real coordinates and the real coordinates
of its product with the negative fourth root. -/
noncomputable def ambientParts {n : ℕ} (M : ℕ) [NeZero M] (unit x : Fin n → ℚ) :=
  (ambientRealPart M n x,
    ambientRealPart M n (-(periodProduct (ambientProductTable M n) unit x)))

theorem ambientParts_poly {Γ : Ctx} {M n : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {u x : ∀ i, Fin (n i) → ℚ} (hM : PolyU Γ M) (hn : PolyU Γ n)
    (hu : Poly Γ u) (hx : Poly Γ x) : Poly Γ fun i => ambientParts (M i) (u i) (x i) := by
  have prod := periodProduct_poly (ambientProductTable_poly hM hn) hu hx
  exact (ambientRealPart_poly hM hn hx).mk (ambientRealPart_poly hM hn
    (Poly.lam (PolyEnum.fin hn) (prod.weaken.app Poly.var).rat_neg))

theorem ambientParts_correct {M : ℕ} [NeZero M] {K L : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {M} ℚ K] [IsCMField K] [Field L] [NumberField L] [IsCMField L]
    {ξ : K} (root : IsPrimitiveRoot ξ M) (f : L →ₐ[ℚ] K) (u x : L) :
    let b := (root.powerBasis ℚ).basis
    ambientParts M (b.equivFun (f u)) (b.equivFun (f x)) =
      (b.equivFun (f (cmRealCoord x : L)), b.equivFun (f (cmRealCoord (-u*x) : L))) := by
  let b := (root.powerBasis ℚ).basis
  have natural (y : L) : (cmRealCoord (f y) : K) = f (cmRealCoord y : L) := by
    let w : K →+* ℂ := Classical.arbitrary _
    apply w.injective
    rw [cmRealCoord_apply]
    exact (cmRealCoord_apply (w.comp f.toRingHom) y).symm
  have prod := decode_periodProduct_of_table (ambientProductTable_correct root)
    (b.equivFun (f u)) (b.equivFun (f x))
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at prod
  have eq : -(periodProduct (ambientProductTable M (root.powerBasis ℚ).dim)
      (b.equivFun (f u)) (b.equivFun (f x))) = b.equivFun (f (-u*x)) := by
    apply b.equivFun.symm.injective
    rw [map_neg, LinearEquiv.symm_apply_apply, prod, map_mul, map_neg, neg_mul]
  change (_, ambientRealPart M _ _) = _
  rw [eq, ambientRealPart_correct root, ambientRealPart_correct root, natural, natural]

/-- Assemble the written Hermitian block form in ambient power coordinates. -/
noncomputable def ambientBlockGram {n r : ℕ} (M : ℕ) [NeZero M] (u : Fin n → ℚ)
    (G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :=
  let A := G.map fun x => (ambientParts M u x).1
  let B := G.map fun x => (ambientParts M u x).2
  Matrix.fromBlocks A (-B) B A

theorem ambientBlockGram_correct {M r : ℕ} [NeZero M] {K L : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {M} ℚ K] [IsCMField K] [Field L] [NumberField L] [IsCMField L]
    {ξ : K} (root : IsPrimitiveRoot ξ M) (f : L →ₐ[ℚ] K) (u : L) (G : Matrix (Fin r) (Fin r) L) :
    let b := (root.powerBasis ℚ).basis
    ambientBlockGram M (b.equivFun (f u)) (G.map fun x => b.equivFun (f x)) =
      (cmBlockGram u G).map (fun x => b.equivFun (f (x : L))) := by
  ext i j k
  have spec (x : L) := ambientParts_correct root f u x
  simp only [Basis.equivFun_apply, neg_mul] at spec
  cases i <;> cases j <;>
    simp [ambientBlockGram, cmBlockGram, Matrix.fromBlocks, spec]

theorem ambientBlockGram_poly {Γ : Ctx} {M n r : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    {u : ∀ i, Fin (n i) → ℚ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hM : PolyU Γ M) (hn : PolyU Γ n) (hr : PolyU Γ r) (hu : Poly Γ u) (hG : Poly Γ G) :
    Poly Γ fun i => ambientBlockGram (M i) (u i) (G i) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  let Δ := Γ.all fun i => Fin (r i)
  let Ω := Δ.all fun i => Fin (r i.1)
  have entry : Poly Ω (fun i => G i.1.1 i.1.2.1 i.2.1) :=
    (hG.weaken.weaken.app Poly.var.weaken).app Poly.var
  have h := ambientParts_poly hM.weaken.weaken hn.weaken.weaken hu.weaken.weaken entry
  exact Poly.fromBlocks (Poly.lam er (Poly.lam er.weaken h.fst))
    (Poly.lam er (Poly.lam er.weaken (Poly.lam en.weaken.weaken (h.snd.weaken.app Poly.var).rat_neg)))
    (Poly.lam er (Poly.lam er.weaken h.snd)) (Poly.lam er (Poly.lam er.weaken h.fst))

end PrimeFiltration
