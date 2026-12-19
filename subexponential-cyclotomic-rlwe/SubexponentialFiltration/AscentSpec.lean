import SubexponentialFiltration.AscentTrial

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder

section Decode

variable {n r : ℕ} {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}
  {T : Fin n → Fin n → Fin n → ℚ}

theorem writtenPlanePullback_decode (hT : IsMultiplicationTable θ T)
    (H : WrittenCovariance (n := n) (r := 2)) (ξ χ : Fin r → Fin n → ℚ) :
    let W := periodPlaneMap (fun i => θ.equivFun.symm (ξ i)) (fun i => θ.equivFun.symm (χ i))
    (writtenPlanePullback T H ξ χ).map θ.equivFun.symm = Wᵀ * (H.map θ.equivFun.symm) * W := by
  intro W
  apply Matrix.ext
  intro i j
  have decode (a b : Fin 2) :
      θ.equivFun.symm (periodProduct T (![ξ, χ] a i) (periodProduct T (H a b) (![ξ, χ] b j))) =
        W a i * (θ.equivFun.symm (H a b) * W b j) := by
    have entry (c : Fin 2) (k : Fin r) : θ.equivFun.symm (![ξ, χ] c k) = W c k := by
      fin_cases c <;> rfl
    simp only [decode_periodProduct_of_table hT, entry]
  change θ.equivFun.symm ((periodProduct T _ (periodProduct T (H 0 0) _) +
      periodProduct T _ (periodProduct T (H 0 1) _)) +
      (periodProduct T _ (periodProduct T (H 1 0) _) + periodProduct T _ (periodProduct T (H 1 1) _))) = _
  rw [map_add, map_add, map_add, decode 0 0, decode 0 1, decode 1 0, decode 1 1]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.map_apply]
  ring

/-- Decode the exact triple of integral form, majorizer and scale. -/
theorem independentMajorant_decode (hT : IsMultiplicationTable θ T)
    (R a s b : ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (S : WrittenImprovementSample n r)
    (H : WrittenCovariance (n := n) (r := 2)) :
    let out := independentMajorant T R a s b q G χ S H
    let p := fun i => θ.equivFun.symm (χ i)
    let ξ := fun i => θ.equivFun.symm (S.1 i)
    let η := fun i => θ.equivFun.symm (S.2.1 i)
    let W := periodPlaneMap ξ p
    (⟨out.1.map θ.equivFun.symm, out.2.1.map θ.equivFun.symm, out.2.2⟩ : MForm F (Fin r)) =
      ⟨q.map θ.equivFun.symm + Wᵀ*(H.map θ.equivFun.symm)*W,
        (3 : F) • G.map θ.equivFun.symm + ((3*a*R : ℚ) : F) • sqf η +
          ((3*a/R : ℚ) : F) • sqf p, 3*s+3*a*b⟩ := by
  intro out p ξ η W
  have hp := writtenPlanePullback_decode hT H S.1 χ
  dsimp only at hp
  have eq₁ : out.1.map θ.equivFun.symm =
      q.map θ.equivFun.symm + Wᵀ*(H.map θ.equivFun.symm)*W := by
    rw [← hp]
    apply Matrix.ext
    intro i j
    exact map_add θ.equivFun.symm _ _
  have eq₂ : out.2.1.map θ.equivFun.symm =
      (3 : F) • G.map θ.equivFun.symm + ((3*a*R : ℚ) : F) • sqf η +
        ((3*a/R : ℚ) : F) • sqf p := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm ((3 : ℚ) • G i j +
        (3*a*R) • periodProduct T (S.2.1 i) (S.2.1 j) +
        (3*a/R) • periodProduct T (χ i) (χ j)) =
      (3 : F)*θ.equivFun.symm (G i j) + (3*a*R : ℚ) * (η i*η j) + (3*a/R : ℚ) * (p i*p j)
    simp only [map_add, map_smul, Rat.smul_def, decode_periodProduct_of_table hT,
      Rat.cast_ofNat, η, p]
  rw [eq₁, eq₂]
  rfl

end Decode

set_option maxHeartbeats 1600000 in
/-- The exact form check certifies the next tensor form at the independently
chosen cutoff. The input shear comparison refers to the unreconstructed
exact plane metric in translated coordinates. -/
theorem independentMajorant_spec {n r : ℕ} {K : Type} [Field K] [NumberField K]
    {F : IntermediateField ℚ K} [IsTotallyReal F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (M : NLat F (Fin r)) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (S : WrittenImprovementSample n r)
    (H : WrittenCovariance (n := n) (r := 2))
    {R X A s b c y z : ℚ} {t : F} (ha : 1 ≤ A) (hy : 0 < y) (hz : 0 < z)
    (hc : 0 ≤ c) (coef : c ≤ 2/9*(1/R)) (norm : R*y^2+z^2/R ≤ b)
    (hw : ValidShear (R,S.2.2,X))
    (accept : tablePlaneFormAccept T one A (R,S.2.2,X) H) :
    let q₀ := q.map θ.equivFun.symm
    let G₀ := G.map θ.equivFun.symm
    let p := fun i => θ.equivFun.symm (χ i)
    let ξ := fun i => θ.equivFun.symm (S.1 i)
    let η := fun i => θ.equivFun.symm (S.2.1 i)
    let t' := θ.equivFun.symm S.2.2
    let a := 3/2*A*X
    let K₀ := q₀ + (c : F) • sqf p
    M.HasIntegralValues q₀ →
    TotPos K₀ →
    M.TraceCond (fun v => K₀.map v) G₀ s →
    ξ ∈ dualModule M.carrierModule → p ∈ dualModule M.carrierModule →
    η = ξ-t • p →
    (∀ v, supFun (M.P v) (atPlace v η) ≤ y) →
    (∀ v, supFun (M.P v) (atPlace v p) ≤ z) →
    TotLe (((2/3 : ℚ) : F) • RankTwo.gram R t) (RankTwo.gram R t') →
    TotLe (RankTwo.gram R t') (((3/2 : ℚ) : F) • RankTwo.gram R t) →
    let out := independentMajorant T R a s b q G χ S H
    M.IsMajorized ⟨out.1.map θ.equivFun.symm, out.2.1.map θ.equivFun.symm, out.2.2⟩ := by
  intro q₀ G₀ p ξ η t' a K₀ int pos trace ξmem pmem ηeq hξ hχ loGram hiGram out
  let plane := decodeShear θ (R,S.2.2,X) hw
  let H₀ := H.map θ.equivFun.symm
  have form : plane.IsForm A H₀ := (planeFormAccept_iff hT one hOne B hB A _ hw H).1 accept
  have hr : 0 < R := plane.r_pos
  have ha' : 1 ≤ a := by
    have hh : 1 ≤ A*X := one_le_mul_of_one_le_of_one_le ha hw.2.2
    dsimp [a]
    nlinarith only [hh]
  have lo : TotLe (((2/9 : ℚ) : F) • RankTwo.gram R t) H₀ := by
    have h : TotLe (((1/3 : ℚ) : F) • RankTwo.gram R t') H₀ := form.lower
    have chain := (loGram.smul (a := (1/3 : ℚ)) (by norm_num)).trans h
    rwa [smul_smul, ← Rat.cast_mul, show (1/3*(2/3) : ℚ) = 2/9 by norm_num] at chain
  have hi : TotLe H₀ ((a : F) • RankTwo.gram R t) := by
    have h : TotLe H₀ ((↑(A*X) : F) • RankTwo.gram R t') := form.upper
    have chain := h.trans (hiGram.smul (a := A*X) (mul_nonneg (by linarith) (by linarith [hw.2.2])))
    rwa [smul_smul, ← Rat.cast_mul, show A*X*(3/2) = a by dsimp [a]; ring] at chain
  have valued := periodPlaneMap_valued ξmem pmem form.integral.val
  have maj := periodShearForm_majorized hr ha' hy hz hc coef norm int pos trace
    (ηeq ▸ hξ) hχ valued lo hi
  rw [independentMajorant_decode hT R a s b q G χ S H]
  change M.IsMajorized ⟨q₀ + (periodPlaneMap ξ p)ᵀ * H₀ * periodPlaneMap ξ p,
    (3 : F) • G₀ + ((3*a*R : ℚ) : F) • sqf η + ((3*a/R : ℚ) : F) • sqf p, 3*s+3*a*b⟩
  rw [ηeq]
  exact maj

end SubexponentialFiltration
