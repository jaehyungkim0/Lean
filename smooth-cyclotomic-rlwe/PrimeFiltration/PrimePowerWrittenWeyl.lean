import PrimeFiltration.PrimePowerPlaneAccept
import PrimeFiltration.PeriodWrittenWeylLattice

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Weyl Matrix Module NumberField OneField Submodule

/-- Compute the metric in any enumerated semistandard tableau basis from
the original written Gram matrix in the input pseudo-basis. -/
noncomputable def primePowerWrittenWeylMetric {n d r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (G : Matrix (Fin d) (Fin d) (Fin n → ℚ)) (ν : Shape d) (e : Fin r ≃ SST ν) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let γ a := Weyl.gam ν ℚ (e a)
  let inverse := ((Weyl.flagY ν)⁻¹).submatrix e e
  periodRationalPullback
    (fun a b => periodBirdDetCoeffWithOne T (fun i => (primePowerUnitRow T i : ℚ)) (flagBlockMatrix (fun i => (primePowerUnitRow T i : ℚ)) ν
      (periodRationalPullback G (γ a) (γ b)))) inverse inverse

set_option maxHeartbeats 1300000 in
/-- Cost uniform in rank and shape, given the enumeration room for the
original rational flag geometry. -/
theorem primePowerWrittenWeylMetric_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {ν : ∀ i, Shape (d i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (frame : Flags Γ ν) (hT : Poly Γ T) (hG : Poly Γ G) :
    Poly Γ fun i => primePowerWrittenWeylMetric (T i) (G i) (ν i) (Enumeration.equiv (SST (ν i))) := by
  let shape := frame.flagged
  let r i := Enumeration.card (SST (ν i))
  let er := PolyEnum.fin frame.enum.enumCard
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hd
  let label (i : Γ.ι) := ⇑(Enumeration.equiv (SST (ν i)))
  have index := periodEnumerationIndex_poly frame.enum
  have inv := Poly.submatrix (e := label) (e' := label) er er shape.inv.poly index index
  let gamma i (q : Fin (r i)) := Weyl.gam (ν i) ℚ (label i q)
  have hγ : Poly Γ gamma := by
    apply Poly.lam er
    exact shape.γ.weaken.app index
  have cols : PolyU Γ fun i => (ν i).cols := PolyU.of_bd frame.shape.shape_cols frame.bd_cols
  unfold primePowerWrittenWeylMetric
  dsimp only
  apply periodRationalPullback_poly en er er _ inv inv
  apply Poly.lam er
  apply Poly.lam er.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun v => Fin (r v.1)
  have a : Poly Δ fun v => v.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun v => v.2.1 := Poly.var
  have G' := periodRationalPullback_poly en.weaken.weaken ed.weaken.weaken ed.weaken.weaken
    hG.weaken.weaken (hγ.weaken.weaken.app a) (hγ.weaken.weaken.app b)
  have hOne : Poly Γ fun i j => (primePowerUnitRow (T i) j : ℚ) :=
    Poly.lam en ((primePowerUnitRow_poly hn hT).weaken.app Poly.var).rat_intCast
  have block := flagBlockMatrix_poly_of_one en.weaken.weaken hd.weaken.weaken frame.shape.weaken.weaken
    cols.weaken.weaken hOne.weaken.weaken G'
  have hr : PolyU Δ fun v => d v.1.1 * (ν v.1.1).cols := (hd.un_mul cols).weaken.weaken
  have det := periodBirdDetCoeff_poly (Γ := Δ) hn.weaken.weaken hr hT.weaken.weaken block
  unfold periodBirdDetCoeffWithOne
  exact (Poly.const 0).nat_lt hr.toPoly |>.ite'
    det hOne.weaken.weaken

set_option maxHeartbeats 1200000 in
theorem primePowerWrittenWeylMetric_eq {n d r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (G : Matrix (Fin d) (Fin d) (Fin n → ℚ)) (ν : Shape d) (e : Fin r ≃ SST ν) :
    (primePowerWrittenWeylMetric T G ν e).map θ.equivFun.symm =
      (ssForm ν (G.map θ.equivFun.symm)).submatrix e e := by
  let one (i : Fin n) : ℚ := primePowerUnitRow T i
  let γ (a : Fin r) := Weyl.gam ν ℚ (e a)
  let I := ((Weyl.flagY ν)⁻¹).submatrix e e
  let H := G.map θ.equivFun.symm
  let M := ssForm ν H
  let B : Matrix (Fin r) (Fin r) (Fin n → ℚ) := fun a b =>
    periodBirdDetCoeffWithOne T one (flagBlockMatrix one ν (periodRationalPullback G (γ a) (γ b)))
  let D : Matrix (SST ν) (SST ν) F := of fun a b =>
    ssVal ν (Weyl.gam ν F a) ⬝ᵥ M *ᵥ ssVal ν (Weyl.gam ν F b)
  change (periodRationalPullback B I I).map θ.equivFun.symm = M.submatrix e e
  have value : B.map θ.equivFun.symm = D.submatrix e e := by
    apply Matrix.ext
    intro a b
    change θ.equivFun.symm (periodBirdDetCoeffWithOne T one
      (flagBlockMatrix one ν (periodRationalPullback G (γ a) (γ b)))) = D (e a) (e b)
    rw [decode_periodBirdDetCoeffWithOne hT one hOne, flagBlockMatrix_decode_of_one hOne, flagBlockMatrix_det,
      periodRationalPullback_eq]
    have gmap (u : Fin r) : (γ u).map (Rat.cast : ℚ → F) = Weyl.gam ν F (e u) := by
      rw [← gam_map ν (Rat.castHom F)]
      rfl
    rw [gmap a, gmap b]
    symm
    simp only [D, Matrix.of_apply, M, ssForm, ← mulVec_mulVec, dotProduct_mulVec _ (yM _ _)ᵀ,
      vecMul_transpose, yM_mulVec_ssVal]
    rw [form_eq_prod]
    exact Finset.prod_congr rfl fun c _ => factor_eq_det (ν.len_le c) H _ _
  rw [periodRationalPullback_eq, value]
  have inv : I.map (Rat.cast : ℚ → F) = (Weyl.flagInv ν F).submatrix e e := rfl
  rw [inv]
  have eM : M = (Weyl.flagInv ν F)ᵀ * D * (Weyl.flagInv ν F) := eq_conj_flagInv M
  rw [eM]
  simp only [Matrix.submatrix_mul_equiv, Matrix.transpose_submatrix]


/-- Present the Weyl lattice in the selected tableau basis. -/
noncomputable def primePowerWrittenWeylLattice {n d r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n d) (ν : Shape d) (e : Fin r ≃ SST ν) : WrittenLattice n r :=
  (fun a => writtenWeightIdeal T x (e a).1.wt, primePowerWrittenWeylMetric T x.2 ν e)

theorem primePowerWrittenWeylLattice_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {ν : ∀ i, Shape (d i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (d i)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (frame : Flags Γ ν) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerWrittenWeylLattice (T i) (x i) (ν i) (Enumeration.equiv (SST (ν i))) :=
  (writtenWeylIdeals_poly hn hd frame hT hx).mk (primePowerWrittenWeylMetric_poly hn hd frame hT hx.snd)

theorem primePowerIntegerBasis_span {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F}
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i) :
    (Submodule.span ℤ (Set.range (1 : Matrix (Fin n) (Fin n) ℚ))).map
      (θ.equivFun.symm.toLinearMap.restrictScalars ℤ) = (1 : Submodule (𝓞 F) F).restrictScalars ℤ := by
  ext x
  obtain ⟨z, rfl⟩ := θ.equivFun.symm.surjective x
  rw [Submodule.mem_map]
  have mem : θ.equivFun.symm z ∈ (1 : Submodule (𝓞 F) F).restrictScalars ℤ ↔
      z ∈ periodIntegerGroup n := by
    have one : ((1 : FractionalIdealOf F) : Submodule (𝓞 F) F) = 1 := FractionalIdeal.coe_one
    rw [← one]
    change θ.equivFun.symm z ∈ (1 : FractionalIdealOf F) ↔ _
    rw [← isIntegral_iff_mem_one, periodIntegerGroup_mem, primePowerCoordinateDenominators_eq_one B hB]
  rw [mem]
  constructor
  · rintro ⟨y, hy, eq⟩
    exact θ.equivFun.symm.injective eq ▸ hy
  · intro hz
    exact ⟨z, hz, rfl⟩

theorem primePowerLatDataMetric_eq {n d : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} (x : WrittenLattice n d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) (v : Place F) : x.2.map θ.equivFun.symm = U.T := by
  ext i j
  apply v.injective
  exact congrFun₂ ((hx.2.2 v).symm.trans (U.over v)) i j

set_option maxHeartbeats 1200000 in
theorem primePowerWrittenWeylLattice_spec {n d r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (ν : Shape d) (e : Fin r ≃ SST ν) :
    let y := primePowerWrittenWeylLattice T x ν e
    let L := (U.weyl ν).lat.reindex e.symm
    (∀ z, z ∈ L.carrierModule ↔ ∀ a, z a ∈ Submodule.span ℤ (Set.range (idealVector θ y a))) ∧
      L.metric.Over (y.2.map θ.equivFun.symm) := by
  let y := primePowerWrittenWeylLattice T x ν e
  let L := (U.weyl ν).lat.reindex e.symm
  have ideals (a : Fin r) : span ℤ (Set.range (idealVector θ y a)) =
    ((U.weyl ν).ideal (e a) : Submodule (RingOfIntegers F) F).restrictScalars ℤ :=
    writtenWeightIdeal_eq_of_table hT (primePowerIntegerBasis_span B hB) x U hx (e a).1.wt
  constructor
  · intro z
    rw [HermitianLattice.mem_reindex]
    change (z ∘ e.symm) ∈ directSumOfIdeals (U.weyl ν).ideal ↔ _
    rw [mem_directSumOfIdeals]
    refine (e.forall_congr fun a => ?_).symm
    change z a ∈ span ℤ (Set.range (idealVector θ y a)) ↔
      z (e.symm (e a)) ∈ (U.weyl ν).ideal (e a)
    rw [Equiv.symm_apply_apply, ideals]
    rfl
  · intro v
    have metric := primePowerWrittenWeylMetric_eq hT hOne x.2 ν e
    rw [primePowerLatDataMetric_eq x U hx v₀] at metric
    change (((U.weyl ν).T.map v).submatrix e e) = (y.2.map θ.equivFun.symm).map v
    rw [show y.2.map θ.equivFun.symm = _ from metric]
    rfl

end PrimeFiltration
