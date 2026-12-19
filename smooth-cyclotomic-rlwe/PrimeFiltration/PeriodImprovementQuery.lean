import PrimeFiltration.PeriodImprovementReindex
import PrimeFiltration.PeriodQuadricProgramCost

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape QL.Square QL.Descent Matrix NumberField Module
open scoped MatrixOrder

variable {n r δ g j : ℕ}

/-- The actual written Gaussian instance for the next improvement trial. -/
noncomputable def writtenImprovementQuery (p : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ) :
    QL.SamplingInstance :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (Matrix.of (periodSharpRows p n cells))
    (writtenWeylLattice T x ((2*j) • ω δ g) e))
  let shear := writtenImprovementShear p T q G χ
  periodLatticeSampler p T Z shear.1 shear.2.1 0 true

theorem writtenImprovementQuery_poly {Γ : Ctx} {p n δ g j : Γ.ι → ℕ}
    {cells : Γ.ι → List (List ℕ)} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {q G : ∀ i, WrittenCovariance (n := n i) (r := Enumeration.card (SST ((2*j i) • ω (δ i) (g i))))}
    {χ : ∀ i, Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    (hCells : Poly Γ cells) (hx : Poly Γ x) (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) :
    Poly Γ fun i => writtenImprovementQuery (p i) (cells i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (q i) (G i) (χ i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  let upper := Flags.power hδ hg hm.toPoly roomBound fun _ => le_rfl
  let r i := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
  have hr : PolyU Γ r := upper.enum.enumCard
  have T := periodMultiplicationTable_poly hp (readPeriodCells_poly hn hCells)
  have D := periodSharpRows_poly hp hn hCells
  have W := writtenWeylLattice_poly hn hδ upper T hx
  have E := writtenSharpLatticeBasis_poly hn hr (writtenSharpLatticeRows_poly hn hr T D W)
  have shear := writtenImprovementShear_poly hn hr hp T hq hG hχ
  have zero : Poly Γ fun i => (0 : Fin (r i) → Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hr) (Poly.lam (PolyEnum.fin hn).weaken (Poly.const 0))
  exact periodLatticeSampler_poly hn hr (hr.un_mul hn) hp T E shear.fst shear.snd.fst zero (Poly.const true)

variable {p Θ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
  [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1600000 in
theorem writtenImprovementQuery_valid (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j)
    (e : Fin r ≃ SST ((2*j) • ω δ g))
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    {s : ℚ} (hs : 0 < s) (hΘ : 0 < Θ)
    (large : 2048*(p : ℝ)^2*(finrank ℚ E : ℝ)^2 ≤ 9 * (Θ : ℝ))
    (quadric : PeriodQuadricResult (calculus U hg j) Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun t => θ.equivFun.symm (χ (e.symm t))) (decodeTableauForm θ e q) (decodeTableauForm θ e G)) :
    let J := writtenImprovementQuery p (writeCells A) x e q G χ
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (Matrix.of (periodSharpRows p n (writeCells A)))
      (writtenWeylLattice T x ((2*j) • ω δ g) e))
    let b := fun a u => θ.equivFun.symm (Z a (e.symm u))
    let χ₀ := fun u => θ.equivFun.symm (χ (e.symm u))
    let q₀ := decodeTableauForm θ e q
    let G₀ := decodeTableauForm θ e G
    J.Valid ∧ J.D = r*n ∧ ((J.SR⁻¹ * J.bR).trace ≤ 1/2^6) ∧
      J = periodInstOn p b (q₀ + sqf χ₀) (periodShearWidth p G₀ χ₀) 0 true ∧
      IsZBasis (sharpMod (calculus U hg j).L.carrierModule) b := by
  let C := calculus U hg j
  let S := reindexNLat C.L e
  let χ₀ := fun t => θ.equivFun.symm (χ (e.symm t))
  let q₀ := decodeTableauForm θ e q
  let G₀ := decodeTableauForm θ e G
  let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  let Z := writtenSharpLatticeBasis (writtenSharpLatticeRows T (Matrix.of (periodSharpRows p n (writeCells A)))
    (writtenWeylLattice T x ((2*j) • ω δ g) e))
  let H := q₀ + sqf χ₀
  let Φ := periodShearWidth p G₀ χ₀
  let J := writtenImprovementQuery p (writeCells A) x e q G χ
  have : S.toHermitianLattice.Full := S.full
  obtain ⟨nz, _, int, pos, width, trace⟩ := periodQuadricShear_valid (valid_calculus U hg j hj)
    (Fact.out : p.Prime).pos hΘ hs large quadric
  have hzBasis : IsZBasis (sharpMod S.carrierModule) (fun a b => θ.equivFun.symm (Z a b)) :=
    writtenWeylSharpBasis_decode hz pres size x U hx (hg.1.trans hg.2) _ e
  have qEq : q.map θ.equivFun.symm = q₀.submatrix e e := by
    apply Matrix.ext
    intro a b
    simp only [q₀, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have gEq : G.map θ.equivFun.symm = G₀.submatrix e e := by
    apply Matrix.ext
    intro a b
    simp only [G₀, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have cEq : (fun a => θ.equivFun.symm (χ a)) = χ₀ ∘ e := by
    funext a
    simp only [χ₀, Function.comp_apply, e.symm_apply_apply]
  have gPos : ((G.map θ.equivFun.symm).map v₀).PosDef := by
    rw [gEq]
    exact (quadric.trace.pos v₀).submatrix e.injective
  have cNe : (fun a => θ.equivFun.symm (χ a)) ≠ 0 := by
    rw [cEq]
    intro eq
    apply nz
    funext a
    have h := congrFun eq (e.symm a)
    change χ₀ (e (e.symm a)) = 0 at h
    rwa [e.apply_symm_apply] at h
  let data := writtenImprovementShear p T q G χ
  obtain ⟨formEq, widthEq, _⟩ := writtenImprovementShear_eq hz pres size q G χ v₀ gPos cNe
  change data.1.map θ.equivFun.symm = _ at formEq
  change data.2.1.map θ.equivFun.symm = _ at widthEq
  rw [qEq, cEq] at formEq
  rw [gEq, cEq, periodShearWidth_reindex] at widthEq
  have normalized : J = periodInstOn p (fun a b => θ.equivFun.symm (Z a b)) (H.submatrix e e)
      (Φ.submatrix e e) 0 true := by
    dsimp only [J, writtenImprovementQuery]
    rw [readPeriodCells_write, periodLatticeSampler_eq hz pres size]
    change periodInstOn p (fun a b => θ.equivFun.symm (Z a b)) (data.1.map θ.equivFun.symm)
      (data.2.1.map θ.equivFun.symm) (fun _ => θ.equivFun.symm 0) true = _
    simp only [map_zero]
    rw [formEq, widthEq]
    rfl
  have hTrace : ∑ v : Place E, ((((Φ.submatrix e e).map v)⁻¹ * (H.submatrix e e).map v).trace) ≤
        1/(2^6*(p : ℝ)^2) := by
    simpa only [periodReindexTrace] using trace
  have valid := valid_periodInstOn hz (periodReindexIntegral C.L e int)
    (fun v => (pos v).submatrix e.injective) (fun v => (width v).submatrix e.injective)
    hTrace hzBasis 0 true
  dsimp only at valid
  refine ⟨?_, rfl, ?_, normalized.trans (periodInstOn_zero_unreindex e p H Φ _ true), ?_⟩
  · change J.Valid
    rw [normalized]
    exact valid.1
  · change ((J.SR⁻¹ * J.bR).trace ≤ 1/2^6)
    rw [normalized]
    exact valid.2.2
  · exact periodSharpBasis_unreindex C.L e hzBasis

end PrimeFiltration.OneField
