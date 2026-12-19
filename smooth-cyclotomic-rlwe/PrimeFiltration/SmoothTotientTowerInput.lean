import PrimeFiltration.TableWrittenPlane
import PrimeFiltration.SmoothTotientRelativePlaneRecode
import PrimeFiltration.PeriodTowerResetSize

namespace PrimeFiltration

open QL QL.P01 QL.RankTwo Matrix Module NumberField OneField

/-- Write an improvement query as a free plane and restrict that plane
to the child field. The returned frame records the exact change of basis. -/
noncomputable def smoothTowerInput {n m : ℕ} [NeZero n] [NeZero m]
    (T : Fin m → Fin m → Fin m → ℚ) (V : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (one : Fin m → ℚ) (oneChild : Fin n → ℚ)
    (Θ : ℕ) (t : Fin m → ℚ) :=
  smoothRelativePlaneRecode T V E oneChild (tableWrittenFreePlane T one (writtenImprovementPlaneQuery Θ t))

set_option maxHeartbeats 2800000 in
theorem smoothTowerInput_spec {n m : ℕ} [NeZero n] [NeZero m]
    {K : Type} [Field K] [NumberField K] {F L : IntermediateField ℚ K} [IsTotallyReal L]
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L} (incl : F ≤ L)
    {T : Fin m → Fin m → Fin m → ℚ} {V : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ}
    (hT : IsMultiplicationTable β T) (hV : IsMultiplicationTable α V)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (BA : Basis (Fin n) ℤ (𝓞 F)) (bA : ∀ i, (BA i : F) = α i)
    (BB : Basis (Fin m) ℤ (𝓞 L)) (bB : ∀ i, (BB i : L) = β i)
    (one : Fin m → ℚ) (hOne : β.equivFun.symm one = 1)
    (oneChild : Fin n → ℚ) (hChild : α.equivFun.symm oneChild = 1)
    (Θ : ℕ) (dyadic : IsPow2 (Θ : ℚ)) (t : Fin m → ℚ) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    let out := smoothTowerInput T V E one oneChild Θ t
    let q := writtenImprovementPlaneRead β Θ dyadic t
    let R := out.2.2.1.map α.equivFun.symm
    out.1 = finrank F L ∧
      ∃ b : Basis (Fin out.1) F L, (∀ j, b j = β (out.2.1 j)) ∧
        ∃ (inj : Function.Injective R.mulVec) (U : LatData F (Fin (2*out.1))),
          U.lat = (periodRelativeRestriction (periodRelativePlaneBasis b) q.lat q.gram
            (plane_over q.r_pos q.t)).pull R inj ∧ IsEncodingOf α out.2.2.2 U.lat := by
  intro out q R
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  let x := tableWrittenFreePlane T one (writtenImprovementPlaneQuery Θ t)
  have hx : IsEncodingOf β x q.lat := tableWrittenFreePlane_spec hT BB bB one hOne Θ dyadic t
  obtain ⟨b, sel, inj, U, lat, encoding⟩ := smoothRelativePlaneRecode_spec incl hT hV hE BA bA
    oneChild hChild x q.lat (rk_plane q.r_pos q.t) hx
  have gram : x.2.map β.equivFun.symm = q.gram := tableWrittenPlaneGram_eq hT one hOne q.r t
  have replace {G G' : Matrix (Fin 2) (Fin 2) L} (e : G = G')
      (h : q.lat.metric.Over G) (h' : q.lat.metric.Over G') :
      periodRelativeRestriction (periodRelativePlaneBasis b) q.lat G h =
        periodRelativeRestriction (periodRelativePlaneBasis b) q.lat G' h' := by
    subst G'
    rfl
  rw [replace gram hx.2.2 (plane_over q.r_pos q.t)] at lat
  exact ⟨((finrank_eq_card_basis b).trans (Fintype.card_fin _)).symm, b, sel, inj, U, lat, encoding⟩

set_option maxHeartbeats 2300000 in
/-- The restricted plane, its frame and its written pseudo-basis can all
be computed in polynomial work from the small shear and field tables. -/
theorem smoothTowerInput_poly {Γ : Ctx} {n m Θ : Γ.ι → ℕ} [∀ i, NeZero (n i)] [∀ i, NeZero (m i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F L : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (L i)]
    {α : ∀ i, Basis (Fin (n i)) ℚ (F i)} {β : ∀ i, Basis (Fin (m i)) ℚ (L i)}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {V : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    {one : ∀ i, Fin (m i) → ℚ} {oneChild : ∀ i, Fin (n i) → ℚ} {t : ∀ i, Fin (m i) → ℚ}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hΘ : Poly Γ Θ) (ht : Poly Γ t)
    (hT : Poly Γ T) (hV : Poly Γ V) (hE : Poly Γ E) (ho : Poly Γ one) (hc : Poly Γ oneChild)
    (incl : ∀ i, F i ≤ L i)
    (correctT : ∀ i, IsMultiplicationTable (β i) (T i))
    (correctV : ∀ i, IsMultiplicationTable (α i) (V i))
    (correctE : ∀ i j k, E i j k = (β i).repr (IntermediateField.inclusion (incl i) (α i k)) j)
    (BB : ∀ i, Basis (Fin (m i)) ℤ (𝓞 (L i))) (bB : ∀ i j, (BB i j : L i) = β i j)
    (unit : ∀ i, (β i).equivFun.symm (one i) = 1) (dyadic : ∀ i, IsPow2 (Θ i : ℚ)) :
    Poly Γ fun i => smoothTowerInput (T i) (V i) (E i) (one i) (oneChild i) (Θ i) (t i) := by
  let q i := writtenImprovementPlaneRead (β i) (Θ i) (dyadic i) (t i)
  exact smoothRelativePlaneRecode_poly hn hm hT hV hE hc
    (tableWrittenFreePlane_poly hm hT ho (writtenImprovementPlaneQuery_poly hΘ ht))
    incl correctT correctV correctE
    (M := fun i => (q i).lat)
    (fun i => rk_plane (q i).r_pos (q i).t)
    (fun i => tableWrittenFreePlane_spec (correctT i) (BB i) (bB i) (one i) (unit i) (Θ i) (dyadic i) (t i))

/-- The conductor-scaled mesh gives an encoded query bound independent of
the lattice from which the shear was drawn. -/
theorem smoothTowerShear_small {Γ : Ctx} {m n Θ : Γ.ι → ℕ}
    (hm : Poly Γ m) (hn : PolyU Γ n) (hΘ : Poly Γ Θ)
    (m0 : ∀ i, 0 < m i) (n0 : ∀ i, 0 < n i) (Θ0 : ∀ i, 0 < Θ i) :
    Small Γ (fun i => WrittenShearQuery (n i))
      (fun i => WrittenImprovementPlaneInput (n i*m i) (Θ i)) :=
  periodTowerShear_small (hn.toPoly.nat_mul hm) hn hΘ (fun i => Nat.mul_pos (n0 i) (m0 i)) Θ0

end PrimeFiltration
