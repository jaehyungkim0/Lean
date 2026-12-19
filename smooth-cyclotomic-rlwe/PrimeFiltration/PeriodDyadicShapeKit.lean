import PrimeFiltration.PeriodShapeKitFast
import PrimeFiltration.PeriodWeylDyadicNormalize
import PrimeFiltration.PeriodComputedShapeModel

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Shape QL.Boot Matrix Module NumberField

/-- The same written scheduler operations with dyadic scale normalization. -/
@[reducible] noncomputable def periodDyadicShapeKit {n δ : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (S : Type) (rank : S → ℕ) (polygon : List S → List (ℕ × ℚ))
    (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) : Kit δ :=
  { periodShapeKit p T x S rank polygon bound with
    normalText := fun ν l => Alg.step [] (writtenWeylDyadicNormalize p T x ν (periodShapeProduct T ν l)) }

noncomputable instance periodDyadicShapeKit_coded {n δ : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (S : Type) [Enc S] (rank : S → ℕ) (polygon : List S → List (ℕ × ℚ))
    (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) :
    (periodDyadicShapeKit p T x S rank polygon bound).Coded where
  form ν := inferInstanceAs (Enc (WrittenNormalizedMajorant n (writtenShapeRank ν)))
  sub := inferInstanceAs (Enc S)
  ix ν := inferInstanceAs (Enc (Path ν ν))
  enum ν := inferInstanceAs (Enumeration (Path ν ν))

theorem periodDyadicShapeKit_normal {n δ : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (S : Type) (rank : S → ℕ) (polygon : List S → List (ℕ × ℚ))
    (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) (ν : Shape δ)
    (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    (periodDyadicShapeKit p T x S rank polygon bound).normal m =
      writtenWeylDyadicNormalize p T x ν m := by
  unfold Kit.normal
  have h : ((periodDyadicShapeKit p T x S rank polygon bound).normalText (S := noInterface) ν
      [⟨ν,m⟩]).Plain (writtenWeylDyadicNormalize p T x ν (periodShapeProduct T ν [⟨ν,m⟩])) := .step
  exact (h.value_eq _).trans (congrArg _ (periodShapeProduct_singleton T ν m))

instance periodDyadicShapeKit_plain {n δ : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (S : Type) (rank : S → ℕ) (polygon : List S → List (ℕ × ℚ))
    (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) :
    (periodDyadicShapeKit p T x S rank polygon bound).Plain where
  normal {S ν l} _ := by
    rw [periodDyadicShapeKit_normal]
    change (Alg.step [] _).Plain (writtenWeylDyadicNormalize p T x ν
      ((periodShapeKit p T x _ rank polygon bound).product ν l))
    rw [periodShapeKit_product]
    exact Alg.Plain.step
  prod h := Kit.Plain.prod (R := periodShapeKit p T x S rank polygon bound) h
  polygon S' W := Kit.Plain.polygon (R := periodShapeKit p T x S rank polygon bound) S' W

set_option maxHeartbeats 1800000 in
theorem periodDyadicShapeKit_fast {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {S : Γ.ι → Type} [∀ i, Enc (S i)] {rank : ∀ i, S i → ℕ}
    {corner : ∀ i, List (S i) → List (ℕ × ℚ)}
    {bound : Γ.ι → List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hx : Poly Γ x)
    (roomZero : PBd Γ fun i => room (δ i) 0)
    (rankPoly : ∀ {Δ : Ctx} {π} (_ : Δ.Le Γ π) {Y : ∀ j, S (π j)}, Poly Δ Y →
      Poly Δ fun j => rank (π j) (Y j)) :
    Kit.Fast Γ (fun i => periodDyadicShapeKit (p i) (T i) (x i) (S i) (rank i) (corner i) (bound i)) := by
  let R i := periodShapeKit (p i) (T i) (x i) (S i) (rank i) (corner i) (bound i)
  have base : Kit.Fast Γ R := periodShapeKit_fast hp hn hδ hT hx roomZero rankPoly
  refine {
    rank := base.rank
    unit := base.unit
    blank := @Kit.Fast.blank _ _ _ _ base
    product := @Kit.Fast.product _ _ _ _ base
    normal := ?_
    prodText := @Kit.Fast.prodText _ _ _ _ base
    inj := base.inj
    subRank := @Kit.Fast.subRank _ _ _ _ base
    ix := @Kit.Fast.ix _ _ _ _ base
    lam := @Kit.Fast.lam _ _ _ _ base
    shapes := @Kit.Fast.shapes _ _ _ _ base }
  intro Δ π o ν l ans frame hl eq
  have h := (base.product o frame hl eq).congr fun j =>
    periodShapeKit_product (p (π j)) (T (π j)) (x (π j)) (S (π j))
      (rank (π j)) (corner (π j)) (bound (π j)) (ν j) (l j)
  exact Feas.step _ (writtenWeylDyadicNormalize_poly (hn.le o) (hδ.le o) (hp.le o)
    frame (hT.le o) (hx.le o) h)

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 1500000 in
/-- The numerical and lattice contracts of the computed scheduler also
hold for its dyadic normalization. -/
noncomputable def periodDyadicShapeModel [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    Model (periodDyadicShapeKit p T x (WrittenSaturated θ U.lat) WrittenSaturated.rank
      (fun W => writtenDegreeCorners T x.2 (W.map Subtype.val))
      (periodPolygonBound n N δ P.M Θ)) P U.lat.degree := by
  intro T
  let X := periodComputedShapeModel P calibration hz pres size realField U x hx v₀
  refine {
    Maj := X.Maj
    lb := X.lb
    Root := X.Root
    sat := X.sat
    w := X.w
    rk_top := X.rk_top
    rank_eq := X.rank_eq
    lb_unit := X.lb_unit
    prod := X.prod
    normal := ?_
    weak := X.weak
    lam_le := X.lam_le
    finite_ix := X.finite_ix
    nonempty_ix := X.nonempty_ix
    weights := X.weights
    near := X.near
    mem_shapes := X.mem_shapes }
  intro ν c hc
  rw [periodDyadicShapeKit_normal]
  exact writtenWeylDyadicNormalize_spec hz pres size realField x U hx v₀ ν c hc

end PrimeFiltration.OneField
