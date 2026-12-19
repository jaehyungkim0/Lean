import SubexponentialFiltration.BinaryProducts

namespace SubexponentialFiltration

open QL QL.P01 Shape Square Matrix Module NumberField PrimeFiltration OneField
open scoped ENNReal

/-- A written descent step. Its child queries are supplied by actual
products of earlier symmetric-power forms and determinant-power forms. -/
noncomputable def binaryDescent [Part3.Apps] [Pow2Rule] {n : ℕ} (p l : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n) :
    Alg SamplingAndCoins (Option (WrittenNormalizedMajorant n (writtenShapeRank (l • ω 2 1)))) :=
  let ν := l • ω 2 1
  let products (a : Path ν ν) := binaryDescendComponent T one row det a
  smoothSquare p T one x (Enumeration.equiv (SST ν)) (fun a => Enumeration.equiv (SST a.shape))
    (fun a => ((products a).1,(products a).2.1)) (fun a => (products a).2.2)

set_option maxHeartbeats 1100000 in
theorem binaryDescent_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {p n D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (root : IsPrimitiveRoot ζ p)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (enc : IsEncodingOf θ x U.lat)
    (v₀ : Place F) {l : ℕ} (hl : 0 < l)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (bound : ∀ a : Path (l • ω 2 1) (l • ω 2 1), writtenShapeRank a.shape*n ≤ D)
    {H : ℝ}
    (rowGood : ∀ a ≤ l, (U.weylN ((2*(l-a)) • ω 2 1)).IsMajorized
      (decodeWeylMajorant θ ⟨_,row (2*(l-a))⟩).2)
    (detGood : ∀ a ≤ l, (U.weylN (a • ω 2 2)).IsMajorized
      (decodeWeylMajorant θ ⟨_,det a⟩).2)
    (estimate : ∀ a ≤ l,
      (decodeWeylMajorant θ ⟨_,row (2*(l-a))⟩).2.logBound +
      (decodeWeylMajorant θ ⟨_,det a⟩).2.logBound ≤ H)
    (answers : AllowedAnswers SamplingAndCoins) :
    let ν := l • ω 2 1
    let run := binaryDescent p l T one x row det
    run.Abides answers (OnInstance D) (fun out => ∀ s ∈ out,
      let m := (decodeWeylMajorant θ ⟨ν,s⟩).2
      (U.weylN ν).IsMajorized m ∧ m.logBound ≤ H/2 + Real.log (periodSquareLoss (n*p) n ν) ∧
      TotLe (((3/10 * m.s : ℚ) : F) • (U.weylN ν).T) ((dimV ν : F) • m.φ) ∧
      TotLe ((dimV ν : F) • m.φ) ((m.s : F) • (U.weylN ν).T)) ∧
    run.prob gauss (· = none) ≤ 1/4 := by
  intro ν run
  let products (a : Path ν ν) := binaryDescendComponent T one row det a
  let major (a : Path ν ν) := (decodeWeylMajorant θ ⟨a.shape,products a⟩).2
  have hν : ν ≠ 0 := smul_ω_ne_zero hl one_pos one_le_two
  have pieces (a : Path ν ν) :
      (U.weylN a.shape).IsMajorized (major a) ∧ (major a).logBound ≤ H := by
    have h := (binaryDescendShape a).1
    obtain ⟨g,eq⟩ := binaryDescendComponent_spec hT one hOne U row det a
      (rowGood _ h) (detGood _ h)
    exact ⟨g, eq.trans_le (estimate _ h)⟩
  have form (a : Path ν ν) : (products a).1.map θ.equivFun.symm =
      (major a).φ.submatrix (Enumeration.equiv (SST a.shape)) (Enumeration.equiv (SST a.shape)) := by
    ext i j
    simp [major, decodeWeylMajorant, decodeTableauForm]
  have cmp (a : Path ν ν) : (products a).2.1.map θ.equivFun.symm =
      (major a).G.submatrix (Enumeration.equiv (SST a.shape)) (Enumeration.equiv (SST a.shape)) := by
    ext i j
    simp [major, decodeWeylMajorant, decodeTableauForm]
  have spec := smoothSquare_spec root B hB hT one hOne x U enc v₀ hν (Enumeration.equiv (SST ν))
    (fun a => Enumeration.equiv (SST a.shape)) (fun a => ((products a).1,(products a).2.1))
    major bound (fun a => (pieces a).1) form cmp answers
  refine ⟨⟨?_,spec.1.asks⟩,spec.2⟩
  intro out hout s hs
  obtain ⟨g,_,scale,lo,hi⟩ := spec.1.sure out hout s hs
  exact ⟨g,scale H (fun a => (pieces a).2),lo,hi⟩

end SubexponentialFiltration
