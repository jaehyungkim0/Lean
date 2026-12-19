import SubexponentialFiltration.BinaryProducts
import SubexponentialFiltration.AscentScales
import SubexponentialFiltration.AscentTrial
import SubexponentialFiltration.IndependentQuadricCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField PrimeFiltration OneField

/-- The written sharp basis used by the binary ascent. It is recomputed
from the original plane and the indicated tensor degree. -/
noncomputable def binarySharpBasis {n : ℕ} (j : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2) :=
  let ν := (2*j) • ω 2 1
  writtenSharpLatticeBasis (writtenSharpLatticeRows T (primePowerSharpRows T)
    (tableWrittenWeylLattice T one x ν (Enumeration.equiv (SST ν))))

/-- The top-degree product uses the initial square and the last known
even tensor power. -/
noncomputable def binaryAscentTop {n : ℕ} (j : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (row : BinaryRowMajorants n) :
    WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω 2 1)) :=
  tableWeylMajorantProduct T one ((2*j) • ω 2 1)
    [⟨2 • ω 2 1,row 2⟩,⟨(2*j-2) • ω 2 1,row (2*j-2)⟩]

/-- A single written binary ascent from lower tensor forms. The
exceptional functional is rounded using `I`, the vanishing biform
using `lam`. The child-plane parameters `R` and `X` are independent. -/
noncomputable def binaryAscent [Part3.Apps] [Pow2Rule] {n N : ℕ} (m j : ℕ) [NeZero m]
    (D₀ : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (I lam Θ R X A ρ b : ℚ) :
    Alg (WrittenImprovementSig n)
      (Option (WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω 2 1)))) :=
  let ν := (2*j) • ω 2 1
  let e := Enumeration.equiv (SST ν)
  let f := Enumeration.equiv (SST (j • ω 2 1))
  let top := binaryAscentTop j T one row
  let part (a : AlphaEven binaryInterior (2*j)) := Enumeration.equiv (SST a.1.nu)
  let child (a : AlphaEven binaryInterior (2*j)) := binaryAscendComponent T one row det a.1
  let prepared := independentQuadric m D₀ T one x e f part top.1 top.2.1 I lam
    (fun a => ((child a).1,(child a).2.1)) (fun a => (child a).2.2)
  prepared.inl.andThen fun q =>
    independentAscentTrial m R X A (Θ*lam) b T one (binarySharpBasis j T one x)
      (rationalTableauFlagLift e f) (ρ • tableWrittenWeylMetric T one x.2 (j • ω 2 1) f)
      q.2.1 q.2.2 q.1

theorem binaryAscentTop_spec {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) {j : ℕ} (hj : 1 ≤ j) (row : BinaryRowMajorants n) :
    let R := (decodeWeylMajorant θ ⟨2 • ω 2 1,row 2⟩).2
    let S := (decodeWeylMajorant θ ⟨(2*j-2) • ω 2 1,row (2*j-2)⟩).2
    (U.weylN (2 • ω 2 1)).IsMajorized R → (U.weylN ((2*j-2) • ω 2 1)).IsMajorized S →
    let ν := (2*j) • ω 2 1
    let out := (decodeWeylMajorant θ ⟨ν,binaryAscentTop j T one row⟩).2
    (U.weylN ν).IsMajorized out ∧ out.logBound = R.logBound + S.logBound := by
  intro R S hR hS ν out
  let l : List (WrittenWeylMajorant n 2) :=
    [⟨2 • ω 2 1,row 2⟩,⟨(2*j-2) • ω 2 1,row (2*j-2)⟩]
  have shape : (l.map Sigma.fst).sum = ν := by
    change (2 : ℕ) • ω 2 1 + ((2*j-2) • ω 2 1 + 0) = ν
    rw [add_zero, ← add_smul, show 2+(2*j-2) = 2*j by omega]
  obtain ⟨g,scale⟩ := tableWeylMajorantProduct_spec hT one hOne U ν l shape (by
    intro a ha
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact hR
    · exact hS)
  refine ⟨g, scale.trans ?_⟩
  change R.logBound + (S.logBound + 0) = _
  rw [add_zero]

end SubexponentialFiltration
