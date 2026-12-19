import PrimeFiltration.PeriodFilteredRoundingCenter
import PrimeFiltration.PeriodLatticeRoundingSpec

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Square QL.Shape Matrix Module NumberField
open scoped ENNReal

/-- The bound matrix for a dilation test in consecutive block coordinates. -/
def writtenRoundingCap {n r : ℕ} (ρ : ℚ) (H : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Matrix (Fin (r+r)) (Fin (r+r)) (Fin n → ℚ) :=
  ρ • (fromBlocks H 0 0 H).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem writtenRoundingCap_eq {n r : ℕ} {F I : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (e : Fin r ≃ I) (ρ : ℚ)
    {H : Matrix (Fin r) (Fin r) (Fin n → ℚ)} {T : Matrix I I F}
    (h : H.map θ.equivFun.symm = T.submatrix e e) :
    (writtenRoundingCap ρ H).map θ.equivFun.symm =
      (ρ : F) • (fromBlocks T 0 0 T).submatrix (roundingBlockCoordinates e) (roundingBlockCoordinates e) := by
  apply Matrix.ext
  intro a b
  let a' := (finSumFinEquiv (m := r) (n := r)).symm a
  let b' := (finSumFinEquiv (m := r) (n := r)).symm b
  change θ.equivFun.symm (ρ • fromBlocks H 0 0 H a' b') =
    (ρ : F) * fromBlocks T 0 0 T ((Equiv.sumCongr e e) a') ((Equiv.sumCongr e e) b')
  rw [map_smul, Rat.smul_def]
  have entry (i j : Fin r) : θ.equivFun.symm (H i j) = T (e i) (e j) := congrFun₂ h i j
  cases a' <;> cases b' <;>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, map_zero, entry]

variable {n δ g j r : ℕ} {hg : g ∈ Set.Ioo 0 δ}
    {s : AlphaEven hg (2*j) → ℕ}

abbrev WrittenTableauFunctionals (n : ℕ) (s : AlphaEven hg (2*j) → ℕ) :=
   (a : AlphaEven hg (2*j)) → Fin (s a) → Fin n → ℚ

abbrev WrittenTableauMajorants (n : ℕ) (s : AlphaEven hg (2*j) → ℕ) :=
   (a : AlphaEven hg (2*j)) → Matrix (Fin (s a)) (Fin (s a)) (Fin n → ℚ) ×
    Matrix (Fin (s a)) (Fin (s a)) (Fin n → ℚ)

/-- Execute one attempt at the intrinsic shape, with the sharp basis and
center computed from the written source and the earlier functionals. -/
noncomputable def writtenTableauRoundingTrial (p : ℕ) (cells : List (List ℕ))
    (x : WrittenLattice n δ) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (B : Finset (AlphaEven hg (2*j))) (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (G : WrittenTableauMajorants n s) (ρ : AlphaEven hg (2*j) → ℚ)
    (a : AlphaEven hg (2*j)) (χ : WrittenTableauFunctionals n s) :
    Alg SamplingAndCoins (Option (Fin (s a) → Fin n → ℚ)) :=
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let D := Matrix.of (periodSharpRows p n cells)
  let E := writtenSharpLatticeBasis
    (writtenSharpLatticeRows T D (writtenWeylLattice T x a.1.nu (f a)))
  let H := writtenWeylMetric T x.2 ((2*j) • ω δ g) e
  let L := rationalTableauRoundingLift a e (f a)
  let c := writtenFilteredCenter B X (fun b => rationalTableauRoundingTheta b e (f b))
    (fun b => rationalTableauRoundingComp b e (f b)) χ a
  writtenLatticeRoundingAlg p T E (G a).1 (G a).2 c L (writtenRoundingCap (ρ a) H)

end PrimeFiltration.OneField
