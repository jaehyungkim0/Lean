import PrimeFiltration.PeriodImprovementCut
import PrimeFiltration.PeriodImprovementFormSpec

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Square Matrix

abbrev WrittenPlaneReply (n : ℕ) :=
  Matrix (Fin 2) (Fin 2) (Fin n → ℚ) ⊕ (Fin n → ℚ)

abbrev writtenPlaneSig (n : ℕ) : Interface :=
  ⟨WrittenShearQuery n, fun _ => WrittenPlaneReply n⟩

instance writtenPlaneSig_code (n : ℕ) : InterfaceCode (writtenPlaneSig n) :=
  ⟨fun q => enc q, fun _ => inferInstanceAs (Enc (WrittenPlaneReply n))⟩

abbrev WrittenImprovementSig (n : ℕ) := SamplingAndCoins ⊞ writtenPlaneSig n

abbrev WrittenImprovementTrialResult (n r : ℕ) :=
  (WrittenCovariance (n := n) (r := r) × WrittenCovariance (n := n) (r := r) × ℚ) ⊕
  Submodule ℤ (Fin r → Fin n → ℚ)

/-- An invalid reply rejects. A valid form improves the majorant. A valid
line intersects the current lattice with the certified field equation. -/
noncomputable def writtenImprovementReply {n r : ℕ} (p Θ : ℕ) (cells : List (List ℕ))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (S : WrittenImprovementSample n r) :
    WrittenPlaneReply n → Option (WrittenImprovementTrialResult n r) := by
  classical
  let T := periodMultiplicationTable p (readPeriodCells n cells)
  let w := writtenImprovementPlaneQuery Θ S.2.2
  exact Sum.elim
    (fun H => if writtenPlaneFormAccept T a₀ w H
      then some (.inl (writtenImprovementMajorant T Θ a₀ s q G χ S H)) else none)
    (fun z => if writtenPlaneLineAccept T w z
      then some (.inr (writtenImprovementCut T X S.1 χ z)) else none)

/-- The bounded improvement trial with its written sampling and plane
queries. The successful form output is the majorant before normalization. -/
noncomputable def writtenImprovementTrial {n r u δ g j : ℕ} [Part3.Apps] [Pow2Rule]
    (p Θ : ℕ) (cells : List (List ℕ)) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (a₀ s : ℚ) (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) :
    Alg (WrittenImprovementSig n) (Option (WrittenImprovementTrialResult n r)) :=
  (writtenImprovementDraw p Θ cells x e f s q G χ).inl.andThen fun sample => do
    let w ← Alg.step [] (writtenImprovementPlaneQuery Θ sample.2.2)
    let answer : WrittenPlaneReply n ← Alg.ask (S := WrittenImprovementSig n) (Sum.inr w)
    Alg.step [] (writtenImprovementReply p Θ cells a₀ s q G χ X sample answer)

end PrimeFiltration.OneField
