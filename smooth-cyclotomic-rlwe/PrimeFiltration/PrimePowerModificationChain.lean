import PrimeFiltration.TableModificationChain
import PrimeFiltration.PrimePowerModificationRecode
import PrimeFiltration.PrimePowerExactOutput
import PrimeFiltration.PeriodModificationPackets
import PrimeFiltration.PeriodModificationMatrices

namespace PrimeFiltration

open QL QL.P01 QL.Approx OneField Matrix Module NumberField

variable {p a n δ : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    {cells : Fin n → Finset (ZMod (p ^ (a + 1)))}

set_option maxHeartbeats 2000000 in
theorem primePowerWrittenCandidate_map (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (hT : IsMultiplicationTable θ T)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (S : Submodule (𝓞 F ⧸ primePowerResiduePrime root F) (U.Residue (primePowerResiduePrime root F)))
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (hB : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let q := primePowerResiduePrime root F
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    ∃ e : Degree.Iso ((U.modif q S).pull (B.map θ.equivFun.symm) hB).degree (U.modif q S).degree,
      ∀ (W : WrittenSaturated θ ((U.modif q S).pull (B.map θ.equivFun.symm) hB)),
      (periodWrittenCandidate p T B x W.1).map read =
        (U.saturationOf (e W.read).1).1.restrictScalars ℤ := by
  have mem : (p : 𝓞 F) ∈ primePowerResiduePrime root F := by
    change primePowerResidueMap root F (p : 𝓞 F) = 0
    rw [map_natCast, ZMod.natCast_self]
  exact tableWrittenCandidate_map _ mem hT U x hx S B hB

set_option maxHeartbeats 2000000 in
/-- Transport an approximate chain through factored prime-power
modification coordinates and saturate each term in the original lattice. -/
theorem primePowerModification_chain_transport (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (hT : IsMultiplicationTable θ T)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (S : Submodule (𝓞 F ⧸ primePowerResiduePrime root F) (U.Residue (primePowerResiduePrime root F)))
    (B : Matrix (Fin δ) (Fin δ) (Fin n → ℚ))
    (hB : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let q := primePowerResiduePrime root F
    let N := U.modif q S
    let V := N.pull (B.map θ.equivFun.symm) hB
    ∀ (W : List (WrittenSaturated θ V)) (ε : ℝ),
      let chain := chainOf WrittenSaturated.read W
      ⊥ ∈ chain → ⊤ ∈ chain →
      (∀ g ≤ δ, V.polygon g ≤ V.polygonOf chain g + ε) →
      ∃ (C : Finset N.Saturated) (out : List (WrittenSaturated θ U)),
        (⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, N.polygon g ≤ N.polygonOf C g + ε) ∧
        out.map Subtype.val = W.map (fun Y => periodWrittenCandidate p T B x Y.1) ∧
        ∀ y ∈ C, U.saturationOf y.1 ∈ chainOf WrittenSaturated.read out := by
  have mem : (p : 𝓞 F) ∈ primePowerResiduePrime root F := by
    change primePowerResidueMap root F (p : 𝓞 F) = 0
    rw [map_natCast, ZMod.natCast_self]
  exact tableModification_chain_transport _ mem hT U x hx S B hB

set_option maxHeartbeats 2500000 in
/-- An approximate packet for each residue subspace supplies all intrinsic
candidates, so exact rational postprocessing returns the public filtration. -/
theorem primePowerModificationPackets_spec (_hp0 : 2 < p)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells) (hT : IsMultiplicationTable θ T)
    (U : HermitianLattice F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U)
    (packets : List (WrittenModificationPacket n δ)) :
    let q := primePowerResiduePrime root F
    let ε := (3 / 16 : ℝ) * periodExactTolerance n
    (∀ packet ∈ packets, ∃ S, ModificationPacketFor θ U q S packet ε) →
    (∀ S, ∃ packet ∈ packets, ModificationPacketFor θ U q S packet ε) →
    let groups := periodModificationPacketGroups p T x packets
    (∃ W : List (WrittenSaturated θ U), W.map Subtype.val = groups) ∧
      IsFiltrationOver θ x U (writtenPeriodFiltrationRaw T x groups) := by
  let q := primePowerResiduePrime root F
  let : q.IsMaximal := primePowerResiduePrime_isMaximal root F
  have mem : (p : 𝓞 F) ∈ q := by
    change primePowerResidueMap root F (p : 𝓞 F) = 0
    rw [map_natCast, ZMod.natCast_self]
  obtain ⟨basis, basisEq⟩ := pres.2.1
  exact tableModificationPackets_spec q mem (primePowerResiduePrime_card root F) basis basisEq hT U x hx packets

set_option maxHeartbeats 2400000 in
/-- An approximate written chain for each matrix in the base-prime
enumeration suffices for exact filtration on the original input. -/
theorem primePowerExactOfModificationChains (odd : 2 < p)
    (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (data : PrimePowerRealTraceData p a θ) (hT : IsMultiplicationTable θ T)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat)
    (chains : Matrix (Fin δ) (Fin δ) (ZMod p) → List (Submodule ℤ (Fin δ → Fin n → ℚ))) :
    let q := primePowerResiduePrime root F
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    let Q := primePowerWrittenResidueLattice p (fun a => (cells a).card) T x
    let basis := writtenResidueBasisFromLattice Q x
    let S (M : Matrix (Fin δ) (Fin δ) (ZMod p)) :=
      periodRowSubspace q U.lat.carrierModule (fun i => read (basis i)) M
    let pack (M : Matrix (Fin δ) (Fin δ) (ZMod p)) : WrittenModificationPacket n δ :=
      ((primePowerModificationRecode T x.2
        (primePowerWrittenModification (fun i => (cells i).card) T x M)).1, chains M)
    let ε := (3 / 16 : ℝ) * periodExactTolerance n
    (∀ M, ModificationPacketFor θ U.lat q (S M) (pack M) ε) →
    let _ : NeZero p := ⟨hp.out.ne_zero⟩
    let groups := periodModificationPacketGroups p T x ((periodModificationMatrices p δ).map pack)
    (∃ W : List (WrittenSaturated θ U.lat), W.map Subtype.val = groups) ∧
      IsFiltrationOver θ x U.lat (writtenPeriodFiltrationRaw T x groups) := by
  intro q read Q basis S pack ε cert _ groups
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have surj : Function.Surjective S := primePowerWrittenModification_surjective root pres data hT x U hx
  apply primePowerModificationPackets_spec odd root pres hT U.lat x hx
  · intro packet mem
    obtain ⟨M, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨S M, cert M⟩
  · intro W
    obtain ⟨M, rfl⟩ := surj W
    refine ⟨pack M, List.mem_map.mpr ⟨M, periodModificationMatrices_mem M, rfl⟩, cert M⟩

end PrimeFiltration
