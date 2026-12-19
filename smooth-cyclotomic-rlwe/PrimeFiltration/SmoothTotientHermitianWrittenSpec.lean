import PrimeFiltration.SmoothTotientHermitianPreprocess
import PrimeFiltration.SmoothTotientInstance

namespace PrimeFiltration

open QL Module NumberField Matrix

set_option maxHeartbeats 2600000 in
theorem hermitianPreprocess_matches (w : SmoothTotientWitness) [NeZero (w.m.lcm 4)]
    {Ω : Type} [Field Ω] [NumberField Ω] [IsCyclotomicExtension {w.m.lcm 4} ℚ Ω]
    {ξ : Ω} (top : IsPrimitiveRoot ξ (w.m.lcm 4))
    (f : w.K →ₐ[ℚ] Ω) (root : f w.ζ = ξ^((w.m.lcm 4)/w.m)) :
    let M := w.m.lcm 4
    let e := (top.powerBasis ℚ).basis
    let z := e.equivFun (ξ^(M/4))
    let X := fun j t => e.equivFun (f ((w.basis j).val t : w.K))
    let G := w.gram.map fun v => e.equivFun (f (v : w.K))
    let C := integerBasisColumns (fixedIntegerRows M (top.powerBasis ℚ).dim
      (hermitianFieldData w.m M (w.generators.map fun g => g.val.val)).1)
    let block := blockBasisData M z (e.equivFun 1) C.col X
    let gram := (ambientBlockGram M z G).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
    let raw := w.input
    hermitianPreprocess w.m raw.2.1 w.rank raw.2.2.2.1 raw.2.2.2.2 =
      ((M,(hermitianFieldData w.m M raw.2.1).2,w.rank+w.rank,
        block.1.map (fun y => List.ofFn fun j => List.ofFn (y j)),
        List.ofFn fun i => List.ofFn fun j => List.ofFn (gram i j)),block.2) := by
  intro M e z X G C block gram raw
  let b := (w.root.powerBasis ℚ).basis
  have n : (w.root.powerBasis ℚ).dim = w.m.totient :=
    (w.root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank w.m w.K)
  have N : (top.powerBasis ℚ).dim = M.totient :=
    (top.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank M Ω)
  obtain ⟨g, same, matrix⟩ := conductorMatrix_spec (Nat.dvd_lcm_left w.m 4) w.root top
  have gf : g = f := by
    apply (w.root.powerBasis ℚ).algHom_ext
    rw [w.root.powerBasis_gen ℚ,same,root]
  rw [gf] at matrix
  let A := conductorMatrix M (top.powerBasis ℚ).dim (w.root.powerBasis ℚ).dim (M/w.m)
  have pw (j : Fin (top.powerBasis ℚ).dim) : e j = ξ^j.val := by
    exact ((top.powerBasis ℚ).basis_eq_pow j).trans (congrArg (·^j.val) (top.powerBasis_gen ℚ))
  have power (j : ℕ) : reducedPower M (top.powerBasis ℚ).dim j = e.equivFun (ξ^j) :=
    reducedPower_correct top e pw j
  have zEq : reducedPower M (top.powerBasis ℚ).dim (M/4) = z := power _
  have oneEq : reducedPower M (top.powerBasis ℚ).dim 0 = e.equivFun 1 := by simpa using power 0
  have basisCoords : (fun j t => A *ᵥ b.equivFun ((w.basis j).val t : w.K)) = X := by
    funext j t
    exact matrix _
  have gramCoords : (w.gram.map fun v => A *ᵥ b.equivFun (v : w.K)) = G := by
    apply Matrix.ext
    intro i j
    exact matrix _
  have count : raw.2.2.2.1.length = w.count := List.length_ofFn
  unfold hermitianPreprocess
  rw [← n, ← N]
  unfold hermitianPreprocessDims
  dsimp only
  rw [count, show raw.2.1 = w.generators.map (fun g => g.val.val) from w.input_exponents]
  dsimp only [raw, SmoothTotientWitness.input, smoothTotientInput, ambientPowerCoords, hermitianPreprocessDims]
  unfold hermitianBlockInputDims
  dsimp only
  simp only [readAmbientArray_ofFn]
  rw [zEq, oneEq]
  let X₀ := fun j t => A *ᵥ b.equivFun ((w.basis j).val t : w.K)
  let G₀ := w.gram.map fun v => A *ᵥ b.equivFun (v : w.K)
  let block₀ := blockBasisData M z (e.equivFun 1) C.col X₀
  let gram₀ := (ambientBlockGram M z G₀).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  change ((M,(hermitianFieldData w.m M (w.generators.map fun g => g.val.val)).2,w.rank+w.rank,
    block₀.1.map (fun y => List.ofFn fun j => List.ofFn (y j)),
    List.ofFn fun i => List.ofFn fun j => List.ofFn (gram₀ i j)),block₀.2) = _
  have hBlock : block₀ = block := congrArg (blockBasisData M z (e.equivFun 1) C.col) basisCoords
  have hGram : gram₀ = gram := congrArg (fun G =>
    (ambientBlockGram M z G).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) gramCoords
  rw [hBlock,hGram]

end PrimeFiltration
