import PrimeFiltration.SmoothTotientHermitianFieldData
import PrimeFiltration.SmoothTotientTowerMachineFields

namespace PrimeFiltration

open NumberField

set_option maxHeartbeats 2400000 in
/-- The Hermitian preprocessing produces an origin for the compiled tower.
Its top field is the image of the real field used in the block reduction. -/
theorem hermitianTowerOrigin_spec {m M : ℕ} [NeZero m] [NeZero M]
    (div : m ∣ M) (four : 4 ∣ M)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ) :
    let Ω := CyclotomicField M ℚ
    let ξ := IsCyclotomicExtension.zeta M ℚ Ω
    let data := hermitianFieldData m M (gs.map fun g => g.val.val)
    ∃ (f : K →ₐ[ℚ] Ω) (hs : List (ZMod M)ˣ),
      f ζ = ξ^(M/m) ∧ hs.map (fun g => g.val.val) = data.1 ∧
      let L := cyclotomicFixedField Ω hs
      L = (IntermediateField.adjoin ((cyclotomicFixedField K gs).map f) {ξ^(M/4)}).restrictScalars ℚ ∧
      IsCMField L ∧
      ∃ (large : 2 < M) (size : data.2.length ≤ M)
        (valid : ∃ rs : List (ZMod M)ˣ, rs.map (fun g => g.val.val) = data.2 ∧
          IsTotallyReal (cyclotomicFixedField Ω rs)),
        let x : SmoothTowerOrigin := ⟨M, large, data.2, size, valid⟩
        x.field (Nat.log 2 M) =
          (L.val.comp (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L)).fieldRange := by
  intro Ω ξ data
  have top : IsPrimitiveRoot ξ M := IsCyclotomicExtension.zeta_spec M ℚ Ω
  obtain ⟨f, hs, rs, rootMap, lists, field, cm, real⟩ := hermitianFieldData_spec div four root top gs
  let L := cyclotomicFixedField Ω hs
  let : IsCMField L := cm
  let embed := L.val.comp (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L)
  have total : IsTotallyReal (cyclotomicFixedField Ω rs) := by
    rw [real]
    exact IsTotallyReal.ofRingEquiv embed.equivFieldRange.toRingEquiv
  have large : 2 < M := (by decide : 2 < 4).trans_le (Nat.le_of_dvd (NeZero.pos M) four)
  have size : data.2.length ≤ M := by
    unfold data hermitianFieldData cmRealFieldSetup fieldStabilizer
    exact List.length_filter_le _ _ |>.trans List.length_range.le
  have read : rs.map (fun g => g.val.val) = data.2 := congrArg Prod.snd lists
  have valid : ∃ rs : List (ZMod M)ˣ, rs.map (fun g => g.val.val) = data.2 ∧
      IsTotallyReal (cyclotomicFixedField Ω rs) := ⟨rs, read, total⟩
  let x : SmoothTowerOrigin := ⟨M, large, data.2, size, valid⟩
  have exponents : x.finalGenerators = rs := by
    apply (List.map_injective_iff.2 (fun a b h => Units.ext (ZMod.val_injective M h)) :
      Function.Injective (List.map fun g : (ZMod M)ˣ => g.val.val))
    exact x.valid.choose_spec.1.trans read.symm
  refine ⟨f, hs, rootMap, congrArg Prod.fst lists, field, cm, large, size, valid, ?_⟩
  change x.field (Nat.log 2 M) = embed.fieldRange
  rw [x.reaches, exponents]
  exact real

end PrimeFiltration
