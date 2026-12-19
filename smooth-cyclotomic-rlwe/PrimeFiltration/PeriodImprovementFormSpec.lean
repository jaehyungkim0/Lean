import PrimeFiltration.PeriodImprovementPullbackMajorized
import PrimeFiltration.PeriodImprovementPullbackDecode
import PrimeFiltration.PeriodImprovementBounds

namespace PrimeFiltration.OneField

open QL QL.Descent QL.RankTwo Matrix NumberField Module
open scoped MatrixOrder

variable {p n r Θ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}
    {J U V α : Type} {τ : α → Type} [Fintype J] [Fintype U] [Fintype V] [Fintype α]
    [LinearOrder α] [OrderBot α] [DecidableEq J] [DecidableEq U] [∀ a, Fintype (τ a)]
    [IsTotallyReal E]

set_option maxHeartbeats 2200000 in
/-- A form accepted for the written rank-two query produces the improved
intrinsic majorant with the specified mass decrease before normalization. -/
theorem writtenImprovementForm_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    {C : Calculus E J U V α τ} (valid : C.Valid)
    (e : Fin r ≃ J) (pol : IsPow2 (Θ : ℚ)) (large : 264 ≤ Θ)
    {s a₀ : ℚ} (hs : 0 < s) (ha₀ : 1 ≤ a₀) (haΘ : a₀ ≤ Θ)
    (q G : WrittenCovariance (n := n) (r := r)) (χ : Fin r → Fin n → ℚ)
    (S : WrittenImprovementSample n r) (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ))
    (quadric : PeriodQuadricResult C Θ (periodQuadricLevel Θ s) (periodQuadricCenterScale Θ s)
      (fun j => θ.equivFun.symm (χ (e.symm j))) (decodeTableauForm θ e q) (decodeTableauForm θ e G)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let χ₀ := fun i => θ.equivFun.symm (χ (e.symm i))
    let ξ := fun i => θ.equivFun.symm (S.1 (e.symm i))
    let η := fun i => θ.equivFun.symm (S.2.1 (e.symm i))
    let P := periodShearBase p (decodeTableauForm θ e G)
    let t := ξ ⬝ᵥ axis P χ₀
    let t' := θ.equivFun.symm S.2.2
    let R := (Θ : ℚ)^11
    ξ ∈ dualModule C.L.carrierModule →
    η = circ P χ₀ ξ →
    AbsLe (C.lift₀ η) (((((Θ : ℚ)*periodQuadricRoot Θ s) : ℚ) : E) • C.L'.T) →
    TotLe (((2/3 : ℚ) : E) • RankTwo.gram R t) (RankTwo.gram R t') →
    TotLe (RankTwo.gram R t') (((3/2 : ℚ) : E) • RankTwo.gram R t) →
    writtenPlaneFormAccept T a₀ (writtenImprovementPlaneQuery Θ S.2.2) H →
    let result := writtenImprovementMajorant T Θ a₀ s q G χ S H
    let out : MForm E J := ⟨decodeTableauForm θ e result.1, decodeTableauForm θ e result.2.1, result.2.2⟩
    C.L.IsMajorized out ∧ 4*out.s ≤ s/(Θ : ℚ)^2 := by
  intro T χ₀ ξ η P t t' R dual eta small hlo hhi pass result out
  let Q := decodeTableauForm θ e q
  let G₀ := decodeTableauForm θ e G
  let H₀ := H.map θ.equivFun.symm
  let plane := writtenImprovementPlaneRead θ Θ pol S.2.2
  let a := 3/2*a₀*(Θ : ℚ)^4
  let lam := periodQuadricLevel Θ s
  let I := periodQuadricCenterScale Θ s
  let μ := periodQuadricRoot Θ s
  let y := (Θ : ℚ)*μ
  let z := (5/4 : ℚ)*I
  let b := 3*R*(Θ : ℚ)^2*lam
  let c : ℚ := 1/((Θ : ℚ)^12)^2
  have Θpos : 0 < Θ := by omega
  have rpos : 0 < R := pow_pos (Nat.cast_pos.2 Θpos) 11
  obtain ⟨hY,hZ,hA,hCoef,hNorm,hBound⟩ := periodImprovementFormBounds hs large ha₀ haΘ
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have μpos : 0 < μ := pos_of_mul_pos_right hY (Nat.cast_nonneg Θ)
  have planeGram : plane.gram = RankTwo.gram R t' := by
    change RankTwo.gram ((Θ^11 : ℕ) : ℚ) t' = _
    rw [Nat.cast_pow]
  have ok : plane.IsForm a₀ H₀ := (writtenPlaneFormAccept_iff hz pres size realField a₀ Θ pol S.2.2 H).1 pass
  have lo : TotLe (((2/9 : ℚ) : E) • RankTwo.gram R t) H₀ := by
    have h := ok.lower
    rw [planeGram] at h
    have chain := (hlo.smul (a := (1/3 : ℚ)) (by norm_num)).trans h
    rwa [smul_smul, ← Rat.cast_mul, show (1/3*(2/3) : ℚ) = 2/9 by norm_num] at chain
  have hi : TotLe H₀ ((a : E) • RankTwo.gram R t) := by
    have xEq : plane.x = (Θ : ℚ)^4 := by change ((Θ^4 : ℕ) : ℚ) = _; rw [Nat.cast_pow]
    have pos : 0 ≤ a₀*plane.x := mul_nonneg (zero_le_one.trans ha₀) (zero_le_one.trans plane.one_le_x)
    have h := ok.upper
    rw [planeGram] at h
    have chain := h.trans (hhi.smul (a := a₀*plane.x) pos)
    rwa [smul_smul, ← Rat.cast_mul, xEq, show a₀*(Θ : ℚ)^4*(3/2) = a by dsimp [a]; ring] at chain
  have valued : C.L.HasIntegralValues ((periodPlaneMap ξ χ₀)ᵀ * H₀ * periodPlaneMap ξ χ₀) :=
    periodPlaneMap_valued dual quadric.functional ok.integral.val
  have chiSq : (lam : E) • sqf (periodQuadricPsi I χ₀) = (c : E) • sqf χ₀ :=
    periodQuadricChiSq_eq Θ Θpos μpos rfl χ₀
  have pos := quadric.positive
  have tr := quadric.trace
  change TotPos (Q + (lam : E) • sqf (periodQuadricPsi I χ₀)) at pos
  change C.L.TraceCond (fun v => (Q + (lam : E) • sqf (periodQuadricPsi I χ₀)).map v) G₀ ((Θ : ℚ)*lam) at tr
  rw [chiSq] at pos tr
  have circEq : η = ξ-t • χ₀ := eta
  have eta_bound : ∀ v, supFun (C.L.P v) (atPlace v (ξ-t • χ₀)) ≤ y := by
    rw [← circEq]
    exact valid.supFun_le small
  have chi_bound : ∀ v, supFun (C.L.P v) (atPlace v χ₀) ≤ z := by
    intro v
    simpa only [z, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using quadric.sup_le v
  have maj := periodShearForm_majorized rpos hA hY hZ hc hCoef hNorm quadric.integral pos tr eta_bound chi_bound
    valued lo hi
  have eq := writtenImprovementMajorant_eq hz pres size e Θ a₀ s q G χ S H
  change decodeTableauForm θ e result.1 = _ ∧ decodeTableauForm θ e result.2.1 = _ at eq
  have outEq : out = ⟨Q + (periodPlaneMap ξ χ₀)ᵀ * H₀ * periodPlaneMap ξ χ₀,
        (3 : E) • G₀ + ((3*a*R : ℚ) : E) • sqf η + ((3*a/R : ℚ) : E) • sqf χ₀,
        3*((Θ : ℚ)*lam)+3*a*b⟩ := by
    have ⟨eq1,eq2⟩ := eq
    change MForm.mk (decodeTableauForm θ e result.1) (decodeTableauForm θ e result.2.1) result.2.2 = _
    rw [eq1, eq2]
    rfl
  rw [outEq, circEq] 
  exact ⟨maj, hBound⟩

end PrimeFiltration.OneField
