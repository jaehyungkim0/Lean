import PrimeFiltration.PeriodLatticeSamplerAnswer
import PrimeFiltration.PeriodSketchAcceptance

namespace PrimeFiltration.OneField
open QL Matrix NumberField Module

/-- Apply the rational coefficient matrix of a norm test to written
field coordinates. -/
def periodRoundingLift {n r k : ℕ} (L : Fin k → Fin k → Fin r → ℚ)
    (x : Fin r → Fin n → ℚ) : Matrix (Fin k) (Fin k) (Fin n → ℚ) :=
  of fun a b t => ∑ j, L a b j * x j t

theorem periodRoundingLift_poly {Γ : Ctx} {n r k : Γ.ι → ℕ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {x : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k) (hL : Poly Γ L) (hx : Poly Γ x) :
    Poly Γ fun i => periodRoundingLift (L i) (x i) := by
  let ek := PolyEnum.fin hk
  apply Poly.lam ek
  apply Poly.lam ek.weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (PolyEnum.fin hr).weaken.weaken.weaken)
  exact (((hL.weaken.weaken.weaken.weaken.app Poly.var.weaken.weaken.weaken).app
    Poly.var.weaken.weaken).app Poly.var).rat_mul
      ((hx.weaken.weaken.weaken.weaken.app Poly.var).app Poly.var.weaken)

theorem decode_periodRoundingLift {F : Type} [Field F] [NumberField F]
    {n r k : ℕ} (θ : Basis (Fin n) ℚ F) (L : Fin k → Fin k → Fin r → ℚ)
    (x : Fin r → Fin n → ℚ) :
    (periodRoundingLift L x).map θ.equivFun.symm =
      of (fun a b => ∑ j, (L a b j : F) * θ.equivFun.symm (x j)) := by
  ext a b
  change θ.equivFun.symm (fun t => ∑ j, L a b j * x j t) = _
  have e : (fun t => ∑ j, L a b j * x j t) = ∑ j, L a b j • x j := by
    funext t
    simp
  rw [e, map_sum]
  simp [Rat.smul_def]

/-- An exact rational semidefiniteness test of the decoded sample error. -/
def periodRoundingAccept {n r k : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ))
    (c x : Fin r → Fin n → ℚ) : Prop :=
  periodAbsLe T (periodRoundingLift L (x-c)) cap

theorem periodRoundingAccept_poly {Γ : Ctx} {n r k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {cap : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (Fin (n i) → ℚ)}
    {c x : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k) (hT : Poly Γ T)
    (hL : Poly Γ L) (hcap : Poly Γ cap) (hc : Poly Γ c) (hx : Poly Γ x) :
    Poly Γ fun i => periodRoundingAccept (T i) (L i) (cap i) (c i) (x i) := by
  have delta : Poly Γ fun i => x i - c i := by
    apply Poly.lam (PolyEnum.fin hr)
    apply Poly.lam (PolyEnum.fin hn).weaken
    simp only [Pi.sub_apply]
    poly
  exact periodAbsLe_poly hT (periodRoundingLift_poly hn hr hk hL delta) hcap

variable {p n r k : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodRoundingAccept_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ))
    (c x : Fin r → Fin n → ℚ) (lift : (Fin r → F) →ₗ[F] Matrix (Fin k) (Fin k) F)
    (formula : ∀ u a b, (lift u) a b = ∑ j, (L a b j : F) * u j) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodRoundingAccept T L cap c x ↔
      AbsLe (lift (fun j => θ.equivFun.symm (x j) - θ.equivFun.symm (c j)))
        (cap.map θ.equivFun.symm) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  change periodAbsLe T (periodRoundingLift L (x-c)) cap ↔ _
  have test := periodAbsLe_iff hz pres size realField (periodRoundingLift L (x-c)) cap
  dsimp only at test
  rw [test, decode_periodRoundingLift]
  have eq : (of fun a b => ∑ j, (L a b j : F) * θ.equivFun.symm ((x-c) j)) =
      lift (fun j => θ.equivFun.symm (x j) - θ.equivFun.symm (c j)) := by
    ext a b
    simp only [formula, of_apply, Pi.sub_apply, map_sub]
  rw [eq]

end PrimeFiltration.OneField
