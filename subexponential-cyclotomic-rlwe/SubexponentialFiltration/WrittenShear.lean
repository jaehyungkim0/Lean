import SubexponentialFiltration.PlaneEncoding
import SubexponentialFiltration.ShearProbability
import PrimeFiltration.SmoothTotientImprovementDraw
import PrimeFiltration.PeriodImprovementLineTransfer

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix NumberField Module PrimeFiltration OneField
open scoped ENNReal

/-- A Gaussian query on the trace-dual lattice in the supplied sharp basis. -/
noncomputable def independentShearSampler {n r D : ℕ} (m : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (Z : Fin D → Fin r → Fin n → ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) : QL.SamplingInstance :=
  let d := n * m^2
  let data := tableWrittenShear d T one q G χ
  primePowerLatticeSampler d T Z data.1 data.2.1 0 true

/-- Decode an integer Gaussian sample, reduce it along the integral
functional, and round the shear to a mesh controlled by the aspect ratio. -/
noncomputable def independentShearOutput {n r D : ℕ} (m : ℕ) (R : ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (Z : Fin D → Fin r → Fin n → ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (y : Fin D → ℤ) : WrittenImprovementSample n r :=
  let d := n * m^2
  let data := tableWrittenShear d T one q G χ
  writtenImprovementReduction (n*m) R T χ data.2.2 (tableLatticeAnswer T Z y)

/-- The sampler and the subsequent classical computation are an actual
oracle algorithm in the existing machine model. -/
noncomputable def independentShearDraw {n r D : ℕ} (m : ℕ) (R : ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (Z : Fin D → Fin r → Fin n → ℚ) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) : Alg SamplingAndCoins (WrittenImprovementSample n r) :=
  (sample (independentShearSampler m T one Z q G χ)).bind fun y =>
    Alg.step [] (independentShearOutput m R T one Z q G χ y)

section Written

variable {Γ : Ctx} {m n r D : Γ.ι → ℕ}
  {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
  {Z : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
  {q G : ∀ i, WrittenCovariance (n := n i) (r := r i)}
  {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ} {R : Γ.ι → ℚ}

theorem independentShearSampler_poly
    (hm : Poly Γ m) (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D)
    (hT : Poly Γ T) (hOne : Poly Γ one) (hZ : Poly Γ Z)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) :
    Poly Γ fun i => independentShearSampler (m i) (T i) (one i) (Z i) (q i) (G i) (χ i) := by
  have hd := hn.toPoly.nat_mul (hm.nat_pow (Poly.un_const 2))
  have shear := tableWrittenShear_poly hn hr hd hT hOne hq hG hχ
  unfold independentShearSampler
  exact primePowerLatticeSampler_poly hn hr hD hd hT hZ shear.fst shear.snd.fst
    (Poly.lam (PolyEnum.fin hr) (Poly.lam (PolyEnum.fin hn.weaken) (Poly.const _))) (Poly.const _)

theorem independentShearOutput_poly
    (hm : Poly Γ m) (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D)
    (hT : Poly Γ T) (hOne : Poly Γ one) (hZ : Poly Γ Z)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) (hR : Poly Γ R)
    {y : ∀ i, Fin (D i) → ℤ} (hy : Poly Γ y) :
    Poly Γ fun i => independentShearOutput (m i) (R i) (T i) (one i) (Z i)
      (q i) (G i) (χ i) (y i) := by
  have hd := hn.toPoly.nat_mul (hm.nat_pow (Poly.un_const 2))
  have shear := tableWrittenShear_poly hn hr hd hT hOne hq hG hχ
  unfold independentShearOutput
  exact writtenImprovementReduction_poly (hn.toPoly.nat_mul hm) hn hr hR hT hχ
    shear.snd.snd (tableLatticeAnswer_poly hn hr hD hT hZ hy)

theorem independentShearDraw_feas (cs : ℕ)
    (hm : Poly Γ m) (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D)
    (hT : Poly Γ T) (hOne : Poly Γ one) (hZ : Poly Γ Z)
    (hq : Poly Γ q) (hG : Poly Γ G) (hχ : Poly Γ χ) (hR : Poly Γ R) :
    Feas Γ (fun _ => baseAns cs) fun i =>
      independentShearDraw (m i) (R i) (T i) (one i) (Z i) (q i) (G i) (χ i) := by
  unfold independentShearDraw
  exact (Feas.sample (cs := cs)
    (independentShearSampler_poly hm hn hr hD hT hOne hZ hq hG hχ)).bind
      (Feas.step [] (independentShearOutput_poly hm.weaken hn.weaken hr.weaken hD.weaken
        hT.weaken hOne.weaken hZ.weaken hq.weaken hG.weaken hχ.weaken hR.weaken Poly.var))

end Written

end SubexponentialFiltration
