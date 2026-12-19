import PrimeFiltration.TableDeterminantData
import PrimeFiltration.SmoothTotientDiscriminant
import PrimeFiltration.PrimePowerLineSeed

namespace PrimeFiltration

open QL QL.P01 NumberField Matrix Module OneField RankOne

/-- Determinant seed at a requested tensor exponent. -/
noncomputable def smoothDeterminantSeed {m d : ℕ} (p : ℕ)
    (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℚ) (one : Fin (m+1) → ℚ) (x : WrittenLattice (m+1) d) (k : ℕ) :
    (Fin (m+1) → ℚ) × ℚ :=
  let L := tablePoweredDeterminant T one x k
  periodLineSeed p T (L.2 0 0) (primePowerUniformLineRows L)

theorem smoothDeterminantSeed_poly {Γ : Ctx} {m k p d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i+1) → Fin (m i+1) → Fin (m i+1) → ℚ} {one : ∀ i, Fin (m i+1) → ℚ}
    {x : ∀ i, WrittenLattice (m i+1) (d i)}
    (hm : PolyU Γ m) (hd : PolyU Γ d) (hk : PolyU Γ k) (hp : Poly Γ p) (hT : Poly Γ T) (hOne : Poly Γ one) (hx : Poly Γ x)
    (pos : ∀ i, let y := tablePoweredDeterminant (T i) (one i) (x i) (k i)
      (periodLineGram (T i) (y.2 0 0) (primePowerUniformLineRows y)).PosDef) :
    Poly Γ fun i => smoothDeterminantSeed (p i) (T i) (one i) (x i) (k i) := by
  have nn := hm.un_succ
  have hx := tablePoweredDeterminant_poly nn hd hk hT hOne hx
  have hh := (hx.snd.app (Poly.const 0)).app (Poly.const 0)
  exact periodLineSeed_poly hm hp hT hh (primePowerUniformLineRows_poly (PolyEnum.fin nn) hx) pos

variable {p m d : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin (m+1)) ℚ F}
    {T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℚ} [IsTotallyReal F]

theorem smoothDeterminantSeed_pos (hT : IsMultiplicationTable θ T) (one : Fin (m+1) → ℚ)
    (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin (m+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (v₀ : Place F) (x : WrittenLattice (m+1) d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) (hd : 0 < d) (k : ℕ) :
    let y := tablePoweredDeterminant T one x k
    (periodLineGram T (y.2 0 0) (primePowerUniformLineRows y)).PosDef := by
  let y := tablePoweredDeterminant T one x k
  let W := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
  obtain ⟨carrier, metric, rank⟩ := tablePoweredDeterminant_spec hT one hOne B hB v₀ x U hx hd k
  exact periodLineGram_pos_of_table hT (y.2 0 0) (primePowerUniformLineRows y) W carrier metric rank

/-- The seed is an integral form on the actual Weyl line, with a placewise
scale bounded in terms of the original lattice degree and the exponent. -/
theorem smoothDeterminantSeed_spec (hz : IsPrimitiveRoot ζ (p))
    (B : Basis (Fin (m+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin (m+1) → ℚ)
    (hOne : θ.equivFun.symm one = 1)
    (v₀ : Place F) (x : WrittenLattice (m+1) d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) (hd : 0 < d) (k : ℕ) :
    let ans := smoothDeterminantSeed p T one x k
    let W := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
    let φ := formMatrix (θ.equivFun.symm ans.1)
    W.IsIntegralForm φ ∧ 0 < ans.2 ∧
      (∀ v : Place F, W.IsAtMostAt v (φ.map v) ((ans.2 : ℝ) • W.metric.gram v)) ∧
        Real.log (ans.2 : ℝ) ≤ 2*(k*U.lat.deg) + (m+1 : ℕ)*Real.log 2 + 2*Real.log (p : ℕ) := by
  let y := tablePoweredDeterminant T one x k
  let W := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
  obtain ⟨carrier, metric, rank⟩ := tablePoweredDeterminant_spec hT one hOne B hB v₀ x U hx hd k
  have deg : W.deg = k * U.lat.deg := by
    dsimp only [W]
    rw [((U.weyl (k • Shape.ω d d)).lat.rk_deg_reindex (uniformDeterminantCoordinate d k)).2, U.deg_weyl_top]
  have mp : 0 < p := NeZero.pos p
  have seed := periodLineSeed_spec_of_table hT mp (fun z h => cyclotomic_clearIntermediateTraceDual hz F z (fun y hy => h ⟨y,hy⟩))
    (y.2 0 0) (primePowerUniformLineRows y) W carrier metric rank
  dsimp only at seed
  rw [deg] at seed
  exact seed

end PrimeFiltration
