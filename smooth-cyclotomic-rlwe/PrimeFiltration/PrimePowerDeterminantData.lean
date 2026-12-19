import PrimeFiltration.PrimePowerRootPowerData
import PrimeFiltration.PeriodDeterminantUniformSeed

namespace PrimeFiltration

open QL QL.P01 QL.Shape Module NumberField Matrix OneField RankOne

def primePowerUniformLineRows {n : ℕ} (x : WrittenLattice n 1) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => (x.1 0).2 i j / (x.1 0).1

theorem primePowerUniformLineRows_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {x : ∀ i, WrittenLattice (n i) 1} (hn : PolyEnum Γ fun i => Fin (n i)) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerUniformLineRows (x i) := by
  apply Poly.lam hn
  apply Poly.lam hn.weaken
  simp only [primePowerUniformLineRows]
  poly

/-- Prepare a determinant Weyl line at the specified exponent. -/
noncomputable def primePowerPoweredDeterminant {n d : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n d) (k : ℕ) : WrittenLattice n 1 :=
  primePowerWriteLinePower T (writtenDeterminantUniform T x) k

theorem primePowerPoweredDeterminant_poly {Γ : Ctx} {n d k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (d i)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hk : PolyU Γ k) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerPoweredDeterminant (T i) (x i) (k i) :=
  primePowerWriteLinePower_poly hn hk hT (writtenDeterminantUniform_poly hn hd hT hx)

variable {n d : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 1300000 in
theorem primePowerDeterminantUniform_spec (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (hd : 0 < d) (v₀ : Place F) :
    let y := writtenDeterminantUniform T x
    Submodule.span ℤ (Set.range (idealVector θ y 0)) =
      ((∏ i, U.ideal i : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ ∧
      θ.equivFun.symm (y.2 0 0) = U.T.det := by
  let y := writtenDeterminantUniform T x
  have ideal := writtenWeightIdeal_eq_of_table hT (primePowerIntegerBasis_span B hB) x U hx (fun _ => 1)
  dsimp only at ideal
  constructor
  · change Submodule.span ℤ (Set.range fun j : Fin n => θ.equivFun.symm
      (fun a => (writtenWeightIdeal T x (fun _ => 1)).2 j a / (writtenWeightIdeal T x (fun _ => 1)).1)) = _
    simpa only [idealPow, pow_one] using ideal
  · change θ.equivFun.symm (periodBirdDetCoeff T x.2) = _
    have one : θ.equivFun.symm (θ.equivFun (1 : F)) = 1 := θ.equivFun.symm_apply_apply _
    have det := decode_periodBirdDetCoeffWithOne hT (θ.equivFun (1 : F)) one x.2
    have eq : periodBirdDetCoeff T x.2 = periodBirdDetCoeffWithOne T (θ.equivFun (1 : F)) x.2 := by
      simp [periodBirdDetCoeff, periodBirdDetCoeffWithOne, hd]
    rw [eq, det, primePowerLatDataMetric_eq x U hx v₀]

/-- The written determinant identifies every intrinsic determinant-line
power in any positive lattice rank. -/
theorem primePowerDeterminantUniform_weyl (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (hd : 0 < d) (v₀ : Place F) (k : ℕ) :
    let H := θ.equivFun.symm ((writtenDeterminantUniform T x).2 0 0)
    ∃ positive : ∀ v : Place F, 0 < v H,
      (U.weyl (k • ω d d)).lat.reindex (uniformDeterminantCoordinate d k) =
        powerLine (∏ i, U.ideal i) H positive k := by
  let H := θ.equivFun.symm ((writtenDeterminantUniform T x).2 0 0)
  let e := uniformDeterminantCoordinate d k
  have h : H = U.T.det := (primePowerDeterminantUniform_spec hT B hB x U hx hd v₀).2
  have positive (v : Place F) : 0 < v H := by
    rw [h, RingHom.map_det]
    exact (U.pos v).det_pos
  refine ⟨positive, HermitianLattice.ext ?_ (Metric.ext (funext fun v => Matrix.ext fun i j => ?_))⟩
  · have ideals (Q : SST (k • ω d d)) : (U.weyl (k • ω d d)).ideal Q = (∏ i, U.ideal i)^k := by
      rw [Subsingleton.elim Q (ssTop (k • ω d d))]
      change idealPow U.ideal (top (k • ω d d)).wt = _
      rw [wt_top, idealPow, ← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      have hi := i.isLt
      simp [Shape.coe_smul, Shape.ω_apply, hi]
    ext z
    rw [HermitianLattice.mem_reindex]
    change (z ∘ e) ∈ directSumOfIdeals (U.weyl (k • ω d d)).ideal ↔
      z ∈ directSumOfIdeals (fun _ : Fin 1 => (∏ i, U.ideal i)^k)
    simp only [mem_directSumOfIdeals, ideals, Function.comp_apply]
    exact e.forall_congr (fun _ => Iff.rfl)
  · change v (ssForm (k • ω d d) U.T _ _) = v (H^k)
    rw [ssForm_top_det hd, h]

/-- The powered writing presents the actual Weyl carrier and form. -/
theorem primePowerPoweredDeterminant_spec (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (v₀ : Place F) (x : WrittenLattice n d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) (hd : 0 < d) (k : ℕ) :
    let y := primePowerPoweredDeterminant T x k
    let W := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
    (∀ v, v ∈ W.carrierModule ↔ ∀ i,
      v i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (primePowerUniformLineRows y j))) ∧
    W.metric.Over (formMatrix (θ.equivFun.symm (y.2 0 0))) ∧ W.rank = 1 := by
  let y₀ := writtenDeterminantUniform T x
  let y := primePowerPoweredDeterminant T x k
  let I := ∏ i, U.ideal i
  let H := θ.equivFun.symm (y₀.2 0 0)
  let W := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
  obtain ⟨ideal, _⟩ := primePowerDeterminantUniform_spec hT B hB x U hx hd v₀
  obtain ⟨pos, W_eq⟩ := primePowerDeterminantUniform_weyl hT B hB x U hx hd v₀ k
  obtain ⟨rows, gram⟩ := primePowerWriteLinePower_spec hT hOne B hB y₀ I ideal k
  change Submodule.span ℤ (Set.range (idealVector θ y 0)) =
    ((I^k : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ at rows
  change (∀ v, v ∈ W.carrierModule ↔ _) ∧ W.metric.Over _ ∧ W.rank = 1
  change W = powerLine I H pos k at W_eq
  rw [W_eq]
  have ne : I ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => U.ne i
  refine ⟨?_, ?_, power_rank I ne H pos k⟩
  · intro v
    change v ∈ directSumOfIdeals (fun _ : Fin 1 => I^k) ↔ _
    rw [mem_directSumOfIdeals]
    change (∀ i, v i ∈ I^k) ↔ ∀ i, v i ∈ Submodule.span ℤ (Set.range (idealVector θ y 0))
    rw [rows]
    rfl
  · intro v
    apply Matrix.ext
    intro i j
    change v (H^k) = v (θ.equivFun.symm (y.2 0 0))
    exact congrArg v gram.symm

end PrimeFiltration
