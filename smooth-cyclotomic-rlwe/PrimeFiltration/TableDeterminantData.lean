import PrimeFiltration.TableRootPowerData
import PrimeFiltration.PrimePowerDeterminantData
import PrimeFiltration.PeriodDeterminantUniformSeed

namespace PrimeFiltration

open QL QL.P01 QL.Shape Module NumberField Matrix OneField RankOne

/-- Prepare a determinant Weyl line at the specified exponent. -/
noncomputable def tablePoweredDeterminant {n d : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n d) (k : ℕ) : WrittenLattice n 1 :=
  tableWriteLinePower T one (writtenDeterminantUniform T x) k

theorem tablePoweredDeterminant_poly {Γ : Ctx} {n d k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) (d i)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hk : PolyU Γ k) (hT : Poly Γ T) (hOne : Poly Γ one) (hx : Poly Γ x) :
    Poly Γ fun i => tablePoweredDeterminant (T i) (one i) (x i) (k i) :=
  tableWriteLinePower_poly hn hk hT hOne (writtenDeterminantUniform_poly hn hd hT hx)

variable {n d : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

/-- The powered writing presents the actual Weyl carrier and form. -/
theorem tablePoweredDeterminant_spec (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ)
    (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (v₀ : Place F) (x : WrittenLattice n d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) (hd : 0 < d) (k : ℕ) :
    let y := tablePoweredDeterminant T one x k
    let W := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
    (∀ v, v ∈ W.carrierModule ↔ ∀ i,
      v i ∈ Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (primePowerUniformLineRows y j))) ∧
    W.metric.Over (formMatrix (θ.equivFun.symm (y.2 0 0))) ∧ W.rank = 1 := by
  let y₀ := writtenDeterminantUniform T x
  let y := tablePoweredDeterminant T one x k
  let I := ∏ i, U.ideal i
  let H := θ.equivFun.symm (y₀.2 0 0)
  let W := (U.weyl (k • Shape.ω d d)).lat.reindex (uniformDeterminantCoordinate d k)
  obtain ⟨ideal, _⟩ := primePowerDeterminantUniform_spec hT B hB x U hx hd v₀
  obtain ⟨pos, W_eq⟩ := primePowerDeterminantUniform_weyl hT B hB x U hx hd v₀ k
  obtain ⟨rows, gram⟩ := tableWriteLinePower_spec hT one hOne B hB y₀ I ideal k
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
