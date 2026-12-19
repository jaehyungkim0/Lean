import PrimeFiltration.PeriodRankOneWrittenTrial

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Module NumberField Matrix

/-- Compute the lower metric and the sharp basis of the squared line
directly from the initial written line and the lower exponent. -/
noncomputable def periodRootPowerData {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (x : WrittenLattice n 1) (k : ℕ) :
    (Fin n → ℚ) × Matrix (Fin n) (Fin n) ℚ :=
  let h := periodPowCoeff T (x.2 0 0) k
  let y := periodWriteLinePower T x (2*k)
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j l => (y.1 0).2 j l / (y.1 0).1
  (h, periodSharpLineBasis T C D)

theorem periodRootPowerData_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {x : ∀ i, WrittenLattice (n i) 1}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hD : Poly Γ D) (hx : Poly Γ x) :
    Poly Γ fun i => periodRootPowerData (T i) (D i) (x i) (k i) := by
  have en := PolyEnum.fin hn
  have h := periodPowCoeff_poly en hk hT (hx.snd.app (Poly.const 0) |>.app (Poly.const 0))
  have y := periodWriteLinePower_poly hn ((Poly.un_const 2).un_mul hk) hT hx
  let C (i : Γ.ι) : Matrix (Fin (n i)) (Fin (n i)) ℚ :=
    of fun j l => ((periodWriteLinePower (T i) (x i) (2*k i)).1 0).2 j l /
      ((periodWriteLinePower (T i) (x i) (2*k i)).1 0).1
  have hC : Poly Γ C := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    simp only [C, Matrix.of_apply]
    have row := y.fst.app (Poly.const 0)
    exact (((row.snd.weaken.weaken.app Poly.var.weaken).app Poly.var).rat_intCast).rat_div
      row.fst.weaken.weaken.rat_natCast
  exact h.mk (periodSharpLineBasis_poly hn hT hC hD)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodRootPowerData_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (x : WrittenLattice n 1) (I : FractionalIdealOf F)
    (ne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin n) (Fin n) ℚ := .of (periodSharpRows p n (writeCells A))
    let data := periodRootPowerData T D x k
    θ.equivFun.symm data.1 = (θ.equivFun.symm (x.2 0 0))^k ∧
      IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => (I^k)^2))
        (fun j _ => θ.equivFun.symm (data.2 j)) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D : Matrix (Fin n) (Fin n) ℚ := .of (periodSharpRows p n (writeCells A))
  let y := periodWriteLinePower T x (2*k)
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j l => (y.1 0).2 j l / (y.1 0).1
  have hb := (periodWriteLinePower_spec hz pres size x I basis (2*k)).1
  have powEq : (I^k)^2 = I^(2*k) := by rw [← pow_mul, mul_comm]
  have cb : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      ((I^k)^2 : FractionalIdealOf F).1.restrictScalars ℤ := by
    rw [powEq]
    exact hb
  exact ⟨decode_periodPowCoeff hz pres size (x.2 0 0) k,
    periodSharpLineBasis_spec hz pres size C ((I^k)^2) (pow_ne_zero _ (pow_ne_zero _ ne)) cb⟩

end PrimeFiltration.RankOne
