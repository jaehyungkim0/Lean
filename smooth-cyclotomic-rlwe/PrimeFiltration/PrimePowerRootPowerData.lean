import PrimeFiltration.PrimePowerWeylSharpBasis
import PrimeFiltration.PeriodRootPowerData

namespace PrimeFiltration

open QL QL.P01 Module NumberField Matrix Submodule OneField RankOne
open scoped Pointwise

/-- A power of a written field element, using its regular multiplication
matrix and the written coordinate vector of one. -/
noncomputable def primePowerPowCoeff {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : Fin n → ℚ) (k : ℕ) : Fin n → ℚ :=
  (periodRegular T x)^k *ᵥ fun i => (primePowerUnitRow T i : ℚ)

theorem primePowerPowCoeff_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerPowCoeff (T i) (x i) (k i) :=
  Poly.mulVec (Poly.const (1 : ℚ)) (Poly.matrix_pow (Poly.const (1 : ℚ)) (periodRegular_poly hT hx) hk)
    (Poly.lam (PolyEnum.fin hn) (((primePowerUnitRow_poly hn hT).weaken.app Poly.var).rat_intCast))

/-- The compressed ideal rows and the metric entry of a tensor power,
written in the ordinary one-row lattice data format. -/
noncomputable def primePowerWriteLinePower {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 1) (k : ℕ) : WrittenLattice n 1 :=
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j a => (x.1 0).2 j a / (x.1 0).1
  let R : Matrix (Fin n) (Fin n) ℚ := of (rankBasis n (periodIdealPower T C k))
  (fun _ => (R.den, R.num), fun _ _ => primePowerPowCoeff T (x.2 0 0) k)

theorem primePowerWriteLinePower_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 1}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerWriteLinePower (T i) (x i) (k i) := by
  let C (i : Γ.ι) : Matrix (Fin (n i)) (Fin (n i)) ℚ :=
    of fun j a => ((x i).1 0).2 j a / ((x i).1 0).1
  have en := PolyEnum.fin hn
  have rows : Poly Γ C := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    simp only [C, Matrix.of_apply]
    poly
  have pow := (periodIdealPower_poly hn hk hT rows).rankBasis en
  have metric := primePowerPowCoeff_poly hn hk hT ((hx.snd.app (Poly.const 0)).app (Poly.const 0))
  exact (Poly.lam PolyEnum.const (pow.matrix_den.weaken.mk pow.matrix_num.weaken)).mk
    (Poly.lam PolyEnum.const (Poly.lam PolyEnum.const metric.weaken.weaken))

/-- Compute the lower metric and the sharp basis of the squared line
directly from the initial written line and the lower exponent. -/
noncomputable def primePowerRootPowerData {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 1) (k : ℕ) :
    (Fin n → ℚ) × Matrix (Fin n) (Fin n) ℚ :=
  let h := primePowerPowCoeff T (x.2 0 0) k
  let y := primePowerWriteLinePower T x (2*k)
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j l => (y.1 0).2 j l / (y.1 0).1
  (h, periodSharpLineBasis T C (primePowerSharpRows T))

theorem primePowerRootPowerData_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 1}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerRootPowerData (T i) (x i) (k i) := by
  have en := PolyEnum.fin hn
  have h := primePowerPowCoeff_poly hn hk hT (hx.snd.app (Poly.const 0) |>.app (Poly.const 0))
  have y := primePowerWriteLinePower_poly hn ((Poly.un_const 2).un_mul hk) hT hx
  let C (i : Γ.ι) : Matrix (Fin (n i)) (Fin (n i)) ℚ :=
    of fun j l => ((primePowerWriteLinePower (T i) (x i) (2*k i)).1 0).2 j l /
      ((primePowerWriteLinePower (T i) (x i) (2*k i)).1 0).1
  have hC : Poly Γ C := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    simp only [C, Matrix.of_apply]
    have row := y.fst.app (Poly.const 0)
    exact (((row.snd.weaken.weaken.app Poly.var.weaken).app Poly.var).rat_intCast).rat_div
      row.fst.weaken.weaken.rat_natCast
  exact h.mk (periodSharpLineBasis_poly hn hT hC (primePowerSharpRows_poly hn hT))

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

theorem primePowerIdealPower_eq (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (C : Matrix (Fin n) (Fin n) ℚ) (I : FractionalIdealOf F)
    (basis : span ℤ (Set.range fun i => θ.equivFun.symm (C i)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ) (k : ℕ) :
    let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
    (periodIdealPower T C k).map read =
      ((I^k : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  change (periodIdealPower T C k).map read = _
  rw [periodIdealPower_span, Submodule.map_span]
  induction k with
  | zero =>
    simp only [rawPeriodPowers, pow_zero, FractionalIdeal.coe_one]
    rw [← Submodule.map_span]
    exact primePowerIntegerBasis_span B hB
  | succ k ih =>
    rw [rawPeriodPowers, pow_succ, FractionalIdeal.coe_mul, Submodule.restrictScalars_mul, ← ih, ← basis,
      Submodule.span_mul_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, b, ⟨j,rfl⟩, rfl⟩, rfl⟩
      rw [show read (periodProduct T a (C j)) = read a * read (C j) from decode_periodProduct_of_table hT a (C j)]
      exact Set.mul_mem_mul ⟨a, ha, rfl⟩ ⟨j, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨j,rfl⟩, rfl⟩
      exact ⟨periodProduct T a (C j), ⟨a, ha, C j, ⟨j,rfl⟩, rfl⟩,
        decode_periodProduct_of_table hT a (C j)⟩

theorem decode_primePowerPowCoeff (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1) (x : Fin n → ℚ) (k : ℕ) :
    θ.equivFun.symm (primePowerPowCoeff T x k) = (θ.equivFun.symm x)^k := by
  induction k with
  | zero =>
    simpa only [primePowerPowCoeff, pow_zero, one_mulVec] using hOne
  | succ k ih =>
    have step : primePowerPowCoeff T x (k+1) = periodProduct T x (primePowerPowCoeff T x k) := by
      simp only [primePowerPowCoeff, pow_succ' (periodRegular T x), ← mulVec_mulVec]
      rfl
    rw [step, decode_periodProduct_of_table hT, ih, ← pow_succ']

/-- The written rows denote the actual powered ideal, and the metric
entry decodes to the actual powered determinant metric. -/
theorem primePowerWriteLinePower_spec (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i) (x : WrittenLattice n 1) (I : FractionalIdealOf F)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ) (k : ℕ) :
    let y := primePowerWriteLinePower T x k
    Submodule.span ℤ (Set.range (idealVector θ y 0)) =
        ((I^k : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ ∧
      θ.equivFun.symm (y.2 0 0) = (θ.equivFun.symm (x.2 0 0))^k := by
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j a => (x.1 0).2 j a / (x.1 0).1
  let X := periodIdealPower T C k
  let R : Matrix (Fin n) (Fin n) ℚ := of (rankBasis n X)
  let y := primePowerWriteLinePower T x k
  refine ⟨?_, decode_primePowerPowCoeff hT hOne (x.2 0 0) k⟩
  have statement : X.FG := periodIdealPower_fg T C k
  have dim : QCoord.dim (Fin n → ℚ) = n := by
    change Enumeration.card (Fin n) * 1 = n
    simp
  have spanR := span_rankBasis statement ((finrank_le_qdim X).trans dim.le)
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  have eq : (idealVector θ y 0) = fun j => read (R j) := by
    funext j
    apply θ.equivFun.symm.injective.eq_iff.2
    funext a
    exact R.num_div_den j a
  change Submodule.span ℤ (Set.range (idealVector θ y 0)) = _
  rw [eq]
  have mapped := congrArg (Submodule.map read) spanR
  change (Submodule.span ℤ (Set.range (rankBasis n X))).map read = X.map read at mapped
  rw [Submodule.map_span, ← Set.range_comp' (fun t : Fin n → ℚ => read t) (rankBasis n X)] at mapped
  exact mapped.trans (primePowerIdealPower_eq hT B hB C I basis k)

theorem primePowerRootPowerData_spec (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i) (x : WrittenLattice n 1) (I : FractionalIdealOf F)
    (ne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) (k : ℕ) :
        let data := primePowerRootPowerData T x k
    θ.equivFun.symm data.1 = (θ.equivFun.symm (x.2 0 0))^k ∧
      IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => (I^k)^2))
        (fun j _ => θ.equivFun.symm (data.2 j)) := by
  let y := primePowerWriteLinePower T x (2*k)
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j l => (y.1 0).2 j l / (y.1 0).1
  have hb := (primePowerWriteLinePower_spec hT hOne B hB x I basis (2*k)).1
  have powEq : (I^k)^2 = I^(2*k) := by rw [← pow_mul, mul_comm]
  have cb : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      ((I^k)^2 : FractionalIdealOf F).1.restrictScalars ℤ := by
    rw [powEq]
    exact hb
  exact ⟨decode_primePowerPowCoeff hT hOne (x.2 0 0) k,
    primePowerSharpLineBasis_spec hT B hB C ((I^k)^2) (pow_ne_zero _ (pow_ne_zero _ ne)) cb⟩

end PrimeFiltration
