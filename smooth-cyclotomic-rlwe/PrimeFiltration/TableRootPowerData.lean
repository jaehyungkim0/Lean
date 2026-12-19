import PrimeFiltration.PrimePowerRootPowerData

namespace PrimeFiltration

open QL QL.P01 Module NumberField Matrix Submodule OneField RankOne
open scoped Pointwise

/-- A power of a written field element, using its regular multiplication
matrix and the written coordinate vector of one. -/
noncomputable def tablePowCoeff {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : Fin n → ℚ) (k : ℕ) : Fin n → ℚ :=
  (periodRegular T x)^k *ᵥ one

theorem tablePowCoeff_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {x : ∀ i, Fin (n i) → ℚ}
    (hk : PolyU Γ k) (hT : Poly Γ T) (hOne : Poly Γ one) (hx : Poly Γ x) :
    Poly Γ fun i => tablePowCoeff (T i) (one i) (x i) (k i) :=
  Poly.mulVec (Poly.const (1 : ℚ)) (Poly.matrix_pow (Poly.const (1 : ℚ)) (periodRegular_poly hT hx) hk)
    hOne

/-- The compressed ideal rows and the metric entry of a tensor power,
written in the ordinary one-row lattice data format. -/
noncomputable def tableWriteLinePower {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 1) (k : ℕ) : WrittenLattice n 1 :=
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j a => (x.1 0).2 j a / (x.1 0).1
  let R : Matrix (Fin n) (Fin n) ℚ := of (rankBasis n (periodIdealPower T C k))
  (fun _ => (R.den, R.num), fun _ _ => tablePowCoeff T one (x.2 0 0) k)

theorem tableWriteLinePower_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 1}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hOne : Poly Γ one) (hx : Poly Γ x) :
    Poly Γ fun i => tableWriteLinePower (T i) (one i) (x i) (k i) := by
  let C (i : Γ.ι) : Matrix (Fin (n i)) (Fin (n i)) ℚ :=
    of fun j a => ((x i).1 0).2 j a / ((x i).1 0).1
  have en := PolyEnum.fin hn
  have rows : Poly Γ C := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    simp only [C, Matrix.of_apply]
    poly
  have pow := (periodIdealPower_poly hn hk hT rows).rankBasis en
  have metric := tablePowCoeff_poly hk hT hOne ((hx.snd.app (Poly.const 0)).app (Poly.const 0))
  exact (Poly.lam PolyEnum.const (pow.matrix_den.weaken.mk pow.matrix_num.weaken)).mk
    (Poly.lam PolyEnum.const (Poly.lam PolyEnum.const metric.weaken.weaken))

/-- Compute the lower metric and the sharp basis of the squared line
directly from the initial written line and the lower exponent. -/
noncomputable def tableRootPowerData {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 1) (k : ℕ) :
    (Fin n → ℚ) × Matrix (Fin n) (Fin n) ℚ :=
  let h := tablePowCoeff T one (x.2 0 0) k
  let y := tableWriteLinePower T one x (2*k)
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j l => (y.1 0).2 j l / (y.1 0).1
  (h, periodSharpLineBasis T C (primePowerSharpRows T))

theorem tableRootPowerData_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 1}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hOne : Poly Γ one) (hx : Poly Γ x) :
    Poly Γ fun i => tableRootPowerData (T i) (one i) (x i) (k i) := by
  have en := PolyEnum.fin hn
  have h := tablePowCoeff_poly hk hT hOne (hx.snd.app (Poly.const 0) |>.app (Poly.const 0))
  have y := tableWriteLinePower_poly hn ((Poly.un_const 2).un_mul hk) hT hOne hx
  let C (i : Γ.ι) : Matrix (Fin (n i)) (Fin (n i)) ℚ :=
    of fun j l => ((tableWriteLinePower (T i) (one i) (x i) (2*k i)).1 0).2 j l /
      ((tableWriteLinePower (T i) (one i) (x i) (2*k i)).1 0).1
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

theorem decode_tablePowCoeff (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ)
    (hOne : θ.equivFun.symm one = 1) (x : Fin n → ℚ) (k : ℕ) :
    θ.equivFun.symm (tablePowCoeff T one x k) = (θ.equivFun.symm x)^k := by
  induction k with
  | zero =>
    simpa only [tablePowCoeff, pow_zero, one_mulVec] using hOne
  | succ k ih =>
    have step : tablePowCoeff T one x (k+1) = periodProduct T x (tablePowCoeff T one x k) := by
      simp only [tablePowCoeff, pow_succ' (periodRegular T x), ← mulVec_mulVec]
      rfl
    rw [step, decode_periodProduct_of_table hT, ih, ← pow_succ']

/-- The written rows denote the actual powered ideal, and the metric
entry decodes to the actual powered determinant metric. -/
theorem tableWriteLinePower_spec (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ)
    (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i) (x : WrittenLattice n 1) (I : FractionalIdealOf F)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ) (k : ℕ) :
    let y := tableWriteLinePower T one x k
    Submodule.span ℤ (Set.range (idealVector θ y 0)) =
        ((I^k : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ ∧
      θ.equivFun.symm (y.2 0 0) = (θ.equivFun.symm (x.2 0 0))^k := by
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j a => (x.1 0).2 j a / (x.1 0).1
  let X := periodIdealPower T C k
  let R : Matrix (Fin n) (Fin n) ℚ := of (rankBasis n X)
  let y := tableWriteLinePower T one x k
  refine ⟨?_, decode_tablePowCoeff hT one hOne (x.2 0 0) k⟩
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

theorem tableRootPowerData_spec (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ)
    (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i) (x : WrittenLattice n 1) (I : FractionalIdealOf F)
    (ne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) (k : ℕ) :
        let data := tableRootPowerData T one x k
    θ.equivFun.symm data.1 = (θ.equivFun.symm (x.2 0 0))^k ∧
      IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => (I^k)^2))
        (fun j _ => θ.equivFun.symm (data.2 j)) := by
  let y := tableWriteLinePower T one x (2*k)
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j l => (y.1 0).2 j l / (y.1 0).1
  have hb := (tableWriteLinePower_spec hT one hOne B hB x I basis (2*k)).1
  have powEq : (I^k)^2 = I^(2*k) := by rw [← pow_mul, mul_comm]
  have cb : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      ((I^k)^2 : FractionalIdealOf F).1.restrictScalars ℤ := by
    rw [powEq]
    exact hb
  exact ⟨decode_tablePowCoeff hT one hOne (x.2 0 0) k,
    primePowerSharpLineBasis_spec hT B hB C ((I^k)^2) (pow_ne_zero _ (pow_ne_zero _ ne)) cb⟩

end PrimeFiltration
