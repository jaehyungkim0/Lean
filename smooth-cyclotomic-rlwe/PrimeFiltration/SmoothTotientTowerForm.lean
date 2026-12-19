import PrimeFiltration.PrimePowerTowerForm
import PrimeFiltration.SmoothTotientDiscriminant

namespace PrimeFiltration

open QL QL.Descent RankOne Matrix Module NumberField OneField

/-- The coordinate of one is the ordinary trace of the corresponding dual
basis element. The normalized trace cancels the degree in the stored dual row. -/
noncomputable def tableUnit {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) : Fin n → ℚ :=
  fun j => periodNormalizedTrace T (primePowerSharpRows T j)

theorem tableUnit_correct {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T) :
    tableUnit T = θ.equivFun 1 := by
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have nz : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (dim ▸ Module.finrank_pos.ne')
  funext j
  rw [tableUnit, periodNormalizedTrace_eq_of_table hT, primePowerSharpRows_eq hT, tr_apply,
    map_smul, smul_eq_mul, dim, mul_div_cancel_left₀ _ nz]
  rw [θ.equivFun_apply, ← θ.traceDual_traceDual, Basis.traceDual_repr_apply,
    Algebra.traceForm_apply, one_mul, θ.traceDual_traceDual]

theorem tableUnit_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} (hn : PolyU Γ n) (hT : Poly Γ T) :
    Poly Γ fun i => tableUnit (T i) := by
  apply Poly.lam (PolyEnum.fin hn)
  exact periodNormalizedTrace_poly hn.toPoly.weaken hT.weaken ((primePowerSharpRows_poly hn hT).weaken.app Poly.var)

/-- Invert the written frame using the unit row of the actual basis. -/
noncomputable def tableFrameInverse {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  Matrix.of fun i j k =>
    periodSolve T B (Function.uncurry (Pi.single j (tableUnit T))) (i,k)

theorem tableFrameInverse_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) :
    Poly Γ fun i => tableFrameInverse (T i) (B i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  apply Poly.lam er
  apply Poly.lam er.weaken
  apply Poly.lam en.weaken.weaken
  let Δ₁ := Γ.all fun i => Fin (r i)
  let Δ₂ := Δ₁.all fun i => Fin (r i.1)
  have j : Poly Δ₂ (fun i => i.2.1) := Poly.var
  have a : Poly Δ₂ (fun i => i.1.2.1) := Poly.var.weaken
  have one : Poly Δ₂ (fun i => tableUnit (T i.1.1)) := (tableUnit_poly hn hT).weaken.weaken
  have zero : Poly Δ₂ (fun i => fun _ : Fin (n i.1.1) => (0 : ℚ)) :=
    Poly.lam en.weaken.weaken (Poly.const _)
  have column := Poly.pi_single er.weaken.weaken j one zero
  have flat : Poly Δ₂ (fun i => Function.uncurry (Pi.single i.2.1 (tableUnit (T i.1.1)))) := by
    apply Poly.lam (er.prod en).weaken.weaken
    exact (column.weaken.app Poly.var.fst).app Poly.var.snd
  exact (periodSolve_poly en.weaken.weaken er.weaken.weaken hT.weaken.weaken hB.weaken.weaken flat).weaken.app
    (a.weaken.mk Poly.var)

theorem tableFrameInverse_spec {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (inj : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    (tableFrameInverse T B).map θ.equivFun.symm = (B.map θ.equivFun.symm)⁻¹ := by
  let R := B.map θ.equivFun.symm
  have unit : IsUnit R.det := (isUnit_iff_isUnit_det R).1 (mulVec_injective_iff_isUnit.1 inj)
  apply Matrix.ext
  intro i j
  let y : Fin r × Fin n → ℚ := Function.uncurry (Pi.single j (tableUnit T))
  have column : readPeriodVector θ y = Pi.single j (1 : F) := by
    funext a
    rcases eq_or_ne a j with rfl | ne
    · simp only [readPeriodVector, y, Function.uncurry_apply_pair, Pi.single_eq_same]
      rw [tableUnit_correct hT, LinearEquiv.symm_apply_apply]
    · simp [readPeriodVector, y, Pi.single_eq_of_ne ne]
  change readPeriodVector θ (periodSolve T B y) i = R⁻¹ i j
  have solved := primePowerSolve_eq hT B y unit
  change readPeriodVector θ (periodSolve T B y) = R⁻¹ *ᵥ readPeriodVector θ y at solved
  rw [solved, column]
  simp [mulVec_single]


noncomputable def tableFormUnpull {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B H : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  let I := tableFrameInverse T B
  periodFieldMatMul T Iᵀ (periodFieldMatMul T H I)

theorem tableFormUnpull_spec {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B H : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (inj : Function.Injective (B.map θ.equivFun.symm).mulVec) :
    let I := (B.map θ.equivFun.symm)⁻¹
    (tableFormUnpull T B H).map θ.equivFun.symm = Iᵀ * (H.map θ.equivFun.symm * I) := by
  intro I
  unfold tableFormUnpull
  rw [periodFieldMatMul_decode_of_table hT, periodFieldMatMul_decode_of_table hT, Matrix.transpose_map,
    tableFrameInverse_spec hT B inj]

theorem tableFormUnpull_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B H : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) (hH : Poly Γ H) :
    Poly Γ fun i => tableFormUnpull (T i) (B i) (H i) := by
  have inv := tableFrameInverse_poly hn hr hT hB
  exact periodFieldMatMul_poly hn hr hT (Poly.transpose (PolyEnum.fin hr) inv (PolyEnum.fin hr))
    (periodFieldMatMul_poly hn hr hT hH inv)

/-- Write the lifted form with the scaled normalized trace-dual rows
of the upper basis. -/
noncomputable def towerFormWrite {n m d : ℕ} (p : ℕ)
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (P : Matrix (Fin (d*n)) (Fin m) ℚ)
    (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :
    Matrix (Fin 2) (Fin 2) (Fin m → ℚ) :=
  primePowerRelativeLiftWritten T U E P ((p : ℚ) • primePowerSharpRows T)
    (tableFormUnpull U R H)

theorem towerFormWrite_spec {n m d : ℕ}
    {K : Type} [Field K] [NumberField K] {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L} (incl : F ≤ L)
    {T : Fin m → Fin m → Fin m → ℚ} {U : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ}
    (hT : IsMultiplicationTable β T) (hU : IsMultiplicationTable α U)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (p : ℕ) (ids : Fin d → Fin m) (R H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ))
    (inj : Function.Injective (R.map α.equivFun.symm).mulVec) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
      let P := periodRelativeFrameInv (periodRelativeBlocks T E) ids
      let I := (R.map α.equivFun.symm)⁻¹
      (towerFormWrite p T U E P R H).map β.equivFun.symm =
        (2 : L) • periodRelativeLiftForm (periodRelativePlaneBasis b) β (p*m)
          (Iᵀ * (H.map α.equivFun.symm * I)) := by
  intro b sel P I
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  have dual (i : Fin m) :
      β.equivFun.symm (((p : ℚ) • primePowerSharpRows T) i) = ((p*m : ℕ) : L) * β.traceDual i := by
    change β.equivFun.symm ((p : ℚ) • primePowerSharpRows T i) = _
    rw [map_smul, primePowerSharpRows_eq hT, smul_smul, Rat.smul_def,
      Nat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
  unfold towerFormWrite
  rw [primePowerRelativeLiftWritten_spec incl hT hU hE (p*m) dual ids _ b sel,
    tableFormUnpull_spec hU R H inj]

theorem towerFormWrite_poly {Γ : Ctx} {p n m d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    {P : ∀ i, Matrix (Fin (d i*n i)) (Fin (m i)) ℚ}
    {R H : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d)
    (hT : Poly Γ T) (hU : Poly Γ U) (hE : Poly Γ E) (hP : Poly Γ P)
    (hR : Poly Γ R) (hH : Poly Γ H) :
    Poly Γ fun i => towerFormWrite (p i) (T i) (U i) (E i) (P i) (R i) (H i) := by
  have dual := primePowerSharpRows_poly hm hT
  have clear : Poly Γ fun i => (p i : ℚ) • primePowerSharpRows (T i) := by
    let em := PolyEnum.fin hm
    apply Poly.lam em
    apply Poly.lam em.weaken
    exact hp.weaken.weaken.rat_natCast.rat_mul
      ((dual.weaken.weaken.app Poly.var.weaken).app Poly.var)
  exact primePowerRelativeLiftWritten_poly hn hm hd hT hU hE hP clear
    (tableFormUnpull_poly hn ((Poly.un_const 2).un_mul hd) hU hR hH)

end PrimeFiltration
