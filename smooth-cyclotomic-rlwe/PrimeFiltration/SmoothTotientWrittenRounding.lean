import PrimeFiltration.SmoothTotientPlaceValues

namespace PrimeFiltration

open QL Module NumberField Matrix OneField

/-- Round a written rational place tuple to dyadic coordinates in the supplied field basis. -/
noncomputable def smoothRoundPlaces {m n d : ℕ} [NeZero m] (p : ℕ)
    (B : Matrix (Fin n) (Fin d) ℚ) (T : Fin d → Fin d → Fin d → ℚ) (x : Fin d → ℚ) : Fin d → ℤ :=
  let D := smoothDualValues (m := m) (p + powerCosineExtra x) B T
  fun j => ⌊(2:ℚ)^p * (D *ᵥ x) j⌋

theorem smoothRoundPlaces_poly {Γ : Ctx} {m n d p : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {B : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ} {T : ∀ i, Fin (d i) → Fin (d i) → Fin (d i) → ℚ}
    {x : ∀ i, Fin (d i) → ℚ} (hm : PolyU Γ m) (hn : PolyU Γ n) (hd : PolyU Γ d) (hp : PolyU Γ p)
    (hB : Poly Γ B) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => smoothRoundPlaces (m := m i) (p i) (B i) (T i) (x i) := by
  let D := smoothDualValues_poly hm hn hd (hp.un_add (powerCosineExtra_poly hx)) hB hT
  let y := Poly.mulVec (QL.Poly.const (1 : ℚ)) D hx
  have q := ((QL.Poly.const (2 : ℕ)).nat_pow hp).rat_natCast
  apply Poly.lam (PolyEnum.fin hd)
  simpa only [smoothRoundPlaces,Nat.cast_pow,Nat.cast_ofNat] using (q.weaken.rat_mul (y.weaken.app Poly.var)).rat_floor

theorem realEmbedding_mul_traceDual {d : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (c : Basis (Fin d) ℚ F) (v : Fin d ≃ Place F) :
    (of fun i j => v i (c j)) * (of fun j i => v i (c.traceDual j)) = 1 := by
  apply (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).mp
  ext i j
  change ∑ k, v k (c.traceDual i) * v k (c j) = _
  simp_rw [← map_mul]
  rw [v.sum_comp (fun w => w (c.traceDual i * c j)), ← QL.trace_eq_sum, c.trace_traceDual_mul]
  by_cases eq : i = j <;> simp [eq, Ne.symm, Matrix.one_apply]

/-- The computed integer vector gives simultaneous absolute error at all real places. -/
theorem smoothRoundPlaces_error {m d : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) [IsTotallyReal F] (c : Basis (Fin d) ℚ F)
    (B : Matrix (Fin (root.powerBasis ℚ).dim) (Fin d) ℚ)
    (cols : ∀ j, B.col j = (root.powerBasis ℚ).basis.equivFun (c j : K))
    {T : Fin d → Fin d → Fin d → ℚ} (hT : IsMultiplicationTable c T)
    {M : ℝ} (short : ∀ (v : Place F) j, |v (c j)| ≤ M) :
    ∃ places : Fin d ≃ Place F, ∀ (x : Fin d → ℚ) (p : ℕ) i,
      let z := smoothRoundPlaces (m := m) p B T x
      |(∑ j, places i (c j) * ((z j : ℝ)/(2:ℝ)^p)) - (x i : ℝ)| ≤ d*M*(2*(2⁻¹ : ℝ)^p) := by
  obtain ⟨v,_,err⟩ := smoothDualValues_error root F c B cols hT
  refine ⟨v,fun x p i => ?_⟩
  intro z
  let k := p + powerCosineExtra x
  let D := smoothDualValues (m := m) k B T
  let A := of fun j w => v w (c.traceDual j)
  let V := of fun w j => v w (c j)
  let X (w : Fin d) := (x w : ℝ)
  let y := A *ᵥ X
  let q := (2 : ℝ)^p
  have pos : 0 < q := by positivity
  have dual (j : Fin d) : |((D *ᵥ x) j : ℝ) - y j| ≤ (2⁻¹ : ℝ)^p := by
    change |(↑(∑ w, D j w * x w) : ℝ) - ∑ w, A j w * X w| ≤ _
    simp only [Rat.cast_sum, Rat.cast_mul, ← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    have bound := Rat.cast_le (K := ℝ).mpr (le_two_pow_ceilLog (∑ w, |x w|))
    push_cast at bound
    calc
      _ ≤ ∑ w, (2⁻¹ : ℝ)^k * |X w| := Finset.sum_le_sum fun w _ => by
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (err k j w) (abs_nonneg _)
      _ ≤ (2⁻¹ : ℝ)^k * (2 : ℝ)^powerCosineExtra x := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left bound (by positivity)
      _ = _ := by rw [show k = _ from rfl,pow_add,mul_assoc,← mul_pow,inv_mul_cancel₀ (by norm_num),one_pow,mul_one]
  have coord (j : Fin d) : |(z j : ℝ)/q - y j| ≤ 2*(2⁻¹ : ℝ)^p := by
    let a := (D *ᵥ x) j
    have floorL := Rat.cast_le (K := ℝ).mpr (Int.floor_le ((2:ℚ)^p*a))
    have floorU := Rat.cast_lt (K := ℝ).mpr (Int.lt_floor_add_one ((2:ℚ)^p*a))
    change (↑((z j : ℤ) : ℚ) : ℝ) ≤ _ at floorL
    change _ < (↑(((z j : ℤ) : ℚ) + 1) : ℝ) at floorU
    push_cast at floorL floorU
    have dist : |(z j : ℝ)/q - (a : ℝ)| ≤ (2⁻¹ : ℝ)^p := by
      rw [inv_pow, ← one_div, div_sub' pos.ne',abs_div,abs_of_pos pos]
      apply div_le_div_of_nonneg_right _ pos.le
      apply abs_le.mpr
      dsimp only [q]
      constructor <;> linarith
    have tri := abs_add_le ((z j : ℝ)/q - (a : ℝ)) ((a : ℝ) - y j)
    rw [sub_add_sub_cancel] at tri
    linarith [dual j]
  have back : V *ᵥ y = X := by rw [show y = _ from rfl,mulVec_mulVec,realEmbedding_mul_traceDual c v,one_mulVec]
  change |(∑ j, V i j * ((z j : ℝ)/q)) - X i| ≤ _
  rw [← back, show (V *ᵥ y) i = ∑ j, V i j * y j from rfl, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _j : Fin d, M * (2*(2⁻¹ : ℝ)^p) := Finset.sum_le_sum fun j _ => by
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (short _ _) (coord j) (abs_nonneg _) ((abs_nonneg _).trans (short (v i) j))
    _ = _ := by simp [mul_assoc]

end PrimeFiltration
