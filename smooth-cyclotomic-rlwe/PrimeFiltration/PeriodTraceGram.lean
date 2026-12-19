import PrimeFiltration.PeriodProjectionTrial
import QL.Data.Matrix.Definite
import QL.NumberField.Place.Above
import QL.LinAlg.Positive.Spectral

namespace PrimeFiltration.OneField
open QL Module NumberField Matrix Finset

/-- The rational Gram matrix of the unnormalized field trace on period
coordinates. This uses exact rational field arithmetic throughout. -/
def periodTraceGram {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Matrix (Fin r × Fin n) (Fin r × Fin n) ℚ :=
  of fun (i,a) (j,b) => Matrix.trace (periodRegular T
    (periodProduct T (fun t => T t a b) (B i j)))

theorem periodTraceGram_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hT : Poly Γ T) (hB : Poly Γ B) :
    Poly Γ fun i => periodTraceGram (T i) (B i) := by
  have en := hT.enum_of_fun
  have rank := hB.enum_of_fun
  let I := fun i => Fin (r i) × Fin (n i)
  let Δ := (Γ.all I).all fun u => I u.1
  apply Poly.lam (rank.prod en)
  apply Poly.lam (rank.prod en).weaken
  have left : Poly Δ fun u => u.1.2.1 := Poly.var.weaken
  have right : Poly Δ fun u => u.2.1 := Poly.var
  have v : Poly Δ fun u t => T u.1.1 t u.1.2.1.2 u.2.1.2 := by
    apply Poly.lam en.weaken.weaken
    exact (((hT.weaken.weaken.weaken.app Poly.var).app left.snd.weaken).app right.snd.weaken)
  have w := (hB.weaken.weaken.app left.fst).app right.fst
  have M := periodRegular_poly hT.weaken.weaken (periodProduct_poly hT.weaken.weaken v w)
  simp only [periodTraceGram, Matrix.of_apply]
  exact Poly.trace (Poly.const (1 : ℚ)) M

private noncomputable def placeChange {E : Type} [Field E] [NumberField E] {n r : ℕ}
    (θ : Basis (Fin n) ℚ E) (places : Fin n → Place E) :
    Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
  of fun (i,w) (j,a) => if i = j then places w (θ a) else 0

private noncomputable def placeChangeInv {E : Type} [Field E] [NumberField E] {n r : ℕ}
    (θ : Basis (Fin n) ℚ E) (places : Fin n → Place E) :
    Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ :=
  of fun (i,a) (j,w) => if i = j then places w (θ.traceDual a) else 0

private theorem placeChange_mul_inv {E : Type} [Field E] [NumberField E] {n r : ℕ}
    (θ : Basis (Fin n) ℚ E) (places : Fin n ↪ Place E) :
    (placeChange (r := r) θ places) * placeChangeInv θ places = 1 := by
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases eq : i = j
  · subst j
    simp [Matrix.mul_apply, Fintype.sum_prod_type, placeChange, placeChangeInv,
      ite_mul, mul_ite, realEmbeddingSelector, places.injective.eq_iff, Matrix.one_apply]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, placeChange, placeChangeInv,
      ite_mul, mul_ite, eq]

private theorem blockDiagonal_psd {r n : ℕ} (B : Fin n → Matrix (Fin r) (Fin r) ℝ) :
    (blockDiagonal B).PosSemidef ↔ ∀ w, (B w).PosSemidef := by
  refine ⟨fun h w => ?_, fun h => Matrix.posSemidef_iff_dotProduct_mulVec.2 ⟨?_, ?_⟩⟩
  · have eq : (blockDiagonal B).submatrix (fun i => (i,w)) (fun i => (i,w)) = B w :=
      Matrix.ext fun i j => blockDiagonal_apply_eq B i j w
    rw [← eq]
    exact h.submatrix _
  · ext ⟨i,w⟩ ⟨j,z⟩
    by_cases eq : w = z
    · subst z
      simpa using (h w).isHermitian.apply i j
    · simp [blockDiagonal_apply, eq, Ne.symm eq]
  · intro x
    have qform : star x ⬝ᵥ (blockDiagonal B *ᵥ x) =
        ∑ w, star (fun i => x (i,w)) ⬝ᵥ (B w *ᵥ fun i => x (i,w)) := by
      simp only [dotProduct, mulVec, Fintype.sum_prod_type, blockDiagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, mem_univ, ite_true, Pi.star_apply, star_trivial]
      exact Finset.sum_comm
    rw [qform]
    exact Finset.sum_nonneg fun w _ => (h w).dotProduct_mulVec_nonneg _

private theorem periodTraceGram_congr_of_table {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (places : Fin n ≃ Place F)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    let D := B.map θ.equivFun.symm
    let X := placeChange (r := r) θ places
    (periodTraceGram T B).map (Rat.castHom ℝ) =
      Xᵀ * blockDiagonal (fun w => D.map (places w)) * X := by
  classical
  let _ : AllPlaces F ℝ := ⟨by rw [← Fintype.card_congr places, Fintype.card_fin, Module.finrank_eq_card_basis θ,
    Fintype.card_fin]⟩
  let X := placeChange (r := r) θ places
  let D := B.map θ.equivFun.symm
  let M := blockDiagonal (fun w => D.map (places w))
  have application (i j : Fin r) (a w : Fin n) :
      (Xᵀ * M) (i,a) (j,w) = places w (θ a) * places w (D i j) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, transpose_apply, X, placeChange, Matrix.of_apply,
      M, blockDiagonal_apply, Matrix.map_apply, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true,
      ite_mul, zero_mul]
  ext ⟨i,a⟩ ⟨j,b⟩
  change ((Matrix.trace (periodRegular T (periodProduct T (fun t => T t a b) (B i j))) : ℚ) : ℝ) =
    (Xᵀ * M * X) (i,a) (j,b)
  have basisMul : θ.equivFun.symm (fun t => T t a b) = θ a * θ b := by
    apply θ.equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext t
    exact hT t a b
  rw [periodRegular_eq_of_table hT, ← Algebra.trace_eq_matrix_trace θ,
    decode_periodProduct_of_table hT, basisMul, QL.trace_eq_sum,
    ← (places.sum_comp fun v => v (θ a * θ b * θ.equivFun.symm (B i j)))]
  have xEntry (l : Fin r) (w : Fin n) : X (l,w) (j,b) = if l = j then places w (θ b) else 0 := rfl
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [xEntry, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ite_true, map_mul]
  exact Finset.sum_congr rfl fun w _ => by rw [application]; simp only [D, Matrix.map_apply]; ring

private theorem periodTraceGram_psd_of_places {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (places : Fin n ≃ Place F)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    (periodTraceGram T B).PosSemidef ↔ ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef := by
  classical
  let X := placeChange (r := r) θ places
  let Y := placeChangeInv (r := r) θ places
  let D := B.map θ.equivFun.symm
  let M := blockDiagonal (fun w => D.map (places w))
  rw [← Matrix.posSemidef_map_ratCast_iff, periodTraceGram_congr_of_table hT places]
  change (Xᵀ * M * X).PosSemidef ↔ ∀ v : Place F, (D.map v).PosSemidef
  have right : X * Y = 1 := placeChange_mul_inv θ places.toEmbedding
  have hermX : Xᴴ = Xᵀ := by ext i j; rfl
  have hermY : Yᴴ = Yᵀ := by ext i j; rfl
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · have enc := h.conjTranspose_mul_mul_same Y
    have restore : Yᵀ * (Xᵀ * M * X) * Y = M := by
      calc
        _ = (Yᵀ * Xᵀ) * M * (X * Y) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [← transpose_mul, right, transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [hermY, restore] at enc
    exact places.apply_symm_apply v ▸ (blockDiagonal_psd _).1 enc (places.symm v)
  · rw [← hermX]
    exact ((blockDiagonal_psd _).2 (fun w => h (places w))).conjTranspose_mul_mul_same X

/-- Test positivity at every real place from any verified table. -/
theorem periodTraceGram_psd_of_table {n r : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    (periodTraceGram T B).PosSemidef ↔ ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef := by
  classical
  have card : Fintype.card (Fin n) = Fintype.card (Place F) := by
    rw [Fintype.card_fin, card_place, finrank_eq_card_basis θ, Fintype.card_fin]
  exact periodTraceGram_psd_of_places hT (Fintype.equivOfCardEq card) B

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- Over a totally real presented field, one rational PSD test is
equivalent to positivity of the original matrix at every real place. -/
theorem periodTraceGram_psd (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    (periodTraceGram T B).PosSemidef ↔ ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosSemidef := by
  obtain ⟨places, _⟩ := writePeriodValues_error hz pres realField
  exact periodTraceGram_psd_of_places (periodMultiplicationTable_eq hz pres size) places B

/-- The period-coordinate matrix representing the identity over the field. -/
def periodIdentity (n r : ℕ) : Matrix (Fin r) (Fin r) (Fin n → ℚ) :=
  of fun i j _ => if i = j then -1 else 0

/-- A rational lower bound using the written identity in the selected basis. -/
noncomputable def periodMetricLowerWithIdentity {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (I B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : ℚ :=
  let G := periodTraceGram T B
  let G₀ := periodTraceGram T I
  (G.det / G.trace^(r*n-1)) / (G₀.trace + 1)

theorem periodMetricLowerWithIdentity_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {I B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hI : Poly Γ I)
    (hB : Poly Γ B) : Poly Γ fun i => periodMetricLowerWithIdentity (T i) (I i) (B i) := by
  let main := periodTraceGram_poly hT hB
  let identity := periodTraceGram_poly hT hI
  let det := Poly.det (Poly.const (1 : ℚ)) main
  let tr := Poly.trace (Poly.const (1 : ℚ)) main
  let trId := Poly.trace (Poly.const (1 : ℚ)) identity
  exact (det.rat_div (tr.rat_pow ((hr.un_mul hn).un_sub (Poly.un_const 1)))).rat_div
    (trId.rat_add (Poly.const (1 : ℚ)))

/-- The identity is the all-minus-one vector in the prime-conductor basis. -/
noncomputable def periodMetricLower {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ)) : ℚ :=
  periodMetricLowerWithIdentity T (periodIdentity n r) B

theorem periodMetricLower_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hB : Poly Γ B) :
    Poly Γ fun i => periodMetricLower (T i) (B i) := by
  have nEnum := PolyEnum.fin hn
  have rEnum := PolyEnum.fin hr
  have unity : Poly Γ fun i => periodIdentity (n i) (r i) := by
    apply Poly.lam rEnum
    apply Poly.lam rEnum.weaken
    apply Poly.lam nEnum.weaken.weaken
    simp only [periodIdentity, Matrix.of_apply]
    poly
  exact periodMetricLowerWithIdentity_poly hn hr hT unity hB

open scoped MatrixOrder in
/-- The written trace-Gram bound is valid for any basis and its true identity. -/
theorem periodMetricLowerWithIdentity_spec {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (places : Fin n ≃ Place F)
    (I B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (identity : I.map θ.equivFun.symm = 1)
    (positive : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosDef) :
    let τ := periodMetricLowerWithIdentity T I B
    0 < τ ∧ ∀ v : Place F, (τ : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (B.map θ.equivFun.symm).map v := by
  classical
  let X := placeChange (r := r) θ places
  let Y := placeChangeInv (r := r) θ places
  let D := B.map θ.equivFun.symm
  let M := blockDiagonal (fun w => D.map (places w))
  let G := (periodTraceGram T B).map (Rat.castHom ℝ)
  let G₀ := (periodTraceGram T I).map (Rat.castHom ℝ)
  let τ := (periodMetricLowerWithIdentity T I B : ℝ)
  have xy : X * Y = 1 := placeChange_mul_inv θ places.toEmbedding
  have yx : Y * X = 1 := mul_eq_one_comm.mp xy
  have inputGram : G = Xᵀ * M * X := periodTraceGram_congr_of_table hT places B
  have identityGram : G₀ = Xᵀ * X := by
    have h := periodTraceGram_congr_of_table hT places I
    change G₀ = Xᵀ * blockDiagonal (fun w => (I.map θ.equivFun.symm).map (places w)) * X at h
    rw [identity] at h
    have eq : blockDiagonal (fun w : Fin n =>
        (1 : Matrix (Fin r) (Fin r) F).map (places w)) = 1 := by
      ext ⟨i,a⟩ ⟨j,b⟩
      by_cases ia : i = j <;> by_cases ab : a = b <;>
        simp [blockDiagonal_apply, Matrix.one_apply, ia, ab]
    rw [eq, Matrix.mul_one] at h
    exact h
  have blockPos : M.PosDef := by
    apply ((blockDiagonal_psd _).2 fun w => (positive (places w)).posSemidef).posDef_iff_det_ne_zero.2
    rw [Matrix.det_blockDiagonal]
    exact Finset.prod_ne_zero_iff.2 fun w _ => (positive (places w)).det_pos.ne'
  have gramPos : G.PosDef := by
    rw [inputGram]
    exact blockPos.conjTranspose_mul_mul_same (mulVec_injective_of_mul_eq_one yx)
  have idPsd : G₀.PosSemidef := by
    rw [identityGram]
    exact posSemidef_conjTranspose_mul_self X
  have traceNonneg : 0 ≤ G₀.trace := idPsd.trace_nonneg
  have idBound : G₀ ≤ (G₀.trace + 1) • 1 := by
    obtain ⟨O, e, spec⟩ := idPsd.isSymm.exists_spectral
    have e0 := spec.posSemidef_iff.1 idPsd
    refine (spec.le_iff (spec.const (G₀.trace + 1))).2 fun i => ?_
    rw [spec.trace_eq]
    exact (Finset.single_le_sum (fun j _ => e0 j) (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  have formula : τ = (G.det / G.trace^(r*n-1)) / (G₀.trace + 1) := by
    simp only [τ, periodMetricLowerWithIdentity, Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_one]
    have determinant : ((periodTraceGram T B).det : ℝ) = G.det :=
      (Rat.castHom ℝ).map_det (periodTraceGram T B)
    have mainTrace : ((periodTraceGram T B).trace : ℝ) = G.trace := by
      simp [G, Matrix.trace]
    have idTrace : ((periodTraceGram T I).trace : ℝ) = G₀.trace := by
      simp [G₀, Matrix.trace]
    rw [determinant, mainTrace, idTrace]
  have τ0 : 0 < τ := by
    rw [formula]
    have power : 0 < G.trace^(r*n-1) := by
      rcases isEmpty_or_nonempty (Fin r × Fin n) with empty | nonempty
      · have zero : r*n = 0 := by
          have c : Fintype.card (Fin r × Fin n) = 0 := Fintype.card_eq_zero_iff.mpr empty
          rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at c
        simp [zero]
      · exact pow_pos gramPos.trace_pos _
    exact div_pos (div_pos gramPos.det_pos power) (by positivity)
  refine ⟨Rat.cast_pos.mp τ0, fun v => ?_⟩
  have eig := gramPos.det_div_trace_pow_smul_one_le
  have gramBound : τ • G₀ ≤ G := by
    refine (smul_le_smul_of_nonneg_left idBound τ0.le).trans ?_
    rw [smul_smul, formula]
    have cancel : (G.det / G.trace^(r*n-1) / (G₀.trace+1)) * (G₀.trace+1) =
        G.det / G.trace^(r*n-1) := div_mul_cancel₀ _ (by positivity)
    rw [cancel]
    simpa using eig
  have restore := Matrix.conj_mono gramBound Yᵀ
  have left : Yᵀ * (τ • G₀) * Y = τ • 1 := by
    rw [identityGram, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc
      _ = (Yᵀ * Xᵀ) * (X * Y) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [← transpose_mul, xy, transpose_one, Matrix.one_mul]
  have right : Yᵀ * G * Y = M := by
    rw [inputGram]
    calc
      _ = (Yᵀ * Xᵀ) * M * (X * Y) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [← transpose_mul, xy, transpose_one, Matrix.one_mul, Matrix.mul_one]
  rw [transpose_transpose, left, right, Matrix.le_iff] at restore
  have block := restore.submatrix (fun j => (j,places.symm v))
  rw [Matrix.le_iff]
  convert block using 1
  ext i j
  simp [M, D, τ, Matrix.submatrix_apply, Matrix.one_apply, Equiv.apply_symm_apply]

open scoped MatrixOrder in
/-- Positive definite input at every real place gives a positive computed
bound valid at every place. -/
theorem periodMetricLower_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (B : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (positive : ∀ v : Place F, ((B.map θ.equivFun.symm).map v).PosDef) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let τ := periodMetricLower T B
    0 < τ ∧ ∀ v : Place F, (τ : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (B.map θ.equivFun.symm).map v := by
  classical
  obtain ⟨places, _⟩ := writePeriodValues_error hz pres realField
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  have identity : (periodIdentity n r).map θ.equivFun.symm = 1 := by
    apply Matrix.ext
    intro i j
    by_cases eq : i = j
    · subst j
      simpa only [periodIdentity, Matrix.of_apply, Matrix.map_apply, ite_true, Matrix.one_apply_eq]
        using decode_periodOne hz pres
    · simp only [periodIdentity, Matrix.of_apply, Matrix.map_apply, ite_eq_right eq, Matrix.one_apply_ne eq]
      exact θ.equivFun.symm.map_zero
  exact periodMetricLowerWithIdentity_spec (periodMultiplicationTable_eq hz pres size) places
    (periodIdentity n r) B identity positive

end PrimeFiltration.OneField
