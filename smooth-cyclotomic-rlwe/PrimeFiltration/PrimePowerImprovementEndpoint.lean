import PrimeFiltration.PrimePowerPlaneAccept
import PrimeFiltration.PrimePowerTowerLine
import PrimeFiltration.PeriodImprovementEndpointTestCost

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent QL.Maps Matrix NumberField Module OneField

/-- On the chosen line, the rationally computed field functional recovers
the scalar coefficient of each vector. A sum of squares avoids selecting
a nonzero coordinate. -/
noncomputable def primePowerLineCoefficient {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (y : Fin r → Fin n → ℚ) : (Fin r → Fin n → ℚ) →ₗ[ℤ] (Fin n → ℚ) :=
  ((periodRegular T (primePowerInverse T (periodDotProduct T y y))).mulVecLin.restrictScalars ℤ).comp
    (periodWrittenDot T y)

noncomputable def primePowerLineCoefficients {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (y : Fin r → Fin n → ℚ) :
    Submodule ℤ (Fin n → ℚ) :=
  X.map (primePowerLineCoefficient T y)

theorem primePowerLineCoefficient_apply {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (y x : Fin r → Fin n → ℚ) :
    primePowerLineCoefficient T y x =
      periodProduct T (primePowerInverse T (periodDotProduct T y y)) (periodDotProduct T y x) := by
  simp [primePowerLineCoefficient, periodWrittenDot_apply, periodProduct]

theorem primePowerLineCoefficients_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {X : ∀ i, Submodule ℤ (Fin (r i) → Fin (n i) → ℚ)} {y : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hX : Poly Γ X) (fg : ∀ i, (X i).FG)
    (hy : Poly Γ y) : Poly Γ fun i => primePowerLineCoefficients (T i) (X i) (y i) := by
  let Δ := Γ.all fun i => Fin (r i) → Fin (n i) → ℚ
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) :=
    Poly.lam (PolyEnum.fin hn) (Poly.const 0)
  have a := primePowerInverse_poly hn hT (periodDotProduct_poly hn hr hT hy hy)
  have x : Poly Δ fun i => i.2.1 := Poly.var
  have out := periodProduct_poly hT.weaken a.weaken
    (periodDotProduct_poly hn.weaken hr.weaken hT.weaken hy.weaken x)
  exact Poly.zmap zero hX (out.congr fun i => (primePowerLineCoefficient_apply _ _ _).symm) fg

/-- A candidate cut can finish only when its intrinsic rank is one and
the canonical written row passes the purity and degree tests. -/
noncomputable def primePowerImprovementEndpointTest {n r δ g j : ℕ}
    {hg : g ∈ Set.Ioo 0 δ} (e : Fin r ≃ SST ((2*j) • ω δ g))
    (T : Fin n → Fin n → Fin n → ℚ) (G : WrittenCovariance (n := n) (r := r))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (x : ℚ) : Option (Fin r → Fin n → ℚ) := by
  classical
  let y := writtenImprovementLineRow X
  exact if finrank ℤ X = n ∧ writtenEndpointPure (hg := hg) e T y ∧
    writtenImprovementLineDegree T G (primePowerLineCoefficients T X y) y x then some y else none

section
variable {n r δ g j : ℕ} {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ}
variable [Part3.Apps] [Pow2Rule]

theorem primePowerEndpointPure_iff (hT : IsMultiplicationTable θ T)
    (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (y : Fin r → Fin n → ℚ) :
    writtenEndpointPure (hg := hg) e T y ↔ (calculus U hg j).Pure (periodReadTableau θ e y) := by
  classical
  let u := periodReadTableau θ e y
  let pairs := Equiv.prodCongr e e
  apply forall_congr'
  intro a
  apply imp_congr_right
  intro _
  let f := Enumeration.equiv (SST a.1.nu)
  let M := (ssMap a.1.R).submatrix f pairs
  let w := writtenEndpointTensor T y
  let B := ssR E a.1.R
  change periodRatLinear M w = 0 ↔ B *ᵥ tensorOfTwo u u = 0
  have wit : (fun k => θ.equivFun.symm (w k)) = tensorOfTwo u u ∘ pairs := by
    funext k
    change θ.equivFun.symm (periodProduct T (y k.1) (y k.2)) =
      θ.equivFun.symm (y (e.symm (e k.1))) * θ.equivFun.symm (y (e.symm (e k.2)))
    rw [decode_periodProduct_of_table hT, e.symm_apply_apply, e.symm_apply_apply]
  have formula :
      (fun k => θ.equivFun.symm (periodRatLinear M w k)) =
      (B *ᵥ tensorOfTwo u u) ∘ f := by
    rw [decode_periodRatLinear, wit]
    funext k
    change ((fun l => B (f k) l) ∘ pairs) ⬝ᵥ (tensorOfTwo u u ∘ pairs) = _
    exact periodDot_reindex pairs _ _
  constructor
  · intro h
    rw [h] at formula
    funext k
    have val := congrFun formula (f.symm k)
    change θ.equivFun.symm 0 = (B *ᵥ tensorOfTwo u u) (f (f.symm k)) at val
    change (B *ᵥ tensorOfTwo u u) k = (0 : E)
    simpa only [map_zero, f.apply_symm_apply] using val.symm
  · intro h
    funext k
    apply θ.equivFun.symm.injective
    change θ.equivFun.symm (periodRatLinear M w k) = θ.equivFun.symm (0 : Fin n → ℚ)
    rw [map_zero]
    have hk := congrFun formula k
    change θ.equivFun.symm (periodRatLinear M w k) = (B *ᵥ tensorOfTwo u u) (f k) at hk
    rw [h] at hk
    exact hk

end

section
variable {n r δ g j : ℕ} {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ}
variable {I : Type} [Fintype I]

theorem primePowerLineCoefficients_eq (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (e : Fin r ≃ I) (v : Place E)
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (y : Fin r → Fin n → ℚ)
    (nonzero : periodReadTableau θ e y ≠ 0)
    (J : FractionalIdealOf E)
    (decoded : X.map (periodReadTableau θ e) =
      (idealLine J (periodReadTableau θ e y)).restrictScalars ℤ) :
    (primePowerLineCoefficients T X y).map (θ.equivFun.symm.restrictScalars ℤ).toLinearMap =
      NumberFields.grp J := by
  let read := periodReadTableau θ e
  let u := read y
  have decodeDot (a b : Fin r → Fin n → ℚ) :
      θ.equivFun.symm (periodDotProduct T a b) = read a ⬝ᵥ read b := by
    have h := decode_periodDotProduct_of_table hT a b
    have eq (w : Fin r → Fin n → ℚ) : (fun i => θ.equivFun.symm (w i)) = read w ∘ e := by
      funext i
      change θ.equivFun.symm (w i) = θ.equivFun.symm (w (e.symm (e i)))
      rw [e.symm_apply_apply]
    rwa [eq a, eq b, periodDot_reindex] at h
  have nrm : u ⬝ᵥ u ≠ 0 := by
    intro zero
    have h := congrArg v zero
    rw [map_dotProduct, map_zero] at h
    have each : ∀ i, v (u i) * v (u i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v (u j)))).1 h _ (Finset.mem_univ i)
    apply nonzero
    funext i
    apply v.injective
    rw [Pi.zero_apply, map_zero]
    exact mul_self_eq_zero.1 (each i)
  have eval {x : Fin r → Fin n → ℚ} {c : E} (line : read x = c • u) :
      θ.equivFun.symm (primePowerLineCoefficient T y x) = c := by
    have nz : periodDotProduct T y y ≠ 0 := fun h => nrm
      ((decodeDot y y).symm.trans (h ▸ θ.equivFun.symm.map_zero))
    rw [primePowerLineCoefficient_apply, decode_periodProduct_of_table hT, primePowerInverse_eq hT hOne _ nz,
      decodeDot, decodeDot, line, dotProduct_smul, smul_eq_mul]
    change (u ⬝ᵥ u)⁻¹*(c*(u ⬝ᵥ u)) = c
    field_simp
  ext c
  constructor
  · rintro ⟨a,⟨x,hx,rfl⟩,rfl⟩
    have hx' : read x ∈ idealLine J u := by
      have mem : read x ∈ X.map read := ⟨x,hx,rfl⟩
      rwa [decoded] at mem
    obtain ⟨b,hb,h⟩ := hx'
    change θ.equivFun.symm (primePowerLineCoefficient T y x) ∈ J
    rwa [eval h.symm]
  · intro hc
    have mem : c • u ∈ X.map read := by
      rw [decoded]
      exact smul_mem_idealLine hc u
    obtain ⟨x,hx,eq⟩ := mem
    exact ⟨primePowerLineCoefficient T y x,⟨x,hx,rfl⟩,eval eq⟩

variable [IsTotallyReal E]

set_option maxHeartbeats 1200000 in
theorem primePowerImprovementLineDegree_iff (hT : IsMultiplicationTable θ T)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (e : Fin r ≃ I) (G : WrittenCovariance (n := n) (r := r))
    (X : Submodule ℤ (Fin n → ℚ)) (fg : X.FG)
    (y : Fin r → Fin n → ℚ) (ynz : periodReadTableau θ e y ≠ 0)
    (J : FractionalIdealOf E) (Jnz : J ≠ 0)
    (Jwrite : X.map (θ.equivFun.symm.restrictScalars ℤ).toLinearMap = NumberFields.grp J)
    (H : Metric E I) (hOver : H.Over (decodeTableauForm θ e G)) {x : ℚ} (hx : 0 < x) :
    writtenImprovementLineDegree T G X y x ↔ Real.log x ≤ 2*H.degree (idealLine J (periodReadTableau θ e y)) := by
  classical
  let C := Matrix.of (rankBasis n X)
  let u := periodReadTableau θ e y
  let B := decodeTableauForm θ e G
  let v := periodDotProduct T y (fun i => periodDotProduct T (G i) y)
  let d := H.degree (idealLine J u)
  let m := (periodRegular T v).det
  have Cnorm : |C.det| = FractionalIdeal.absNorm J := primePowerGroupDet_absNorm B₀ hB₀ X fg Jnz Jwrite
  have bEq : G.map θ.equivFun.symm = B.submatrix e e := by
    ext i j
    simp only [B, decodeTableauForm, Matrix.map_apply, Matrix.submatrix_apply, e.symm_apply_apply]
  have yEq : (fun i => θ.equivFun.symm (y i)) = u ∘ e := by
    funext i
    change θ.equivFun.symm (y i) = θ.equivFun.symm (y (e.symm (e i)))
    rw [e.symm_apply_apply]
  have mulVec : (fun i => θ.equivFun.symm (periodDotProduct T (G i) y)) =
      (B *ᵥ u) ∘ e := by
    funext i
    have h := decode_periodDotProduct_of_table hT (G i) y
    change θ.equivFun.symm (periodDotProduct T (G i) y) =
      (fun a => (G.map θ.equivFun.symm) i a) ⬝ᵥ (fun a => θ.equivFun.symm (y a)) at h
    rw [bEq, yEq] at h
    change _ = ((fun a => B (e i) a) ∘ e) ⬝ᵥ (u ∘ e) at h
    rwa [periodDot_reindex] at h
  have scalar : θ.equivFun.symm v = u ⬝ᵥ B *ᵥ u := by
    have eq := decode_periodDotProduct_of_table hT y (fun i => periodDotProduct T (G i) y)
    change θ.equivFun.symm v = _ at eq
    rwa [yEq, mulVec, periodDot_reindex] at eq
  have mEq : m = Algebra.norm ℚ (u ⬝ᵥ B *ᵥ u) := by
    change (periodRegular T v).det = _
    rw [periodRegular_eq_of_table hT, ← Algebra.norm_eq_matrix_det θ, scalar]
  have detCalc : (gramOn B.bilin (fun _ : Unit => u)).det = u ⬝ᵥ B *ᵥ u := by
    rw [det_unique]
    rfl
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have expEq : Real.exp (-(2*(n : ℝ)*d)) = ((C.det^2*m : ℚ) : ℝ) := by
    have h := hOver.exp_deg_eq (isPseudoBasis_idealLine Jnz ynz)
    change Real.exp (-(2*(finrank ℚ E : ℝ)*d)) = _ at h
    rw [normDet, show (∏ _ : Unit, J) = J by simp, detCalc, ← mEq, ← Cnorm, sq_abs] at h
    simpa only [dim] using h
  change C.det^2*m*x^n ≤ 1 ↔ Real.log x ≤ 2*d
  rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, Rat.cast_pow, Rat.cast_one, ← expEq]
  have castX : (x : ℝ)^n = Real.exp ((n : ℝ)*Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log (Rat.cast_pos.2 hx)]
  rw [castX, ← Real.exp_add, ← Real.exp_zero, Real.exp_le_exp]
  have npos : (0 : ℝ) < n := by rw [← dim]; exact Nat.cast_pos.2 finrank_pos
  calc
    _ ↔ (n : ℝ)*(Real.log x-2*d) ≤ 0 := by ring_nf
    _ ↔ _ := ⟨fun h => sub_nonpos.1 (nonpos_of_mul_nonpos_right h npos),
      fun h => mul_nonpos_of_nonneg_of_nonpos npos.le (sub_nonpos.2 h)⟩

end

section
variable {n r δ g j : ℕ} {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ E}
    {T : Fin n → Fin n → Fin n → ℚ}
variable [IsTotallyReal E] [Part3.Apps] [Pow2Rule]

set_option maxHeartbeats 1500000 in
/-- The exact written endpoint test is equivalent to the intrinsic
rank, purity and degree tests for the saturated cut. -/
theorem primePowerImprovementEndpointTest_iff (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ) (v : Place E)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (G : WrittenCovariance (n := n) (r := r))
    (metric : (calculus U hg j).L.metric.Over (decodeTableauForm θ e G))
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (fg : X.FG) {x : ℚ} (hx : 0 < x)
    (decode : X.map (periodReadTableau θ e) =
      ((calculus U hg j).L.intersection J).restrictScalars ℤ) :
    let C := calculus U hg j
    let y := writtenImprovementLineRow X
    primePowerImprovementEndpointTest (hg := hg) e T G X x = some y ↔
      finrank E J = 1 ∧ C.Pure (periodReadTableau θ e y) ∧
        Real.log x ≤ 2*C.L.metric.degree (C.L.intersection J) := by
  classical
  intro C y
  let read := periodReadTableau θ e
  let Y := C.L.intersection J
  let u := read y
  have hn : 0 < n := by
    rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
    exact finrank_pos
  have Yrank : moduleRank Y = finrank E J := C.L.rk_saturatedCut J
  have Xrank : finrank ℤ X = finrank E J*n := (periodImprovementRank_eq θ e X Y decode).trans
    (congrArg (fun z => z*n) Yrank)
  have rankTest : finrank ℤ X = n ↔ finrank E J = 1 := by
    rw [Xrank]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_right hn (h.trans (one_mul _).symm),
      fun h => h ▸ one_mul _⟩
  by_cases rk : finrank E J = 1
  · have writtenRank := rankTest.2 rk
    obtain ⟨ymem,ynz⟩ := writtenImprovementLineRow_mem X fg (by simpa only [writtenRank] using hn)
    have uNZ : u ≠ 0 := fun h => ynz (periodReadTableau_injective θ e (h.trans read.map_zero.symm))
    have uMem : u ∈ Y := by
      have h : u ∈ X.map read := ⟨y,ymem,rfl⟩
      rwa [decode] at h
    have Yfg := C.L.fg_of_le (C.L.intersection_le J)
    obtain ⟨I,Inz,Yline⟩ :=
      exists_eq_idealLine Yfg (Yrank.trans rk) (Submodule.subset_span uMem) uNZ
    have Xline : X.map read = (idealLine I u).restrictScalars ℤ := by rw [decode, Yline]
    have coef := primePowerLineCoefficients_eq hT hOne e v X y uNZ I Xline
    have d := primePowerImprovementLineDegree_iff hT B hB e G (primePowerLineCoefficients T X y)
      (fg.map _) y uNZ I Inz coef C.L.metric metric hx
    have pure := primePowerEndpointPure_iff hT U hg e y
    change (if finrank ℤ X = n ∧ writtenEndpointPure (hg := hg) e T y ∧
      writtenImprovementLineDegree T G (primePowerLineCoefficients T X y) y x
      then some y else none) = some y ↔ _
    simp only [writtenRank, true_and, rk, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
    exact and_congr pure (d.trans (by rw [← Yline]))
  · have h := mt rankTest.1 rk
    change (if finrank ℤ X = n ∧ writtenEndpointPure (hg := hg) e T y ∧
      writtenImprovementLineDegree T G (primePowerLineCoefficients T X y) y x
      then some y else none) = some y ↔ _
    simp [h, rk]

set_option maxHeartbeats 1400000 in
/-- The canonical written row passes the endpoint test whenever the
rank-one cut contains a surviving pure witness at the required degree. -/
theorem primePowerImprovementEndpointTest_of_witness (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Basis (Fin n) ℤ (𝓞 E)) (hB : ∀ i, (B i : E) = θ i)
    (U : LatData E (Fin δ)) (hg : g ∈ Set.Ioo 0 δ) (v : Place E)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (G : WrittenCovariance (n := n) (r := r))
    (metric : (calculus U hg j).L.metric.Over (decodeTableauForm θ e G))
    (J : Submodule E (SST ((2*j) • ω δ g) → E))
    (X : Submodule ℤ (Fin r → Fin n → ℚ)) (fg : X.FG) {x : ℚ} (hx : 0 < x)
    (decode : X.map (periodReadTableau θ e) =
      ((calculus U hg j).L.intersection J).restrictScalars ℤ)
    (small : finrank E J ≤ 1)
    {u : SST ((2*j) • ω δ g) → E} (uMem : u ∈ J) (uNZ : u ≠ 0)
    (pure : (calculus U hg j).Pure u)
    (deg : Real.log x ≤ 2*(calculus U hg j).L.metric.degree ((calculus U hg j).L.line u).1) :
    primePowerImprovementEndpointTest (hg := hg) e T G X x = some (writtenImprovementLineRow X) := by
  classical
  let C := calculus U hg j
  let read := periodReadTableau θ e
  let y := writtenImprovementLineRow X
  have rank : finrank E (Submodule.span E {u}) = 1 := finrank_span_singleton uNZ
  have span : Submodule.span E {u} = J :=
    Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).2 uMem) (rank ▸ small)
  have Jrank : finrank E J = 1 := span ▸ rank
  have dim : finrank ℚ E = n := by simpa using finrank_eq_card_basis θ
  have npos : 0 < n := dim ▸ finrank_pos
  have Xrank := periodImprovementRank_eq θ e X (C.L.intersection J) decode
  rw [show moduleRank (C.L.intersection J) = finrank E J from C.L.rk_saturatedCut J, Jrank, one_mul] at Xrank
  obtain ⟨qy,_⟩ := writtenImprovementLineRow_mem X fg (by rw [Xrank]; exact npos)
  have mapped : read y ∈ X.map read := ⟨y,qy,rfl⟩
  rw [decode] at mapped
  have ymem : read y ∈ J := (HermitianLattice.mem_intersection C.L.toHermitianLattice |>.1 mapped).2
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.1 (span.symm ▸ ymem)
  have pure' : C.Pure (read y) := by
    rw [← hc]
    intro a ha
    have id : tensorOfTwo (c • u) (c • u) = c^2 • tensorOfTwo u u := by
      funext v
      simp only [tensorOfTwo_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [id, mulVec_smul, pure a ha, smul_zero]
  apply (primePowerImprovementEndpointTest_iff hT hOne B hB U hg v e G metric J X fg hx decode).2
  refine ⟨Jrank,pure',?_⟩
  rw [← span]
  exact deg

end

private noncomputable abbrev width {Γ : Ctx} (δ g j : Γ.ι → ℕ) (i : Γ.ι) :=
  Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))

set_option maxHeartbeats 1100000 in
theorem primePowerImprovementEndpointTest_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, WrittenCovariance (n := n i) (r := width δ g j i)}
    {X : ∀ i, Submodule ℤ (Fin (width δ g j i) → Fin (n i) → ℚ)} {x : Γ.ι → ℚ}
    (hT : Poly Γ T) (hG : Poly Γ G) (hX : Poly Γ X) (fg : ∀ i, (X i).FG) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerImprovementEndpointTest (hg := hg i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (T i) (G i) (X i) (x i) := by
  classical
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ (width δ g j) :=
    (Maps.Family.alpha (hg := hg) hδ hg' hm roomBound).base.enum.enumCard
  have row := writtenImprovementLineRow_poly hn hr hX
  have rank := hX.un_zrank.toPoly.eq hn.toPoly
  have pure := writtenEndpointPure_poly hg hn hδ hg' hj roomBound hT row
  have coef := primePowerLineCoefficients_poly hn hr hT hX fg row
  have deg := writtenImprovementLineDegree_poly hn hr hT hG coef row hx
  let e i := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
  let y i := writtenImprovementLineRow (X i)
  have ok : Poly Γ fun i => finrank ℤ (X i) = n i ∧ writtenEndpointPure (hg := hg i) (e i) (T i) (y i) ∧
      writtenImprovementLineDegree (T i) (G i) (primePowerLineCoefficients (T i) (X i) (y i)) (y i) (x i) :=
    (rank.decide.bool_and (pure.decide.bool_and deg.decide)).eq_true.congr_iff
      fun _ => by simp only [Bool.and_eq_true, decide_eq_true_eq, e, y]
  exact Poly.ite' ok row.some Poly.none

end PrimeFiltration
