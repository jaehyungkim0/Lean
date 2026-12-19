import SubexponentialFiltration.PlaneSeed

namespace SubexponentialFiltration

open QL QL.P01 Matrix NumberField Module

noncomputable def seedScalarDegree {F : Type} [Field F] [NumberField F]
    (I : FractionalIdealOf F) (g : F) : ℝ :=
  -Real.log (FractionalIdeal.absNorm I) / finrank ℚ F -
    mean (fun v : Place F => Real.log (v g)) / 2

def seedBlockIndex (i j a : Fin 2) := if a = 0 then i else j

noncomputable def seedProductData {F : Type} [Field F] [NumberField F]
    (U : LatData F (Fin 2)) (i j : Fin 2) (g h : F)
    (gp : ∀ v : Place F, 0 < v g) (hp : ∀ v : Place F, 0 < v h) : LatData F (Fin 2) :=
  ⟨fun a => U.ideal (seedBlockIndex i j a), fun a => U.ne (seedBlockIndex i j a),
    scalarBlockMetric g h, scalarBlockMetric_pos gp hp⟩

theorem encodedIdeal_span {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : LatData F (Fin 2)}
    {x : WrittenLattice n 2} (hx : IsEncodingOf θ x U.lat) (i : Fin 2) :
    Submodule.span ℤ (Set.range (idealVector θ x i)) =
      (U.ideal i : Submodule (𝓞 F) F).restrictScalars ℤ := by
  ext a
  let w : Fin 2 → F := Pi.single i a
  have right : (∀ j, w j ∈ (U.ideal j : Submodule (𝓞 F) F)) ↔ a ∈ U.ideal i := by
    constructor
    · intro h
      simpa [w] using h i
    · intro h j
      by_cases e : j = i
      · subst j
        simpa [w] using h
      · simp [w,Pi.single_eq_of_ne e]
  have left : (∀ j, w j ∈ Submodule.span ℤ (Set.range (idealVector θ x j))) ↔
      a ∈ Submodule.span ℤ (Set.range (idealVector θ x i)) := by
    constructor
    · intro h
      simpa [w] using h i
    · intro h j
      by_cases e : j = i
      · subst j
        simpa [w] using h
      · simp [w,Pi.single_eq_of_ne e]
  exact left.symm.trans ((hx.2.1 w).symm.trans (mem_directSumOfIdeals.trans right))

theorem seedProductData_encoding {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {U : LatData F (Fin 2)}
    {x : WrittenLattice n 2} (hx : IsEncodingOf θ x U.lat) (i j : Fin 2)
    (g h : Fin n → ℚ) (gp : ∀ v : Place F, 0 < v (θ.equivFun.symm g))
    (hp : ∀ v : Place F, 0 < v (θ.equivFun.symm h)) :
    let y := scalarProductInput x i j g h
    let V := seedProductData U i j (θ.equivFun.symm g) (θ.equivFun.symm h) gp hp
    IsEncodingOf θ y V.lat ∧ V.T = diagonal ![θ.equivFun.symm (y.2 0 0),θ.equivFun.symm (y.2 1 1)] := by
  intro y V
  have data (a : Fin 2) : y.1 a = x.1 (seedBlockIndex i j a) := by
    by_cases h : a = 0 <;> simp [y,scalarProductInput,seedBlockIndex,h]
  have eq (a : Fin 2) : idealVector θ y a = idealVector θ x (seedBlockIndex i j a) := by
    funext b
    simp only [idealVector,data]
  have entry : V.T = y.2.map θ.equivFun.symm := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [V,y,seedProductData,scalarProductInput,scalarBlockMetric]
  refine ⟨⟨fun a => ?_, fun w => ?_, entry ▸ V.over⟩,?_⟩
  · rw [eq,data]
    exact hx.1 _
  · change w ∈ directSumOfIdeals V.ideal ↔ _
    simp only [mem_directSumOfIdeals,eq,encodedIdeal_span hx]
    rfl
  · ext a b
    fin_cases a <;> fin_cases b <;> rfl

theorem seedProductData_degree {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (U : LatData F (Fin 2)) (i j : Fin 2) (g h : F)
    (gp : ∀ v : Place F, 0 < v g) (hp : ∀ v : Place F, 0 < v h) :
    (seedProductData U i j g h gp hp).lat.deg =
      seedScalarDegree (U.ideal i) g + seedScalarDegree (U.ideal j) h := by
  let V := seedProductData U i j g h gp hp
  change V.lat.deg = _
  rw [LatData.lat,HermitianLattice.deg_ofIdeals _ V.ne]
  have det (v : Place F) : (V.lat.metric.gram v).det = v g * v h := by
    rw [V.over v]
    have matrix : V.T.map v = diagonal ![v g,v h] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [V,seedProductData,scalarBlockMetric]
    rw [matrix,det_diagonal,Fin.prod_univ_two]
    rfl
  change (-(∑ a : Fin 2, Real.log (FractionalIdeal.absNorm (V.ideal a)))) / finrank ℚ F -
    (mean fun v : Place F => Real.log (RCLike.re (V.lat.metric.gram v).det)) / 2 = _
  simp only [Fin.sum_univ_two,det,RCLike.re_to_real,Real.log_mul (gp _).ne' (hp _).ne',mean_add,seedScalarDegree]
  change (-(Real.log (FractionalIdeal.absNorm (U.ideal i)) +
      Real.log (FractionalIdeal.absNorm (U.ideal j)))) / _ - _ = _
  ring

end SubexponentialFiltration
