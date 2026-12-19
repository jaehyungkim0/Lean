import PrimeFiltration.PrimePowerResidueRows
import PrimeFiltration.PeriodWeylMajorantProductCost

namespace PrimeFiltration

open QL QL.Shape QL.Weyl Matrix Module NumberField OneField

/-- Multiply period-coordinate values with the identity from the actual table. -/
def primePowerProductList {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (l : List (Fin n → ℚ)) :
    Fin n → ℚ :=
  (l.map (periodRegular T)).prod *ᵥ (fun i => (primePowerUnitRow T i : ℚ))

theorem decode_primePowerProductList {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1) (l : List (Fin n → ℚ)) :
    θ.equivFun.symm (primePowerProductList T l) = (l.map θ.equivFun.symm).prod := by
  induction l with
  | nil =>
    simpa only [primePowerProductList, List.map_nil, List.prod_nil, one_mulVec] using hOne
  | cons a l ih =>
    simp only [primePowerProductList, List.map_cons, List.prod_cons, ← mulVec_mulVec]
    rw [← periodProduct, decode_periodProduct_of_table hT]
    exact congrArg (θ.equivFun.symm a * ·) ih

theorem primePowerProductList_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {l : ∀ i, List (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hl : Poly Γ l) :
    Poly Γ fun i => primePowerProductList (T i) (l i) := by
  let e := PolyEnum.fin hn
  let Δ := Γ.ext (fun i => Fin (n i) → ℚ) fun i v => v ∈ l i
  have each : Poly Δ fun q => periodRegular (T q.1) q.2.1 := periodRegular_poly hT.weaken Poly.var
  have mats := hl.list_map (f := fun i => periodRegular (T i)) each
  exact Poly.mulVec (Poly.const (1 : ℚ)) (periodRationalMatrixListProd_poly hn mats)
    (Poly.lam e (((primePowerUnitRow_poly hn hT).weaken.app Poly.var).rat_intCast))

/-- Compute a product directly at the flags of the combined shape, then
return to its semistandard tableau basis. -/
noncomputable def primePowerWeylFormProduct {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (ν : Shape δ) (l : List (WrittenWeylForm n δ)) :
    WrittenCovariance (n := n) (r := writtenShapeRank ν) :=
  let e := Enumeration.equiv (SST ν)
  let inv := ((Weyl.flagY ν)⁻¹).submatrix e e
  let γ a := Weyl.gam ν ℚ (e a)
  periodRationalPullback (Matrix.of fun a b =>
    primePowerProductList T (l.map fun f => writtenWeylValue f (γ a) (γ b))) inv inv

section
variable {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 1400000 in
theorem primePowerWeylFormProduct_characterize (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (ν : Shape δ) (l : List (WrittenWeylForm n δ)) (G : Matrix (SST ν) (SST ν) F)
    (value : ∀ γ γ' : Matrix (Fin δ) (Fin δ) F,
      ssVal ν γ ⬝ᵥ G *ᵥ ssVal ν γ' =
        (l.map fun a => ssVal a.1 γ ⬝ᵥ (decodeWeylForm θ a).2 *ᵥ ssVal a.1 γ').prod) :
    let e := Enumeration.equiv (SST ν)
    decodeTableauForm θ e (primePowerWeylFormProduct T ν l) = G := by
  intro e
  let Y := Matrix.of fun (a b : SST ν) => ssVal ν (Weyl.gam ν F a) ⬝ᵥ G *ᵥ ssVal ν (Weyl.gam ν F b)
  let γ a := Weyl.gam ν ℚ (e a)
  let M := Matrix.of fun (a b : Fin (writtenShapeRank ν)) =>
    primePowerProductList T (l.map fun f => writtenWeylValue f (γ a) (γ b))
  let inv := ((Weyl.flagY ν)⁻¹).submatrix e e
  change decodeTableauForm θ e (periodRationalPullback M inv inv) = G
  apply decodeTableauForm_of_matrix θ e
  have values : M.map θ.equivFun.symm = Y.submatrix e e := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (primePowerProductList T (l.map fun a => writtenWeylValue a (γ i) (γ j))) =
      ssVal ν (Weyl.gam ν F (e i)) ⬝ᵥ G *ᵥ ssVal ν (Weyl.gam ν F (e j))
    rw [decode_primePowerProductList hT hOne, List.map_map, value]
    apply congrArg List.prod
    apply List.map_congr_left
    intro a _
    rw [Function.comp_apply, decode_writtenWeylValue, ← gam_map ν (Rat.castHom F),
      ← gam_map ν (Rat.castHom F)]
    rfl
  have back : inv.map (Rat.cast : ℚ → F) = (Weyl.flagInv ν F).submatrix e e := rfl
  rw [periodRationalPullback_eq, values, back]
  nth_rw 1 [show G = (Weyl.flagInv ν F)ᵀ * Y * Weyl.flagInv ν F from eq_conj_flagInv G]
  simp only [Matrix.submatrix_mul_equiv, Matrix.transpose_submatrix]

end

noncomputable def primePowerWeylMajorantProduct {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (ν : Shape δ) (l : List (WrittenWeylMajorant n δ)) :
    WrittenNormalizedMajorant n (writtenShapeRank ν) :=
  (primePowerWeylFormProduct T ν (l.map fun a => ⟨a.1, a.2.1⟩),
    primePowerWeylFormProduct T ν (l.map fun a => ⟨a.1, a.2.2.1⟩),
    (l.map fun a => a.2.2.2).prod)

private theorem primePowerWeylMajorantProduct_exists {δ : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (U : LatData F (Fin δ)) (l : List (Σ ν : Shape δ, MForm F (SST ν)))
    (good : ∀ a ∈ l, (U.weylN a.1).IsMajorized a.2) :
    ∃ c : MForm F (SST (l.map Sigma.fst).sum),
      Weyl.IsProduct l c ∧ (U.weylN (l.map Sigma.fst).sum).IsMajorized c ∧
        c.logBound = (l.map fun a => a.2.logBound).sum := by
  induction l with
  | nil =>
    exact ⟨⟨1,1,1⟩, by constructor <;> simp [dotProduct, ssVal, wordVal],
      U.isMajorized_unit, by simp [MForm.logBound]⟩
  | cons a l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 good
    obtain ⟨m,hProd,hM,hLog⟩ := ih rest
    let ν := (l.map Sigma.fst).sum
    let c := a.2.prod m ((ssAdd a.1 ν).map Int.cast)
    refine ⟨c, ⟨fun x y => (ssVal_form_add ..).trans (congrArg _ (hProd.φ x y)),
      fun x y => (ssVal_form_add ..).trans (congrArg _ (hProd.G x y)), congrArg _ hProd.s⟩,
      (LatData.rule_product first hM).imp_right (·.trans (congrArg _ hLog))⟩

variable {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

variable [IsTotallyReal F]

set_option maxHeartbeats 2050000 in
theorem primePowerWeylMajorantProduct_spec (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (U : LatData F (Fin δ)) (ν : Shape δ) (l : List (WrittenWeylMajorant n δ))
    (shape : (l.map Sigma.fst).sum = ν)
    (good : ∀ a ∈ l, (U.weylN a.1).IsMajorized (decodeWeylMajorant θ a).2) :
    let w := primePowerWeylMajorantProduct T ν l
    let c := (decodeWeylMajorant θ ⟨ν,w⟩).2
    (U.weylN ν).IsMajorized c ∧
      c.logBound = (l.map fun a => (decodeWeylMajorant θ a).2.logBound).sum := by
  have shapeRead : ((l.map (decodeWeylMajorant θ)).map Sigma.fst).sum = ν := by
    rw [List.map_map]
    exact shape
  clear shape
  subst ν
  let L := l.map (decodeWeylMajorant θ)
  let ν := (L.map Sigma.fst).sum
  let w := primePowerWeylMajorantProduct T ν l
  let c : MForm F (SST ν) := (decodeWeylMajorant θ ⟨ν,w⟩).2
  obtain ⟨m,prod,cert,bound⟩ := primePowerWeylMajorantProduct_exists U L (fun a ha => by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha
    exact good b hb)
  have phi : c.φ = m.φ := by
    change decodeTableauForm θ (Enumeration.equiv (SST ν))
      (primePowerWeylFormProduct T ν (l.map fun a => ⟨a.1, a.2.1⟩)) = m.φ
    apply primePowerWeylFormProduct_characterize hT hOne ν
    intro γ γ'
    rw [prod.φ, List.map_map, List.map_map]
    rfl
  have cmp : c.G = m.G := by
    change decodeTableauForm θ (Enumeration.equiv (SST ν))
      (primePowerWeylFormProduct T ν (l.map fun a => ⟨a.1, a.2.2.1⟩)) = m.G
    apply primePowerWeylFormProduct_characterize hT hOne ν
    intro γ γ'
    rw [prod.G, List.map_map, List.map_map]
    rfl
  have scale : c.s = m.s := by
    rw [prod.s, List.map_map]
    rfl
  have eq : c = m := by
    calc
      c = ⟨c.φ,c.G,c.s⟩ := rfl
      _ = ⟨m.φ,m.G,m.s⟩ := by rw [phi,cmp,scale]
      _ = m := rfl
  change (U.weylN ν).IsMajorized c ∧ c.logBound = _
  rw [eq]
  refine ⟨cert, ?_⟩
  simpa only [L, List.map_map, Function.comp_def] using bound

set_option maxHeartbeats 1850000 in
/-- List products are evaluated directly, with one polynomial envelope
for all scalar products of the factors. -/
theorem primePowerWeylFormProduct_poly {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {l : ∀ i, List (WrittenWeylForm (n i) (δ i))}
    (hn : PolyU Γ n) (hT : Poly Γ table) (hν : Poly Γ ν) (hl : Poly Γ l)
    (roomBound : PBd Γ fun i => room (δ i) (ν i).cols)
    (cols : ∀ i a, a ∈ l i → a.1.cols ≤ (ν i).cols) :
    Poly Γ fun i => primePowerWeylFormProduct (table i) (ν i) (l i) := by
  let frame := Flags.of_room hν roomBound (fun _ => le_rfl)
  let r i := writtenShapeRank (ν i)
  let er := PolyEnum.fin frame.enum.enumCard
  let en := PolyEnum.fin hn
  let e i := ⇑(Enumeration.equiv (SST (ν i)))
  let γ i a := Weyl.gam (ν i) ℚ (e i a)
  have index := periodEnumerationIndex_poly frame.enum
  let inv := Poly.submatrix (e := e) (e' := e) er er frame.flagged.inv.poly index index
  have hgam : Poly Γ γ := Poly.lam er (frame.flagged.γ.weaken.app index)
  unfold primePowerWeylFormProduct
  dsimp only
  apply periodRationalPullback_poly en er er _ inv inv
  apply Poly.lam er
  apply Poly.lam er.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)
  let Ω := Δ.ext (fun q => WrittenWeylForm (n q.1.1) (δ q.1.1)) fun q b => b ∈ l q.1.1
  have a : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun q => q.2.1 := Poly.var
  have fa : Poly Ω fun q => q.2.1 := Poly.var
  have child := Flags.of_room fa.sigma_fst roomBound.weaken.weaken.weaken
    (fun q => cols q.1.1.1 q.2.1 q.2.2)
  have val := writtenWeylValue_poly hn.weaken.weaken.weaken child fa
    (hgam.weaken.weaken.app a).weaken (hgam.weaken.weaken.app b).weaken
  let lval : Poly Δ fun q => (l q.1.1).map
      (fun f => writtenWeylValue f (γ q.1.1 q.1.2.1) (γ q.1.1 q.2.1)) :=
    hl.weaken.weaken.list_map val
  exact primePowerProductList_poly hn.weaken.weaken hT.weaken.weaken lval

set_option maxHeartbeats 1400000 in
theorem primePowerWeylMajorantProduct_poly {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {l : ∀ i, List (WrittenWeylMajorant (n i) (δ i))}
    (hn : PolyU Γ n) (hT : Poly Γ table) (hν : Poly Γ ν) (hl : Poly Γ l)
    (roomBound : PBd Γ fun i => room (δ i) (ν i).cols)
    (cols : ∀ i a, a ∈ l i → a.1.cols ≤ (ν i).cols) :
    Poly Γ fun i => primePowerWeylMajorantProduct (table i) (ν i) (l i) := by
  let Δ := Γ.ext (fun i => WrittenWeylMajorant (n i) (δ i)) fun i a => a ∈ l i
  let φ (i : Γ.ι) (a : WrittenWeylMajorant (n i) (δ i)) : WrittenWeylForm (n i) (δ i) := ⟨a.1,a.2.1⟩
  let G (i : Γ.ι) (a : WrittenWeylMajorant (n i) (δ i)) : WrittenWeylForm (n i) (δ i) := ⟨a.1,a.2.2.1⟩
  have a : Poly Δ fun q => q.2.1 := Poly.var
  let τ (q : Δ.ι) (ν : Shape (δ q.1)) := WrittenCovariance (n := n q.1) (r := writtenShapeRank ν)
  have mat : Poly Δ fun q => q.2.1.2 := a.sigma_snd
  have hφ : Poly Δ fun q => φ q.1 q.2.1 := Poly.sigma_mk (τ := τ) a.sigma_fst mat.fst
  have hG : Poly Δ fun q => G q.1 q.2.1 := Poly.sigma_mk (τ := τ) a.sigma_fst mat.snd.fst
  have hφList : Poly Γ fun i => (l i).map (φ i) := hl.list_map (f := φ) hφ
  have hGList : Poly Γ fun i => (l i).map (G i) := hl.list_map (f := G) hG
  have allCols (f : ∀ i, WrittenWeylMajorant (n i) (δ i) → WrittenWeylForm (n i) (δ i))
      (shape : ∀ i a, (f i a).1 = a.1) (i) (a) (ha : a ∈ (l i).map (f i)) :
      a.1.cols ≤ (ν i).cols := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rw [shape]
    exact cols i x hx
  have left := primePowerWeylFormProduct_poly hn hT hν hφList roomBound (allCols φ fun _ _ => rfl)
  have right := primePowerWeylFormProduct_poly hn hT hν hGList roomBound (allCols G fun _ _ => rfl)
  have scales := hl.list_map (f := fun _ a => a.2.2.2) mat.snd.snd
  exact left.mk (right.mk (Poly.list_prod (Poly.const (1 : ℚ)) scales))

end PrimeFiltration
