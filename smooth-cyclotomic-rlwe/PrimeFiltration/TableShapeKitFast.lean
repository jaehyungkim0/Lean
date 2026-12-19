import PrimeFiltration.TableShapeModel
import PrimeFiltration.PeriodShapeKitFast

namespace PrimeFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Weyl Matrix OneField

set_option maxHeartbeats 1850000 in
/-- List products are evaluated directly, with one polynomial envelope
for all scalar products of the factors. -/
theorem tableWeylFormProduct_poly_flags {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {l : ∀ i, List (WrittenWeylForm (n i) (δ i))}
    (hn : PolyU Γ n) (hT : Poly Γ table) (ho : Poly Γ one) (frame : Flags Γ ν) (hl : Poly Γ l)
    (cols : ∀ i a, a ∈ l i → a.1.cols ≤ (ν i).cols) :
    Poly Γ fun i => tableWeylFormProduct (table i) (one i) (ν i) (l i) := by
  let r i := writtenShapeRank (ν i)
  let er := PolyEnum.fin frame.enum.enumCard
  let en := PolyEnum.fin hn
  let e i := ⇑(Enumeration.equiv (SST (ν i)))
  let γ i a := Weyl.gam (ν i) ℚ (e i a)
  have index := periodEnumerationIndex_poly frame.enum
  let inv := Poly.submatrix (e := e) (e' := e) er er frame.flagged.inv.poly index index
  have hgam : Poly Γ γ := Poly.lam er (frame.flagged.γ.weaken.app index)
  unfold tableWeylFormProduct
  dsimp only
  apply periodRationalPullback_poly en er er _ inv inv
  apply Poly.lam er
  apply Poly.lam er.weaken
  let Δ := (Γ.all fun i => Fin (r i)).all fun q => Fin (r q.1)
  let Ω := Δ.ext (fun q => WrittenWeylForm (n q.1.1) (δ q.1.1)) fun q b => b ∈ l q.1.1
  have a : Poly Δ fun q => q.1.2.1 := Poly.var.weaken
  have b : Poly Δ fun q => q.2.1 := Poly.var
  have fa : Poly Ω fun q => q.2.1 := Poly.var
  have bdCols : PBd Ω fun q => q.2.1.1.cols :=
    frame.bd_cols.weaken.weaken.weaken.of_le (fun q => cols q.1.1.1 q.2.1 q.2.2)
  have dim : PBd Ω fun q => dimV q.2.1.1 :=
    fa.sigma_snd.enum_of_fun.enumCard.bd.of_le fun q => by
      simp only [dimV_eq_card, writtenShapeRank]
      exact (Enumeration.card_eq (SST q.2.1.1)).ge.trans
        (by rw [Enumeration.card_fin])
  have child := periodTableauEnum fa.sigma_fst frame.rank.weaken.weaken.weaken bdCols
    frame.bd_two_pow.weaken.weaken.weaken dim
  have val := periodWeylValue_poly_enum hn.weaken.weaken.weaken child bdCols fa
    (hgam.weaken.weaken.app a).weaken (hgam.weaken.weaken.app b).weaken
  let lval : Poly Δ fun q => (l q.1.1).map
      (fun f => writtenWeylValue f (γ q.1.1 q.1.2.1) (γ q.1.1 q.2.1)) :=
    hl.weaken.weaken.list_map val
  exact tableProductList_poly hn.weaken.weaken hT.weaken.weaken ho.weaken.weaken lval

set_option maxHeartbeats 1400000 in
theorem tableWeylMajorantProduct_poly_flags {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {l : ∀ i, List (WrittenWeylMajorant (n i) (δ i))}
    (hn : PolyU Γ n) (hT : Poly Γ table) (ho : Poly Γ one) (frame : Flags Γ ν) (hl : Poly Γ l)
    (cols : ∀ i a, a ∈ l i → a.1.cols ≤ (ν i).cols) :
    Poly Γ fun i => tableWeylMajorantProduct (table i) (one i) (ν i) (l i) := by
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
  have left := tableWeylFormProduct_poly_flags hn hT ho frame hφList (allCols φ fun _ _ => rfl)
  have right := tableWeylFormProduct_poly_flags hn hT ho frame hGList (allCols G fun _ _ => rfl)
  have scales := hl.list_map (f := fun _ a => a.2.2.2) mat.snd.snd
  exact left.mk (right.mk (Poly.list_prod (Poly.const (1 : ℚ)) scales))

private theorem shapeCast_enc {n δ : ℕ} {ν μ : Shape δ} (h : ν = μ)
    (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    enc m = enc (cast (congrArg (fun sh => WrittenNormalizedMajorant n (writtenShapeRank sh)) h) m) := by
  subst μ
  rfl

set_option maxHeartbeats 1350000 in
theorem tableShapeProduct_poly_flags {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {l : ∀ i, List (WrittenWeylMajorant (n i) (δ i))}
    (hn : PolyU Γ n) (hT : Poly Γ table) (ho : Poly Γ one) (frame : Flags Γ ν) (hl : Poly Γ l)
    (cols : ∀ i a, a ∈ l i → a.1.cols ≤ (ν i).cols) :
    Poly Γ fun i => tableShapeProduct (table i) (one i) (ν i) (l i) := by
  let W i := WrittenWeylMajorant (n i) (δ i)
  let R i := WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))
  let pureProduct (i : Γ.ι) : R i := tableWeylMajorantProduct (table i) (one i) (ν i) (l i)
  let single (i : Γ.ι) (w : W i) : R i :=
    if h : w.1 = ν i then
      cast (congrArg (fun sh => WrittenNormalizedMajorant (n i) (writtenShapeRank sh)) h) w.2
    else pureProduct i
  let carry (i : Γ.ι) (w : W i) (rest : List (W i)) : R i :=
    rest.casesOn (single i w) (fun _ _ => pureProduct i)
  let Δ := Γ.ext (fun i => W i × List (W i)) fun i a => l i = a.1 :: a.2
  let P := fun q : Δ.ι => q.2.1.2 = []
  let Ω := Δ.sub P
  have base : Poly Γ pureProduct := tableWeylMajorantProduct_poly_flags hn hT ho frame hl cols
  have pack : Poly Δ fun q => q.2.1 := Poly.var
  have head : Poly Ω fun q => q.1.2.1.1 := pack.fst.weakenSub
  have right : Poly Ω fun q => ν q.1.1 := frame.shape.weaken.weakenSub
  let eq : Ω.ι → Prop := fun q => q.1.2.1.1.1 = ν q.1.1
  have small : Poly Ω fun q => single q.1.1 q.1.2.1.1 := by
    unfold single
    apply Poly.dite (head.sigma_fst.eq right)
    · have form : Poly (Ω.sub eq) fun q => q.1.1.2.1.1.2 := head.sigma_snd.weakenSub
      refine form.of_enc fun q => ?_
      exact shapeCast_enc q.2 _
    · exact base.weaken.weakenSub.weakenSub
  have casesTail : Poly Δ fun q => carry q.1 q.2.1.1 q.2.1.2 := by
    unfold carry
    exact Poly.listCases (Γ := Δ) (b := fun q => single q.1 q.2.1.1)
      (f := fun q _ _ => pureProduct q.1) pack.snd small base.weaken.weaken
  refine (Poly.listCases (Γ := Γ) (b := pureProduct) (f := carry) hl base.weakenSub casesTail).congr ?_
  intro i
  unfold carry single tableShapeProduct
  cases e : l i with
  | nil => simp [pureProduct, e]
  | cons a rest =>
    cases rest with
    | nil => by_cases h : a.1 = ν i <;> simp [h, pureProduct, e]
    | cons b tail => simp [pureProduct, e]

private theorem cols_le_shape {δ n : ℕ} {ν : Shape δ} (l : List (WrittenWeylMajorant n δ))
    (eq : (l.map Sigma.fst).sum = ν) : ∀ a ∈ l, a.1.cols ≤ ν.cols := by
  subst ν
  intro a ha
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, Shape.cols_add]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact Nat.le_add_right .. 
    · exact (ih ha).trans (Nat.le_add_left ..)

private theorem tableBlank_poly {Γ : Ctx} {δ n : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    (hn : PolyU Γ n) (frame : Shaped Γ ν) :
    Poly Γ fun i => ((0,0,0) : WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))) := by
  let er := PolyEnum.fin frame.sst.enum.enumCard
  let en := PolyEnum.fin hn
  let zero := Poly.fun_const er (Poly.fun_const er (Poly.fun_const en (Poly.const (0 : ℚ))))
  exact zero.mk (zero.mk (Poly.const (0 : ℚ)))

set_option maxHeartbeats 2300000 in
/-- Polynomial routines of the actual kit. Product costs depend on the
target flags and the shapes written in the factor matrices. -/
theorem tableShapeKit_fast {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {S : Γ.ι → Type} [∀ i, Enc (S i)] {rank : ∀ i, S i → ℕ}
    {corner : ∀ i, List (S i) → List (ℕ × ℚ)}
    {bound : Γ.ι → List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (roomZero : PBd Γ fun i => room (δ i) 0)
    (rankPoly : ∀ {Δ : Ctx} {π} (_ : Δ.Le Γ π) {Y : ∀ j, S (π j)}, Poly Δ Y →
      Poly Δ fun j => rank (π j) (Y j)) :
    Kit.Fast Γ (fun i => tableShapeKit (p i) (T i) (one i) (x i) (S i) (rank i) (corner i) (bound i)) := by
  let R i := tableShapeKit (p i) (T i) (one i) (x i) (S i) (rank i) (corner i) (bound i)
  have polyProduct {Δ : Ctx} {π} (o : Δ.Le Γ π) {ν : ∀ j, Shape (δ (π j))}
      {l : ∀ j, List (WrittenWeylMajorant (n (π j)) (δ (π j)))}
      (frame : Flags Δ ν) (hl : Poly Δ l) (shape : ∀ j, Kit.shape (R := R (π j)) (l j) = ν j) :
      Poly Δ fun j => tableShapeProduct (T (π j)) (one (π j)) (ν j) (l j) :=
    tableShapeProduct_poly_flags (hn.le o) (hT.le o) (ho.le o) frame hl
      fun j => cols_le_shape _ (shape j)
  refine {
    rank := hδ
    unit := tableWeylMajorantProduct_poly hn hT ho (Poly.shape_zero hδ) (Poly.nil) (by simpa using roomZero)
      (by simp)
    blank := fun o _ frame => tableBlank_poly (hn.le o) frame
    product := ?_
    normal := ?_
    prodText := ?_
    inj := fun _ ν => inferInstanceAs (Enc.Injective (QL.Path ν ν))
    subRank := fun o _ hY => rankPoly o hY
    ix := fun _ _ frame => frame.path
    lam := fun _ _ _ hν ha => Poly.path_shape hν ha
    shapes := ?_ }
  · intro Δ π o ν l frame hl shape
    exact (polyProduct o frame hl shape).congr fun j => (tableShapeKit_product
      (p (π j)) (T (π j)) (one (π j)) (x (π j)) (S (π j)) (rank (π j)) (corner (π j)) (bound (π j)) (ν j) (l j)).symm
  · intro Δ π o ν l ans frame hl shape
    exact Feas.step _ (tableWeylDyadicNormalize_poly (hn.le o) (hδ.le o) (hp.le o) frame (hT.le o) (ho.le o) (hx.le o)
      (polyProduct o frame hl shape))
  · intro Δ π o sig sigCode ans J enum enc inj ν l hJ frame hl shape
    have poly := polyProduct (Ctx.Le.refl.ext.trans o) frame hl fun a => shape a.1 a.2.1
    refine ⟨Feas.step _ (Poly.lam hJ poly),?_⟩
    intro j
    exact Alg.Plain.step.congr (funext fun a => (tableShapeKit_product
      (p (π j)) (T (π j)) (one (π j)) (x (π j)) (S (π j)) (rank (π j)) (corner (π j)) (bound (π j)) (ν j a) (l j a)).symm)
  · intro Δ π o D hD hc
    exact (PolyEnum.upTo (hδ.le o) hD hc).list_map Poly.var.val

end PrimeFiltration
