import PrimeFiltration.PeriodShapeKitFlagCost
import QL.P01.Counts.Sizes.Stages

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx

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

private theorem periodBlank_poly {Γ : Ctx} {δ n : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    (hn : PolyU Γ n) (frame : Shaped Γ ν) :
    Poly Γ fun i => ((0,0,0) : WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))) := by
  let er := PolyEnum.fin frame.sst.enum.enumCard
  let en := PolyEnum.fin hn
  let zero := Poly.fun_const er (Poly.fun_const er (Poly.fun_const en (Poly.const (0 : ℚ))))
  exact zero.mk (zero.mk (Poly.const (0 : ℚ)))

set_option maxHeartbeats 2300000 in
/-- Polynomial routines of the actual kit. Product costs depend on the
target flags and the shapes written in the factor matrices. -/
theorem periodShapeKit_fast {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {S : Γ.ι → Type} [∀ i, Enc (S i)] {rank : ∀ i, S i → ℕ}
    {corner : ∀ i, List (S i) → List (ℕ × ℚ)}
    {bound : Γ.ι → List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hx : Poly Γ x)
    (roomZero : PBd Γ fun i => room (δ i) 0)
    (rankPoly : ∀ {Δ : Ctx} {π} (_ : Δ.Le Γ π) {Y : ∀ j, S (π j)}, Poly Δ Y →
      Poly Δ fun j => rank (π j) (Y j)) :
    Kit.Fast Γ (fun i => periodShapeKit (p i) (T i) (x i) (S i) (rank i) (corner i) (bound i)) := by
  let R i := periodShapeKit (p i) (T i) (x i) (S i) (rank i) (corner i) (bound i)
  have polyProduct {Δ : Ctx} {π} (o : Δ.Le Γ π) {ν : ∀ j, Shape (δ (π j))}
      {l : ∀ j, List (WrittenWeylMajorant (n (π j)) (δ (π j)))}
      (frame : Flags Δ ν) (hl : Poly Δ l) (shape : ∀ j, Kit.shape (R := R (π j)) (l j) = ν j) :
      Poly Δ fun j => periodShapeProduct (T (π j)) (ν j) (l j) :=
    periodShapeProduct_poly_flags (hn.le o) (hT.le o) frame hl
      fun j => cols_le_shape _ (shape j)
  refine {
    rank := hδ
    unit := writtenWeylMajorantProduct_poly hn hT (Poly.shape_zero hδ) (Poly.nil) (by simpa using roomZero)
      (by simp)
    blank := fun o _ frame => periodBlank_poly (hn.le o) frame
    product := ?_
    normal := ?_
    prodText := ?_
    inj := fun _ ν => inferInstanceAs (Enc.Injective (QL.Path ν ν))
    subRank := fun o _ hY => rankPoly o hY
    ix := fun _ _ frame => frame.path
    lam := fun _ _ _ hν ha => Poly.path_shape hν ha
    shapes := ?_ }
  · intro Δ π o ν l frame hl shape
    exact (polyProduct o frame hl shape).congr fun j => (periodShapeKit_product
      (p (π j)) (T (π j)) (x (π j)) (S (π j)) (rank (π j)) (corner (π j)) (bound (π j)) (ν j) (l j)).symm
  · intro Δ π o ν l ans frame hl shape
    exact Feas.step _ (writtenWeylNormalize_poly (hn.le o) (hδ.le o) (hp.le o) frame (hT.le o) (hx.le o)
      (polyProduct o frame hl shape))
  · intro Δ π o sig sigCode ans J enum enc inj ν l hJ frame hl shape
    have poly := polyProduct (Ctx.Le.refl.ext.trans o) frame hl fun a => shape a.1 a.2.1
    refine ⟨Feas.step _ (Poly.lam hJ poly),?_⟩
    intro j
    exact Alg.Plain.step.congr (funext fun a => (periodShapeKit_product
      (p (π j)) (T (π j)) (x (π j)) (S (π j)) (rank (π j)) (corner (π j)) (bound (π j)) (ν j a) (l j a)).symm)
  · intro Δ π o D hD hc
    exact (PolyEnum.upTo (hδ.le o) hD hc).list_map Poly.var.val

end PrimeFiltration.OneField
