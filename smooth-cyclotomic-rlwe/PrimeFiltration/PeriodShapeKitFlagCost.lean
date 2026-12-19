import PrimeFiltration.PeriodShapeKitCost
import PrimeFiltration.PeriodWeylMajorantFlagCost

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Approx QL.P01

private theorem shapeCast_enc {n δ : ℕ} {ν μ : Shape δ} (h : ν = μ)
    (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    enc m = enc (cast (congrArg (fun sh => WrittenNormalizedMajorant n (writtenShapeRank sh)) h) m) := by
  subst μ
  rfl

set_option maxHeartbeats 1350000 in
theorem periodShapeProduct_poly_flags {Γ : Ctx} {n δ : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {l : ∀ i, List (WrittenWeylMajorant (n i) (δ i))}
    (hn : PolyU Γ n) (hT : Poly Γ table) (frame : Flags Γ ν) (hl : Poly Γ l)
    (cols : ∀ i a, a ∈ l i → a.1.cols ≤ (ν i).cols) :
    Poly Γ fun i => periodShapeProduct (table i) (ν i) (l i) := by
  let W i := WrittenWeylMajorant (n i) (δ i)
  let R i := WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))
  let pureProduct (i : Γ.ι) : R i := writtenWeylMajorantProduct (table i) (ν i) (l i)
  let single (i : Γ.ι) (w : W i) : R i :=
    if h : w.1 = ν i then
      cast (congrArg (fun sh => WrittenNormalizedMajorant (n i) (writtenShapeRank sh)) h) w.2
    else pureProduct i
  let carry (i : Γ.ι) (w : W i) (rest : List (W i)) : R i :=
    rest.casesOn (single i w) (fun _ _ => pureProduct i)
  let Δ := Γ.ext (fun i => W i × List (W i)) fun i a => l i = a.1 :: a.2
  let P := fun q : Δ.ι => q.2.1.2 = []
  let Ω := Δ.sub P
  have base : Poly Γ pureProduct := periodWeylMajorantProduct_poly_flags hn hT frame hl cols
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
  unfold carry single periodShapeProduct
  cases e : l i with
  | nil => simp [pureProduct, e]
  | cons a rest =>
    cases rest with
    | nil => by_cases h : a.1 = ν i <;> simp [h, pureProduct, e]
    | cons b tail => simp [pureProduct, e]

end PrimeFiltration.OneField
