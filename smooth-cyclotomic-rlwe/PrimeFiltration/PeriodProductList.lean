import PrimeFiltration.PeriodFieldArithmetic
import QL.Data.Matrix.Basic
import QL.Poly.Loop

namespace PrimeFiltration.OneField

open QL Matrix Module NumberField

/-- Multiply the regular-representation matrices before decoding the
product on the period coordinates of one. -/
def periodProductList {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (l : List (Fin n → ℚ)) :
    Fin n → ℚ :=
  (l.map (periodRegular T)).prod *ᵥ (fun _ => -1)

theorem decode_periodProductList {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (l : List (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    θ.equivFun.symm (periodProductList T l) = (l.map θ.equivFun.symm).prod := by
  intro T
  induction l with
  | nil =>
    simpa only [periodProductList, List.map_nil, List.prod_nil, one_mulVec] using decode_periodOne hz pres
  | cons a l ih =>
    simp only [periodProductList, List.map_cons, List.prod_cons, ← mulVec_mulVec]
    rw [← periodProduct, decode_periodProduct hz pres size]
    exact congrArg (θ.equivFun.symm a * ·) ih

/-- Every prefix product of rational matrices has height bounded by the
encoding size and the original list length. -/
theorem periodRationalMatrixListProd_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {l : ∀ i, List (Matrix (Fin (n i)) (Fin (n i)) ℚ)} (hn : PolyU Γ n) (hl : Poly Γ l) :
    Poly Γ fun i => (l i).prod := by
  let e := PolyEnum.fin hn
  let M i := Matrix (Fin (n i)) (Fin (n i)) ℚ
  let Δ := Γ.ext (fun i => M i × M i) fun i p =>
    ∃ u v, l i = u ++ p.2 :: v ∧ p.1 = u.foldl (· * ·) 1
  let ht i := (l i).length * (leafCount (l i) + n i)
  have hm : PBd Γ ht := hl.un_length.bd.mul (hl.leafCount.add hn.bd)
  have small : Small Γ M fun i A => ∃ u v, l i = u ++ v ∧ A = u.foldl (· * ·) 1 := by
    refine (Small.ratHt hn.bd hn.bd hm).mono ?_
    rintro i _ ⟨u,v,eq,rfl⟩
    rw [← List.prod_eq_foldl]
    have h := (HtOn.entries (l i)).matrix_prod (μ := Fin (n i)) (l i).length
    simp only [Fintype.card_fin] at h
    apply h.ht
    intro j k
    refine ⟨u, by rw [eq, List.length_append]; omega, ?_, j,k,rfl⟩
    intro B Bmem a b
    rw [eq]
    exact ⟨B,List.mem_append_left _ Bmem,a,b,rfl⟩
  have unit : Poly Γ fun i => (1 : M i) := Poly.matrix_one (Poly.const (1 : ℚ)) e
  have args : Poly Δ fun q => q.2.1 := Poly.var
  have mul := Poly.matrix_mul (Poly.const (1 : ℚ)) e.weaken args.fst args.snd
  exact (Poly.foldl_of_length hl hl.un_length.bd unit mul small).congr fun _ => List.prod_eq_foldl.symm

theorem periodProductList_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {l : ∀ i, List (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hl : Poly Γ l) :
    Poly Γ fun i => periodProductList (T i) (l i) := by
  let e := PolyEnum.fin hn
  let Δ := Γ.ext (fun i => Fin (n i) → ℚ) fun i v => v ∈ l i
  have each : Poly Δ fun q => periodRegular (T q.1) q.2.1 := periodRegular_poly hT.weaken Poly.var
  have mats := hl.list_map (f := fun i => periodRegular (T i)) each
  exact Poly.mulVec (Poly.const (1 : ℚ)) (periodRationalMatrixListProd_poly hn mats)
    (Poly.lam e (Poly.const (-1 : ℚ)))

end PrimeFiltration.OneField
