import PrimeFiltration.PeriodIdealProduct
import QL.Data.ZModule.Height
import QL.Data.Basic.Loop

namespace PrimeFiltration.RankOne
open QL OneField NumberField Matrix Module Submodule Finset
open scoped Pointwise

/-- Only used to bound the state. The algorithm compresses the products
after each step and never enumerates these iterated generating sets. -/
def rawPeriodPowers {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) : ℕ → Set (Fin n → ℚ)
  | 0 => Set.range (1 : Matrix (Fin n) (Fin n) ℚ)
  | i+1 => periodProductSet T (rawPeriodPowers T C i) (Set.range C)

private theorem rawPeriodPowers_finite {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (i : ℕ) : (rawPeriodPowers T C i).Finite := by
  induction i with
  | zero => exact Set.finite_range _
  | succ i ih => exact ih.image2 _ (Set.finite_range _)

private theorem rawPeriodPowers_height {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (i : ℕ) :
    CoordHt (leafCount (1 : Matrix (Fin n) (Fin n) ℚ) + i * (leafCount T + leafCount C + 2*n))
      (rawPeriodPowers T C i) := by
  have tab : HtOn (leafCount T) fun q => ∃ i j k, q = T i j k :=
    (coordHt_vec₂.1 (coordHt_family (V := fun _ : Unit => Fin n → Fin n → ℚ) (i := ()) T)).mono
      fun _ ⟨i,j,k,e⟩ => ⟨T i, ⟨i,rfl⟩, j, k, e⟩
  induction i with
  | zero =>
    simp only [rawPeriodPowers, Nat.zero_mul, Nat.add_zero]
    apply coordHt_vec.2
    refine HtOn.mono (Ht.of_leafCount (1 : Matrix (Fin n) (Fin n) ℚ)) ?_
    rintro q ⟨x, hx, j, eq⟩
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, j, eq.trans (congrFun hi.symm j)⟩
  | succ i ih =>
    have step := periodProductSet_height tab ih (coordHt_family (V := fun _ : Unit => Fin n → ℚ) (i := ()) C)
    have scale : leafCount (1 : Matrix (Fin n) (Fin n) ℚ) +
        (i+1) * (leafCount T + leafCount C + 2*n) =
        leafCount T + (leafCount (1 : Matrix (Fin n) (Fin n) ℚ) +
          i * (leafCount T + leafCount C + 2*n) + leafCount C) + 2*n := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [scale]
    exact step

/-- At exponent zero, use the ambient integral period basis. Thereafter
multiply the compressed current basis by the same original ideal rows. -/
noncomputable def periodIdealPower {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : Submodule ℤ (Fin n → ℚ) :=
  (List.replicate k ()).foldl (fun X _ => multiplyPeriodGenerators T C X)
    (span ℤ (Set.range (1 : Matrix (Fin n) (Fin n) ℚ)))

theorem periodIdealPower_span {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    periodIdealPower T C k = span ℤ (rawPeriodPowers T C k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [periodIdealPower, List.replicate_succ', List.foldl_append]
    change multiplyPeriodGenerators T C (periodIdealPower T C k) = _
    rw [ih]
    exact multiplyPeriodGenerators_span T C _ (Submodule.fg_span (rawPeriodPowers_finite T C k))

theorem periodIdealPower_fg {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : (periodIdealPower T C k).FG := by
  rw [periodIdealPower_span]
  exact Submodule.fg_span (rawPeriodPowers_finite T C k)

theorem periodIdealPower_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {C : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hC : Poly Γ C) :
    Poly Γ fun i => periodIdealPower (T i) (C i) (k i) := by
  let V := fun i => Fin (n i) → ℚ
  let One := fun i => (1 : Matrix (Fin (n i)) (Fin (n i)) ℚ)
  let I (i : Γ.ι) (u : List Unit) (X : Submodule ℤ (V i)) :=
    X = span ℤ (rawPeriodPowers (T i) (C i) u.length)
  have en := PolyEnum.fin hn
  have zero : Poly Γ fun i => (0 : V i) := Poly.lam en (Poly.const (0 : ℚ))
  have hOne : Poly Γ One := by poly
  have init := Poly.zspan_range zero hOne
  have hdim (i : Γ.ι) : QCoord.dim (V i) = n i := by
    change Enumeration.card (Fin (n i)) * 1 = n i
    simp
  have dim : PBd Γ fun i => QCoord.dim (V i) := hn.bd.of_le fun p => (hdim p).le
  have rb : PBd Γ fun i => leafCount (One i) + k i * (leafCount (T i) + leafCount (C i) + 2*n i) :=
    hOne.leafCount.add (hk.bd.mul ((hT.leafCount.add hC.leafCount).add ((PBd.const 2).mul hn.bd)))
  have small : Small Γ (fun i => Submodule ℤ (V i))
      fun i X => ∃ u, u <+: List.replicate (k i) () ∧ I i u X := by
    apply (Small.basis zero dim (dim.basisBits rb)).mono
    intro i X h
    obtain ⟨u, initial, eq⟩ := h
    subst X
    have fg : (span ℤ (rawPeriodPowers (T i) (C i) u.length)).FG :=
      Submodule.fg_span (rawPeriodPowers_finite (T i) (C i) u.length)
    refine ⟨fg, ?_⟩
    apply CoordHt.basis _ fg rfl
    refine (rawPeriodPowers_height (T i) (C i) u.length).of_le (Nat.add_le_add_left ?_ _)
    exact Nat.mul_le_mul_right _ (by simpa using initial.length_le)
  unfold periodIdealPower
  refine Poly.foldl_inv I hk.un_units init (by intros; rfl) ?_ small ?_
  · intro i u1 _ _ X _ h
    change X = span ℤ (rawPeriodPowers (T i) (C i) u1.length) at h
    subst X
    change multiplyPeriodGenerators (T i) (C i) _ =
      span ℤ (rawPeriodPowers (T i) (C i) (u1 ++ [()]).length)
    rw [List.length_append, List.length_singleton, rawPeriodPowers]
    exact multiplyPeriodGenerators_span (T i) (C i) _
      (Submodule.fg_span (rawPeriodPowers_finite (T i) (C i) _))
  · exact multiplyPeriodGenerators_poly en.weaken hT.weaken hC.weaken Poly.var.fst

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem integralPeriodSpan (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A) :
    span ℤ (Set.range θ) = (1 : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  ext y
  change y ∈ span ℤ (Set.range θ) ↔ y ∈ (1 : Submodule (RingOfIntegers F) F)
  rw [Submodule.mem_one]
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      have int : IsIntegral ℤ (θ j) := by
        apply (isIntegral_algebraMap_iff (B := K)).mp
        change IsIntegral ℤ (θ j : K)
        rw [pres.2.2.2 j]
        exact IsIntegral.sum _ fun t _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow t.val
      exact ⟨⟨_,int⟩,rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a,rfl⟩ := ha
      obtain ⟨b,rfl⟩ := hb
      exact ⟨a+b, map_add ..⟩
    | smul q a _ ha =>
      obtain ⟨a,rfl⟩ := ha
      exact ⟨q • a, map_zsmul ..⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨c,hc,_⟩ := (periodIntegralExpansion hz pres (y:F)).mp y.2
    change (y:F) ∈ _
    rw [← hc]
    exact Submodule.sum_mem _ fun j _ => by
      rw [show (c j:ℚ) • θ j = c j • θ j by simp [Algebra.smul_def]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

/-- A written product state denotes the exact fractional ideal power,
including the multiplicative identity at exponent zero. -/
theorem periodIdealPower_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (C : Matrix (Fin n) (Fin n) ℚ) (I : FractionalIdealOf F)
    (basis : span ℤ (Set.range fun i => θ.equivFun.symm (C i)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
    (periodIdealPower T C k).map read =
      ((I^k : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  change (periodIdealPower T C k).map read = _
  rw [periodIdealPower_span, Submodule.map_span]
  induction k with
  | zero =>
    simp only [rawPeriodPowers, pow_zero, FractionalIdeal.coe_one]
    have image : read '' Set.range (1 : Matrix (Fin n) (Fin n) ℚ) = Set.range θ := by
      rw [← Set.range_comp' (fun c : Fin n → ℚ => read c) (1 : Matrix (Fin n) (Fin n) ℚ)]
      congr 1
      funext j
      change θ.equivFun.symm ((1 : Matrix (Fin n) (Fin n) ℚ) j) = θ j
      apply θ.equivFun.injective
      rw [LinearEquiv.apply_symm_apply]
      funext a
      simp [Matrix.one_apply]
    rw [image, integralPeriodSpan hz pres]
  | succ k ih =>
    rw [rawPeriodPowers, pow_succ, FractionalIdeal.coe_mul, Submodule.restrictScalars_mul, ← ih, ← basis,
      Submodule.span_mul_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, b, ⟨j,rfl⟩, rfl⟩, rfl⟩
      rw [show read (periodProduct T a (C j)) = read a * read (C j) from decode_periodProduct hz pres size a (C j)]
      exact Set.mul_mem_mul ⟨a, ha, rfl⟩ ⟨j, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨j,rfl⟩, rfl⟩
      exact ⟨periodProduct T a (C j), ⟨a, ha, C j, ⟨j,rfl⟩, rfl⟩,
        decode_periodProduct hz pres size a (C j)⟩

end PrimeFiltration.RankOne
