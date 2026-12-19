import PrimeFiltration.RankOne
import QL.Data.ZModule.Vectors
import QL.Data.ZModule.Basis
import QL.LinAlg.Matrix.Denominator

namespace PrimeFiltration.RankOne
open OneField QL QL.P01 NumberField Matrix Module Finset
open scoped Pointwise

def powCoeff (p : ℕ) (a : PairQ) (k : ℕ) : PairQ :=
  (periodMulMatrix p a)^k *ᵥ fun _ => -1

def monomial (p : ℕ) (C : MatQ) (k : ℕ) (j : Fin (k+1)) : PairQ :=
  mulCoeff p (powCoeff p (C 0) j.val) (powCoeff p (C 1) (k-j.val))

noncomputable def powerRows (p : ℕ) (C : MatQ) (k : ℕ) : MatQ :=
  if k = 0 then 1 else Matrix.of (rankBasis 2 (Submodule.span ℤ (Set.range (monomial p C k))))

def pack (C : MatQ) (h : PairQ) : WrittenLattice 2 1 :=
  (fun _ => (C.den, C.num), fun _ _ => h)

noncomputable def writePower (p : ℕ) (C : MatQ) (h : PairQ) (k : ℕ) : WrittenLattice 2 1 :=
  pack (powerRows p C k) (powCoeff p h k)

noncomputable def initializePower (p : ℕ) (C : MatQ) (h : PairQ) (k : ℕ) : PairQ × ℚ :=
  initializeLine p (writePower p C h k)

theorem rows_pack (C : MatQ) (h : PairQ) : idealRows (pack C h) = C :=
  Matrix.ext fun i j => C.num_div_den i j

/-- Degree-k monomials in two generators enumerate the whole pointwise power. -/
theorem twoGen_set_pow {R : Type} [CommMonoid R] (a : Fin 2 → R) (k : ℕ) :
    Set.range (fun j : Fin (k+1) => a 0 ^ j.val * a 1 ^ (k-j.val)) = (Set.range a)^k := by
  induction k with
  | zero =>
    ext t
    simp [Set.mem_one]
  | succ k ih =>
    rw [pow_succ, ← ih]
    ext t
    constructor
    · rintro ⟨j,rfl⟩
      by_cases hj : j.val = 0
      · refine ⟨_, ⟨(0 : Fin (k+1)),rfl⟩, a 1, ⟨1,rfl⟩, ?_⟩
        simp [hj, pow_succ]
      · let z : Fin (k+1) := ⟨j.val-1, by omega⟩
        refine ⟨_, ⟨z,rfl⟩, a 0, ⟨0,rfl⟩, ?_⟩
        have ej : j.val = z.val+1 := by dsimp [z]; omega
        have ek : k-z.val = k+1-j.val := by omega
        change (a 0 ^ z.val * a 1 ^ (k-z.val)) * a 0 = a 0 ^ j.val * a 1 ^ (k+1-j.val)
        rw [← ek, ej, pow_succ]; ac_rfl
    · rintro ⟨_, ⟨j,rfl⟩, _, ⟨i,rfl⟩, rfl⟩
      fin_cases i
      · refine ⟨j.succ, ?_⟩
        simp only [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
        ac_rfl
      · refine ⟨j.castSucc, ?_⟩
        have diff : k+1-j.val = (k-j.val)+1 := by omega
        simp only [Fin.val_castSucc, diff, pow_succ]
        ac_rfl

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)}

theorem decode_pow (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (a : PairQ) (k : ℕ) : θ.equivFun.symm (powCoeff p a k) = (θ.equivFun.symm a)^k := by
  induction k with
  | zero =>
    obtain ⟨hs,_⟩ := quadraticPeriodRelations hz pres
    simp [powCoeff, Basis.equivFun_symm_apply, Fin.sum_univ_two, hs]
  | succ k ih =>
    have e : powCoeff p a (k+1) = mulCoeff p a (powCoeff p a k) := by
      simp only [powCoeff, pow_succ' (periodMulMatrix p a), ← mulVec_mulVec]; rfl
    rw [e, decodeProduct hz pres, ih, ← pow_succ']

private theorem span_periods (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A) :
    Submodule.span ℤ (Set.range θ) = (1 : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  ext y
  change y ∈ Submodule.span ℤ (Set.range θ) ↔ y ∈ (1 : Submodule (RingOfIntegers F) F)
  rw [Submodule.mem_one]
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      have : IsIntegral ℤ (θ j) := by
        apply (isIntegral_algebraMap_iff (B := K)).mp
        change IsIntegral ℤ (θ j : K)
        rw [pres.2.2.2 j]
        exact IsIntegral.sum _ fun t _ => (hz.isIntegral (Fact.out : p.Prime).pos).pow t.val
      exact ⟨⟨_,this⟩,rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨a,rfl⟩ := ha; obtain ⟨b,rfl⟩ := hb; exact ⟨a+b, map_add ..⟩
    | smul n a _ ha =>
      obtain ⟨a,rfl⟩ := ha; exact ⟨n • a, map_zsmul ..⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨c,hc,_⟩ := (periodIntegralExpansion hz pres (y:F)).mp y.2
    change (y:F) ∈ _
    rw [← hc]
    exact Submodule.sum_mem _ fun j _ => by
      rw [show (c j:ℚ) • θ j = c j • θ j by simp [Algebra.smul_def]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

/-- Equality with the actual fractional ideal power, also at exponent zero. -/
theorem power_span (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (C : MatQ) (I : FractionalIdealOf F)
    (basis : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ) (k : ℕ) :
    Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (powerRows p C k j)) =
      ((I^k : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ := by
  by_cases zero : k = 0
  · subst k
    simp only [powerRows, ↓reduceIte, pow_zero, FractionalIdeal.coe_one]
    convert span_periods hz pres using 2
    apply congrArg Set.range
    funext j
    rw [Basis.equivFun_symm_apply, Fin.sum_univ_two]
    fin_cases j <;> simp [Matrix.one_apply]
  · let g := monomial p C k
    let X := Submodule.span ℤ (Set.range g)
    let f := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
    have rows : Submodule.span ℤ (Set.range (powerRows p C k)) = X := by
      simp only [powerRows, zero, ↓reduceIte]
      exact span_rankBasis (Submodule.fg_span (Set.finite_range _)) (finrank_le_qdim X)
    have trans := congrArg (Submodule.map f) rows
    change (Submodule.span ℤ _).map f = (Submodule.span ℤ (Set.range g)).map f at trans
    simp only [Submodule.map_span] at trans
    have l := Set.range_comp' (fun t : PairQ => f t) (fun j => powerRows p C k j)
    have r := Set.range_comp' (fun t : PairQ => f t) g
    rw [← l, ← r] at trans
    refine trans.trans ?_
    simp only [FractionalIdeal.coe_pow, Submodule.restrictScalars_pow zero, ← basis, Submodule.span_pow]
    rw [← twoGen_set_pow (fun j => θ.equivFun.symm (C j))]
    apply congrArg (Submodule.span ℤ)
    apply congrArg Set.range
    funext j
    change θ.equivFun.symm (mulCoeff p _ _) = _
    rw [decodeProduct hz pres, decode_pow hz pres, decode_pow hz pres]

end PrimeFiltration.RankOne
