import PrimeFiltration.PeriodIdealPower

namespace PrimeFiltration.RankOne
open QL QL.P01 OneField Matrix Module NumberField

/-- A power of a written field element, using its regular multiplication
matrix and the written coordinate vector of one. -/
noncomputable def periodPowCoeff {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : Fin n → ℚ) (k : ℕ) : Fin n → ℚ :=
  (periodRegular T x)^k *ᵥ fun _ => -1

theorem periodPowCoeff_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, Fin (n i) → ℚ}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hk : PolyU Γ k) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => periodPowCoeff (T i) (x i) (k i) :=
  Poly.mulVec (Poly.const (1 : ℚ)) (Poly.matrix_pow (Poly.const (1 : ℚ)) (periodRegular_poly hT hx) hk)
    (Poly.lam hn (Poly.const (-1 : ℚ)))

/-- The compressed ideal rows and the metric entry of a tensor power,
written in the ordinary one-row lattice data format. -/
noncomputable def periodWriteLinePower {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 1) (k : ℕ) : WrittenLattice n 1 :=
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j a => (x.1 0).2 j a / (x.1 0).1
  let R : Matrix (Fin n) (Fin n) ℚ := of (rankBasis n (periodIdealPower T C k))
  (fun _ => (R.den, R.num), fun _ _ => periodPowCoeff T (x.2 0 0) k)

theorem periodWriteLinePower_poly {Γ : Ctx} {n k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {x : ∀ i, WrittenLattice (n i) 1}
    (hn : PolyU Γ n) (hk : PolyU Γ k) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => periodWriteLinePower (T i) (x i) (k i) := by
  let C (i : Γ.ι) : Matrix (Fin (n i)) (Fin (n i)) ℚ :=
    of fun j a => ((x i).1 0).2 j a / ((x i).1 0).1
  have en := PolyEnum.fin hn
  have rows : Poly Γ C := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    simp only [C, Matrix.of_apply]
    poly
  have pow := (periodIdealPower_poly hn hk hT rows).rankBasis en
  have metric := periodPowCoeff_poly en hk hT ((hx.snd.app (Poly.const 0)).app (Poly.const 0))
  exact (Poly.lam PolyEnum.const (pow.matrix_den.weaken.mk pow.matrix_num.weaken)).mk
    (Poly.lam PolyEnum.const (Poly.lam PolyEnum.const metric.weaken.weaken))

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem decode_periodPowCoeff (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (x : Fin n → ℚ) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    θ.equivFun.symm (periodPowCoeff T x k) = (θ.equivFun.symm x)^k := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  change θ.equivFun.symm (periodPowCoeff T x k) = _
  induction k with
  | zero =>
    simpa only [periodPowCoeff, pow_zero, one_mulVec] using decode_periodOne hz pres
  | succ k ih =>
    have step : periodPowCoeff T x (k+1) = periodProduct T x (periodPowCoeff T x k) := by
      simp only [periodPowCoeff, pow_succ' (periodRegular T x), ← mulVec_mulVec]
      rfl
    rw [step, decode_periodProduct hz pres size, ih, ← pow_succ']

/-- The written rows denote the actual powered ideal, and the metric
entry decodes to the actual powered determinant metric. -/
theorem periodWriteLinePower_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (x : WrittenLattice n 1) (I : FractionalIdealOf F)
    (basis : Submodule.span ℤ (Set.range (idealVector θ x 0)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ) (k : ℕ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let y := periodWriteLinePower T x k
    Submodule.span ℤ (Set.range (idealVector θ y 0)) =
        ((I^k : FractionalIdealOf F) : Submodule (RingOfIntegers F) F).restrictScalars ℤ ∧
      θ.equivFun.symm (y.2 0 0) = (θ.equivFun.symm (x.2 0 0))^k := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let C : Matrix (Fin n) (Fin n) ℚ := of fun j a => (x.1 0).2 j a / (x.1 0).1
  let X := periodIdealPower T C k
  let R : Matrix (Fin n) (Fin n) ℚ := of (rankBasis n X)
  let y := periodWriteLinePower T x k
  refine ⟨?_, decode_periodPowCoeff hz pres size (x.2 0 0) k⟩
  have statement : X.FG := periodIdealPower_fg T C k
  have dim : QCoord.dim (Fin n → ℚ) = n := by
    change Enumeration.card (Fin n) * 1 = n
    simp
  have spanR := span_rankBasis statement ((finrank_le_qdim X).trans dim.le)
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  have eq : (idealVector θ y 0) = fun j => read (R j) := by
    funext j
    apply θ.equivFun.symm.injective.eq_iff.2
    funext a
    exact R.num_div_den j a
  change Submodule.span ℤ (Set.range (idealVector θ y 0)) = _
  rw [eq]
  have mapped := congrArg (Submodule.map read) spanR
  change (Submodule.span ℤ (Set.range (rankBasis n X))).map read = X.map read at mapped
  rw [Submodule.map_span, ← Set.range_comp' (fun t : Fin n → ℚ => read t) (rankBasis n X)] at mapped
  exact mapped.trans (periodIdealPower_eq hz pres size C I basis k)

end PrimeFiltration.RankOne
