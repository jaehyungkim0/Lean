import PrimeFiltration.SmoothTotientRealification

namespace PrimeFiltration

open Matrix Complex
open scoped ComplexOrder

/-- The real Gram matrix in the real and imaginary coordinates at a complex embedding. -/
def realBlockGram {ι : Type*} (G : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (G.map Complex.re) (-(G.map Complex.im)) (G.map Complex.im) (G.map Complex.re)

/-- Assemble the two real coordinate blocks of a vector. -/
def complexOfBlocks {ι : Type*} (x : ι ⊕ ι → ℝ) : ι → ℂ :=
  fun j => ⟨x (.inl j), x (.inr j)⟩

theorem complexOfBlocks_mulVec {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ)
    (x : ι ⊕ ι → ℝ) :
    complexOfBlocks (realBlockGram G *ᵥ x) = G *ᵥ complexOfBlocks x := by
  funext i
  apply Complex.ext <;>
    simp [complexOfBlocks, realBlockGram, Matrix.mulVec, dotProduct,
      Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib, add_comm, sub_eq_add_neg]

/-- The real form evaluates to the real part of the Hermitian form, including on pairs
of distinct vectors. -/
theorem realBlockGram_pair {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ)
    (x y : ι ⊕ ι → ℝ) :
    x ⬝ᵥ (realBlockGram G *ᵥ y) =
      (star (complexOfBlocks x) ⬝ᵥ (G *ᵥ complexOfBlocks y)).re := by
  rw [← complexOfBlocks_mulVec]
  simp [dotProduct, Fintype.sum_sum_type, complexOfBlocks, Complex.mul_re, Finset.sum_add_distrib]

theorem realBlockGram_posDef {ι : Type*} [Fintype ι] {G : Matrix ι ι ℂ}
    (h : G.PosDef) : (realBlockGram G).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have re (a b : ι) := congrArg Complex.re (h.isHermitian.apply a b)
    have im (a b : ι) := congrArg Complex.im (h.isHermitian.apply a b)
    cases i with
    | inl a => cases j with
      | inl b => exact re a b
      | inr b => simpa [realBlockGram] using congrArg Neg.neg (im a b)
    | inr a => cases j with
      | inl b => simpa [realBlockGram] using im a b
      | inr b => exact re a b
  · intro x hx
    have nz : complexOfBlocks x ≠ 0 := by
      intro eq
      apply hx
      funext j
      cases j with
      | inl i => exact congrArg Complex.re (congrFun eq i)
      | inr i => exact congrArg Complex.im (congrFun eq i)
    have pos := (Matrix.posDef_iff_dotProduct_mulVec.mp h).2 nz
    simpa [realBlockGram_pair] using (Complex.lt_def.mp pos).1

/-- Multiplication by the fourth root of unity in real and imaginary coordinates.
The signed permutation acts on integral coordinates as well. -/
def blockQuarterTurn {ι R : Type*} [Neg R] (x : ι ⊕ ι → R) : ι ⊕ ι → R :=
  Sum.elim (fun j => -x (.inr j)) (fun j => x (.inl j))

theorem blockQuarterTurn_sq {ι R : Type*} [AddGroup R] (x : ι ⊕ ι → R) :
    blockQuarterTurn (blockQuarterTurn x) = -x := by
  funext j
  cases j <;> rfl

theorem complexOfBlocks_quarterTurn {ι : Type*} (x : ι ⊕ ι → ℝ) :
    complexOfBlocks (blockQuarterTurn x) = Complex.I • complexOfBlocks x := by
  funext j
  apply Complex.ext <;> simp [blockQuarterTurn, complexOfBlocks, Complex.mul_re, Complex.mul_im]

/-- The quarter turn preserves the realified metric at each place. -/
theorem realBlockGram_quarterTurn {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ)
    (x y : ι ⊕ ι → ℝ) :
    blockQuarterTurn x ⬝ᵥ (realBlockGram G *ᵥ blockQuarterTurn y) =
      x ⬝ᵥ (realBlockGram G *ᵥ y) := by
  rw [realBlockGram_pair, realBlockGram_pair, complexOfBlocks_quarterTurn,
    complexOfBlocks_quarterTurn, Matrix.mulVec_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_left_comm, mul_assoc, smul_eq_mul]
  rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

end PrimeFiltration
