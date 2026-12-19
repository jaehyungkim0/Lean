import PrimeFiltration.DeterminantInput

namespace PrimeFiltration.RankOne
open QL OneField Matrix

private theorem polyFinSum {Γ : Ctx} {n : ℕ} {f : Γ.ι → Fin n → ℚ}
    (hf : ∀ j, Poly Γ fun i => f i j) : Poly Γ fun i => ∑ j, f i j := by
  induction n with
  | zero => simpa only [Finset.univ_eq_empty, Finset.sum_empty] using Poly.const (Γ := Γ) (0 : ℚ)
  | succ n ih =>
    have rest := ih (f := fun i j => f i j.succ) fun j => hf j.succ
    have first := hf 0
    simp only [Fin.sum_univ_succ]
    poly

/-- For each fixed rank, all operations in the Laplace expansion are polynomial
in the written bit size. The theorem places no uniform bound in the rank. -/
theorem detCoeff_poly {Γ : Ctx} {p : Γ.ι → ℕ} {r : ℕ}
    {G : Γ.ι → Matrix (Fin r) (Fin r) PairQ}
    (hp : Poly Γ p) (hG : ∀ j k, Poly Γ fun i => G i j k) :
    Poly Γ fun i => detCoeff (p i) r (G i) := by
  induction r with
  | zero => exact Poly.const _
  | succ r ih =>
    apply polyPair <;> simp only [detCoeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] <;>
      apply polyFinSum <;> intro j
    all_goals
      have minor := ih (G := fun i => (G i).submatrix Fin.succ j.succAbove)
        fun a b => hG a.succ (j.succAbove b)
      have term := polyMul hp (hG 0 j) minor
      have sign := Poly.const (Γ := Γ) ((-1 : ℚ)^j.val)
      poly

theorem determinantInput_poly {Γ : Ctx} {p : Γ.ι → ℕ} {x : Γ.ι → WrittenPseudoBasis 4}
    (hp : Poly Γ p) (hx : Poly Γ x) : Poly Γ fun i => determinantInput (p i) (x i) := by
  have coeffs := hx.fst
  have gram := hx.snd
  have products : Poly Γ fun i => productRows (p i) (x i).1 := by
    apply Poly.lam PolyEnum.const
    simp only [productRows]
    apply polyMul hp.weaken
    · apply polyMul hp.weaken
      · apply polyMul hp.weaken <;> poly
      · poly
    · poly
  have sub := Poly.zspan_range (Poly.const (0:PairQ)) products
  have rows := sub.rankBasis (n := fun _ => 2) (by poly)
  exact rows.mk (detCoeff_poly hp (fun j k => by poly))

/-- The output for every exponent through the written cutoff. -/
noncomputable def determinantBatch (p : ℕ) (x : WrittenPseudoBasis 4) (D : ℕ) :
    Fin (D+1) → PairQ × PairQ × ℚ :=
  let y := determinantInput p x
  fun j => powerTriple p y.1 y.2 j.val

abbrev DeterminantBatchInput := ℕ × WrittenPseudoBasis 4 × UnaryNumber

def ValidDeterminantBatch (b : DeterminantBatchInput) : Prop :=
  let y := determinantInput b.1 b.2.1
  ValidBatch (b.1, y.1, y.2, b.2.2)

/-- One polynomial-time computation from the rank-four pseudo-basis. The
conductor and rational coefficients are binary, and the cutoff is unary. -/
theorem determinantBatch_from_input :
    let data := fun i : {b : DeterminantBatchInput // ValidDeterminantBatch b} => i.val
    Poly (.given data) fun i => determinantBatch i.1.1 i.1.2.1 i.1.2.2.n := by
  intro data
  have b : Poly (.given data) data := Poly.given
  have d := b.snd.snd.un_n
  have y := determinantInput_poly b.fst b.snd.fst
  apply Poly.lam (by poly)
  exact powerTriple_poly b.fst.weaken y.fst.weaken y.snd.weaken
    (Poly.var.un_fin_val d.un_succ.bd.weaken) fun j => j.1.2 j.2

end PrimeFiltration.RankOne
