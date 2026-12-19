import PrimeFiltration.DeterminantPower
import PrimeFiltration.RankOnePowerCost

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Module

/-- Program text for the rational binary reduction followed by the exact square and scale. -/
def lineText {S : Interface} (p : ℕ) (x : WrittenLattice 2 1) : Alg S (PairQ × ℚ) :=
  (lllText (inv2 (gram p (x.2 0 0) (idealRows x)))).bind fun B =>
    Alg.pure (finish p (x.2 0 0) (idealRows x) (B 0))

/-- The program has exactly one possible output, for every oracle interface. -/
theorem lineText_out {S : Interface} (answers : AllowedAnswers S) (p : ℕ) (x : WrittenLattice 2 1)
    (pos : (gram p (x.2 0 0) (idealRows x)).PosDef) (out : PairQ × ℚ) :
    (lineText p x).Out answers out ↔ out = initializeLine p x := by
  have good : (inv2 (gram p (x.2 0 0) (idealRows x))).PosDef := inv2_eq _ ▸ pos.inv
  simp only [lineText, Alg.out_bind, Alg.out_pure, out_lllText good]
  constructor
  · rintro ⟨_, rfl, rfl⟩; rfl
  · intro e; exact ⟨_,rfl,e⟩

/-- Compute forms and scales for the entire requested interval. -/
noncomputable def initializeBatch (p : ℕ) (C : MatQ) (h : PairQ) (D : ℕ) :
    Fin (D+1) → PairQ × ℚ := fun j => initializePower p C h j.val

theorem initializeBatch_poly {Γ : Ctx} {p D : Γ.ι → ℕ} {C : Γ.ι → MatQ} {h : Γ.ι → PairQ}
    (hp : Poly Γ p) (hC : Poly Γ C) (hh : Poly Γ h) (hD : PolyU Γ D)
    (pos : ∀ i (j : Fin (D i+1)), let x := writePower (p i) (C i) (h i) j.val
      (gram (p i) (x.2 0 0) (idealRows x)).PosDef) :
    Poly Γ fun i => initializeBatch (p i) (C i) (h i) (D i) := by
  apply Poly.lam (by poly)
  exact initializePower_poly hp.weaken hC.weaken hh.weaken
    (Poly.var.un_fin_val hD.un_succ.bd.weaken) fun i => pos i.1 i.2

abbrev BatchInput := ℕ × MatQ × PairQ × UnaryNumber

def ValidBatch (b : BatchInput) : Prop :=
  ∀ j : Fin (b.2.2.2.n+1), let x := writePower b.1 b.2.1 b.2.2.1 j.val
    (gram b.1 (x.2 0 0) (idealRows x)).PosDef

/-- One polynomial-time program in the actual encoded input: binary p and
rational coefficients, together with unary D. Proofs of validity are not inputs. -/
theorem batch_from_input :
    let input := fun i : {b : BatchInput // ValidBatch b} => i.val
    Poly (.given input) fun i => initializeBatch i.1.1 i.1.2.1 i.1.2.2.1 i.1.2.2.2.n := by
  intro data
  have b : Poly (.given data) data := Poly.given
  exact initializeBatch_poly b.fst b.snd.fst b.snd.snd.fst b.snd.snd.snd.un_n fun i => i.2

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)} [IsTotallyReal F]

/-- A single valid determinant line implies the batch program's entire promise. -/
theorem validBatch_of_line (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (C : MatQ) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ)
    (h : PairQ) (pos : ∀ v : Place F, 0 < v (θ.equivFun.symm h)) (D : ℕ) :
    ValidBatch (p,C,h,⟨D⟩) := by
  intro j
  exact gram_pos hz pres _ _ (power_presents hz pres C I basis h pos j.val) (power_rank I hne _ pos _)

end PrimeFiltration.RankOne
