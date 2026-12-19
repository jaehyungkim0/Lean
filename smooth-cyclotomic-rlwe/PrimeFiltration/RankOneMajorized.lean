import PrimeFiltration.RankOneBatch
import QL.P01.Major.Basic
import QL.P01.Form.Integral
import QL.Lattice.Hermitian.Degree.TopPower

namespace PrimeFiltration.RankOne
open QL QL.P01 NumberField Matrix Module
open scoped MatrixOrder

/-- Write the three entries of the majorized form as (φ, s h^k, s). -/
noncomputable def powerTriple (p : ℕ) (C : MatQ) (h : PairQ) (k : ℕ) : PairQ × PairQ × ℚ :=
  let a := initializePower p C h k
  (a.1, a.2 • powCoeff p h k, a.2)

theorem powerTriple_poly {Γ : Ctx} {p k : Γ.ι → ℕ} {C : Γ.ι → MatQ} {h : Γ.ι → PairQ}
    (hp : Poly Γ p) (hC : Poly Γ C) (hh : Poly Γ h) (hk : PolyU Γ k)
    (pos : ∀ i, let x := writePower (p i) (C i) (h i) (k i)
      (gram (p i) (x.2 0 0) (idealRows x)).PosDef) :
    Poly Γ fun i => powerTriple (p i) (C i) (h i) (k i) := by
  have a := initializePower_poly hp hC hh hk pos
  have t := powCoeff_poly hp hh hk
  apply a.fst.mk
  apply Poly.mk _ a.snd
  apply polyPair <;> simp only [Pi.smul_apply, smul_eq_mul] <;> poly

/-- The triples for all exponents from zero through D in a single program. -/
theorem allTriples_from_input :
    let data := fun i : {b : BatchInput // ValidBatch b} => i.val
    Poly (.given data) fun i (j : Fin (i.1.2.2.2.n+1)) => powerTriple i.1.1 i.1.2.1 i.1.2.2.1 j.val := by
  intro data
  have b : Poly (.given data) data := Poly.given
  have d := b.snd.snd.snd.un_n
  apply Poly.lam (by poly)
  exact powerTriple_poly b.fst.weaken b.snd.fst.weaken b.snd.snd.fst.weaken
    (Poly.var.un_fin_val d.un_succ.bd.weaken) fun j => j.1.2 j.2

/-- The intrinsic degree used in the scale bound is linear in the tensor exponent. -/
theorem power_degree {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    (I : FractionalIdealOf E) (hne : I ≠ 0) (H : E) (pos : ∀ v : Place E, 0 < v H) (k : ℕ) :
    (powerLine I H pos k).deg = k * (powerLine I H pos 1).deg := by
  unfold powerLine
  rw [HermitianLattice.deg_ofIdeals _ (fun _ => pow_ne_zero k hne),
    HermitianLattice.deg_ofIdeals _ (fun _ => pow_ne_zero 1 hne)]
  simp [formMatrix, Metric.ofE, Metric.ofReal, mean_mul_left]
  ring

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin 2) ℚ F} {A : Fin 2 → Finset (ZMod p)} [IsTotallyReal F]

/-- Proposition 19.7 with the adapted constant, in the paper's IsMajorized predicate,
for every choice of admissible norming sets on the determinant power. -/
theorem determinantPower_majorized (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (C : MatQ) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      (I : Submodule (RingOfIntegers F) F).restrictScalars ℤ)
    (h : PairQ) (pos : ∀ v : Place F, 0 < v (θ.equivFun.symm h)) (k : ℕ)
    (S : NLat F (Fin 1)) (same : S.toHermitianLattice = powerLine I (θ.equivFun.symm h) pos k)
    (c : ℝ) (hc : 1 ≤ c) :
    let a := powerTriple p C h k
    let m : MForm F (Fin 1) :=
      ⟨formMatrix (θ.equivFun.symm a.1), formMatrix (θ.equivFun.symm a.2.1), a.2.2⟩
    S.IsMajorized m ∧ m.logBound ≤ 2*S.deg + (2*Real.log (c*(p:ℝ)*2*Real.sqrt (Real.log 8)) + 12) := by
  let ans := initializePower p C h k
  let φ := formMatrix (θ.equivFun.symm ans.1)
  let L := powerLine I (θ.equivFun.symm h) pos k
  obtain ⟨int,positive,le,scale⟩ := initializePower_spec hz pres C I hne basis h pos k
  change L.IsIntegralForm φ at int
  change ∀ v : Place F, L.IsAtMostAt v (φ.map v) ((ans.2:ℝ) • L.metric.gram v) at le
  change Real.log (ans.2:ℝ) ≤ 2*L.deg + 2*Real.log p + Real.log 2 at scale
  change S.toHermitianLattice = L at same
  rw [← same] at int le scale
  have T : S.T = formMatrix ((θ.equivFun.symm h)^k) := by
    obtain ⟨v⟩ : Nonempty (Place F) := inferInstance
    have e : S.toHermitianLattice.metric.gram v = (formMatrix ((θ.equivFun.symm h)^k)).map v := by rw [same]; rfl
    rw [S.over v] at e
    apply Matrix.ext
    intro i j
    exact v.injective (congrFun (congrFun e i) j)
  have second : formMatrix (θ.equivFun.symm (ans.2 • powCoeff p h k)) = (ans.2:F) • S.T := by
    rw [T, θ.equivFun.symm.map_smul, decode_pow hz pres]
    ext i j
    simp [formMatrix, Algebra.smul_def]
  change S.IsMajorized ⟨φ,formMatrix (θ.equivFun.symm (ans.2 • powCoeff p h k)),ans.2⟩ ∧ Real.log (ans.2:ℝ) ≤ _
  rw [second]
  constructor
  · apply NLat.IsMajorized.ofForm (x := (ans.2:ℝ)) int _ (by simp [ans]) positive
    intro v
    rw [← S.over v]
    apply (S.toHermitianLattice.leAt_iff_le _ _).1 (le v)
    · exact int.symm.map v
    · exact Matrix.IsSymm.ext fun i j => by rw [Subsingleton.elim i j]
  · linarith [adapted_constant p (Fact.out : p.Prime).pos c hc]

end PrimeFiltration.RankOne
