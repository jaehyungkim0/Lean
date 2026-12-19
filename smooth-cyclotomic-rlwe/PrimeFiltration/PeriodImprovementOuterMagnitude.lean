import PrimeFiltration.PeriodImprovementOuterSpec
import PrimeFiltration.PeriodRoundingErrorSize

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Descent Matrix NumberField Module
open scoped MatrixOrder

/-- One rational bound for every period coefficient of a form passing
the two exact comparison tests against the fixed cap. -/
def periodImprovementEntryBound {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (cap : WrittenCovariance (n := n) (r := r)) : ℚ :=
  (n : ℚ) * (∑ t, ∑ b, |D t b / n|) * (2 * |(periodTraceGram T cap).trace|)

theorem periodImprovementEntryBound_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}
    {cap : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (hD : Poly Γ D) (hc : Poly Γ cap) :
    Poly Γ fun i => periodImprovementEntryBound (T i) (D i) (cap i) := by
  let en := PolyEnum.fin hn
  have sum : Poly Γ fun i => ∑ t, ∑ b, |D i t b / n i| := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en)
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en.weaken)
    exact ((((hD.weaken.weaken.app Poly.var.weaken).app Poly.var).rat_div
      hn.toPoly.weaken.weaken.rat_natCast).rat_abs)
  have trace := (Poly.trace (Poly.const (1 : ℚ)) (periodTraceGram_poly hT hc)).rat_abs
  exact (hn.toPoly.rat_natCast.rat_mul sum).rat_mul ((Poly.const 2).rat_mul trace)

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 850000 in
theorem periodImprovementEntryBound_le (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = Module.finrank E K)
    (B cap : WrittenCovariance (n := n) (r := r)) (i j : Fin r) (k : Fin n) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    periodAbsLe T B cap →
      |B i j k| ≤ periodImprovementEntryBound T (Matrix.of (periodSharpRows p n (writeCells A))) cap := by
  classical
  intro T pass
  have row := Finset.single_le_sum (s := Finset.univ)
    (f := fun a : Fin n => ∑ b : Fin n, |periodSharpRows p n (writeCells A) a b / (n : ℚ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
  have abs := le_abs_self (periodTraceGram T cap).trace
  refine (periodRoundingLift_coordinate_bound hz pres size B cap i j k pass).trans ?_
  unfold periodImprovementEntryBound
  change (n : ℚ) * (∑ b, |periodSharpRows p n (writeCells A) k b / n|) *
    (2 * (periodTraceGram T cap).trace) ≤
    (n : ℚ) * (∑ t, ∑ b, |periodSharpRows p n (writeCells A) t b / n|) *
    (2 * |(periodTraceGram T cap).trace|)
  calc
    _ ≤ (n : ℚ) * (∑ b, |periodSharpRows p n (writeCells A) k b / n|) *
        (2 * |(periodTraceGram T cap).trace|) := by gcongr
    _ ≤ _ := by gcongr

theorem periodImprovementMajorized_absLe {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    {L : NLat F ι} {c : MForm F ι} [CharZero F] (hc : L.IsMajorized c) (orbit : L.Orbits)
    {top : ℚ} (h : c.s ≤ top) :
    AbsLe c.φ (((top * Fintype.card ι : ℚ) : F) • L.T) ∧
      AbsLe c.G (((top * Fintype.card ι : ℚ) : F) • L.T) := by
  have lim : TotLe c.G (((top * Fintype.card ι : ℚ) : F) • L.T) :=
    (totLe_smul_iff.2 fun v => by
      refine (hc.le_of_orbit (orbit v)).trans (smul_le_smul_of_nonneg_right ?_ (L.totPos v).posSemidef.nonneg)
      push_cast
      gcongr
      )
  have zero_le {B : Matrix ι ι F} (hp : TotPos B) : TotLe (-B) B := by
    intro v
    rw [Matrix.map_neg _ (map_neg v)]
    exact (neg_nonpos.mpr (hp v).posSemidef.nonneg).trans (hp v).posSemidef.nonneg
  have form := hc.le.trans lim
  exact ⟨⟨form, (zero_le hc.integral.totPos).trans form⟩, ⟨lim, (zero_le hc.pos).trans lim⟩⟩

end PrimeFiltration.OneField
