import PrimeFiltration.PeriodWeylMajorantNormalize
import PrimeFiltration.PeriodImprovementOuterStateSize

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape Matrix Module NumberField

/-- The least rational power of two at or above a positive rational. -/
noncomputable def periodDyadicAbove (s : ℚ) : ℚ :=
  2 ^ Int.clog 2 s

theorem periodDyadicAbove_bounds {s : ℚ} (hs : 0 < s) :
    s ≤ periodDyadicAbove s ∧ periodDyadicAbove s < 2*s :=
  ⟨by simpa [periodDyadicAbove] using Int.self_le_zpow_clog (by decide : 1 < (2 : ℕ)) s,
    by simpa [periodDyadicAbove] using Int.zpow_clog_lt_mul (by decide : 1 < (2 : ℕ)) hs⟩

theorem periodDyadicAbove_poly {Γ : Ctx} {s : Γ.ι → ℚ} (hs : Poly Γ s) :
    Poly Γ fun i => periodDyadicAbove (s i) := by
  unfold periodDyadicAbove
  poly

/-- Round the certified bound itself in addition to resetting the
comparison matrix. The old scale may be any positive written rational. -/
noncomputable def writtenWeylDyadicNormalize {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    WrittenNormalizedMajorant n (writtenShapeRank ν) :=
  writtenImprovementNormalize p table (writtenWeylMetric table x.2 ν (Enumeration.equiv (SST ν)))
    (periodDyadicAbove (4*m.2.2)) m

theorem writtenWeylDyadicNormalize_poly {Γ : Ctx} {n δ p : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {m : ∀ i, WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : Poly Γ p) (frame : Flags Γ ν)
    (hT : Poly Γ table) (hx : Poly Γ x) (hm : Poly Γ m) :
    Poly Γ fun i => writtenWeylDyadicNormalize (p i) (table i) (x i) (ν i) (m i) :=
  writtenImprovementNormalize_poly hn frame.enum.enumCard hp
    (writtenWeylMetric_poly hn hδ frame hT hx.snd) hT hm.fst hm.snd.fst hm.snd.snd
    (periodDyadicAbove_poly ((Poly.const 4).rat_mul hm.snd.snd))

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

set_option maxHeartbeats 1100000 in
theorem writtenWeylDyadicNormalize_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν))
    (good : (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,m⟩).2) :
    let table := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let out := writtenWeylDyadicNormalize p table x ν m
    let c := (decodeWeylMajorant θ ⟨ν,out⟩).2
    (U.weylN ν).IsMajorized c ∧ c.logBound ≤ (decodeWeylMajorant θ ⟨ν,m⟩).2.logBound + 3 := by
  let table := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  let e := Enumeration.equiv (SST ν)
  let H := writtenWeylMetric table x.2 ν e
  have metric : decodeTableauForm θ e H = (U.weylN ν).T := by
    apply decodeTableauForm_of_matrix θ e
    have write := writtenWeylMetric_eq hz pres size x.2 ν e
    dsimp only at write
    rw [writtenLatDataMetric_eq x U hx v₀] at write
    exact write
  let s := m.2.2
  let s' := periodDyadicAbove (4*s)
  obtain ⟨lo,hi⟩ := periodDyadicAbove_bounds (mul_pos four_pos good.s_pos)
  refine ⟨writtenImprovementNormalize_spec hz pres size realField e (U.weylN ν)
    H m.1 m.2.1 metric s s' lo good, ?_⟩
  have spos : (0 : ℝ) < s := by exact_mod_cast good.s_pos
  have castlo : (4 : ℝ)*s ≤ (s' : ℝ) := by exact_mod_cast lo
  have casthi : (s' : ℝ) ≤ 8*s := by
    change s' < 2*(4*s) at hi
    exact_mod_cast (show s' ≤ 8*s by linarith)
  change Real.log (s' : ℝ) ≤ Real.log (s : ℝ) + 3
  have hlog : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ Real.log (8*(s : ℝ)) := Real.log_le_log (by linarith) casthi
    _ = Real.log (s : ℝ) + Real.log 8 := by rw [Real.log_mul (by norm_num) spos.ne', add_comm]
    _ ≤ _ := by linarith

end PrimeFiltration.OneField
