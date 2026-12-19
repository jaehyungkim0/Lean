import PrimeFiltration.PeriodImprovementPlane

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module
open scoped MatrixOrder

/-- Check the integral form reply by two rational PSD tests and coordinate
integrality in the presented number field. -/
def writtenPlaneFormAccept {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (a₀ : ℚ) (q : WrittenShearQuery n) (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) : Prop :=
  let G := writtenShearGram T q.1 q.2.1
  (∀ i j k, (H i j k).den = 1) ∧
    (periodTraceGram T (H - (1/3 : ℚ) • G)).PosSemidef ∧
    (periodTraceGram T ((a₀ * q.2.2) • G - H)).PosSemidef

theorem writtenPlaneFormAccept_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {a₀ : Γ.ι → ℚ} {q : ∀ i, WrittenShearQuery (n i)}
    {H : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hT : Poly Γ T) (ha : Poly Γ a₀) (hq : Poly Γ q) (hH : Poly Γ H) :
    Poly Γ fun i => writtenPlaneFormAccept (T i) (a₀ i) (q i) (H i) := by
  classical
  let two : PolyU Γ fun _ => 2 := Poly.un_const 2
  let e := PolyEnum.fin two
  let en := PolyEnum.fin hn
  have G := writtenShearGram_poly hn hT hq.fst hq.snd.fst
  have integral : Poly Γ fun i => ∀ a b k, (H i a b k).den = 1 := by
    apply Poly.forall_enum e
    apply Poly.forall_enum e.weaken
    apply Poly.forall_enum en.weaken.weaken
    exact (((hH.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var.weaken).app Poly.var).rat_den.eq
      (Poly.const 1)
  have lo := periodRationalFormScale_poly hn two G (Poly.const (1/3 : ℚ))
  have hi := periodRationalFormScale_poly hn two G (ha.rat_mul hq.snd.snd)
  have sub {X Y : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)}
      (hX : Poly Γ X) (hY : Poly Γ Y) : Poly Γ fun i => X i-Y i := by
    apply Poly.lam e
    apply Poly.lam e.weaken
    apply Poly.lam en.weaken.weaken
    simp only [Matrix.sub_apply, Pi.sub_apply]
    poly
  exact integral.and' ((periodTraceGram_poly hT (sub hH lo)).posSemidef.and'
    (periodTraceGram_poly hT (sub hi hH)).posSemidef)

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem periodCoordinateDenominators_eq_one (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (x : Fin n → ℚ) :
    (∀ k, (x k).den = 1) ↔ IsIntegral ℤ (θ.equivFun.symm x) := by
  constructor
  · intro h
    let w := fun k => (x k).num
    have wEq (k : Fin n) : (w k : ℚ) = x k := Rat.coe_int_num_of_den_eq_one (h k)
    apply (periodIntegralExpansion hz pres _).2
    refine ⟨w, ?_, ?_⟩
    · simpa only [wEq] using (θ.equivFun_symm_apply x).symm
    · intro c hc
      have eq := congrArg θ.equivFun hc
      rw [LinearEquiv.apply_symm_apply] at eq
      funext k
      exact_mod_cast (congrFun (θ.repr_sum_self fun a => (c a : ℚ)) k).symm.trans
        ((congrFun eq k).trans (wEq k).symm)
  · intro h k
    have hx := integralPeriodCoordinates hz pres (θ.equivFun.symm x) h k
    have val : θ.repr (θ.equivFun.symm x) k = x k := by
      exact congrFun (θ.equivFun.apply_symm_apply x) k
    rw [val] at hx
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx
    rw [← hm]
    exact Rat.den_intCast m

theorem planeFormIntegral_iff (q : Query E) (H : Matrix (Fin 2) (Fin 2) E) :
    q.lat.HasIntegralValues H ↔ ∀ i j, IsIntegral ℤ (H i j) := by
  classical
  constructor
  · intro h i j
    let e (a : Fin 2) (k : Fin 2) : E := if k = a then 1 else 0
    have mem (a : Fin 2) : e a ∈ q.lat.carrierModule := (mem_plane q.r_pos q.t).2 fun k => by
      dsimp only [e]
      split
      · exact isIntegral_one
      · exact isIntegral_zero
    have val := h (e i) (mem i) (e j) (mem j)
    simpa [e, dotProduct, Matrix.mulVec, mul_ite, ite_mul] using val
  · intro h x hx y hy
    have xint := (mem_plane q.r_pos q.t).1 hx
    have yint := (mem_plane q.r_pos q.t).1 hy
    unfold dotProduct Matrix.mulVec
    exact IsIntegral.sum _ fun i _ => (xint i).mul (IsIntegral.sum _ fun j _ => (h i j).mul (yint j))

variable [IsTotallyReal E]

set_option maxHeartbeats 1400000 in
theorem writtenPlaneFormAccept_iff (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (realField : ∀ w : E →+* ℂ, ∃ v : E →+* ℝ, w = Complex.ofRealHom.comp v)
    (a₀ : ℚ) (Θ : ℕ) (pol : IsPow2 (Θ : ℚ)) (t : Fin n → ℚ)
    (H : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    writtenPlaneFormAccept T a₀ (writtenImprovementPlaneQuery Θ t) H ↔
      (writtenImprovementPlaneRead θ Θ pol t).IsForm a₀ (H.map θ.equivFun.symm) := by
  intro T
  let w := writtenImprovementPlaneQuery Θ t
  let q := writtenImprovementPlaneRead θ Θ pol t
  let B := writtenShearGram T w.1 w.2.1
  let Φ := H.map θ.equivFun.symm
  have gram : B.map θ.equivFun.symm = q.gram := writtenShearGram_eq hz pres size w.1 w.2.1
  have leTest (X Y : Matrix (Fin 2) (Fin 2) (Fin n → ℚ)) :
      (periodTraceGram T (Y-X)).PosSemidef ↔
        TotLe (X.map θ.equivFun.symm) (Y.map θ.equivFun.symm) := by
    refine (periodTraceGram_psd hz pres size realField (Y-X)).trans ?_
    unfold TotLe
    apply forall_congr'
    intro v
    rw [Matrix.le_iff]
    have maps : ((Y-X).map θ.equivFun.symm).map v =
        (Y.map θ.equivFun.symm).map v - (X.map θ.equivFun.symm).map v := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.sub_apply, Matrix.map_apply, map_sub]
    rw [maps]
  have scale (c : ℚ) : (c • B).map θ.equivFun.symm = (c : E) • q.gram := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm (c • B i j) = (c : E) * q.gram i j
    rw [map_smul, Rat.smul_def]
    exact congrArg _ (congrFun₂ gram i j)
  change (∀ i j k, (H i j k).den = 1) ∧ _ ∧ _ ↔ q.IsForm a₀ Φ
  rw [leTest, leTest, scale, scale]
  constructor
  · rintro ⟨ints, low, high⟩
    refine ⟨HermitianLattice.isIntegralForm_iff.2 ⟨?_, (planeFormIntegral_iff q Φ).2 fun i j =>
      (periodCoordinateDenominators_eq_one hz pres (H i j)).1 (ints i j)⟩, low, high⟩
    intro v
    have lowAt := (smul_totLe_iff.1 low) v
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] at lowAt
    exact (((totPos_gram q.r_pos q.t) v).smul (by norm_num : (0 : ℝ) < 1/3)).of_le lowAt
  · intro h
    refine ⟨fun i j => (periodCoordinateDenominators_eq_one hz pres (H i j)).2
      ((planeFormIntegral_iff q Φ).1 h.integral.val i j), h.lower, h.upper⟩

end PrimeFiltration.OneField
