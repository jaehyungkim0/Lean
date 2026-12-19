import PrimeFiltration.PeriodTowerLineHeight
import PrimeFiltration.PeriodImprovementTrialProb

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix Module NumberField

/-- Correct written replies have polynomial encoding length in the
query shape, uniformly over the represented real period fields. -/
theorem periodTowerCorrect_small {Γ : Ctx} {p n Θ : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i))}
    {t : ∀ i, Fin (n i) → ℚ} {a : Γ.ι → ℚ}
    (hΘ : ∀ i, IsPow2 (Θ i : ℚ)) (hq : Poly Γ fun i => writtenImprovementPlaneQuery (Θ i) (t i))
    (hn : PolyU Γ n) (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (pres : ∀ i, IsPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (size : ∀ i j, (A i j).card = finrank (F i) (K i))
    (smallT : ∀ i j, |t i j| ≤ 1) (pΘ : ∀ i, p i ≤ Θ i)
    (a0 : ∀ i, 0 ≤ a i) (aΘ : ∀ i, a i ≤ Θ i) :
    Small Γ (fun i => WrittenPlaneReply (n i)) (fun i => WrittenPlaneReply.Correct (θ i) (Θ i) (hΘ i) (a i) (t i)) := by
  let r i := (Θ i)^11
  have rpoly : Poly Γ r := (hq.fst.rat_num.int_natAbs).congr fun i => by
    change ((((Θ i)^11 : ℕ) : ℚ).num).natAbs = _
    simp [r]
  let B i := 2*n i*((r i)^(n i) + r i + (r i)^3*(1+(r i)^2)) + 1
  have hB : Poly Γ B := by
    have pN := rpoly.nat_pow hn
    have p2 := rpoly.nat_pow (Poly.un_const 2)
    have p3 := rpoly.nat_pow (Poly.un_const 3)
    exact (((Poly.const 2).nat_mul hn.toPoly).nat_mul
      ((pN.nat_add rpoly).nat_add (p3.nat_mul ((Poly.const 1).nat_add p2)))).nat_add (Poly.const 1)
  let P (i : Γ.ι) (s : ℚ) := s.den ≤ 2^(B i).size ∧ |s| ≤ 2^(B i).size
  have entry : Small Γ (fun _ => ℚ) P := Small.rat hB.un_size.bd hB.un_size.bd
  have pp := Small.finPi hn.bd entry
  have e₂ : PolyEnum Γ (fun _ => Fin 2) := PolyEnum.const
  refine ((Small.matrix e₂ e₂ pp).sum pp).mono ?_
  intro i answer correct
  let q := writtenImprovementPlaneRead (θ i) (Θ i) (hΘ i) (t i)
  have r0 : (0 : ℝ) < r i := by
    have pos : 0 < Θ i := by exact_mod_cast (hΘ i).pos
    exact Nat.cast_pos.2 (pow_pos pos _)
  have θr : Θ i ≤ r i := Nat.le_self_pow (by decide) _
  have pR : (p i : ℝ) ≤ r i := Nat.cast_le.2 ((pΘ i).trans θr)
  have aR : (a i : ℝ) ≤ r i :=
    (by exact_mod_cast aΘ i : (a i : ℝ) ≤ Θ i).trans (Nat.cast_le.2 θr)
  have xr : (q.x : ℝ) ≤ r i := by
    change ((↑((Θ i)^4 : ℕ) : ℚ) : ℝ) ≤ _
    exact_mod_cast Nat.pow_le_pow_right (by
      have t := (hΘ i).pos
      exact_mod_cast t) (show 4 ≤ 11 by decide)
  have qr : (q.r : ℝ) = r i := by change ((↑((Θ i)^11 : ℕ) : ℚ) : ℝ) = _; rw [Rat.cast_natCast]
  have qr1 : 1 ≤ q.r := by
    have s : 0 < r i := Nat.cast_pos.1 r0
    change (1 : ℚ) ≤ ((r i : ℕ) : ℚ)
    exact_mod_cast s
  have shear (v : Place (F i)) : |v q.t| ≤ (r i : ℝ) :=
    (periodTowerShearPlace_abs_le (hz i) (pres i) (t i) (smallT i) v).trans pR
  have dim : finrank ℚ (F i) = n i := by rw [finrank_eq_card_basis (θ i),Fintype.card_fin]
  have n0 : 0 < n i := dim ▸ finrank_pos
  have toB : (B i : ℝ) ≤ 2^(B i).size := by exact_mod_cast (Nat.lt_size_self (B i)).le
  have nB : (r i)^(n i) ≤ B i := by
    let V := (r i)^(n i) + r i + (r i)^3*(1+(r i)^2)
    have v : (r i)^(n i) ≤ V := by dsimp [V]; omega
    exact v.trans ((Nat.le_mul_of_pos_left V (by positivity : 0 < 2*n i)).trans (Nat.le_succ _))
  have pack (s : ℚ) (ds : s.den ≤ B i) (vs : |(s : ℝ)| ≤ B i) : P i s := by
    refine ⟨ds.trans (Nat.lt_size_self _).le,?_⟩
    exact_mod_cast vs.trans toB
  cases answer with
  | inl H =>
    intro j k c
    let G := H.map (θ i).equivFun.symm
    have valid : q.IsForm (a i) G := correct
    have ints := periodTowerFormEntries_integral q valid.integral j k
    have den := (periodCoordinateDenominators_eq_one (hz i) (pres i) (H j k)).2 ints c
    apply pack _ (by rw [den]; exact Nat.succ_le_succ (Nat.zero_le _))
    have gBound (v : Place (F i)) : |v (G j k)| ≤ (r i : ℝ)^3*(1+(r i : ℝ)^2) := by
      have h := periodTowerFormEntries_bound q valid (a0 i) qr1 shear v j k
      rw [qr] at h
      refine h.trans ?_
      rw [show (r i : ℝ)^3 = (r i : ℝ)*(r i : ℝ)*(r i : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul aR xr (by exact_mod_cast zero_le_one.trans q.one_le_x)
          r0.le) r0.le) (by positivity)
    have vBound := periodTowerCoordinate_abs_le (hz i) (pres i) (size i) (G j k) gBound c
    have equiv : (θ i).repr (G j k) c = H j k c := congrFun ((θ i).equivFun.apply_symm_apply _) c
    rw [equiv] at vBound
    refine vBound.trans ?_
    push_cast [B]
    have le : (r i : ℝ)^3*(1+(r i : ℝ)^2) ≤
        (r i : ℝ)^(n i) + r i + (r i : ℝ)^3*(1+(r i : ℝ)^2) :=
      le_add_of_nonneg_left (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ 2*(n i : ℝ) by positivity)]
  | inr z =>
    intro c
    let w := (θ i).equivFun.symm z
    have valid : q.IsLine (Submodule.span (F i) {![w,1]}) := correct
    obtain ⟨D,d0,dle,integ,wBound⟩ := periodTowerLineHeight q qr1 w shear valid
    rw [dim,qr] at dle wBound
    have coords : ∀ c, ((D : ℚ) * z c).den = 1 := by
      have e : (θ i).equivFun.symm (fun c => (D : ℚ)*z c) = (D : F i)*w := by
        change (θ i).equivFun.symm ((D : ℚ) • z) = _
        rw [map_smul,Rat.smul_def,Rat.cast_natCast]
      exact (periodCoordinateDenominators_eq_one (hz i) (pres i) _).2 (e.symm ▸ integ)
    have den : (z c).den ≤ D := Rat.den_le_of_mul_eq (z := ((D : ℚ)*z c).num) d0
      (Rat.den_eq_one_iff _ |>.1 (coords c)).symm
    apply pack _ (den.trans ((by exact_mod_cast dle : D ≤ (r i)^(n i)).trans nB))
    have vBound := periodTowerCoordinate_abs_le (hz i) (pres i) (size i) w wBound c
    have equiv : (θ i).repr w c = z c := congrFun ((θ i).equivFun.apply_symm_apply _) c
    rw [equiv] at vBound
    refine vBound.trans ?_
    push_cast [B]
    have le : (r i : ℝ)^(n i) + r i ≤ (r i : ℝ)^(n i) + r i +
        (r i : ℝ)^3*(1+(r i : ℝ)^2) := le_add_of_nonneg_right (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ 2*(n i : ℝ) by positivity)]

end PrimeFiltration.OneField
