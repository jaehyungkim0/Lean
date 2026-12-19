import SubexponentialFiltration.AscentSpec
import Mathlib.Algebra.Order.Floor.Semiring

namespace SubexponentialFiltration

open QL QL.P01 QL.Descent Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder

/-- A positive integer multiplier that makes the final rounded integral
form dominate one third of the original metric. -/
def finalPlaneMultiplier (d : ℕ) (s : ℚ) : ℕ :=
  ⌈(10/9 : ℚ) * d / s⌉₊

theorem finalPlaneMultiplier_spec {d : ℕ} {s : ℚ} (hd : 0 < d) (hs : 0 < s) :
    let k := (finalPlaneMultiplier d s : ℚ)
    0 < k ∧ 1/3 ≤ k*(3/10*s/d) ∧ k*(s/d) ≤ s/d+10/9 := by
  intro k
  let a := (10/9 : ℚ)*d/s
  have ha : 0 < a := by dsimp [a]; positivity
  have dpos : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hle := Nat.le_ceil a
  have hlt := Nat.ceil_lt_add_one ha.le
  change a ≤ k at hle
  change k < a+1 at hlt
  have cap : 0 < s/d := div_pos hs dpos
  have low : a*(3/10*s/d) = 1/3 := by dsimp [a]; field_simp; ring
  have high : (a+1)*(s/d) = s/d+10/9 := by dsimp [a]; field_simp; ring
  exact ⟨ha.trans_le hle, low ▸ mul_le_mul_of_nonneg_right hle (by positivity),
    high ▸ mul_le_mul_of_nonneg_right hlt.le cap.le⟩

/-- Scale the integral form in the same written basis. -/
def finalPlaneForm {n r : ℕ} (d : ℕ) (s : ℚ)
    (H : WrittenCovariance (n := n) (r := r)) : WrittenCovariance (n := n) (r := r) :=
  (finalPlaneMultiplier d s : ℚ) • H

theorem finalPlaneForm_poly {Γ : Ctx} {n r d : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    {H : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hd : Poly Γ d) (hs : Poly Γ s) (hH : Poly Γ H) :
    Poly Γ (fun i => finalPlaneForm (d i) (s i) (H i)) :=
  periodRationalFormScale_poly hn hr hH
    ((((Poly.const (10/9 : ℚ)).rat_mul hd.rat_natCast).rat_div hs).rat_natCeil.rat_natCast)

set_option maxHeartbeats 850000 in
/-- The normalized integral form satisfies the relative lower bound,
with an additive absolute constant in the upper bound. -/
theorem finalPlaneForm_spec {n r : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (θ : Basis (Fin n) ℚ F) (M : HermitianLattice F (Fin r)) [M.Full]
    {P : Matrix (Fin r) (Fin r) F} (pPos : TotPos P)
    (H : WrittenCovariance (n := n) (r := r)) {d : ℕ} {s : ℚ}
    (hd : 0 < d) (hs : 0 < s)
    (int : M.HasIntegralValues (H.map θ.equivFun.symm))
    (lo : TotLe (((3/10*s : ℚ) : F) • P) ((d : F) • H.map θ.equivFun.symm))
    (hi : TotLe ((d : F) • H.map θ.equivFun.symm) ((s : F) • P)) :
    let A := (finalPlaneForm d s H).map θ.equivFun.symm
    M.IsIntegralForm A ∧ TotLe (((1/3 : ℚ) : F) • P) A ∧
      TotLe A (((s/d+10/9 : ℚ) : F) • P) := by
  intro A
  let k := finalPlaneMultiplier d s
  let Q := H.map θ.equivFun.symm
  have dQ : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  obtain ⟨hk, kl, kh⟩ := finalPlaneMultiplier_spec hd hs
  have eq : A = (k : F) • Q := by
    apply Matrix.ext
    intro i j
    change θ.equivFun.symm ((k : ℚ) • H i j) = (k : F) * θ.equivFun.symm (H i j)
    simp only [map_smul, Rat.smul_def, Rat.cast_natCast]
  have natQ : (d : F) = ((d : ℚ) : F) := (Rat.cast_natCast d).symm
  rw [natQ] at lo hi
  have h₀ : TotLe (((3/10*s/d : ℚ) : F) • P) Q := by
    have h := lo.smul (a := (1/d : ℚ)) (by positivity)
    rwa [smul_smul, smul_smul, ← Rat.cast_mul, ← Rat.cast_mul,
      one_div_mul_cancel dQ.ne', Rat.cast_one, one_smul,
      show (1/(d : ℚ))*(3/10*s) = 3/10*s/d by ring] at h
  have h₁ : TotLe Q (((s/d : ℚ) : F) • P) := by
    have h := hi.smul (a := (1/d : ℚ)) (by positivity)
    rwa [smul_smul, smul_smul, ← Rat.cast_mul, ← Rat.cast_mul,
      one_div_mul_cancel dQ.ne', Rat.cast_one, one_smul,
      show (1/(d : ℚ))*s = s/d by ring] at h
  have lower : TotLe (((1/3 : ℚ) : F) • P) A := by
    rw [eq, ← Rat.cast_natCast]
    refine (pPos.smul_mono kl).trans ?_
    simpa only [smul_smul, ← Rat.cast_mul] using h₀.smul (a := (k : ℚ)) hk.le
  have upper : TotLe A (((s/d+10/9 : ℚ) : F) • P) := by
    rw [eq, ← Rat.cast_natCast]
    exact (by simpa only [smul_smul, ← Rat.cast_mul] using h₁.smul (a := (k : ℚ)) hk.le :
      TotLe (((k : ℚ) : F) • Q) ((((k : ℚ)*(s/d) : ℚ) : F) • P)).trans (pPos.smul_mono kh)
  refine ⟨HermitianLattice.isIntegralForm_iff.2 ⟨lower.totPos ?_, ?_⟩, lower, upper⟩
  · intro v
    rw [QL.map_ratCast_smul]
    exact (pPos v).smul (by norm_num)
  · intro x hx y hy
    rw [eq, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact (isIntegral_natCast (R := ℤ) k).mul (int x hx y hy)

end SubexponentialFiltration
