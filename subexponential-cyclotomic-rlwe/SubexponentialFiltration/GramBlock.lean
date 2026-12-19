import SubexponentialFiltration.ClassicalBlock
import QL.LinAlg.Positive.SimDiag

namespace SubexponentialFiltration

open QL QL.Common QL.HSVP Matrix Real
open scoped MatrixOrder

/-- The classical seed in the supplied integer basis of a positive trace
Gram matrix. When the block fits the whole lattice, call exact SVP once. -/
noncomputable def gramBlockVector {d : ℕ} (k : ℕ) (G : RatMatrix d d) : Fin d → ℤ :=
  let C := cholBelow 1 G
  if h : 1 ≤ k ∧ k+1 < d then
    icoords (C.num.map (↑)) (classicalBlockVector k C.num (by omega))
  else
    icoords C (Mic08.exactSVP C)

theorem cholBelow_one_bounds {d : ℕ} {G : RatMatrix d d} (hG : G.PosDef) :
    let C := cholBelow 1 G
    let P := colGram C
    HasIndependentColumns C ∧
      (∀ z : Fin d → ℤ, (quadZ G z : ℚ)/2 ≤ quadZ P z) ∧
      P.det ≤ G.det := by
  intro C P
  have lo (x : Fin d → ℚ) : quad G x/2 ≤ quad P x := by
    have q := (quad_cholBelow (K := ℚ) hG 1 x).1
    have castId (A : RatMatrix d d) : A.map (Rat.cast : ℚ → ℚ) = A := by
      ext i j
      exact Rat.cast_id (A i j)
    rw [castId, castId] at q
    convert q using 1
    · norm_num
      ring
    · rfl
  have basis : HasIndependentColumns C := isBasis_iff_posDef.2 (posDef_iff_quad.2
    ⟨by simp [colGram, IsSymm, transpose_mul], fun x hx =>
      (div_pos (hG.quad_pos hx) (by norm_num)).trans_le (lo x)⟩)
  refine ⟨basis, fun z => lo (ratV z), ?_⟩
  have co (A : RatMatrix d d) : ((A.map (Rat.castHom ℝ)).det) = (A.det : ℝ) :=
    (RingHom.map_det (Rat.castHom ℝ) A).symm
  have gram : P.map (Rat.castHom ℝ) = ((C.map (↑) : Matrix _ _ ℝ)ᵀ * C.map (↑)) := by
    rw [show P = Cᵀ*C from rfl, Matrix.map_mul, Matrix.transpose_map]
    rfl
  have le : P.map (Rat.castHom ℝ) ≤ G.map (Rat.castHom ℝ) := by
    rw [Matrix.le_iff, QL.posSemidef_iff_quad]
    refine ⟨(hG.isSymm.map _).sub (basis.posDef.isSymm.map _), fun x => ?_⟩
    rw [quad_apply, sub_mulVec, dotProduct_sub, sub_nonneg, ← quad_apply, ← quad_apply, gram]
    exact (quad_cholBelow (K := ℝ) hG 1 x).2
  have det := (posDef_map_ratCast_iff.mpr basis.posDef).posSemidef.det_mono le
  rw [co, co] at det
  exact_mod_cast det

private theorem gram_num {d : ℕ} (C : RatMatrix d d) :
    colGram (C.num.map (↑) : RatMatrix d d) = (C.den : ℚ)^2 • colGram C := by
  change colGram (C.num.map (Int.castRingHom ℚ)) = _
  rw [Matrix.map_num]
  simp [colGram, Matrix.transpose_smul, smul_smul, pow_two]

private theorem scaled_det_root {d : ℕ} {a t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    ((a^2)^d * t)^(1/(d : ℝ)) = a^2*t^(1/(d : ℝ)) := by
  rw [Real.mul_rpow (by positivity) ht, ← Real.rpow_natCast (a^2), ← Real.rpow_mul (by positivity)]
  rw [mul_one_div_cancel (Nat.cast_ne_zero.mpr hd.ne'), Real.rpow_one]

set_option maxHeartbeats 1600000 in
theorem gramBlockVector_correct {d k : ℕ} (hd : 0 < d)
    (G : RatMatrix d d) (hG : G.PosDef) :
    let z := gramBlockVector k G
    let H := if 1 ≤ k ∧ k+1 < d then 2 * (√(k+1 : ℕ))^((d-1 : ℝ)/k) else √(d : ℝ)
    z ≠ 0 ∧ (quadZ G z : ℝ) ≤ 2 * H^2 * (G.det : ℝ)^(1/(d : ℝ)) := by
  intro z H
  let C := cholBelow 1 G
  obtain ⟨hC, low, det⟩ := cholBelow_one_bounds hG
  have dd : 0 ≤ (1/(d : ℝ)) := by positivity
  have detPow : ((colGram C).det : ℝ)^(1/(d : ℝ)) ≤ (G.det : ℝ)^(1/(d : ℝ)) :=
    Real.rpow_le_rpow (by exact_mod_cast hC.posDef.det_pos.le) (by exact_mod_cast det) dd
  have close (z : Fin d → ℤ) (H : ℝ)
      (norm : (quadZ (colGram C) z : ℝ) ≤ H^2*((colGram C).det : ℝ)^(1/(d : ℝ))) :
      (quadZ G z : ℝ) ≤ 2*H^2*(G.det : ℝ)^(1/(d : ℝ)) := by
    have lo : (quadZ G z : ℝ)/2 ≤ (quadZ (colGram C) z : ℝ) := by exact_mod_cast low z
    have hi := norm.trans (mul_le_mul_of_nonneg_left detPow (sq_nonneg H))
    linarith only [lo,hi]
  by_cases test : 1 ≤ k ∧ k+1 < d
  · have eq : z = icoords (C.num.map (↑)) (classicalBlockVector k C.num hd) := by
      simp [z, gramBlockVector, C, test]
    have hEq : H = 2 * (√(k+1 : ℕ))^((d-1 : ℝ)/k) := ite_eq_left test
    let B : RatMatrix d d := C.num.map (↑)
    have gram := gram_num C
    have hB : HasIndependentColumns B := by
      change HasIndependentColumns (C.num.map (Int.castRingHom ℚ))
      rw [Matrix.map_num]
      exact hC.smul (by exact_mod_cast C.den_ne_zero)
    have sol : DBKZ.hsvpAns d d H B (classicalBlockVector k C.num hd) := by
      rw [hEq]
      exact classicalBlockVector_correct test.2 test.1 hB
    have hH : 0 ≤ H := by rw [hEq]; positivity
    obtain ⟨w, nonzero, e, short⟩ := (DBKZ.hsvpAns_iff hH hB.posDef).1 sol
    have zw : z = w := by rw [eq, e, hB.icoords_mulVec]
    refine ⟨zw.symm ▸ nonzero, close z H ?_⟩
    have hp : 0 < ((C.den : ℕ) : ℝ)^2 := by have := C.den_pos; positivity
    have lhs : (quadZ (colGram B) w : ℝ) = ((C.den : ℕ) : ℝ)^2*(quadZ (colGram C) w : ℝ) := by
      rw [show colGram B = _ from gram]
      simp [quadZ, quad_apply, Matrix.smul_mulVec, dotProduct_smul]
    have rhs : ((colGram B).det : ℝ)^(1/(d : ℝ)) =
        ((C.den : ℕ) : ℝ)^2*((colGram C).det : ℝ)^(1/(d : ℝ)) := by
      rw [show colGram B = _ from gram, det_smul]
      push_cast
      simp only [Fintype.card_fin]
      exact scaled_det_root hd (by exact_mod_cast hC.posDef.det_pos.le)
    rw [lhs,rhs] at short
    rw [zw]
    apply (mul_le_mul_iff_of_pos_left hp).mp
    convert short using 1
    ring
  · have eq : z = icoords C (Mic08.exactSVP C) := by
      simp [z, gramBlockVector, C, test]
    have hEq : H = √(d : ℝ) := ite_eq_right test
    have sol := exactBlock_isHermite hd C hC
    obtain ⟨w, nonzero, e, short⟩ := (DBKZ.hsvpAns_iff (Real.sqrt_nonneg _) hC.posDef).1 sol
    have zw : z = w := by rw [eq, e, hC.icoords_mulVec]
    exact ⟨zw.symm ▸ nonzero, close z H (by rw [hEq,zw]; exact short)⟩

end SubexponentialFiltration

namespace SubexponentialFiltration

open QL QL.Common Matrix

private theorem icoords_poly {Γ : Ctx} {d : Γ.ι → ℕ}
    {B : ∀ i, RatMatrix (d i) (d i)} {v : ∀ i, RatVector (d i)}
    (hd : PolyU Γ d) (hB : Poly Γ B) (hv : Poly Γ v) :
    Poly Γ fun i => icoords (B i) (v i) := by
  exact icoords.poly (PolyEnum.fin hd) hB hv

/-- The only exponential argument of the classical calculation is the
block dimension. This theorem counts classical work in the augmented
context with (2^{k+1}) as a size bound. -/
theorem gramBlockVector_poly {Γ : Ctx} {d k : Γ.ι → ℕ} {G : ∀ i, RatMatrix (d i) (d i)}
    (hd : PolyU Γ d) (hk : PolyU Γ k) (exp : PBd Γ fun i => 2^(k i+1))
    (hG : Poly Γ G) (pos : ∀ i, (G i).PosDef) (kPos : ∀ i, 1 ≤ k i) :
    Poly Γ fun i => gramBlockVector (k i) (G i) := by
  let C i := cholBelow 1 (G i)
  have cPoly : Poly Γ C := poly_cholBelow (Poly.un_const 1) hG pos
  have cBasis i : HasIndependentColumns (C i) := (cholBelow_one_bounds (pos i)).1
  let check i := 1 ≤ k i ∧ k i+1 < d i
  have test : Poly Γ check := ((Poly.const (1 : ℕ)).nat_le hk.toPoly).and' (hk.un_succ.toPoly.nat_lt hd.toPoly)
  have eq i : gramBlockVector (k i) (G i) =
      if c : check i then
        icoords ((C i).num.map (↑)) (classicalBlockVector (k i) (C i).num (by exact Nat.zero_lt_of_lt c.2))
      else icoords (C i) (Mic08.exactSVP (C i)) := rfl
  apply Poly.congr _ (fun i => (eq i).symm)
  apply Poly.dite test
  · have bPoly := cPoly.matrix_num
    have bBasis i : HasIndependentColumns ((C i).num.map (↑) : RatMatrix (d i) (d i)) := by
      change HasIndependentColumns ((C i).num.map (Int.castRingHom ℚ))
      rw [Matrix.map_num]
      exact (cBasis i).smul (by exact_mod_cast (C i).den_ne_zero)
    have short := classicalBlockVector_poly (Γ := Γ.sub check) (fun i => i.2.2) (fun i => i.2.1)
      hd.weakenSub hd.weakenSub hk.un_succ.weakenSub (exp.le Ctx.Le.refl.sub) bPoly.weakenSub (fun i => bBasis i.1)
    exact icoords_poly hd.weakenSub bPoly.weakenSub.matrix_intCast short
  · have exp' : PBd (Γ.sub fun i => ¬check i) fun i => 2^(d i.1) := by
      refine (exp.le Ctx.Le.refl.sub).of_le fun i => ?_
      have le : d i.1 ≤ k i.1+1 := Nat.le_of_not_gt fun bad => i.2 ⟨kPos i.1,bad⟩
      exact Nat.pow_le_pow_right (by decide) le
    have short := Mic08.poly_exactSVP hd.weakenSub hd.weakenSub exp' cPoly.weakenSub (fun i => cBasis i.1)
    exact icoords_poly hd.weakenSub cPoly.weakenSub short

end SubexponentialFiltration
