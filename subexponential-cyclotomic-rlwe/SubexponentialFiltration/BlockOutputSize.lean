import SubexponentialFiltration.GramBlock
import SubexponentialFiltration.WrittenMinorHeight
import QL.LinAlg.Form.Schwarz

namespace SubexponentialFiltration

open QL QL.Common Matrix Real

/-- The running-time factor of the exact block solver does not enter
the written size of its returned lattice vector. -/
theorem gramBlockVector_entry_bound {d k : ℕ} (hd : 0 < d)
    (G : RatMatrix d d) (hG : G.PosDef) (i : Fin d) :
    |(gramBlockVector k G i : ℝ)| ≤
      1 + minorInverseCap G * (8*((d : ℝ)^d)^2*(1+|(G.det : ℝ)|)) := by
  let z := gramBlockVector k G
  let H := if 1 ≤ k ∧ k+1 < d then 2 * (√(k+1 : ℕ))^((d-1 : ℝ)/k) else √(d : ℝ)
  let Q := 8*((d : ℝ)^d)^2*(1+|(G.det : ℝ)|)
  have d₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have Hpos : 0 ≤ H := by dsimp [H]; split <;> positivity
  have hH : H ≤ 2*(d : ℝ)^d := by
    dsimp only [H]
    split
    · rename_i good
      have k₁ : (1 : ℝ) ≤ k := by exact_mod_cast good.1
      have k₀ : (0 : ℝ) < k := by linarith
      have frac : ((d : ℝ)-1)/k ≤ d :=
        (div_le_iff₀ k₀).2 (by nlinarith only [mul_nonneg (sub_nonneg.mpr k₁) (show 0 ≤ (d:ℝ) by positivity)])
      have root : √(k+1 : ℕ) ≤ (d : ℝ) := by
        refine (Real.sqrt_le_iff).2 ⟨by positivity,?_⟩
        have b : ((k+1 : ℕ) : ℝ) ≤ d := by exact_mod_cast good.2.le
        exact b.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr d₁) (show 0 ≤ (d:ℝ) by positivity)])
      refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (Real.sqrt_nonneg _) root (by positivity)).trans ?_) (by norm_num)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le d₁ frac
    · have rt : √(d : ℝ) ≤ d := (Real.sqrt_le_iff).2 ⟨by positivity,by
        nlinarith only [mul_nonneg (sub_nonneg.mpr d₁) (show 0 ≤ (d:ℝ) by positivity)]⟩
      exact rt.trans (((pow_one (d : ℝ)).symm.le.trans (pow_le_pow_right₀ d₁ hd)).trans (by linarith [show 0 ≤ (d:ℝ)^d by positivity]))
  have hdet : (G.det : ℝ) > 0 := by exact_mod_cast hG.det_pos
  have droot : (G.det : ℝ)^(1/(d : ℝ)) ≤ 1+|(G.det : ℝ)| := by
    have f : 1/(d : ℝ) ≤ 1 := (div_le_one (show (0 : ℝ) < d from Nat.cast_pos.mpr hd)).2 d₁
    refine (Real.rpow_le_rpow (y := 1+|(G.det : ℝ)|) hdet.le ?_ (by positivity)).trans ?_
    · exact (le_abs_self _).trans (by linarith)
    · conv_rhs => rw [← Real.rpow_one (1+|(G.det : ℝ)|)]
      exact Real.rpow_le_rpow_of_exponent_le (x := 1+|(G.det : ℝ)|) (by linarith [abs_nonneg (G.det : ℝ)]) f
  have norm := (gramBlockVector_correct hd G hG (k := k)).2
  have q : (quadZ G z : ℝ) ≤ Q := by
    refine norm.trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Hpos hH 2) (by norm_num))
      droot (by positivity) (by positivity)).trans_eq (by dsimp [Q]; ring)
  let M := G.map (Rat.castHom ℝ)
  have pd : M.PosDef := posDef_map_ratCast_iff.mpr hG
  let v (j : Fin d) : ℝ := z j
  have eq : quad M v = (quadZ G z : ℝ) := by
    simp [M,v,quadZ,quad_apply,dotProduct,mulVec,ratV]
  have inverse : M⁻¹ i i ≤ (minorInverseCap G : ℝ) := by
    dsimp only [M]
    rw [inv_map_ringHom]
    have sum : (G⁻¹ i i).num.natAbs ≤ minorInverseCap G := by
      unfold minorInverseCap
      exact (Finset.single_le_sum (fun j _ => Nat.zero_le ((G⁻¹ j j).num.natAbs))
        (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
    let t := G⁻¹ i i
    have a : t ≤ (t.num.natAbs : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den t]
      apply (div_le_iff₀ (show (0:ℚ) < t.den by exact_mod_cast t.den_pos)).mpr
      have aa : (t.num : ℚ) ≤ ((t.num.natAbs : ℤ) : ℚ) := (Int.cast_le (R := ℚ)).mpr Int.le_natAbs
      rw [Int.cast_natCast] at aa
      exact aa.trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.succ_le_of_lt t.den_pos))
    change (t : ℝ) ≤ _
    exact_mod_cast a.trans (Nat.cast_le.mpr sum)
  have v2 := (coord_sq_le pd v i).trans (mul_le_mul inverse (eq.symm ▸ q) (pd.quad_nonneg v) (by positivity))
  change |v i| ≤ 1 + (minorInverseCap G : ℝ) * Q
  nlinarith only [v2,sq_abs (v i),sq_nonneg (|v i|-1),abs_nonneg (v i)]

end SubexponentialFiltration
