import SubexponentialFiltration.PlaneEncoding
import QL.P01.RankTwoOracle.Basic
import QL.Lattice.Hermitian.Degree.TopPower

namespace SubexponentialFiltration

open QL QL.P01 RankTwo Matrix Module NumberField Real

/-- A nonzero vector on the first coordinate axis determines the
horizontal line and its degree over every totally real field. -/
theorem plane_horizontal_degree {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {r : ℚ} (hr : 0 < r) (t : F) {W : (plane hr t).Saturated}
    (rank : moduleRank W.1 = 1) {z : Fin 2 → F}
    (mem : z ∈ W.1) (nz : z ≠ 0) (second : z 1 = 0) :
    (plane hr t).metric.degree W.1 = -Real.log (r : ℝ)/2 := by
  have first : z 0 ≠ 0 := fun bad => nz (funext (Fin.forall_fin_two.2 ⟨bad,second⟩))
  have sz := (finrank_eq_one_iff_of_nonzero' ⟨z, Submodule.subset_span mem⟩
    (mt Subtype.ext_iff.1 nz)).mp rank
  have carrier : W.1 = idealLine 1 ![1,0] := by
    ext x
    constructor
    · intro hx
      refine ⟨x 0,isIntegral_iff_mem_one.1 ((mem_plane hr t).1 (W.2.le hx) 0),?_⟩
      obtain ⟨a,ha⟩ := sz ⟨x,Submodule.subset_span hx⟩
      obtain rfl : a • z = x := Subtype.ext_iff.1 ha
      ext i
      fin_cases i <;> simp [second]
    · rintro ⟨a,ha,rfl⟩
      refine W.2.mem _ ((mem_plane hr t).2 (Fin.forall_fin_two.2
        ⟨by simpa using isIntegral_iff_mem_one.2 ha,by simpa using isIntegral_zero⟩)) ?_
      convert Submodule.smul_mem _ (a/z 0) (Submodule.subset_span mem) using 1
      ext i
      fin_cases i <;> simp [second,first]
  have lognorm (v : Place F) :
      Real.log ((plane hr t).metric.normAt v ![1,0]) = Real.log (r : ℝ)/2 := by
    rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0),mul_comm,← Nat.cast_ofNat (R := ℝ),← Real.log_pow,
      Metric.normAt_sq]
    change Real.log ((atPlace v ![(1 : F),0]) ⬝ᵥ (gram r t).map v *ᵥ (atPlace v ![(1 : F),0])) = _
    rw [dot_gram_map]
    simp
  rw [carrier,Metric.deg_idealLine _ one_ne_zero (by simp)]
  simp [lognorm,mean_const,neg_div]

end SubexponentialFiltration
