import SubexponentialFiltration.ResiduePivot
import QL.LinAlg.Canonical.Solve
import QL.LinAlg.Span.Rows

namespace SubexponentialFiltration

open QL Module Matrix

/-- The integral points spanned by the rows of a matrix. -/
abbrev integralRows {u d : ℕ} (A : Matrix (Fin u) (Fin d) ℤ) :=
  Submodule.span ℤ (Set.range A.row)

/-- A basis of a primitive integral submodule remains independent after
reduction by any prime. -/
theorem primitive_rows_independent_mod {u d p : ℕ} [Fact p.Prime]
    (A : Matrix (Fin u) (Fin d) ℤ) (indep : LinearIndependent ℤ A.row)
    (sat : ∀ v : Fin d → ℤ, (p : ℤ) • v ∈ integralRows A → v ∈ integralRows A) :
    LinearIndependent (ZMod p) (A.map (Int.castRingHom (ZMod p))).row := by
  by_contra dependent
  obtain ⟨c,nc,hc⟩ := not_linearIndependent_row_iff.mp dependent
  apply nc
  let f := Int.castRingHom (ZMod p)
  let z (i : Fin u) : ℤ := (c i).val
  have zc (i : Fin u) : f (z i) = c i := by
    change (((c i).val : ℤ) : ZMod p) = c i
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]
  have zero (j : Fin d) : f ((z ᵥ* A) j) = 0 := by
    have atj := congrFun hc j
    change ((c ᵥ* A.map f) j) = 0 at atj
    simpa only [vecMul,dotProduct,map_sum,map_mul,zc,Matrix.map_apply] using atj
  have divisible (j : Fin d) : (p : ℤ) ∣ (z ᵥ* A) j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (zero j)
  choose y hy using divisible
  have eq : z ᵥ* A = (p : ℤ) • y := funext hy
  have spanA : z ᵥ* A ∈ integralRows A := (range_vecMulLinear A).le (LinearMap.mem_range_self _ z)
  have ym : y ∈ integralRows A := sat y (eq ▸ spanA)
  obtain ⟨v,hv⟩ := (range_vecMulLinear A).ge ym
  have mi : ((p : ℤ) • v) ᵥ* A = z ᵥ* A := by
    change v ᵥ* A = y at hv
    rw [smul_vecMul,eq,hv]
  have veq : (p : ℤ) • v - z = 0 := by
    by_contra h
    exact (not_linearIndependent_row_iff.mpr ⟨_,h,by rw [sub_vecMul,mi,sub_self]⟩) indep
  have e : z = (p : ℤ) • v := (sub_eq_zero.mp veq).symm
  funext i
  rw [← zc i,e]
  change f ((p : ℤ)*v i) = 0
  rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

end SubexponentialFiltration
