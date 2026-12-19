import SubexponentialFiltration.IntegralLineReduction
import SubexponentialFiltration.CramerResidue
import SubexponentialFiltration.LiftedResidue

namespace SubexponentialFiltration

open QL Matrix Module

def reduceIntVector (q : ℕ) {d : ℕ} (x : Fin d → ℤ) : Fin d → ZMod q :=
  fun i => (x i : ZMod q)

theorem mem_span_reduced_rows {r d q : ℕ} [NeZero q]
    (A : Matrix (Fin r) (Fin d) ℤ) (v : Fin d → ZMod q) :
    v ∈ Submodule.span (ZMod q) (Set.range (A.map (Int.castRingHom (ZMod q))).row) ↔
      ∃ y ∈ integralRows A, reduceIntVector q y = v := by
  constructor
  · intro hv
    obtain ⟨c,rfl⟩ := (range_vecMulLinear _).ge hv
    let z (i : Fin r) : ℤ := (c i).val
    have coeff (i : Fin r) : (z i : ZMod q) = c i := by
      simp only [z,Int.cast_natCast,ZMod.natCast_zmod_val]
    refine ⟨z ᵥ* A,(range_vecMulLinear A).le (LinearMap.mem_range_self _ _),?_⟩
    funext j
    simp only [vecMulLinear_apply,reduceIntVector,vecMul,dotProduct,Int.cast_sum,Int.cast_mul,coeff,Int.coe_castRingHom]
    rfl
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨c,rfl⟩ := (range_vecMulLinear A).ge hy
    refine (range_vecMulLinear _).le ⟨fun i => (c i : ZMod q),?_⟩
    ext j
    simp only [vecMulLinear_apply,reduceIntVector,vecMul,dotProduct,Int.cast_sum,Int.cast_mul,
      Matrix.map_apply,Int.coe_castRingHom]

def restrictPivots {d u : ℕ} (piv : Fin u → Fin d) : (Fin d → ℤ) →ₗ[ℤ] (Fin u → ℤ) where
  toFun x i := x (piv i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Every coordinate pivot unit of the modular space lifts to an exact
integer pivot unit in the preimage lattice, by correcting the
coordinates by multiples of the rational modulus. -/
theorem pivot_unit_mem_map {d u q : ℕ} [NeZero q] (X W : Submodule ℤ (Fin d → ℤ))
    (piv : Fin u → Fin d) (inj : Function.Injective piv)
    (incl : W ≤ X) (multiple : ∀ x : Fin d → ℤ, (q : ℤ) • x ∈ X)
    {i : Fin u} {y : Fin d → ℤ} (hy : y ∈ W)
    (modular : ∀ j, (y (piv j) : ZMod q) = (Pi.single i (1 : ZMod q) : Fin u → ZMod q) j) :
    Pi.single i 1 ∈ X.map (restrictPivots piv) := by
  classical
  have dvd (j : Fin u) : (q : ℤ) ∣ ((Pi.single i (1 : ℤ) : Fin u → ℤ) j - y (piv j)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,modular]
    by_cases eq : i = j <;> simp [eq]
  choose z hz using dvd
  let v (k : Fin d) := if h : ∃ j, piv j = k then z (Classical.choose h) else 0
  have value (j : Fin u) : v (piv j) = z j := by
    have h : ∃ i, piv i = piv j := ⟨j,rfl⟩
    unfold v
    rw [dite_eq_left h]
    exact congrArg z (inj (Classical.choose_spec h))
  refine ⟨y+(q : ℤ) • v,X.add_mem (incl hy) (multiple v),?_⟩
  ext j
  change y (piv j)+(q : ℤ)*v (piv j) = (Pi.single i (1 : ℤ) : Fin u → ℤ) j
  rw [value,← hz j]
  ring

/-- Select exact pivot-unit lifts by the checked integer solver. -/
noncomputable def pivotUnits {d u : ℕ} (X : Submodule ℤ (Fin d → ℤ))
    (piv : Fin u → Fin d) : Matrix (Fin u) (Fin d) ℤ :=
  Matrix.of fun i => zSolve X (restrictPivots piv) (Pi.single i 1)

theorem pivotUnits_normal {d u : ℕ} (X : Submodule ℤ (Fin d → ℤ))
    (piv : Fin u → Fin d) (units : ∀ i, Pi.single i 1 ∈ X.map (restrictPivots piv)) :
    (pivotUnits X piv).submatrix id piv = 1 := by
  ext i j
  change zSolve X (restrictPivots piv) (Pi.single i 1) (piv j) = _
  change restrictPivots piv (zSolve X (restrictPivots piv) (Pi.single i 1)) j = _
  rw [map_zSolve (by exact IsNoetherian.noetherian X) (units i)]
  by_cases eq : i = j <;> simp [eq,Matrix.one_apply]

/-- The reduction of the integer lift rows only sees their primitive
component in the preimage lattice. -/
theorem pivotUnits_lift {d u q : ℕ} [NeZero q]
    (X : Submodule ℤ (Fin d → ℤ)) (A : Matrix (Fin u) (Fin d) ℤ)
    (preimage : ∀ x ∈ X, ∃ y ∈ integralRows A, ∃ z : Fin d → ℤ, x = y+(q : ℤ) • z)
    (piv : Fin u → Fin d) :
    ∃ c : Matrix (Fin u) (Fin u) ℤ,
      (pivotUnits X piv).map (Int.castRingHom (ZMod q)) = (c*A).map (Int.castRingHom (ZMod q)) := by
  have h (i : Fin u) : ∃ c : Fin u → ℤ, ∃ z : Fin d → ℤ,
      pivotUnits X piv i = c ᵥ* A+(q : ℤ) • z := by
    obtain ⟨y,hy,z,eq⟩ := preimage _ (zSolve_mem (IsNoetherian.noetherian X) (restrictPivots piv) (Pi.single i 1))
    obtain ⟨c,hc⟩ := (range_vecMulLinear A).ge hy
    exact ⟨c,z,eq.trans (congrArg (fun b => b+(q : ℤ) • z) hc.symm)⟩
  choose c z eq using h
  refine ⟨Matrix.of c,?_⟩
  ext i j
  have e := congrFun (eq i) j
  change ((pivotUnits X piv i j : ℤ) : ZMod q) = ((c i ᵥ* A) j : ZMod q)
  rw [e,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,add_zero]

end SubexponentialFiltration
