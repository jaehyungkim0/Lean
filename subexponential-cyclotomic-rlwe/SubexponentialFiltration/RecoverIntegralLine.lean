import SubexponentialFiltration.PivotLifts
import QL.LinAlg.Matrix.Cast

namespace SubexponentialFiltration

open QL Module Matrix

noncomputable def writtenIntegralLifts {d : ℕ} (X : Submodule ℤ (Fin d → ℤ)) :
    Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of (rankBasis d X)

/-- Recover the rational row basis of the primitive component of a
written congruence preimage. -/
noncomputable def recoverIntegralLine {u d : ℕ} (p q H : ℕ) [Fact p.Prime]
    (X : Submodule ℤ (Fin (d+1) → ℤ)) : Option (Matrix (Fin u) (Fin (d+1)) ℚ) := do
  let B := writtenIntegralLifts X
  let piv ← residuePivotColumns (List.ofFn (B.map (Int.castRingHom (ZMod p))).row)
  reconstructPivotRows q H (pivotUnits X piv)

set_option maxHeartbeats 2400000 in
theorem recoverIntegralLine_spec {u d p e H : ℕ} [Fact p.Prime] (he : 0 < e)
    (X : Submodule ℤ (Fin (d+1) → ℤ)) (A : Matrix (Fin u) (Fin (d+1)) ℤ)
    (indep : LinearIndependent ℤ A.row)
    (primitive : ∀ v : Fin (d+1) → ℤ, (p : ℤ) • v ∈ integralRows A → v ∈ integralRows A)
    (decomp : ∀ x : Fin (d+1) → ℤ, x ∈ X ↔
      ∃ y ∈ integralRows A, ∃ z : Fin (d+1) → ℤ, x = y+((p^e : ℕ) : ℤ) • z)
    (height : ∀ piv : Fin u → Fin (d+1), |(A.submatrix id piv).det| ≤ (H : ℤ))
    (size : 2*H^2 < p^e) :
    ∃ R : Matrix (Fin u) (Fin (d+1)) ℚ, recoverIntegralLine p (p^e) H X = some R ∧
      Submodule.span ℚ (Set.range R.row) = Submodule.span ℚ (Set.range (A.map (Int.castRingHom ℚ)).row) := by
  classical
  let B := writtenIntegralLifts X
  let f := Int.castRingHom (ZMod p)
  let q := p^e
  have eqX : integralRows B = X := by
    apply span_rankBasis (IsNoetherian.noetherian X)
    exact X.finrank_le.trans_eq (by simp)
  have lp : p.Prime := Fact.out
  have qp : 1 < q := one_lt_pow₀ lp.one_lt he.ne'
  have rqp : (q : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_pow_self p he.ne')
  have residueEq (x y z : Fin (d+1) → ℤ) (eq : x = y+(q : ℤ) • z) :
      reduceIntVector p x = reduceIntVector p y := by
    rw [eq]
    funext j
    simp only [reduceIntVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul,
      Int.cast_natCast,rqp,zero_mul,add_zero]
  have incl : integralRows A ≤ X := fun x hx => (decomp x).mpr ⟨x,hx,0,by simp⟩
  have mult (x : Fin (d+1) → ℤ) : (q : ℤ) • x ∈ X :=
    (decomp _).mpr ⟨0,Submodule.zero_mem _,x,by simp [q]⟩
  have reduced :
      Submodule.span (ZMod p) (Set.range (B.map f).row) =
        Submodule.span (ZMod p) (Set.range (A.map f).row) := by
    ext x
    rw [mem_span_reduced_rows,mem_span_reduced_rows,eqX]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨y,hy,z,eq⟩ := (decomp t).mp ht
      exact ⟨y,hy,(residueEq t y z eq).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y,incl hy,rfl⟩
  have ind := primitive_rows_independent_mod A indep primitive
  have rank : finrank (ZMod p) (Submodule.span (ZMod p) {x | x ∈ List.ofFn (B.map f).row}) = u := by
    rw [show {x | x ∈ List.ofFn (B.map f).row} = Set.range (B.map f).row by ext x; exact List.mem_ofFn,
      reduced,finrank_span_eq_card ind,Fintype.card_fin]
  obtain ⟨piv,eqp,each⟩ := residuePivotColumns_spec (u := u) (List.ofFn (B.map f).row) rank
  have pinj : Function.Injective piv := by
    intro i j eq
    by_contra ne
    obtain ⟨v,_,hv⟩ := each i
    have ei := congrFun hv i
    have ej := congrFun hv j
    rw [Pi.single_eq_same] at ei
    rw [Pi.single_eq_of_ne (Ne.symm ne),← eq,ei] at ej
    exact one_ne_zero ej
  let P := A.submatrix id piv
  have unitModp : IsUnit (P.det : ZMod p) := by
    rw [show (P.det : ZMod p) = (P.map f).det from RingHom.map_det f P]
    have lifts (i : Fin u) : ∃ v : Fin u → ZMod p, v ᵥ* P.map f = Pi.single i 1 := by
      obtain ⟨y,hy,eq⟩ := each i
      have hy' : y ∈ Submodule.span (ZMod p) (Set.range (A.map f).row) := by
        rw [← reduced]
        exact List.setOfPred_mem_ofFn _ ▸ hy
      obtain ⟨v,rfl⟩ := (range_vecMulLinear (A.map f)).ge hy'
      exact ⟨v,eq⟩
    choose v hv using lifts
    have inv : (Matrix.of v) * P.map f = 1 := by
      ext i j
      have eq := congrFun (hv i) j
      change (v i ᵥ* P.map f) j = _
      rw [eq]
      by_cases h : i = j <;> simp [h,Matrix.one_apply]
    exact Matrix.isUnit_det_of_left_inverse inv

  have unit : IsUnit (P.det : ZMod q) := by
    apply zmod_unit_of_reduction_ne_zero he
    rw [map_intCast]
    exact unitModp.ne_zero
  have choices (i : Fin u) : ∃ y ∈ integralRows A,
      ∀ j, (y (piv j) : ZMod q) = (Pi.single i (1 : ZMod q) : Fin u → ZMod q) j := by
    let S := P.map (Int.castRingHom (ZMod q))
    have dunit : IsUnit S.det := by
      have eq : (P.det : ZMod q) = S.det := RingHom.map_det (Int.castRingHom (ZMod q)) P
      exact eq ▸ unit
    let v := (Pi.single i 1 : Fin u → ZMod q) ᵥ* S⁻¹
    let l (i : Fin u) : ℤ := (v i).val
    have cast (i : Fin u) : (l i : ZMod q) = v i := by
      simp only [l,Int.cast_natCast,ZMod.natCast_zmod_val]
    refine ⟨l ᵥ* A,(range_vecMulLinear A).le (LinearMap.mem_range_self _ _),fun j => ?_⟩
    have one : v ᵥ* S = Pi.single i 1 := by
      rw [show v = (Pi.single i 1 : Fin u → ZMod q) ᵥ* S⁻¹ from rfl,vecMul_vecMul,
        nonsing_inv_mul _ dunit,vecMul_one]
    have point := congrFun one j
    simpa only [S,P,vecMul,dotProduct,Matrix.map_apply,Matrix.submatrix_apply,id_eq,Int.coe_castRingHom,
      ← cast,← Int.cast_mul,← Int.cast_sum] using point
  have units (i : Fin u) : Pi.single i 1 ∈ X.map (restrictPivots piv) := by
    obtain ⟨y,hy,hyp⟩ := choices i
    exact pivot_unit_mem_map X _ piv pinj incl mult hy hyp
  obtain ⟨c,lc⟩ := pivotUnits_lift X A (fun x h => (decomp x).mp h) piv
  have minor (i : Fin u) (j : Fin (d+1)) :
      |(P.updateCol i (A.col j)).det| ≤ (H : ℤ) := by
    let select k := if k = i then j else piv k
    have eq : P.updateCol i (A.col j) = A.submatrix id select := by
      ext s t
      by_cases h : t = i <;> simp [P,select,h]
    rw [eq]
    exact height _
  have recon := reconstructPivotRows_cramer qp A (pivotUnits X piv) piv c lc
    (pivotUnits_normal X piv units) unit (height piv) minor size
  let R := ((P.det : ℚ)⁻¹) • (pivotNumerators A piv).map (Int.castRingHom ℚ)
  refine ⟨R,?_,?_⟩
  · change Option.bind (residuePivotColumns (List.ofFn (B.map f).row))
        (fun piv => reconstructPivotRows q H (pivotUnits X piv)) = some R
    rw [eqp,Option.bind_some]
    exact recon
  · let Q := P.map (Int.castRingHom ℚ)
    let Z := A.map (Int.castRingHom ℚ)
    have nz : P.det ≠ 0 := by
      intro hz
      exact unitModp.ne_zero (by rw [hz,Int.cast_zero])
    have det : IsUnit Q.det := by
      have eq : (P.det : ℚ) = Q.det := RingHom.map_det (Int.castRingHom ℚ) P
      exact eq ▸ (Int.cast_ne_zero.mpr nz : (P.det : ℚ) ≠ 0).isUnit
    have rEq : R = Q⁻¹ * Z := by
      unfold R pivotNumerators
      rw [Matrix.map_mul (f := Int.castRingHom ℚ),← Matrix.smul_mul]
      change ((P.det : ℚ)⁻¹ • P.adjugate.map (Int.castRingHom ℚ)) * Z = _
      rw [inv_map_eq_smul_adjugate]
      rfl
    rw [← range_vecMulLinear R,← range_vecMulLinear Z]
    apply le_antisymm
    · rintro _ ⟨v,rfl⟩
      refine ⟨v ᵥ* Q⁻¹,?_⟩
      change (v ᵥ* Q⁻¹) ᵥ* Z = v ᵥ* R
      rw [rEq,vecMul_vecMul]
    · rintro _ ⟨v,rfl⟩
      refine ⟨v ᵥ* Q,?_⟩
      change (v ᵥ* Q) ᵥ* R = v ᵥ* Z
      rw [rEq,vecMul_vecMul,← Matrix.mul_assoc,mul_nonsing_inv _ det,Matrix.one_mul]

end SubexponentialFiltration
