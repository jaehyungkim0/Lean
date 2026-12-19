import SubexponentialFiltration.RootTower
import PrimeFiltration.TableModificationCarrier

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Module NumberField
open scoped nonZeroDivisors

/-- Integral rows for the kernel of a residue evaluation. The same
formula is used at depth one and at all lifted moduli. -/
def residueKernelRows {n : ℕ} (modulus : ℕ) (unit : Fin n → ℤ)
    (values : Fin n → ℕ) : (Fin n ⊕ Unit) → Fin n → ℤ
  | .inl i => Pi.single i 1 - (values i : ℤ) • unit
  | .inr _ => (modulus : ℤ) • unit

set_option maxHeartbeats 1300000 in
theorem residueKernelRows_span {n modulus : ℕ} [NeZero modulus] {O : Type} [CommRing O]
    (B : Basis (Fin n) ℤ O) (χ : O →+* ZMod modulus) :
    Submodule.span ℤ (Set.range fun i =>
      B.equivFun.symm (residueKernelRows modulus (B.equivFun 1) (fun j => (χ (B j)).val) i)) =
      (RingHom.ker χ : Submodule O O).restrictScalars ℤ := by
  classical
  let rows i := B.equivFun.symm
    (residueKernelRows modulus (B.equivFun 1) (fun j => (χ (B j)).val) i)
  have scaled (c : ℤ) : B.equivFun.symm (c • B.equivFun 1) = (c : O) := by
    rw [map_zsmul,LinearEquiv.symm_apply_apply,zsmul_eq_mul,mul_one]
  have atRow (i : Fin n) : rows (.inl i) = B i - ((χ (B i)).val : O) := by
    change B.equivFun.symm (Pi.single i 1 - ((χ (B i)).val : ℤ) • B.equivFun 1) = _
    rw [map_sub,Basis.equivFun_symm_single,scaled,Int.cast_natCast]
  have last : rows (.inr ()) = (modulus : O) := by
    change B.equivFun.symm ((modulus : ℤ) • B.equivFun 1) = _
    rw [scaled,Int.cast_natCast]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change χ (rows i) = 0
    cases i with
    | inl i => rw [atRow,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self]
    | inr i => cases i; rw [last,map_natCast,ZMod.natCast_self]
  · intro y hy
    change χ y = 0 at hy
    let c := B.equivFun y
    let z : ℤ := ∑ i, c i*((χ (B i)).val : ℤ)
    have expansion : (∑ i, c i • B i) = y := by
      simpa only [c,Basis.equivFun_symm_apply] using B.equivFun.symm_apply_apply y
    have eq : (∑ i, c i • rows (.inl i)) = y-(z : O) := by
      rw [show (∑ i, c i • rows (.inl i)) = ∑ i, (c i • B i - c i • ((χ (B i)).val : O)) from
        Finset.sum_congr rfl fun i _ => by rw [atRow,smul_sub],Finset.sum_sub_distrib,expansion]
      simp only [z,Int.cast_sum,Int.cast_mul,Int.cast_natCast,zsmul_eq_mul]
    have zero : (z : ZMod modulus) = 0 := by
      have h := congrArg χ eq
      have lhs : χ (∑ i, c i • rows (.inl i)) = 0 := by
        simp only [map_sum,map_zsmul,atRow,map_sub,map_natCast,ZMod.natCast_zmod_val,sub_self,smul_zero,
          Finset.sum_const_zero]
      rw [lhs,map_sub,hy,zero_sub,map_intCast] at h
      exact neg_eq_zero.mp h.symm
    obtain ⟨q,hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z modulus).mp zero
    have eqY : y = (∑ i, c i • rows (.inl i)) + q • rows (.inr ()) := by
      rw [eq,last,hq,zsmul_eq_mul,Int.cast_mul,Int.cast_natCast,mul_comm (q : O),sub_add_cancel]
    rw [eqY]
    have mem (i : Fin n ⊕ Unit) : rows i ∈ Submodule.span ℤ (Set.range rows) :=
      Submodule.subset_span (Set.mem_range_self i)
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i)
      (mem (.inl i))) (Submodule.smul_mem _ q (mem (.inr ())))

theorem tableResidueKernelLattice_map {n δ modulus : ℕ} [NeZero modulus]
    {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (χ : 𝓞 F →+* ZMod modulus) (unit : Fin n → ℤ) (unit_eq : unit = B.equivFun 1)
    {x : WrittenLattice n δ} {U : HermitianLattice F (Fin δ)} (hx : IsEncodingOf θ x U) :
    let rows := residueKernelRows modulus unit (fun i => (χ (B i)).val)
    (tableWrittenResidueLattice rows T x).map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      (RingHom.ker χ • U.carrierModule).restrictScalars ℤ := by
  intro rows
  apply tableWrittenResidueLattice_map hT _ rows _ hx
  let coe := Algebra.linearMap (𝓞 F) F
  let cast := coe.restrictScalars ℤ
  have h (i : Fin n ⊕ Unit) :
      θ.equivFun.symm (fun j => (rows i j : ℚ)) = cast (B.equivFun.symm (rows i)) := by
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply,map_sum]
    simp only [map_zsmul,Int.cast_smul_eq_zsmul]
    exact Finset.sum_congr rfl fun j _ => congrArg (rows i j • ·) (hB j).symm
  rw [show (fun i => θ.equivFun.symm (fun j => (rows i j : ℚ))) =
    cast ∘ (fun i => B.equivFun.symm (rows i)) from funext h, Set.range_comp, ← Submodule.map_span]
  have eq : rows = residueKernelRows modulus (B.equivFun 1) (fun j => (χ (B j)).val) := by
    dsimp only [rows]
    rw [unit_eq]
  rw [eq,residueKernelRows_span]
  ext z
  exact FractionalIdeal.mem_coeIdeal (S := (𝓞 F)⁰) |>.symm

theorem liftedResidueEval_spec {m p e a : ℕ} [NeZero m] [NeZero (p^e)] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) (he : 0 < e) (hp : ¬ p ∣ m)
    (h : IsPrimitiveRoot (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) (a : ZMod (p^e))) m)
    (lift : (a : ZMod (p^e))^m = 1) (coeffs : List ℤ) :
    liftedResidueHom root he hp h lift
      (∑ j ∈ Finset.range coeffs.length, (coeffs.getD j 0 : 𝓞 K) * root.toInteger^j) =
        writtenResidueEval (p^e) a coeffs := by
  simp [writtenResidueEval,liftedResidueHom_root]

end SubexponentialFiltration
