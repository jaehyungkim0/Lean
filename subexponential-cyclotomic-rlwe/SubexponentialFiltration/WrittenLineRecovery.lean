import SubexponentialFiltration.WrittenIntegralCoordinates
import SubexponentialFiltration.WrittenMinorHeight
import SubexponentialFiltration.WrittenLineReadout
import SubexponentialFiltration.RecoverIntegralLine
import SubexponentialFiltration.ReconstructionDepth

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField NumberField Module Matrix

noncomputable def recoverWrittenLineRows {n : ℕ} (m p : ℕ) [Fact p.Prime]
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (x : WrittenLattice (n+1) 2)
    (Y : Submodule ℤ (Fin 2 → Fin (n+1) → ℚ)) :
    Option (Matrix (Fin (n+1)) (Fin (2*(n+1))) ℚ) :=
  let H := writtenMinorHeight m T x
  recoverIntegralLine (d := 2*n+1) p (p^(reconstructionDepth H+1)) H (writtenIntegralCoordinates x Y)

set_option maxHeartbeats 5600000 in
theorem recoverWrittenLineRows_spec {m n p : ℕ} [NeZero m] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (hT : IsMultiplicationTable θ T)
    (M : HermitianLattice F (Fin 2)) [M.Full] (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x M)
    (W : M.Saturated) (rank : moduleRank W.1 = 1) (pos : 0 ≤ M.metric.degree W.1)
    (Y : Submodule ℤ (Fin 2 → Fin (n+1) → ℚ)) (sub : Y ≤ writtenLatticeCarrier x)
    (preimage : ∀ z : Fin 2 → F, z ∈ Y.map (periodReadTableau θ (Equiv.refl _)) ↔
      ∃ y ∈ W.1, ∃ v ∈ M.carrierModule,
        z = y + (p^(reconstructionDepth (writtenMinorHeight m T x)+1) : ℕ) • v) :
    ∃ A, recoverWrittenLineRows m p T x Y = some A ∧
      Submodule.span F (Set.range fun i =>
        periodReadTableau θ (Equiv.refl _) (writtenLineVector x (A i))) = W.span := by
  classical
  obtain ⟨b,hb⟩ := writtenParentRows_basis x hx
  have finite : Module.Finite ℤ (W.1.restrictScalars ℤ) := Module.Finite.iff_fg.2 ((M.fg_of_le W.2.le).restrictScalars)
  have dim : finrank ℤ (W.1.restrictScalars ℤ) = n+1 := by
    change finrank ℤ W.1 = _
    rw [finrank_int_eq_moduleRank_mul,rank,one_mul,finrank_eq_card_basis θ,Fintype.card_fin]
  let a := (Module.finBasis ℤ (W.1.restrictScalars ℤ)).reindex (finCongr dim)
  let f : (W.1.restrictScalars ℤ) →ₗ[ℤ] (M.carrierModule.restrictScalars ℤ) :=
    Submodule.inclusion W.2.le
  let A : Matrix (Fin (n+1)) (Fin (2*(n+1))) ℤ := Matrix.of fun i => b.equivFun (f (a i))
  let coords := b.equivFun.toLinearMap.comp f
  have inj : Function.Injective coords := b.equivFun.injective.comp (Submodule.inclusion_injective _)
  have indep : LinearIndependent ℤ A.row := a.linearIndependent.map' coords (LinearMap.ker_eq_bot.mpr inj)
  have aSpan : integralRows A = LinearMap.range coords := by
    change Submodule.span ℤ (Set.range (coords ∘ a)) = _
    rw [Set.range_comp,← Submodule.map_span,a.span_eq,Submodule.map_top]
  have aMem (z : Fin (2*(n+1)) → ℤ) : z ∈ integralRows A ↔ (b.equivFun.symm z).1 ∈ W.1 := by
    rw [aSpan]
    constructor
    · rintro ⟨y,rfl⟩
      change (b.equivFun.symm (b.equivFun (f y))).1 ∈ _
      rw [LinearEquiv.symm_apply_apply]
      exact y.2
    · intro h
      refine ⟨⟨(b.equivFun.symm z).1,h⟩,?_⟩
      change b.equivFun (b.equivFun.symm z) = z
      exact b.equivFun.apply_symm_apply z
  let e := reconstructionDepth (writtenMinorHeight m T x)+1
  let q := p^e
  have saturated (v : Fin (2*(n+1)) → ℤ) (hm : (p : ℤ) • v ∈ integralRows A) :
      v ∈ integralRows A := by
    apply (aMem v).mpr
    have vmem := (aMem _).mp hm
    rw [map_zsmul] at vmem
    apply W.2.mem _ (b.equivFun.symm v).2
    have sp : (p : F) • (b.equivFun.symm v).1 ∈ W.span := by
      rw [Nat.cast_smul_eq_nsmul]
      apply Submodule.subset_span (R := F) (s := (W.1 : Set (Fin 2 → F)))
      change p • (b.equivFun.symm v).1 ∈ W.1
      simpa only [SetLike.val_smul,Nat.cast_smul_eq_nsmul ℤ,AddSubmonoidClass.coe_nsmul] using vmem
    have h := Submodule.smul_mem W.span ((p : F)⁻¹) sp
    rwa [smul_smul,inv_mul_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero),one_smul] at h
  have decomp (z : Fin (2*(n+1)) → ℤ) : z ∈ writtenIntegralCoordinates x Y ↔
      ∃ y ∈ integralRows A, ∃ t : Fin (2*(n+1)) → ℤ, z = y+(q : ℤ) • t := by
    rw [writtenIntegralCoordinates_spec x hx b hb Y sub,preimage]
    constructor
    · rintro ⟨y,hy,v,hv,eq⟩
      let y' : M.carrierModule.restrictScalars ℤ := ⟨y,W.2.le hy⟩
      let v' : M.carrierModule.restrictScalars ℤ := ⟨v,hv⟩
      refine ⟨b.equivFun y',(aMem _).mpr (by simpa only [LinearEquiv.symm_apply_apply] using hy),b.equivFun v',?_⟩
      have eq' : b.equivFun.symm z = y'+(q : ℤ) • v' := by
        apply Subtype.ext
        simpa only [AddMemClass.coe_add,SetLike.val_smul,Nat.cast_smul_eq_nsmul ℤ,AddSubmonoidClass.coe_nsmul,y',v',q,e] using eq
      apply b.equivFun.symm.injective
      simpa only [map_add,map_zsmul,LinearEquiv.symm_apply_apply] using eq'
    · rintro ⟨y,hy,v,rfl⟩
      exact ⟨(b.equivFun.symm y).1,(aMem _).mp hy,(b.equivFun.symm v).1,(b.equivFun.symm v).2,
        by simp only [map_add,Nat.cast_smul_eq_nsmul ℤ,map_nsmul,AddMemClass.coe_add,AddSubmonoidClass.coe_nsmul,q,e]⟩
  have hc (r : Fin (n+1) → Fin (2*(n+1))) :
      |(A.submatrix id r).det| ≤ (writtenMinorHeight m T x : ℤ) := by
    have eq : A.submatrix id r =
        ((Matrix.of fun i j => b.equivFun (f (a j)) i).submatrix r id).transpose := rfl
    rw [eq,det_transpose]
    exact writtenMinorHeight_spec hT M x hx b hb W rank pos a r
  obtain ⟨R,hR,rspace⟩ := recoverIntegralLine_spec (d := 2*n+1) (e := e)
    (by dsimp only [e]; omega) _ A indep saturated decomp hc
    (reconstructionDepth_modulus (Fact.out : p.Prime).two_le)
  refine ⟨R,hR,?_⟩
  let read := periodReadTableau θ (Equiv.refl (Fin 2))
  let P := Fintype.linearCombination ℚ (fun j : Fin (2*(n+1)) => (b j).1)
  have decode (v : Fin (2*(n+1)) → ℚ) : read (writtenLineVector x v) = P v := by
    simp only [P,Fintype.linearCombination_apply,writtenLineVector,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (fun k => θ.equivFun.symm (v j • periodParentRows x j k)) = _
    simp only [map_smul]
    exact congrArg (v j • ·) (funext (hb j)).symm
  have aDecode (j : Fin (n+1)) : P ((A.map (Int.castRingHom ℚ)).row j) = (a j).1 := by
    have eq := congrArg Subtype.val (b.equivFun.symm_apply_apply (f (a j)))
    change (∑ i, ((b.equivFun (f (a j)) i : ℤ) : ℚ) • (b i).1) = (f (a j)).1
    simpa only [Basis.equivFun_symm_apply,AddSubmonoidClass.coe_finsetSum,SetLike.val_smul,
      P,Fintype.linearCombination_apply,A,Matrix.row_apply,Matrix.map_apply,Matrix.of_apply,
      Int.coe_castRingHom,Int.cast_smul_eq_zsmul,f,Submodule.inclusion_apply] using eq
  have mapEq := congrArg (Submodule.map P) rspace
  rw [Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp] at mapEq
  have spanF := congrArg (fun S : Submodule ℚ (Fin 2 → F) => Submodule.span F (S : Set (Fin 2 → F))) mapEq
  rw [Submodule.span_span_of_tower,Submodule.span_span_of_tower] at spanF
  have aFull : Submodule.span ℤ (Set.range (fun j => (a j).1)) = W.1.restrictScalars ℤ := by
    rw [show (fun j => (a j).1) = (W.1.restrictScalars ℤ).subtype ∘ a from rfl, Set.range_comp,
      ← Submodule.map_span,a.span_eq,Submodule.map_top,Submodule.range_subtype]
  change _ = Submodule.span F (W.1 : Set (Fin 2 → F))
  have phys : Submodule.span F (Set.range (fun j => (a j).1)) =
      Submodule.span F (W.1 : Set (Fin 2 → F)) := by
    have eq := congrArg (fun S : Submodule ℤ (Fin 2 → F) => Submodule.span F (S : Set (Fin 2 → F))) aFull
    rwa [Submodule.span_span_of_tower] at eq
  rw [← phys]
  simp only [Function.comp_def,aDecode] at spanF
  exact (show Submodule.span F (Set.range fun i => read (writtenLineVector x (R i))) = _ from
    by simp only [decode]; exact spanF)

end SubexponentialFiltration
