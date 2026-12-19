import SubexponentialFiltration.WrittenChartSystem
import SubexponentialFiltration.LiftedModification
import SubexponentialFiltration.PlaneRecode
import SubexponentialFiltration.WrittenParentBasis

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Module NumberField Matrix

/-- Write a chart preimage in the integral basis using the original
residue frame and the kernel at the requested precision. -/
noncomputable def recodeResidueChart {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (unit : Fin n → ℤ) (p q : ℕ) (base deep : Fin n → ℕ)
    (x : WrittenLattice n 2) (t : ResidueLine) :
    Matrix (Fin 2) (Fin 2) (Fin n → ℚ) × WrittenLattice n 2 :=
  let Q₁ := tableWrittenResidueLattice (residueKernelRows p unit base) T x
  let Qe := tableWrittenResidueLattice (residueKernelRows q unit deep) T x
  tableModificationRecode T one x.2 (writtenLiftedModification Q₁ Qe T x t.1 t.2)

set_option maxHeartbeats 2400000 in
theorem recodeResidueChart_spec {n p q : ℕ} [NeZero p] [NeZero q]
    {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (one_eq : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (unit : Fin n → ℤ) (unit_eq : unit = B.equivFun 1)
    (χ₁ : 𝓞 F →+* ZMod p) (χe : 𝓞 F →+* ZMod q)
    (x : WrittenLattice n 2) (M : HermitianLattice F (Fin 2)) [M.Full]
    (hx : IsEncodingOf θ x M) (t : ResidueLine) :
    let base i := (χ₁ (B i)).val
    let deep i := (χe (B i)).val
    let Q₁ := tableWrittenResidueLattice (residueKernelRows p unit base) T x
    let frame i := periodReadTableau θ (Equiv.refl _) (writtenResidueBasisFromLattice Q₁ x i)
    let X := recodeResidueChart T one unit p q base deep x t
    let D := X.1.map θ.equivFun.symm
    ∃ (M' : HermitianLattice F (Fin 2)) (_full : M'.Full)
      (injective : Function.Injective D.mulVec) (U : LatData F (Fin 2)),
      M'.carrierModule = Submodule.span (𝓞 F) {chartLift frame t} ⊔ RingHom.ker χe • M.carrierModule ∧
      M'.carrierModule ≤ M.carrierModule ∧ M'.metric = M.metric ∧
      (∀ v ∈ M.carrierModule, q • v ∈ M'.carrierModule) ∧
      U.lat = M'.pull D injective ∧ IsEncodingOf θ X.2 U.lat := by
  classical
  intro base deep Q₁ frame X D
  let Qe := tableWrittenResidueLattice (residueKernelRows q unit deep) T x
  let W := Submodule.span (𝓞 F) {chartLift frame t} ⊔ RingHom.ker χe • M.carrierModule
  have deep_map : Qe.map (periodReadTableau θ (Equiv.refl (Fin 2))) =
      (RingHom.ker χe • M.carrierModule).restrictScalars ℤ :=
    tableResidueKernelLattice_map hT B hB χe unit unit_eq hx
  have frame_mem (i : Fin 2) : frame i ∈ M.carrierModule := by
    let L : Fin n → (Fin 2 → Fin n → ℚ) := fun j => periodParentRows x (finProdFinEquiv (i,j))
    change periodReadTableau θ _ ((List.ofFn L).find? (fun z => decide (z ∉ Q₁)) |>.getD 0) ∈ _
    cases eq : (List.ofFn L).find? (fun z => decide (z ∉ Q₁)) with
    | none => simpa only [Option.getD_none,map_zero] using M.carrierModule.zero_mem
    | some r =>
      obtain ⟨j,ej⟩ := List.mem_ofFn.mp (List.mem_of_find?_eq_some eq)
      change periodReadTableau θ (Equiv.refl _) r ∈ M.carrierModule
      rw [← ej]
      exact (writtenParentRows_span x hx).le (Submodule.subset_span (Set.mem_range_self _))
  have sub : W ≤ M.carrierModule := by
    apply sup_le
    · apply Submodule.span_le.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      change chartLift frame t ∈ M.carrierModule
      cases h : t.1
      · rw [chartLift,h,ite_eq_right Bool.false_ne_true]
        exact M.carrierModule.add_mem (frame_mem 0) (nsmul_mem (frame_mem 1) t.2)
      · rw [chartLift,h,ite_eq_left rfl]
        exact M.carrierModule.add_mem (nsmul_mem (frame_mem 0) t.2) (frame_mem 1)
    · exact Submodule.smul_le.mpr (fun a _ _ v => Submodule.smul_mem _ a v)
  let M' : HermitianLattice F (Fin 2) := ⟨W,M.fg_of_le sub,M.metric⟩
  have kill (z : Fin 2 → F) (hz : z ∈ M.carrierModule) : q • z ∈ W := by
    have hq : (q : 𝓞 F) ∈ RingHom.ker χe := by
      change χe (q : 𝓞 F) = 0
      rw [map_natCast,ZMod.natCast_self]
    have mem := Submodule.smul_mem_smul hq hz
    rw [Nat.cast_smul_eq_nsmul] at mem
    exact (show RingHom.ker χe • M.carrierModule ≤ W from le_sup_right) mem
  have full : M'.Full := by
    constructor
    apply top_unique
    rw [← HermitianLattice.Full.span_eq (M := M)]
    apply Submodule.span_le.mpr
    intro z hz
    have h : q • z ∈ M'.span := Submodule.subset_span (kill z hz)
    have nz : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have cancel := Submodule.smul_mem M'.span ((q : F)⁻¹) h
    rwa [← Nat.cast_smul_eq_nsmul F,smul_smul,inv_mul_cancel₀ nz,one_smul] at cancel
  have carrier : (writtenLiftedModification Q₁ Qe T x t.1 t.2).map
      (periodReadTableau θ (Equiv.refl (Fin 2))) = M'.carrierModule.restrictScalars ℤ := by
    have eq := writtenLiftedModification_map hT B hB x M.carrierModule (RingHom.ker χe) Q₁ Qe deep_map t.1 t.2
    exact eq
  obtain ⟨inj,U,lat,enc,_,_⟩ := tableFullRecode_spec hT B hB one one_eq M' full x.2 hx.2.2 _ carrier
  exact ⟨M',full,inj,U,rfl,sub,rfl,kill,lat,enc⟩

end SubexponentialFiltration
