import SubexponentialFiltration.DeepResidueBasis
import QL.Lattice.Hermitian.Module.Adapted

namespace SubexponentialFiltration

open QL NumberField Module Matrix

/-- Reduction modulo any ideal preserves the embedding of a saturated
line and its complementary module. -/
theorem saturated_smul_inf {F : Type} [Field F] [NumberField F]
    {r : ℕ} {M : HermitianLattice F (Fin r)} (W : M.Saturated) (q : Ideal (𝓞 F)) :
    q • M.carrierModule ⊓ W.1 = q • W.1 := by
  obtain ⟨P,into,fixed⟩ := W.exists_proj
  have image (x : Fin r → F) (h : x ∈ q • M.carrierModule) : P *ᵥ x ∈ q • W.1 :=
    Submodule.smul_induction_on (p := fun z => P *ᵥ z ∈ q • W.1) h
      (fun a ha b hb => by
        rw [mulVec_smul]
        exact Submodule.smul_mem_smul ha (into b hb))
      (fun x y hx hy => by rw [mulVec_add]; exact Submodule.add_mem _ hx hy)
  refine le_antisymm (fun x hx => ?_) (le_inf (Submodule.smul_mono le_rfl W.2.le) Submodule.smul_le_right)
  exact fixed x (Submodule.subset_span hx.2) ▸ image x hx.1

private theorem idealLine_ideal_smul {F : Type} [Field F] [NumberField F]
    {r : ℕ} (q : Ideal (𝓞 F)) (I : FractionalIdealOf F) (v : Fin r → F) :
    q • idealLine I v = ((q • (I : Submodule (𝓞 F) F)).map ((LinearMap.smulRight (LinearMap.id : F →ₗ[F] F) v).restrictScalars (𝓞 F))) := by
  rw [Submodule.map_smul'']
  congr 1

theorem saturatedLine_lifted_generator {F : Type} [Field F] [NumberField F]
    {r : ℕ} {M : HermitianLattice F (Fin r)} (W : M.Saturated) (rank : moduleRank W.1 = 1)
    (p : Ideal (𝓞 F)) [p.IsMaximal] :
    ∃ v ∈ W.1, v ∉ p • M.carrierModule ∧
      ∀ e : ℕ, W.1 = Submodule.span (𝓞 F) {v} ⊔ p^e • W.1 := by
  obtain ⟨I,z,pb⟩ := exists_isPseudoBasis (M.fg_of_le W.2.le)
  have idx : ∀ i : Fin (moduleRank W.1), i = ⟨0,by omega⟩ := by
    intro i
    ext
    have h := i.isLt
    omega
  let i₀ : Fin (moduleRank W.1) := ⟨0,by omega⟩
  let a := I i₀
  let w := z i₀
  have no : w ≠ 0 := pb.indep.ne_zero i₀
  have line : W.1 = idealLine a w := by
    ext y
    rw [pb.mem_iff,mem_idealLine]
    constructor
    · rintro ⟨c,hc,rfl⟩
      refine ⟨c i₀,hc i₀,?_⟩
      rw [Finset.sum_eq_single i₀]
      · intro i hi ne'
        exact (ne' (idx i)).elim
      · simp
    · rintro ⟨c,hc,rfl⟩
      refine ⟨fun _ => c,fun i => by rwa [idx i],?_⟩
      rw [Finset.sum_eq_single i₀]
      · intro i hi ne'
        exact (ne' (idx i)).elim
      · simp
  have az : a ≠ 0 := pb.ne i₀
  obtain ⟨b,nb⟩ := exists_notMem_smul (p := p) (fg_coe_ideal a)
    (FractionalIdeal.coeToSubmodule_ne_bot.mpr az) (b := fun x : a => x.1)
    (fun y hy => Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩)
  have vw : (b : F) • w ∈ W.1 := line ▸ smul_mem_idealLine b.2 w
  refine ⟨(b : F) • w,vw,fun bad => nb ?_,?_⟩
  · have u : (b : F) • w ∈ p • W.1 := saturated_smul_inf W p ▸ ⟨bad,vw⟩
    rw [line,idealLine_ideal_smul] at u
    obtain ⟨a,ha,eq⟩ := u
    change a • w = (b : F) • w at eq
    have en : a = (b : F) := by
      have zero : (a-(b : F)) • w = 0 := by rw [sub_smul,eq,sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right no)
    exact en ▸ ha
  · intro e
    obtain ⟨gen,_⟩ := fractionalIdeal_lifted_generator p a az b.2 nb e
    let f := (LinearMap.smulRight (LinearMap.id : F →ₗ[F] F) w).restrictScalars (𝓞 F)
    have source : ((a : Submodule (𝓞 F) F).map f) = W.1 := by rw [line]; rfl
    have left : (Submodule.span (𝓞 F) {(b : F)}).map f = Submodule.span (𝓞 F) {(b : F) • w} := by
      rw [Submodule.map_span,Set.image_singleton]
      rfl
    have right : (p^e • (a : Submodule (𝓞 F) F)).map f = p^e • W.1 := by
      rw [Submodule.map_smul'',source]
    simpa only [source,Submodule.map_sup,left,right] using congrArg (Submodule.map f) gen

end SubexponentialFiltration
