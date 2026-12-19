import SubexponentialFiltration.ResidueProjection

namespace SubexponentialFiltration

open QL Module NumberField

private theorem map_mem_smul_top {R P Q : Type} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : P →ₗ[R] Q) (I : Ideal R) {x : P} (h : x ∈ I • (⊤ : Submodule R P)) :
    f x ∈ I • (⊤ : Submodule R Q) := by
  have eq : (I • (⊤ : Submodule R P)).map f = I • (⊤ : Submodule R P).map f := Submodule.map_smul'' _ _ _
  exact (Submodule.smul_mono le_rfl le_top) (eq ▸ Submodule.mem_map_of_mem h)

/-- A family of residue conditions whose kernels intersect in a rational
principal ideal has the same intersection on every projective module. -/
theorem projective_residue_mem {R P ι : Type} [CommRing R] [AddCommGroup P] [Module R P]
    [Projective R P] (I : ι → Ideal R) (q : R)
    (detect : ∀ x : R, (∀ i, x ∈ I i) → ∃ y : R, x = q*y)
    (x : P) (mem : ∀ i, x ∈ I i • (⊤ : Submodule R P)) :
    ∃ y : P, x = q • y := by
  classical
  obtain ⟨L,_,_,free,inc,pr,e⟩ := Module.Projective.iff_split.mp (inferInstance : Projective R P)
  let b := Module.Free.chooseBasis R L
  let c := b.repr (inc x)
  have cm (j : Module.Free.ChooseBasisIndex R L) (i : ι) : c j ∈ I i := by
    let f : P →ₗ[R] R := (Finsupp.lapply j).comp (b.repr.toLinearMap.comp inc)
    have inside := map_mem_smul_top f (I i) (mem i)
    change f x ∈ I i • (⊤ : Submodule R R) at inside
    rw [Ideal.smul_eq_mul,Ideal.mul_top] at inside
    exact inside
  choose d hd using fun j => detect (c j) (cm j)
  let d₀ := ∑ j ∈ c.support, Finsupp.single j (d j)
  have scaled : c = q • d₀ := by
    ext j
    change c j = q * d₀ j
    by_cases h : j ∈ c.support
    · rw [hd j]
      congr 1
      change _ = (∑ k ∈ c.support, Finsupp.single k (d k)) j
      simp [Finsupp.finsetSum_apply,Finsupp.single_apply,h]
    · have z : c j = 0 := Finsupp.notMem_support_iff.mp h
      simp [z,d₀,Finsupp.finsetSum_apply,Finsupp.single_apply,h]
  have img : inc x = q • b.repr.symm d₀ := b.repr.injective (by simpa only
    [map_smul,LinearEquiv.apply_symm_apply] using scaled)
  refine ⟨pr (b.repr.symm d₀),?_⟩
  have h := congrArg pr img
  simpa only [map_smul,← LinearMap.comp_apply,e,LinearMap.id_apply] using h

/-- Intersecting every chart preimage returns the saturated line plus
the rational modulus times the parent. This uses the torsion-free
quotient by the line, so repeated kernels cause no problem. -/
theorem saturated_residue_intersection {F ι : Type} [Field F] [NumberField F]
    {r : ℕ} {M : HermitianLattice F (Fin r)} (W : M.Saturated)
    (I : ι → Ideal (𝓞 F)) (q : 𝓞 F)
    (detect : ∀ x : 𝓞 F, (∀ i, x ∈ I i) → ∃ y : 𝓞 F, x = q*y)
    {x : Fin r → F} (hx : x ∈ M.carrierModule)
    (hm : ∀ i, x ∈ W.1 ⊔ I i • M.carrierModule) :
    ∃ y ∈ W.1, ∃ z ∈ M.carrierModule, x = y + q • z := by
  let L := W.1.submoduleOf M.carrierModule
  let π := L.mkQ
  have := Module.Finite.iff_fg.2 M.finitelyGenerated
  have := W.2.isTorsionFree_quotient
  have := Module.finitePresentation_of_finite (𝓞 F) (M.carrierModule ⧸ L)
  let inst : Projective (𝓞 F) (M.carrierModule ⧸ L) := Module.Flat.projective_of_finitePresentation
  have im (i : ι) : π ⟨x,hx⟩ ∈ I i • (⊤ : Submodule (𝓞 F) (M.carrierModule ⧸ L)) := by
    obtain ⟨y,hy,z,hz,eq⟩ := Submodule.mem_sup.mp (hm i)
    let a : M.carrierModule := ⟨y,W.2.le hy⟩
    let b : M.carrierModule := ⟨z,Submodule.smul_le_right hz⟩
    have xy : (⟨x,hx⟩ : M.carrierModule) = a+b := Subtype.ext eq.symm
    have zero : π a = 0 := (Submodule.Quotient.mk_eq_zero L).mpr hy
    rw [xy,map_add,zero,zero_add]
    exact map_mem_smul_top π (I i) ((Submodule.mem_smul_top_iff _ _ _).mpr hz)
  obtain ⟨t,ht⟩ := projective_residue_mem I q detect _ im
  obtain ⟨z,hz⟩ := Submodule.mkQ_surjective L t
  have zero : π (⟨x,hx⟩ - q • z) = 0 := by rw [map_sub,map_smul,hz,ht,sub_self]
  have inside : x-q • z.1 ∈ W.1 := (Submodule.Quotient.mk_eq_zero L).mp zero
  exact ⟨_,inside,z.1,z.2,(sub_add_cancel x _).symm⟩

end SubexponentialFiltration
