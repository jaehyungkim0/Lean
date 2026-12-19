import PrimeFiltration.SmoothTotientEmbeddingEvaluation
import PrimeFiltration.SmoothTotientFixedCoordinates
import PrimeFiltration.SmoothTotientConductorMap

namespace PrimeFiltration

open QL Module NumberField Matrix

/-- Retain the least exponent with each restriction matrix. -/
noncomputable def smoothPlaceLabels {m n d : ℕ} [NeZero m] (B : Matrix (Fin n) (Fin d) ℚ) :
    Finset ℕ :=
  let units := (Finset.range m).filter (·.Coprime m)
  units.filter fun a => ∀ b ∈ units, ambientAction m n b * B = ambientAction m n a * B → a ≤ b

theorem smoothPlaceLabels_poly {Γ : Ctx} {m n d : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {B : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ}
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hd : PolyU Γ d) (hB : Poly Γ B) :
    Poly Γ fun i => smoothPlaceLabels (m := m i) (B i) := by
  let units i := (Finset.range (m i)).filter (·.Coprime (m i))
  have hs : Poly Γ units := (Poly.finset_range hm).finset_filter (Poly.var.nat_coprime hm.toPoly.weaken)
  let Δ := Γ.ext (fun _ => ℕ) fun i a => a ∈ units i
  have act : Poly Δ fun z => ambientAction (m z.1) (n z.1) z.2.1 * B z.1 :=
    Poly.matrix_mul (QL.Poly.const (1 : ℚ)) (PolyEnum.fin hd.weaken) (ambientAction_poly hm.weaken hn.weaken Poly.var) hB.weaken
  apply hs.finset_filter
  apply Poly.finset_forall hs.weaken
  let Ω := Δ.ext (fun _ => ℕ) fun z b => b ∈ units z.1
  have b : Poly Ω fun z => ambientAction (m z.1.1) (n z.1.1) z.2.1 * B z.1.1 := Poly.matrix_mul (QL.Poly.const (1 : ℚ)) (PolyEnum.fin hd.weaken.weaken)
    (ambientAction_poly hm.weaken.weaken hn.weaken.weaken Poly.var) hB.weaken.weaken
  have cmp : Poly Ω fun z => z.1.2.1 ≤ z.2.1 := Poly.var.weaken.nat_le Poly.var
  exact (b.eq act.weaken).imp (cmp.le Ctx.Le.refl.sub)

/-- The filter produces exactly one representative for each unit restriction. -/
theorem smoothPlaceLabels_unique {m n d : ℕ} [NeZero m] (B : Matrix (Fin n) (Fin d) ℚ)
    {a : ℕ} (lt : a < m) (cop : a.Coprime m) :
    ∃! b, b ∈ smoothPlaceLabels (m := m) B ∧ ambientAction m n b * B = ambientAction m n a * B := by
  classical
  let units := (Finset.range m).filter (·.Coprime m)
  let C := units.filter fun b => ambientAction m n b * B = ambientAction m n a * B
  have ha : a ∈ units := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,cop⟩
  have h : C.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  let b := C.min' h
  obtain ⟨ub,eq⟩ := Finset.mem_filter.mp (C.min'_mem h)
  have hb : b ∈ smoothPlaceLabels (m := m) B := by
    apply Finset.mem_filter.mpr
    exact ⟨ub, fun t ht he => C.min'_le _ (Finset.mem_filter.mpr ⟨ht,he.trans eq⟩)⟩
  refine ⟨b, ⟨hb,eq⟩, fun t ⟨ht,et⟩ => ?_⟩
  obtain ⟨ut,minimal⟩ := Finset.mem_filter.mp ht
  exact le_antisymm (minimal b ub (eq.trans et.symm)) (C.min'_le _ (Finset.mem_filter.mpr ⟨ut,et⟩))

/-- Exact equality of the comparison matrices tests equality on the entire subfield. -/
theorem ambientRestrictions_eq_iff {m d : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) (c : Basis (Fin d) ℚ F)
    (B : Matrix (Fin (root.powerBasis ℚ).dim) (Fin d) ℚ)
    (cols : ∀ j, B.col j = (root.powerBasis ℚ).basis.equivFun (c j : K))
    (s t : K ≃ₐ[ℚ] K) :
    let e := IsCyclotomicExtension.Rat.galEquivZMod m K
    ambientAction m _ (e s).val.val * B = ambientAction m _ (e t).val.val * B ↔
      ∀ x : F, s (x : K) = t (x : K) := by
  intro e
  let b := (root.powerBasis ℚ).basis
  have hB : B = LinearMap.toMatrix c b F.val.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    exact congrFun (cols j) i
  rw [ambientAction_correct root s, ambientAction_correct root t, hB]
  change LinearMap.toMatrix b b s.toLinearMap * LinearMap.toMatrix c b F.val.toLinearMap =
    LinearMap.toMatrix b b t.toLinearMap * LinearMap.toMatrix c b F.val.toLinearMap ↔ _
  rw [← LinearMap.toMatrix_comp,
    ← LinearMap.toMatrix_comp, (LinearMap.toMatrix c b).injective.eq_iff]
  exact ⟨fun h x => LinearMap.congr_fun h x, fun h => LinearMap.ext h⟩

/-- The computed representatives enumerate every real place exactly once. -/
theorem smoothPlaceLabels_equiv {m d : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (F : IntermediateField ℚ K) [IsTotallyReal F] (c : Basis (Fin d) ℚ F)
    (B : Matrix (Fin (root.powerBasis ℚ).dim) (Fin d) ℚ)
    (cols : ∀ j, B.col j = (root.powerBasis ℚ).basis.equivFun (c j : K)) :
    ∃ places : smoothPlaceLabels (m := m) B ≃ Place F, ∀ i, ∃ σ : K →+* ℂ,
      (∀ x : F, σ (x : K) = (places i x : ℂ)) ∧
      σ ζ = Complex.exp ((↑(2 * Real.pi * ((i.val : ℝ) / m)) : ℂ) * Complex.I) := by
  classical
  let S := smoothPlaceLabels (m := m) B
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have prim : IsPrimitiveRoot z m := by
    simpa [z, div_eq_mul_inv] using Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  obtain ⟨base,baseRoot⟩ := exists_cyclotomic_embed_root root prim
  let e := IsCyclotomicExtension.Rat.galEquivZMod m K
  let σ (g : (ZMod m)ˣ) := base.comp (e.symm g).toAlgHom
  have phase (g : (ZMod m)ˣ) : σ g ζ = Complex.exp
      ((↑(2 * Real.pi * ((g.val.val : ℝ) / m)) : ℂ) * Complex.I) := by
    change base (e.symm g ζ) = _
    rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m K _ root.pow_eq_one]
    change base (ζ ^ (e (e.symm g)).val.val) = _
    rw [e.apply_symm_apply, map_pow, baseRoot]
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have valid {a : ℕ} (ha : a ∈ S) : a < m ∧ a.Coprime m :=
    ⟨Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1,
      (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2⟩
  let unit (i : S) := ZMod.unitOfCoprime i.val (valid i.property).2
  have val (i : S) : (unit i).val.val = i.val := ZMod.val_natCast_of_lt (valid i.property).1
  have real (i : S) : ∃ v : Place F, ∀ x : F, σ (unit i) (x : K) = (v x : ℂ) := by
    let w := (σ (unit i)).toRingHom.comp F.subtype
    have h : ComplexEmbedding.IsReal (K := F) w := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
    exact ⟨h.embedding, fun x => (h.coe_embedding_apply x).symm⟩
  choose v hv using real
  have cmp (g h : (ZMod m)ˣ) : ambientAction m _ g.val.val * B = ambientAction m _ h.val.val * B ↔
      ∀ x : F, σ g (x : K) = σ h (x : K) := by
    have r := ambientRestrictions_eq_iff root F c B cols (e.symm g) (e.symm h)
    dsimp only at r
    change ambientAction m _ (e (e.symm g)).val.val * B = ambientAction m _ (e (e.symm h)).val.val * B ↔ _ at r
    rw [e.apply_symm_apply,e.apply_symm_apply] at r
    exact r.trans ⟨fun H x => congrArg base (H x), fun H x => base.injective (H x)⟩
  have inj : Function.Injective v := by
    intro i j eq
    have same := (cmp (unit i) (unit j)).mpr fun x => (hv i x).trans (eq ▸ (hv j x).symm)
    rw [val,val] at same
    obtain ⟨_,_,unique⟩ := smoothPlaceLabels_unique B (valid j.property).1 (valid j.property).2
    exact Subtype.ext ((unique _ ⟨i.property,same⟩).trans (unique _ ⟨j.property,rfl⟩).symm)
  have surj : Function.Surjective v := by
    intro w
    obtain ⟨a,lt,cp,f,extF,rootF⟩ := exists_cyclotomic_cosineLabel root w
    let g := ZMod.unitOfCoprime a cp
    have vg : g.val.val = a := ZMod.val_natCast_of_lt lt
    have same : σ g = f.toRatAlgHom := by
      apply (root.powerBasis ℚ).algHom_ext
      rw [root.powerBasis_gen ℚ]
      exact (phase g).trans (vg ▸ rootF.symm)
    obtain ⟨b,⟨hb,eq⟩,_⟩ := smoothPlaceLabels_unique B lt cp
    let i : S := ⟨b,hb⟩
    have restrict := (cmp (unit i) g).mp (by rw [val,vg]; exact eq)
    refine ⟨i,RingHom.ext fun x => Complex.ofReal_injective ?_⟩
    exact (hv i x).symm.trans ((restrict x).trans ((AlgHom.congr_fun same _).trans (extF x)))
  exact ⟨Equiv.ofBijective v ⟨inj,surj⟩, fun i => ⟨(σ (unit i)).toRingHom,hv i,val i ▸ phase (unit i)⟩⟩

end PrimeFiltration
