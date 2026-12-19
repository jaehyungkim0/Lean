import PrimeFiltration.PeriodIntegers
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

namespace PrimeFiltration
open Module NumberField

variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K}

private noncomputable def primitiveAutEquiv (hz : IsPrimitiveRoot ζ p) : (K ≃ₐ[ℚ] K) ≃* (ZMod p)ˣ := by
  refine MulEquiv.ofBijective (hz.autToPow ℚ) ⟨IsPrimitiveRoot.autToPow_injective (K := ℚ) hz, ?_⟩
  intro u
  have hu := hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have irr := Polynomial.cyclotomic.irreducible_rat hp.out.pos
  have same : minpoly ℚ (hz.powerBasis ℚ).gen = minpoly ℚ (hu.powerBasis ℚ).gen := by
    simp only [IsPrimitiveRoot.powerBasis_gen]
    exact (hz.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans
      (hu.minpoly_eq_cyclotomic_of_irreducible irr)
  let σ := (hz.powerBasis ℚ).equivOfMinpoly (hu.powerBasis ℚ) same
  refine ⟨σ, Units.ext (ZMod.val_injective p ?_)⟩
  apply hz.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  have gen : σ (hz.powerBasis ℚ).gen = (hu.powerBasis ℚ).gen :=
    PowerBasis.equivOfMinpoly_gen (hz.powerBasis ℚ) (hu.powerBasis ℚ) same
  exact (hz.autToPow_spec ℚ σ).trans (by simpa only [IsPrimitiveRoot.powerBasis_gen] using gen)

private noncomputable def fixingExponents (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K) :
    Subgroup (ZMod p)ˣ := F.fixingSubgroup.map (primitiveAutEquiv hz).toMonoidHom

private noncomputable def periodCoset (H : Subgroup (ZMod p)ˣ) (r : (ZMod p)ˣ) : Finset (ZMod p) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  exact Finset.univ.image (fun h : H => ((r * (h : (ZMod p)ˣ) : (ZMod p)ˣ) : ZMod p))

private theorem mem_periodCoset (H : Subgroup (ZMod p)ˣ) (r : (ZMod p)ˣ) (a : ZMod p) :
    a ∈ periodCoset H r ↔ ∃ h : H, a = (r : ZMod p) * ((h : (ZMod p)ˣ) : ZMod p) := by
  classical
  simp only [periodCoset, Finset.mem_image, Finset.mem_univ, true_and, Units.val_mul]
  exact exists_congr fun _ => eq_comm

/-- Each Gaussian coset period is exactly the relative trace of the power at
its representative. In particular it belongs to the intermediate field. -/
private theorem periodCoset_trace (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K)
    (r : (ZMod p)ˣ) :
    ((Algebra.trace F K (ζ ^ (r : ZMod p).val) : F) : K) =
      period ζ (periodCoset (fixingExponents hz F) r) := by
  classical
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let e : (K ≃ₐ[F] K) ≃* fixingExponents hz F :=
    F.fixingSubgroupEquiv.symm.trans ((primitiveAutEquiv hz).subgroupMap F.fixingSubgroup)
  let : Fintype (fixingExponents hz F) := Fintype.ofFinite _
  rw [← IntermediateField.algebraMap_apply, trace_eq_sum_automorphisms]
  unfold period periodCoset
  rw [Finset.sum_image]
  · apply Fintype.sum_equiv e.toEquiv
    intro σ
    have eval : ζ ^ (((e σ : fixingExponents hz F) : (ZMod p)ˣ) : ZMod p).val = σ ζ :=
      hz.autToPow_spec ℚ (σ.restrictScalars ℚ)
    rw [map_pow, ← eval, ← pow_mul, pow_eq_pow_mod _ hz.pow_eq_one, Units.val_mul, ZMod.val_mul, Nat.mul_comm]
    rfl
  · intro x _ y _ eq
    exact Subtype.ext (mul_left_cancel (Units.ext eq))

private theorem mem_periodCoset_units (H : Subgroup (ZMod p)ˣ) (r a : (ZMod p)ˣ) :
    (a : ZMod p) ∈ periodCoset H r ↔ QuotientGroup.mk' H r = QuotientGroup.mk' H a := by
  rw [mem_periodCoset, QuotientGroup.mk'_eq_mk']
  constructor
  · rintro ⟨h, eq⟩
    exact ⟨h, h.property, Units.ext eq.symm⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩

private theorem periodCoset_eq (H : Subgroup (ZMod p)ˣ) {a b : (ZMod p)ˣ}
    (same : QuotientGroup.mk' H a = QuotientGroup.mk' H b) :
    periodCoset H a = periodCoset H b := by
  ext z
  by_cases zero : z = 0
  · subst z
    simp [mem_periodCoset, Units.ne_zero]
  · let u := Units.mk0 z zero
    change (u : ZMod p) ∈ periodCoset H a ↔ (u : ZMod p) ∈ periodCoset H b
    rw [mem_periodCoset_units, mem_periodCoset_units, same]

private theorem periodCoset_card (H : Subgroup (ZMod p)ˣ) (r : (ZMod p)ˣ) :
    (periodCoset H r).card = Nat.card H := by
  classical
  let : Fintype H := Fintype.ofFinite H
  unfold periodCoset
  rw [Finset.card_image_of_injective, Finset.card_univ, Nat.card_eq_fintype_card]
  intro x y eq
  exact Subtype.ext (mul_left_cancel (Units.ext eq))

private theorem periodCoset_neg (H : Subgroup (ZMod p)ˣ) (neg : (-1 : (ZMod p)ˣ) ∈ H)
    (r : (ZMod p)ˣ) : (periodCoset H r).image (fun a => -a) = periodCoset H r := by
  classical
  ext a
  simp only [Finset.mem_image, mem_periodCoset]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨⟨(u : (ZMod p)ˣ) * (-1), H.mul_mem u.property neg⟩, by simp⟩
  · rintro ⟨u, rfl⟩
    refine ⟨-((r : ZMod p) * ((u : (ZMod p)ˣ) : ZMod p)), ?_, neg_neg _⟩
    exact ⟨⟨(u : (ZMod p)ˣ) * (-1), H.mul_mem u.property neg⟩, by simp⟩

private theorem neg_mem_fixingExponents (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v) :
    (-1 : (ZMod p)ˣ) ∈ fixingExponents hz F := by
  let e := primitiveAutEquiv hz
  let τ := e.symm (-1)
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have exponent : ((e τ : (ZMod p)ˣ) : ZMod p).val = p - 1 := by
    rw [e.apply_symm_apply]
    change (-(1 : ZMod p)).val = _
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one'']
    exact hp.out.ne_one
  have tauZeta : τ ζ = ζ^(p - 1) := by
    have act : ζ ^ ((e τ : (ZMod p)ˣ) : ZMod p).val = τ ζ := hz.autToPow_spec ℚ τ
    exact (exponent ▸ act).symm
  have root : (ι ζ)^p = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  have nonzero : ι ζ ≠ 0 := (map_ne_zero ι).2 (hz.ne_zero hp.out.ne_zero)
  have nroot := Complex.norm_eq_one_of_pow_eq_one root hp.out.ne_zero
  have conjZeta : star (ι ζ) = (ι ζ)^(p - 1) := by
    apply mul_left_cancel₀ nonzero
    rw [show ι ζ * star (ι ζ) = 1 by simpa [nroot] using Complex.mul_conj' (ι ζ),
      ← pow_succ', Nat.sub_add_cancel hp.out.one_lt.le, root]
  have hom : ι.comp τ.toAlgHom = ((starRingEnd ℂ).comp ι.toRingHom).toRatAlgHom := by
    apply (hz.powerBasis ℚ).algHom_ext
    simp only [IsPrimitiveRoot.powerBasis_gen, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      RingHom.toRatAlgHom_apply, RingHom.comp_apply, starRingEnd_apply,
      tauZeta, map_pow]
    exact conjZeta.symm
  have fix : τ ∈ F.fixingSubgroup := by
    intro x
    obtain ⟨v, hv⟩ := realField (ι.toRingHom.comp F.subtype)
    have re : ι (x : K) = (v x : ℂ) := RingHom.congr_fun hv x
    apply ι.injective
    have h := congrFun (congrArg DFunLike.coe hom) (x : K)
    change ι (τ x) = star (ι (x : K)) at h
    simpa [re] using h
  exact ⟨τ, fix, e.apply_symm_apply _⟩

/-- Gaussian periods give the presentation demanded by the project target
for every totally real intermediate field of a prime cyclotomic field. -/
theorem exists_periodPresentation_with_sizes (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v) :
    ∃ n : ℕ, ∃ θ : Basis (Fin n) ℚ F, ∃ A : Fin n → Finset (ZMod p),
      IsPeriodPresentation ζ F θ A ∧ ∀ i, (A i).card = finrank F K := by
  classical
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {p} ℚ K
  let H := fixingExponents hz F
  let Q := (ZMod p)ˣ ⧸ H
  let : Fintype Q := Fintype.ofFinite Q
  let q := QuotientGroup.mk' H
  let rep : Q → (ZMod p)ˣ := Function.surjInv (QuotientGroup.mk'_surjective H)
  have hrep (i : Q) : q (rep i) = i := Function.surjInv_eq (QuotientGroup.mk'_surjective H) i
  let b : Q → F := fun i => Algebra.trace F K (ζ ^ ((rep i : (ZMod p)ˣ) : ZMod p).val)
  have bPeriod (i : Q) : (b i : K) = period ζ (periodCoset H (rep i)) := periodCoset_trace hz F _
  have span : ⊤ ≤ Submodule.span ℚ (Set.range b) := by
    intro x _
    obtain ⟨y, rfl⟩ := Algebra.trace_surjective F K x
    let tr := (Algebra.trace F K).restrictScalars ℚ
    let B := shiftedRationalBasis hz
    change tr y ∈ _
    rw [show tr y = ∑ i, B.repr y i • tr (B i) by
      simp_rw [← tr.map_smul, ← map_sum, Basis.sum_repr]]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    have ib : i.val + 1 < p := by have := i.isLt; omega
    let u := Units.mk0 ((i.val + 1 : ℕ) : ZMod p) (by
      intro eq
      have h := congrArg ZMod.val eq
      rw [ZMod.val_natCast_of_lt ib, ZMod.val_zero] at h
      omega)
    have row : B i = ζ ^ (u : ZMod p).val := by
      rw [shiftedRationalBasis_apply, show (u : ZMod p).val = i.val + 1 from ZMod.val_natCast_of_lt ib]
    refine ⟨q u, Subtype.ext ?_⟩
    have sameCoset := periodCoset_eq H (hrep (q u))
    rw [bPeriod (q u), sameCoset]
    exact (row ▸ periodCoset_trace hz F u).symm
  let powEquiv := primitiveAutEquiv hz
  have degreeH : Nat.card H = finrank F K := by
    let f : (K ≃ₐ[F] K) ≃* H :=
      F.fixingSubgroupEquiv.symm.trans (powEquiv.subgroupMap F.fixingSubgroup)
    rw [← Nat.card_congr f.toEquiv, IsGalois.card_aut_eq_finrank]
  have ncard : Fintype.card Q = finrank ℚ F := by
    have a := Nat.card_congr powEquiv.toEquiv
    rw [IsGalois.card_aut_eq_finrank, Subgroup.card_eq_card_quotient_mul_card_subgroup H, degreeH,
      Nat.card_eq_fintype_card (α := Q), ← finrank_mul_finrank ℚ F K] at a
    exact Nat.eq_of_mul_eq_mul_right (finrank_pos (R := F) (M := K)) a.symm
  let B := basisOfTopLeSpanOfCardEqFinrank b span ncard
  let e := Fintype.equivFin Q
  let θ := B.reindex e
  let A (i : Fin (Fintype.card Q)) := periodCoset H (rep (e.symm i))
  refine ⟨_, θ, A, ⟨⟨H, fun i => ⟨_, mem_periodCoset H _⟩⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro a nz
    let u := Units.mk0 a nz
    have choice : q (rep (e.symm (e (q u)))) = q u := (hrep _).trans (e.symm_apply_apply _)
    refine ⟨e (q u), (mem_periodCoset_units H _ u).2 choice, ?_⟩
    intro j hj
    have eq := (mem_periodCoset_units H (rep (e.symm j)) u).1 hj
    change q (rep (e.symm j)) = q u at eq
    rw [hrep] at eq
    exact e.symm.injective (eq.trans (e.symm_apply_apply _).symm)
  · exact fun i => periodCoset_neg H (neg_mem_fixingExponents hz F realField) _
  · intro i
    simpa only [θ, Basis.reindex_apply, B, coe_basisOfTopLeSpanOfCardEqFinrank] using bPeriod (e.symm i)

  · exact fun i => (periodCoset_card H (rep (e.symm i))).trans degreeH

theorem exists_periodPresentation (hz : IsPrimitiveRoot ζ p) (F : IntermediateField ℚ K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v) :
    ∃ n : ℕ, ∃ θ : Basis (Fin n) ℚ F, ∃ A : Fin n → Finset (ZMod p),
      IsPeriodPresentation ζ F θ A := by
  obtain ⟨n, θ, A, pres, _⟩ := exists_periodPresentation_with_sizes hz F realField
  exact ⟨n, θ, A, pres⟩

end PrimeFiltration
