import PrimeFiltration.PrimePowerTowerCells
import PrimeFiltration.PeriodEmbeddingLabels

namespace PrimeFiltration

open QL Module NumberField Finset OneField

/-- Choose the least residue in each unit coset of the power subgroup.
These labels depend on the degree and ambient conductor. -/
def primePowerPlaceLabels (m d : ℕ) : Finset ℕ :=
  ((Finset.range m).filter (fun x => x.Coprime m)).filter
    (fun x => ∀ y ∈ primePowerTameCell m d x, x ≤ y)

theorem primePowerPlaceLabels_poly {Γ : Ctx} {m d : Γ.ι → ℕ}
    (hm : PolyU Γ m) (hd : PolyU Γ d) :
    Poly Γ fun i => primePowerPlaceLabels (m i) (d i) := by
  let S i := (Finset.range (m i)).filter (fun x => x.Coprime (m i))
  let Δ := Γ.ext (fun _ => ℕ) fun i x => x ∈ S i
  let C (q : Δ.ι) := primePowerTameCell (m q.1) (d q.1) q.2.1
  have hC : Poly Δ C := primePowerTameCell_poly hm.weaken hd.weaken Poly.var
  have cmp : Poly (Δ.ext (fun _ => ℕ) fun q y => y ∈ C q) fun q => q.1.2.1 ≤ q.2.1 :=
    Poly.var.weaken.nat_le Poly.var
  have hS : Poly Γ S := (Poly.finset_range hm).finset_filter (Poly.var.nat_coprime hm.toPoly.weaken)
  exact hS.finset_filter (Poly.finset_forall (s := C) (P := fun q y => q.2.1 ≤ y) hC cmp)

private theorem primePowerUnitCoset_choose {m : ℕ} [NeZero m] (d : ℕ) (u : (ZMod m)ˣ) :
    ∃ v : (ZMod m)ˣ, (v : ZMod m).val ∈ primePowerPlaceLabels m d ∧
      v*u⁻¹ ∈ primePowerSubgroup m d := by
  classical
  let H := primePowerSubgroup m d
  let C := primePowerTameCell m d (u : ZMod m).val
  have nonempty : C.Nonempty := by
    refine ⟨(u : ZMod m).val, (primePowerTameCell_spec d (u : ZMod m) _).2 ?_⟩
    exact ⟨1, by simp⟩
  let a := C.min' nonempty
  have ha : a ∈ C := C.min'_mem nonempty
  obtain ⟨g, hg⟩ := (primePowerTameCell_spec d (u : ZMod m) a).1 ha
  let v := g.1*u
  have value : (v : ZMod m).val = a := hg
  have reduced : v*u⁻¹ ∈ H := by
    change (g.1*u)*u⁻¹ ∈ H
    rw [mul_assoc, mul_inv_cancel, mul_one]
    exact g.2
  refine ⟨v, ?_, reduced⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨
    Finset.mem_range.2 (ZMod.val_lt _), ZMod.val_coe_unit_coprime v⟩, ?_⟩
  intro b hb
  rw [value]
  apply C.min'_le
  obtain ⟨z, hz⟩ := (primePowerTameCell_spec d (v : ZMod m) b).1 hb
  exact (primePowerTameCell_spec d (u : ZMod m) b).2
    ⟨z*g, by simpa only [Subgroup.coe_mul, Units.val_mul, v, mul_assoc] using hz⟩

private theorem primePowerUnitCoset_unique {m : ℕ} [NeZero m] {d : ℕ}
    (u v : (ZMod m)ˣ) (hu : (u : ZMod m).val ∈ primePowerPlaceLabels m d)
    (hv : (v : ZMod m).val ∈ primePowerPlaceLabels m d)
    (same : u*v⁻¹ ∈ primePowerSubgroup m d) : u = v := by
  have uv : (u : ZMod m).val ∈ primePowerTameCell m d (v : ZMod m).val :=
    (primePowerTameCell_spec d (v : ZMod m) _).2 ⟨⟨u*v⁻¹,same⟩, by
      change (((u*v⁻¹)*v : (ZMod m)ˣ) : ZMod m).val = _
      rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  have flip : v*u⁻¹ ∈ primePowerSubgroup m d := by
    simpa only [mul_inv_rev, inv_inv] using (primePowerSubgroup m d).inv_mem same
  have vu : (v : ZMod m).val ∈ primePowerTameCell m d (u : ZMod m).val :=
    (primePowerTameCell_spec d (u : ZMod m) _).2 ⟨⟨v*u⁻¹,flip⟩, by
      change (((v*u⁻¹)*u : (ZMod m)ˣ) : ZMod m).val = _
      rw [mul_assoc, inv_mul_cancel, mul_one]⟩
  exact Units.ext (ZMod.val_injective _ (le_antisymm ((Finset.mem_filter.1 hu).2 _ vu)
    ((Finset.mem_filter.1 hv).2 _ uv)))

/-- The cosine table uses the computed coset labels in their natural order. -/
noncomputable def primePowerPlaceValues (m k n : ℕ) (cells : List (List ℕ)) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => cosineCell m k (((primePowerPlaceLabels m n).sort (· ≤ ·)).getD i.val 0)
    (readPeriodCells n cells j)

theorem primePowerPlaceValues_poly {Γ : Ctx} {m k n : Γ.ι → ℕ} {cells : Γ.ι → List (List ℕ)}
    (hm : PolyU Γ m) (hk : PolyU Γ k) (hn : PolyU Γ n) (hc : Poly Γ cells) :
    Poly Γ fun i => primePowerPlaceValues (m i) (k i) (n i) (cells i) := by
  let e := PolyEnum.fin hn
  have order : Poly (Γ.all fun _ => ℕ × ℕ) fun u => u.2.1.1 ≤ u.2.1.2 :=
    Poly.var.fst.nat_le Poly.var.snd
  have labels := (primePowerPlaceLabels_poly hm hn).finset_sort (r := fun _ a b => a ≤ b) order
  have cs := readPeriodCells_poly hn hc
  apply Poly.lam e
  apply Poly.lam e.weaken
  simp only [primePowerPlaceValues, Matrix.of_apply]
  apply cosineCell_poly hm.toPoly.weaken.weaken hk.weaken.weaken
  · poly
  · exact cs.weaken.weaken.app Poly.var

private noncomputable def primePowerLabelUnit {m d : ℕ} (q : primePowerPlaceLabels m d) :
    (ZMod m)ˣ :=
  ZMod.unitOfCoprime q.1 (Finset.mem_filter.1 (Finset.mem_filter.1 q.2).1).2

private theorem primePowerLabelUnit_val {m d : ℕ} [NeZero m] (q : primePowerPlaceLabels m d) :
    ((primePowerLabelUnit q : (ZMod m)ˣ) : ZMod m).val = q.1 :=
  ZMod.val_natCast_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 q.2).1).1)

private theorem primePowerPlaceLabels_card {m : ℕ} [NeZero m] [IsCyclic (ZMod m)ˣ]
    {d : ℕ} (div : d ∣ m.totient) :
    (primePowerPlaceLabels m d).card = d := by
  classical
  let H := primePowerSubgroup m d
  let f (q : primePowerPlaceLabels m d) : (ZMod m)ˣ ⧸ H := QuotientGroup.mk (primePowerLabelUnit q)
  have inj : Function.Injective f := by
    intro a b heq
    apply Subtype.ext
    have mem : primePowerLabelUnit a * (primePowerLabelUnit b)⁻¹ ∈ H := by
      rw [← div_eq_mul_inv]
      exact QuotientGroup.eq_iff_div_mem.1 heq
    have h := primePowerUnitCoset_unique (primePowerLabelUnit a) (primePowerLabelUnit b)
      (primePowerLabelUnit_val a ▸ a.2) (primePowerLabelUnit_val b ▸ b.2) mem
    simpa only [primePowerLabelUnit_val] using congrArg (fun u : (ZMod m)ˣ => (u : ZMod m).val) h
  have sur : Function.Surjective f := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨v, mem, same⟩ := primePowerUnitCoset_choose d u
    let b : primePowerPlaceLabels m d := ⟨(v : ZMod m).val, mem⟩
    refine ⟨b, ?_⟩
    have eq : primePowerLabelUnit b = v := Units.ext
      (ZMod.val_injective _ (primePowerLabelUnit_val b))
    change (primePowerLabelUnit b : (ZMod m)ˣ ⧸ H) = _
    rw [eq, QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]
    exact same
  have count : (primePowerPlaceLabels m d).card = H.index := by
    change _ = Nat.card ((ZMod m)ˣ ⧸ H)
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,sur⟩), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have Hsize : Nat.card H = m.totient / d := by
    unfold H primePowerSubgroup
    rw [IsCyclic.card_powMonoidHom_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.gcd_eq_right div]
  have eq := H.index_mul_card
  rw [Hsize, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at eq
  have pos : 0 < m.totient / d := Hsize ▸ Nat.card_pos
  have dEq : H.index = d := Nat.eq_of_mul_eq_mul_right pos (eq.trans (Nat.mul_div_cancel' div).symm)
  exact count.trans dEq

private theorem primePowerExponent_re (p a t : ℕ) :
    ((Complex.exp ((↑(2 * Real.pi * ((a : ℝ) / p)) : ℂ) * Complex.I))^t).re =
      Real.cos (2 * Real.pi * (((a : ℚ) * t / p : ℚ) : ℝ)) := by
  rw [← Complex.exp_nat_mul]
  have eq : (t : ℂ) * (↑(2 * Real.pi * ((a : ℝ) / p)) * Complex.I) =
      (↑(2 * Real.pi * (((a : ℚ) * t / p : ℚ) : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [eq, Complex.exp_re]
  simp

private theorem primePowerCosineCell_error {m n : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod m)}
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (v : Place F)
    (σ : K →+* ℂ) (extension : ∀ x : F, σ (x : K) = (v x : ℂ))
    (a k : ℕ) (root : σ ζ = Complex.exp ((↑(2 * Real.pi * ((a : ℝ)/m)) : ℂ) * Complex.I))
    (j : Fin n) :
    |(cosineCell m k a ((A j).image ZMod.val) : ℝ) - v (θ j)| ≤
      ((A j).card : ℝ) * (2⁻¹ : ℝ)^k := by
  have eval := congrArg Complex.re (extension (θ j))
  rw [pres.1 j] at eval
  simp only [period, map_sum, map_pow, root, Complex.re_sum, primePowerExponent_re, Complex.ofReal_re] at eval
  rw [← eval]
  simp only [cosineCell, Rat.cast_sum]
  rw [Finset.sum_image (fun _ _ _ _ h => ZMod.val_injective m h), ← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  simpa only [Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_le_sum fun t (_ : t ∈ A j) => abs_cosQ_sub_le k ((a : ℚ) * t.val / m))

set_option maxHeartbeats 1500000 in
/-- The written embedding table approximates every place of the presented
field, in one ordering independent of the requested precision. -/
theorem primePowerPlaceValues_error {p a n : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p^(a+1)} ℚ K]
    {ζ : K} (hz : IsPrimitiveRoot ζ (p^(a+1)))
    {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod (p^(a+1)))}
    (pres : IsPrimePowerPeriodPresentation ζ F θ A) (odd : 2 < p) :
    ∃ places : Fin n ≃ Place F, ∀ k i j,
      |(primePowerPlaceValues (p^(a+1)) k n (writeCells A) i j : ℝ) - places i (θ j)| ≤
        ((A j).card : ℝ) * (2⁻¹ : ℝ)^k := by
  classical
  let m := p^(a+1)
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow p hp.out (by omega) _
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have pos : 0 < m := pow_pos hp.out.pos _
  have dn : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have div : n ∣ m.totient := by
    rw [← dn, ← IsCyclotomicExtension.Rat.finrank m K]
    exact ⟨finrank F K, (finrank_mul_finrank ℚ F K).symm⟩
  let S := primePowerPlaceLabels m n
  have hS : S.card = n := primePowerPlaceLabels_card div
  let labels := S.orderIsoOfFin hS
  let unit (i : Fin n) : (ZMod m)ˣ := primePowerLabelUnit (labels i)
  let H := primePowerSubgroup m n
  let irr := Polynomial.cyclotomic.irreducible_rat pos
  let e : Gal(K/ℚ) ≃* (ZMod m)ˣ := IsCyclotomicExtension.autEquivPow K irr
  let α (i : Fin n) := e.symm (unit i)
  have fix : F.fixingSubgroup = H.comap e.toMonoidHom := by
    have eq : IntermediateField.fixedField (H.comap e.toMonoidHom) = F := by
      change primePowerTowerField m K n = F
      rw [← dn, primePowerTowerField_eq]
    rw [← eq, IntermediateField.fixingSubgroup_fixedField]
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have prim : IsPrimitiveRoot z m := by
    simpa [z, div_eq_mul_inv] using Complex.isPrimitiveRoot_exp m (NeZero.ne m)
  let base : K →ₐ[ℚ] ℂ := (hz.powerBasis ℚ).lift z (by
    have hζ : minpoly ℚ ζ = Polynomial.cyclotomic m ℚ :=
      (hz.minpoly_eq_cyclotomic_of_irreducible irr).symm
    have hz' : minpoly ℚ z = Polynomial.cyclotomic m ℚ :=
      (prim.minpoly_eq_cyclotomic_of_irreducible irr).symm
    rw [IsPrimitiveRoot.powerBasis_gen, hζ, ← hz']
    exact minpoly.aeval ℚ _)
  have baseRoot : base ζ = z := by
    simpa only [base, IsPrimitiveRoot.powerBasis_gen] using (hz.powerBasis ℚ).lift_gen z _
  let σ (i : Fin n) : K →+* ℂ := base.toRingHom.comp (α i).toRingHom
  have real (i : Fin n) : ∃ v : Place F, (σ i).comp F.subtype = Complex.ofRealHom.comp v := by
    let w : F →+* ℂ := (σ i).comp F.subtype
    have h : ComplexEmbedding.IsReal (K := F) w :=
      InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
    exact ⟨h.embedding, RingHom.ext fun x => (h.coe_embedding_apply x).symm⟩
  choose v hv using real
  have injective : Function.Injective v := by
    intro i j same
    have point (x : F) : α i (x : K) = α j (x : K) := by
      apply base.injective
      exact (RingHom.congr_fun (hv i) x).trans (same ▸ (RingHom.congr_fun (hv j) x).symm)
    have hf : (α i)⁻¹ * α j ∈ F.fixingSubgroup := by
      apply (IntermediateField.mem_fixingSubgroup_iff F _).2
      intro x hx
      change (α i).symm (α j x) = x
      rw [← point ⟨x,hx⟩, (α i).symm_apply_apply]
    rw [fix] at hf
    have hinv : (unit i)⁻¹ * unit j ∈ H := by
      have h : e ((α i)⁻¹ * α j) ∈ H := hf
      simpa only [map_inv, map_mul, α, MulEquiv.apply_symm_apply] using h
    have h : unit i * (unit j)⁻¹ ∈ H := by
      simpa only [mul_inv_rev, inv_inv, mul_comm] using H.inv_mem hinv
    have member (i : Fin n) : (unit i : ZMod m).val ∈ primePowerPlaceLabels m n := by
      rw [primePowerLabelUnit_val]
      exact (labels i).2
    have units := primePowerUnitCoset_unique (unit i) (unit j) (member i) (member j) h
    apply labels.injective
    apply Subtype.ext
    simpa only [unit, primePowerLabelUnit_val] using congrArg (fun u : (ZMod m)ˣ => (u : ZMod m).val) units
  have count : Fintype.card (Fin n) = Fintype.card (Place F) := by
    rw [Fintype.card_fin, card_place, dn]
  let places := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).2 ⟨injective,count⟩)
  refine ⟨places, fun k i j => ?_⟩
  have phase : σ i ζ = Complex.exp
      ((↑(2*Real.pi*(((unit i : ZMod m).val : ℝ)/m)) : ℂ) * Complex.I) := by
    have exponent : α i ζ = ζ^((unit i : ZMod m).val) := by
      let ζ₀ := IsCyclotomicExtension.zeta m ℚ K
      have hζ₀ := IsCyclotomicExtension.zeta_spec m ℚ K
      obtain ⟨b, _, eq⟩ := hζ₀.eq_pow_of_pow_eq_one hz.pow_eq_one
      have onRoot := hζ₀.autToPow_spec ℚ (α i)
      change ζ₀^((e (α i) : ZMod m).val) = α i ζ₀ at onRoot
      rw [show e (α i) = unit i from e.apply_symm_apply _] at onRoot
      change ζ₀^b = ζ at eq
      rw [← eq, map_pow, ← onRoot, ← pow_mul, ← pow_mul, Nat.mul_comm b]
    change base (α i ζ) = _
    rw [exponent, map_pow, baseRoot]
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have label : ((primePowerPlaceLabels m n).sort (· ≤ ·)).getD i.val 0 = (unit i : ZMod m).val := by
    rw [primePowerLabelUnit_val]
    rw [Finset.coe_orderIsoOfFin_apply, Finset.orderEmbOfFin_apply]
    change (S.sort (· ≤ ·)).getD i.val 0 = (S.sort (· ≤ ·))[i.val]'(by simp [hS, i.isLt])
    exact List.getD_eq_getElem _ _ _
  change |(cosineCell m k (((primePowerPlaceLabels m n).sort (· ≤ ·)).getD i.val 0)
    (readPeriodCells n (writeCells A) j) : ℝ) - places i (θ j)| ≤ _
  rw [label, readPeriodCells_write]
  exact primePowerCosineCell_error pres (places i) (σ i) (RingHom.congr_fun (hv i))
    _ k phase j

end PrimeFiltration
