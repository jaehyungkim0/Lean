import PrimeFiltration.SmoothTotientHermitianChain
import PrimeFiltration.SmoothTotientDescent
import PrimeFiltration.SmoothTotientBound

namespace PrimeFiltration

open NumberField Module Polynomial Algebra

/-- A cyclotomic ambient field embeds into one whose conductor is any multiple
of the original conductor. -/
theorem cyclotomic_embed_of_dvd {m n : ℕ} [NeZero m] [NeZero n] (dvd : m ∣ n)
    (K Ω : Type) [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    [Field Ω] [NumberField Ω] [IsCyclotomicExtension {n} ℚ Ω] :
    Nonempty (K →ₐ[ℚ] Ω) := by
  obtain ⟨z, hz⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (A := ℚ) (B := Ω)
    (Set.mem_singleton n) (NeZero.ne n)
  obtain ⟨d, hd⟩ := dvd
  have dpos : d ≠ 0 := by intro h; exact NeZero.ne n (by simp [hd,h])
  have hm : IsPrimitiveRoot (z^d) m := by
    have h := hz.pow_of_dvd dpos (hd ▸ dvd_mul_left d m)
    simpa [hd, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero dpos)] using h
  let S := IntermediateField.adjoin ℚ {z^d}
  let : IsCyclotomicExtension {m} ℚ S := hm.intermediateField_adjoin_isCyclotomicExtension ℚ
  exact ⟨S.val.comp (IsCyclotomicExtension.algEquiv {m} ℚ K S).toAlgHom⟩

/-- In an abelian cyclotomic ambient field containing a fourth root, adjoining
that root to any subfield produces a CM extension of degree at most two. -/
theorem cyclotomic_adjoin_fourth_root {Ω : Type} [Field Ω] [NumberField Ω]
    [IsAbelianGalois ℚ Ω] (S : IntermediateField ℚ Ω) {j : Ω} (root : IsPrimitiveRoot j 4) :
    let L := IntermediateField.adjoin S {j}
    IsCMField L ∧ finrank S L ≤ 2 ∧ ∃ i : L, i^2 = -1 ∧ (i : Ω) = j := by
  intro L
  let i : L := ⟨j, IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  have prim : IsPrimitiveRoot i 4 := IsPrimitiveRoot.of_map_of_injective
    (f := L.val.toMonoidHom) root L.val.injective
  have sq : j^2 = -1 := (show IsPrimitiveRoot (j^2) 2 from
    root.pow_of_dvd (by decide : 2 ≠ 0) (by decide : 2 ∣ 4)).eq_neg_one_of_two_right
  let : IsAbelianGalois ℚ L := IsAbelianGalois.tower_bot ℚ L Ω
  refine ⟨isCMField_of_primitive_fourth_root prim, ?_, i, L.val.injective (by simpa [i] using sq), rfl⟩
  change finrank S (IntermediateField.adjoin S {j}) ≤ 2
  rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral j)]
  let p : S[X] := X^2 + C 1
  have hp : p.natDegree = 2 := natDegree_X_pow_add_C
  have nonzero : p ≠ 0 := fun h => by simp [h] at hp
  have rootP : aeval j p = 0 := by simp [p, sq]
  exact (natDegree_le_of_dvd (minpoly.dvd S j rootP) nonzero).trans hp.le

/-- For every input subfield, the CM field used in realification is contained
in the cyclotomic field of conductor lcm(m,4). The conductor grows by at most
four and the extension of the input field has degree at most two. -/
theorem cyclotomic_hermitian_extension {m : ℕ} [NeZero m] {b : ℝ} (hb : 2 ≤ b)
    (smooth : TotientSmooth m b) {K Ω : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] [Field Ω] [NumberField Ω]
    [IsCyclotomicExtension {m.lcm 4} ℚ Ω] (F : IntermediateField ℚ K) :
    m.lcm 4 ≤ 4*m ∧ TotientSmooth (m.lcm 4) b ∧
    ∃ (S : IntermediateField ℚ Ω) (_ : F ≃ₐ[ℚ] S) (j : Ω),
      let L := IntermediateField.adjoin S {j}
      IsCMField L ∧ finrank S L ≤ 2 ∧ ∃ i : L, i^2 = -1 ∧ (i : Ω) = j := by
  have pos : 0 < m.lcm 4 := Nat.lcm_pos (NeZero.pos m) (by decide)
  let : NeZero (m.lcm 4) := ⟨pos.ne'⟩
  obtain ⟨f⟩ := cyclotomic_embed_of_dvd (Nat.dvd_lcm_left m 4) K Ω
  let : IsAbelianGalois ℚ Ω := IsCyclotomicExtension.isAbelianGalois {m.lcm 4} ℚ Ω
  let : IsCyclotomicExtension ({m.lcm 4} ∪ {4}) ℚ Ω :=
    IsCyclotomicExtension.of_union_of_dvd ℚ Ω ⟨m.lcm 4, rfl, pos.ne', Nat.dvd_lcm_right m 4⟩
  obtain ⟨j, root⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot (A := ℚ) (B := Ω)
    (S := ({m.lcm 4} ∪ {4})) (show 4 ∈ _ from Or.inr rfl) (by decide)
  refine ⟨Nat.le_of_dvd (by positivity) (Nat.lcm_dvd (dvd_mul_left m 4) (dvd_mul_right 4 m)),
    smooth.lcm_four hb, F.map f, F.equivMap f, j, cyclotomic_adjoin_fourth_root _ root⟩

/-- The real field in the reduction has the same fixed-field input format as
the original problem, including a finite list of ambient automorphism exponents. -/
theorem cmRealField_fixedFieldPresentation {m : ℕ} [NeZero m]
    {Ω L : Type} [Field Ω] [NumberField Ω] [IsCyclotomicExtension {m} ℚ Ω]
    [Field L] [NumberField L] (embedding : L →ₐ[ℚ] Ω) :
    ∃ generators : List (ZMod m)ˣ,
      IsTotallyReal (cyclotomicFixedField Ω generators) ∧
      Nonempty (maximalRealSubfield L ≃ₐ[ℚ] cyclotomicFixedField Ω generators) := by
  let f := embedding.comp (IsScalarTower.toAlgHom ℚ (maximalRealSubfield L) L)
  obtain ⟨gens, hg⟩ := exists_cyclotomicFixedField (m := m) f.fieldRange
  refine ⟨gens, ?_⟩
  rw [hg]
  exact ⟨IsTotallyReal.ofRingEquiv f.equivFieldRange.toRingEquiv, ⟨f.equivFieldRange⟩⟩

open QL in
/-- A vector in the supplied carrier lies in its canonical term exactly when its
extended block coordinates lie in the translated real term. -/
theorem cyclotomic_hermitian_filtration_descent {F L : Type} [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsCMField L] {i : L} (hi : i^2 = -1)
    {r : ℕ} (U : HermitianLattice F (Fin r) ℂ) (G : Matrix (Fin r) (Fin r) F)
    (over : ∀ w, U.metric.gram w = G.map w) (t : ℝ) {x : Fin r → F} (hx : x ∈ U.carrierModule) :
    let H := G.map (algebraMap F L)
    let certified : ∀ w, (U.extend L).metric.gram w = H.map w := fun w => over (w.below F)
    let R := cmRealLattice hi (U.extend L) H certified
    let E := maximalRealSubfield L
    (cmBlockEquiv hi).symm (atPlace (algebraMap F L) x) ∈
        (R.ge (t + (Real.log (intCovol E) / finrank ℚ E - Real.log (intCovol L) / finrank ℚ L))).1
      ↔ x ∈ (U.ge t).1 := by
  intro H certified R E
  rw [← cmRealLattice_filtration hi (U.extend L) H certified t]
  change _ ∈ cmRealModule hi ((U.extend L).ge t).1 ↔ _
  rw [mem_cmRealModule_iff]
  change (cmBlockEquiv hi) ((cmBlockEquiv hi).symm _) ∈ ((U.extend L).ge t).1 ↔ _
  rw [LinearEquiv.apply_symm_apply, HermitianLattice.ge_extend]
  exact mem_saturated_of_extend_iff L U _ hx

end PrimeFiltration
