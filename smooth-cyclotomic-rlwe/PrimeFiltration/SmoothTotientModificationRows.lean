import PrimeFiltration.SmoothTotientSplitIdeal
import PrimeFiltration.TableModificationCarrier

namespace PrimeFiltration

open QL Module NumberField Matrix OneField

/-- Choose the residue root and form the kernel generators from integral ambient coordinates. -/
noncomputable def smoothModificationRows {n N : ℕ} (m : ℕ) [NeZero m]
    (one : Fin n → ℤ) (C : Matrix (Fin N) (Fin n) ℤ) : (Fin n ⊕ Unit) → Fin n → ℤ :=
  let p := leastCyclotomicSplitPrime m
  let a := (splitRootSearch m p).getD 0
  let rows := splitIdealRows p one (fun j => (writtenResidueEval p a (List.ofFn (C.col j))).val)
  Sum.elim rows.2 (fun _ => rows.1)

theorem smoothModificationRows_poly {Γ : Ctx} {m n N : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {one : ∀ i, Fin (n i) → ℤ} {C : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℤ}
    (hm : PolyU Γ m) (large : ∀ i, 2 ≤ m i) (hn : PolyU Γ n) (hN : PolyU Γ N)
    (hOne : Poly Γ one) (hC : Poly Γ C) : Poly Γ fun i => smoothModificationRows (m i) (one i) (C i) := by
  let en := PolyEnum.fin hn
  let eN := PolyEnum.fin hN
  have hp := cyclotomic_splitPrime_poly hm large
  let inst : ∀ i : Γ.ι, NeZero (leastCyclotomicSplitPrime (m i)) :=
    fun i => ⟨(leastCyclotomicSplitPrime_spec (m i)).1.ne_zero⟩
  have ha := (cyclotomic_splitRoot_poly hm large).option_getD (QL.Poly.const 0)
  have coeff : Poly (Γ.all fun i => Fin (n i)) fun u => List.ofFn ((C u.1).col u.2.1) := by
    apply Poly.ofFn_fun
    apply Poly.lam eN.weaken
    exact (hC.weaken.weaken.app Poly.var).app Poly.var.weaken
  have res : Poly Γ fun i j =>
      (writtenResidueEval (leastCyclotomicSplitPrime (m i))
        ((splitRootSearch (m i) (leastCyclotomicSplitPrime (m i))).getD 0) (List.ofFn ((C i).col j))).val := by
    apply Poly.lam en
    exact (writtenResidueEval_poly hp.weaken ha.weaken coeff).zmod_val
  let rows := splitIdealRows_poly hp hOne res
  apply Poly.lam (en.sum (PolyEnum.const (ι := Unit)))
  let E := Γ.all fun i => Fin (n i) ⊕ Unit
  exact (Poly.sumCases
    (f := fun (u : E.ι) j => (splitIdealRows (leastCyclotomicSplitPrime (m u.1)) (one u.1)
      (fun k => (writtenResidueEval (leastCyclotomicSplitPrime (m u.1))
        ((splitRootSearch (m u.1) (leastCyclotomicSplitPrime (m u.1))).getD 0) (List.ofFn ((C u.1).col k))).val)).2 j)
    (g := fun (u : E.ι) _ => (splitIdealRows (leastCyclotomicSplitPrime (m u.1)) (one u.1)
      (fun k => (writtenResidueEval (leastCyclotomicSplitPrime (m u.1))
        ((splitRootSearch (m u.1) (leastCyclotomicSplitPrime (m u.1))).getD 0) (List.ofFn ((C u.1).col k))).val)).1)
    Poly.var ((rows.snd.weaken.weaken).app Poly.var) rows.fst.weaken.weaken).congr
    fun ⟨_,⟨j,_⟩⟩ => by cases j <;> rfl

theorem smoothModificationRows_span {m n : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ m) {F : Type} [Field F] [NumberField F] (embed : F →ₐ[ℚ] K) (b : Basis (Fin n) ℤ (𝓞 F))
    (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin n) ℤ)
    (cols : ∀ j, ∑ i, (C i j : K) * ζ^i.val = embed (b j : F)) :
    let p := leastCyclotomicSplitPrime m
    let rows := smoothModificationRows m (b.equivFun 1) C
    let θ := b.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    ∃ f : 𝓞 F →+* ZMod p, Function.Surjective f ∧
      Submodule.span ℤ (Set.range fun i => θ.equivFun.symm (fun k => (rows i k : ℚ))) =
        NumberFields.grp ((RingHom.ker f : Ideal (𝓞 F)) : FractionalIdealOf F) := by
  classical
  intro p rows θ
  have spec : p.Prime ∧ m ∣ p - 1 := leastCyclotomicSplitPrime_spec m
  obtain ⟨prime, split⟩ := spec
  let : Fact p.Prime := ⟨prime⟩
  let a := (splitRootSearch m p).getD 0
  obtain ⟨a₀, _, found, root₀⟩ := splitRootSearch_spec split
  have primitive : IsPrimitiveRoot (a : ZMod p) m := by simpa [a, found] using root₀
  let f := (splitResidueHom root split primitive).toRingHom.comp
    (RingOfIntegers.mapRingHom embed.toRingHom)
  have res (j : Fin n) : f (b j) = writtenResidueEval p a (List.ofFn (C.col j)) := by
    rw [← writtenResidueEval_spec root split primitive]
    apply congrArg (splitResidueHom root split primitive)
    have expansion :
        (∑ i ∈ Finset.range (List.ofFn (C.col j)).length,
          ((List.ofFn (C.col j)).getD i 0 : 𝓞 K) * root.toInteger ^ i) =
        ∑ i : Fin (root.powerBasis ℚ).dim, (C i j : 𝓞 K) * root.toInteger ^ i.val := by
      rw [List.length_ofFn, ← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
      rfl
    rw [expansion]
    apply Subtype.ext
    change embed (b j : F) = (algebraMap (𝓞 K) K) (∑ i : Fin (root.powerBasis ℚ).dim,
      (C i j : 𝓞 K) * root.toInteger ^ i.val)
    simpa only [map_sum,map_mul,map_pow,map_intCast,show (algebraMap (𝓞 K) K) root.toInteger = ζ from root.coe_toInteger] using (cols j).symm
  have dec (z : Fin n → ℤ) : θ.equivFun.symm (fun j => (z j : ℚ)) = (b.equivFun.symm z : F) := by
    simp [Basis.equivFun_symm_apply, θ, Basis.localizationLocalization_apply, Algebra.smul_def]
  let incl := (Algebra.linearMap (𝓞 F) F).restrictScalars ℤ
  have mapIdeal : ((RingHom.ker f).restrictScalars ℤ).map incl =
      NumberFields.grp ((RingHom.ker f : Ideal (𝓞 F)) : FractionalIdealOf F) := by
    ext x
    exact (FractionalIdeal.mem_coeIdeal (S := nonZeroDivisors (𝓞 F))).symm
  refine ⟨f, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective x
    exact ⟨k,(map_natCast f k).trans hk⟩
  · rw [← mapIdeal, splitIdeal_span f b, Submodule.map_span]
    congr 1
    have hdec (j : Fin n ⊕ Unit) : θ.equivFun.symm (fun k => (rows j k : ℚ)) =
        (Sum.elim (fun i => incl (b i - ((f (b i)).val : 𝓞 F))) (fun _ => incl (p : 𝓞 F)) j) := by
      have eq : (fun i => (writtenResidueEval p a (List.ofFn (C.col i))).val) = fun i => (f (b i)).val :=
        funext fun i => congrArg ZMod.val (res i).symm
      have checked := splitIdealRows_correct f b
      cases j with
      | inl i =>
        rw [dec]
        change incl (b.equivFun.symm ((splitIdealRows p (b.equivFun 1)
          (fun i => (writtenResidueEval p a (List.ofFn (C.col i))).val)).2 i)) = _
        rw [eq, checked.2]
        rfl
      | inr u => exact (dec _).trans (congrArg incl checked.1)
    ext y
    constructor
    · rintro ⟨i | u, rfl⟩
      · exact ⟨_, Set.mem_insert_of_mem _ ⟨i,rfl⟩, (hdec (.inl i)).symm⟩
      · exact ⟨_, Set.mem_insert _ _, (hdec (.inr u)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      rcases hz with rfl | ⟨i,rfl⟩
      · exact ⟨.inr (),hdec (.inr ())⟩
      · exact ⟨.inl i,hdec (.inl i)⟩

end PrimeFiltration
