import PrimeFiltration.PrimePowerModification
import PrimeFiltration.PeriodModifications
import PrimeFiltration.PeriodResidueBasisCost

namespace PrimeFiltration

open QL QL.P01 OneField Matrix Module NumberField
open scoped nonZeroDivisors

/-- The integer group of the residue-prime multiple of the input module. -/
noncomputable def tableWrittenResidueLattice {n δ : ℕ} (rows : (Fin n ⊕ Unit) → Fin n → ℤ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ) :
    Submodule ℤ (Fin δ → Fin n → ℚ) :=
  Submodule.span ℤ (Set.range fun a : (Fin n ⊕ Unit) × Fin (δ*n) =>
    fun j => periodProduct T (fun k => rows a.1 k)
      (periodParentRows x a.2 j))

set_option maxHeartbeats 2400000 in
theorem tableWrittenResidueLattice_map {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (q : Ideal (𝓞 F)) (rows : (Fin n ⊕ Unit) → Fin n → ℤ)
    (span : Submodule.span ℤ (Set.range fun i => θ.equivFun.symm (fun k => (rows i k : ℚ))) =
      NumberFields.grp (q : FractionalIdealOf F))
    {x : WrittenLattice n δ} {U : HermitianLattice F (Fin δ)} (hx : IsEncodingOf θ x U) :
    (tableWrittenResidueLattice rows T x).map
      (periodReadTableau θ (Equiv.refl (Fin δ))) = (q • U.carrierModule).restrictScalars ℤ := by
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let qrow (a : Fin n ⊕ Unit) := θ.equivFun.symm (fun k => (rows a k : ℚ))
  let brow (a : Fin (δ*n)) := read (periodParentRows x a)
  have b : Submodule.span ℤ (Set.range brow) = U.carrierModule.restrictScalars ℤ := by
    have e : writtenLatticeCarrier x = Submodule.span ℤ (Set.range (periodParentRows x)) := by
      unfold writtenLatticeCarrier
      refine congrArg (Submodule.span ℤ) ?_
      ext z
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨finProdFinEquiv j, by simp [periodParentRows]⟩
      · rintro ⟨j,rfl⟩
        exact ⟨finProdFinEquiv.symm j, rfl⟩
    have t := writtenLatticeCarrier_map θ (Equiv.refl _) x U hx.2.1
    rw [e, Submodule.map_span, ← Set.range_comp] at t
    exact t
  let Q := (q : FractionalIdealOf F)
  have qrows : Submodule.span ℤ (Set.range qrow) = NumberFields.grp Q :=
    span
  have base : Submodule.span ℤ (Set.range fun a : (Fin n ⊕ Unit) × Fin (δ*n) => qrow a.1 • brow a.2) =
      ((Q : Submodule (𝓞 F) F) • U.carrierModule).restrictScalars ℤ :=
    span_smul_eq qrows (span_eq_of_span_int b)
  have eq : ((Q : Submodule (𝓞 F) F) • U.carrierModule) = q • U.carrierModule := by
    have frac : (Q : Submodule (𝓞 F) F) = Submodule.map (Algebra.linearMap (𝓞 F) F) (q : Submodule (𝓞 F) (𝓞 F)) := by
      ext v
      exact FractionalIdeal.mem_coeIdeal (S := (𝓞 F)⁰)
    rw [frac]
    apply le_antisymm
    · intro z hz
      refine Submodule.smul_induction_on (p := fun y => y ∈ q • U.carrierModule) hz ?_ (fun _ _ => Submodule.add_mem _)
      intro a ha v hv
      obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.1 ha
      exact Submodule.smul_mem_smul hw hv
    · intro z hz
      refine Submodule.smul_induction_on
        (p := fun y => y ∈ (Submodule.map (Algebra.linearMap (𝓞 F) F)
          (q : Submodule (𝓞 F) (𝓞 F))) • U.carrierModule) hz ?_ (fun _ _ => Submodule.add_mem _)
      intro a ha v hv
      exact Submodule.smul_mem_smul (Submodule.mem_map.2 ⟨a,ha,rfl⟩) hv
  rw [eq] at base
  unfold tableWrittenResidueLattice
  rw [Submodule.map_span, ← Set.range_comp, ← base]
  apply congrArg (Submodule.span ℤ)
  apply congrArg Set.range
  funext a j
  exact decode_periodProduct_of_table hT _ _

theorem tableWrittenResidueLattice_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {rows : ∀ i, (Fin (n i) ⊕ Unit) → Fin (n i) → ℤ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hrows : Poly Γ rows) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => tableWrittenResidueLattice (rows i) (T i) (x i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hδ
  let ei := (en.sum (PolyEnum.const (ι := Unit))).prod (PolyEnum.fin (hδ.un_mul hn))
  let Δ := Γ.all fun i => (Fin (n i) ⊕ Unit) × Fin (δ i * n i)
  have pair : Poly Δ fun u => u.2.1 := Poly.var
  have left := hrows.weaken.app pair.fst
  have right := (periodParentRows_poly hn hδ hx).weaken.app pair.snd
  have products : Poly Δ fun u j => periodProduct (T u.1)
      (fun k => (rows u.1 u.2.1.1 k : ℚ)) (periodParentRows (x u.1) u.2.1.2 j) := by
    apply Poly.lam er.weaken
    exact periodProduct_poly hT.weaken.weaken
      (Poly.lam en.weaken.weaken ((left.weaken.weaken.app Poly.var).rat_intCast))
      (right.weaken.app Poly.var)
  have zero : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) :=
    Poly.fun_const er (Poly.fun_const en (Poly.const (0 : ℚ)))
  exact Poly.zspan_range zero (Poly.lam ei products)

/-- The written module obtained by lifting a residue-subspace matrix. -/
noncomputable def tableWrittenModification {p n δ : ℕ} (Q : Submodule ℤ (Fin δ → Fin n → ℚ))
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) : Submodule ℤ (Fin δ → Fin n → ℚ) :=
  let basis := writtenResidueBasisFromLattice Q x
  let lift := periodResidueRows basis M
  Submodule.span ℤ (Set.range fun a : Fin n × Fin δ =>
    fun j => periodProduct T (Pi.single a.1 1) (lift a.2 j)) ⊔ Q

set_option maxHeartbeats 2200000 in
/-- Each written matrix encodes the carrier of the corresponding
intrinsic elementary modification. -/
theorem tableWrittenModification_map {p n δ : ℕ} [NeZero p]
    {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (q : Ideal (𝓞 F)) [q.IsMaximal] (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (Q : Submodule ℤ (Fin δ → Fin n → ℚ))
    (rowmap : Q.map (periodReadTableau θ (Equiv.refl (Fin δ))) = (q • U.lat.carrierModule).restrictScalars ℤ)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) :
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    let basis := writtenResidueBasisFromLattice Q x
    let S := periodRowSubspace q U.lat.carrierModule (fun i => read (basis i)) M
    (tableWrittenModification Q T x M).map read =
      (Residue.preimage q U.lat.carrierModule S).restrictScalars ℤ := by
  classical
  intro read basis S
  let b i := read (basis i)
  let sb := writtenResidueBasisFromLattice_spec q x U hx Q rowmap
  let lift := periodResidueRows basis M
  have R (i : Fin δ) : read (lift i) = periodResidueRows b M i := by
    simp only [lift, periodResidueRows, map_sum, map_nsmul, b]
  have one : Submodule.span ℤ (Set.range θ) =
      (1 : Submodule (𝓞 F) F).restrictScalars ℤ := by
    let incl := (Algebra.linearMap (𝓞 F) F).restrictScalars ℤ
    have eq : (⇑θ : Fin n → F) = incl ∘ B := funext (fun i => (hB i).symm)
    rw [eq, Set.range_comp, ← Submodule.map_span, B.span_eq]
    ext z
    simp only [Submodule.mem_map, Submodule.mem_top, true_and, Submodule.restrictScalars_mem,
      Submodule.mem_one]
    rfl
  have product : Submodule.span ℤ (Set.range fun a : Fin n × Fin δ =>
      θ a.1 • (periodResidueRows b M a.2)) =
      (Submodule.span (𝓞 F) (Set.range (periodResidueRows b M))).restrictScalars ℤ :=
    span_smul_eq_of_one one rfl
  have w : ((Submodule.span ℤ (Set.range fun a : Fin n × Fin δ =>
      fun j => periodProduct T (Pi.single a.1 1) (lift a.2 j))).map read) =
      (Submodule.span (𝓞 F) (Set.range (periodResidueRows b M))).restrictScalars ℤ := by
    rw [Submodule.map_span, ← Set.range_comp, ← product]
    apply congrArg (Submodule.span ℤ)
    apply congrArg Set.range
    funext a j
    have dst := decode_periodProduct_of_table hT (Pi.single a.1 1) (lift a.2 j)
    rw [Basis.equivFun_symm_single] at dst
    rw [← R]
    exact dst
  change (Submodule.span ℤ (Set.range fun a : Fin n × Fin δ =>
    fun j => periodProduct T (Pi.single a.1 1) (lift a.2 j)) ⊔ Q).map read = _
  rw [Submodule.map_sup, w, rowmap]
  rw [show S = periodRowSubspace q U.lat.carrierModule b M from rfl,
    preimage_periodRowSubspace sb.mem, Submodule.restrictScalars_sup]

theorem tableWrittenModification_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {Q : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {M : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))}
    (hn : PolyU Γ n)
    (hδ : PolyU Γ δ) (hQ : Poly Γ Q) (fgQ : ∀ i, (Q i).FG) (hT : Poly Γ T) (hx : Poly Γ x) (hM : Poly Γ M) :
    Poly Γ fun i => tableWrittenModification (Q i) (T i) (x i) (M i) := by
  classical
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  let basis i := writtenResidueBasisFromLattice (Q i) (x i)
  let lift i := periodResidueRows (basis i) (M i)
  have hb : Poly Γ basis := writtenResidueBasisFromLattice_poly hn hδ hx hQ fgQ
  have hl : Poly Γ lift := by
    apply Poly.lam ed
    apply Poly.lam ed.weaken
    apply Poly.lam en.weaken.weaken
    let B := ((Γ.all fun i => Fin (δ i)).all fun u => Fin (δ u.1)).all
      fun u => Fin (n u.1.1)
    let term (u : B.ι) (a : Fin (δ u.1.1.1)) : ℚ :=
      (M u.1.1.1 u.1.1.2.1 a).val * basis u.1.1.1 a u.1.2.1 u.2.1
    refine (Poly.finset_sum (f := term) (Poly.const (1 : ℚ))
      (Poly.finset_univ ed.weaken.weaken.weaken) ?_).congr ?_
    · let E := B.ext (fun u => Fin (δ u.1.1.1)) fun _ a => a ∈ Finset.univ
      have coef : Poly E fun u => ((M u.1.1.1.1 u.1.1.1.2.1 u.2.1).val : ℚ) := by
        let A := Γ.all fun i => Fin (δ i)
        have index : Poly A fun u => u.2.1 := Poly.var
        have row : Poly A fun u => M u.1 u.2.1 :=
          Poly.matrix_app (Γ := A) hM.weaken index
        have entry : Poly E fun u => M u.1.1.1.1 u.1.1.1.2.1 u.2.1 :=
          row.weaken.weaken.weaken.app Poly.var
        exact entry.zmod_val.rat_natCast
      have point : Poly E fun u => basis u.1.1.1.1 u.2.1 u.1.1.2.1 u.1.2.1 :=
        ((hb.weaken.weaken.weaken.weaken.app Poly.var).app Poly.var.weaken.weaken).app Poly.var.weaken
      exact coef.rat_mul point
    · intro u
      simp [term, lift, periodResidueRows, mul_comm]
  let J := Γ.all fun i => Fin (n i) × Fin (δ i)
  have j : Poly J fun u => u.2.1 := Poly.var
  have one : Poly J fun u => (Pi.single u.2.1.1 (1 : ℚ) : Fin (n u.1) → ℚ) :=
    Poly.pi_single en.weaken j.fst (Poly.const 1) (Poly.const 0)
  have rows : Poly J fun u v => periodProduct (T u.1) (Pi.single u.2.1.1 1) (lift u.1 u.2.1.2 v) := by
    apply Poly.lam ed.weaken
    exact periodProduct_poly hT.weaken.weaken one.weaken
      ((hl.weaken.app j.snd).weaken.app Poly.var)
  have zero : Poly Γ fun i => (0 : Fin (δ i) → Fin (n i) → ℚ) :=
    Poly.fun_const ed (Poly.fun_const en (Poly.const (0 : ℚ)))
  exact (Poly.zspan_range zero (Poly.lam (en.prod ed) rows)).zsup
    hQ
    (fun _ => Submodule.fg_span (Set.finite_range _)) fgQ

end PrimeFiltration
