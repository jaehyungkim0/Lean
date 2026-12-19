import SubexponentialFiltration.LiftedIdealBasis
import PrimeFiltration.PeriodResidueBasis

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

/-- The generators that survive at depth one remain a basis after
reduction modulo each power of the split prime. -/
theorem isResidueBasis_primePower_pi {F : Type} [Field F] [NumberField F]
    {δ : ℕ} (p : Ideal (𝓞 F)) [p.IsMaximal] (e : ℕ)
    (I : Fin δ → FractionalIdealOf F) (nz : ∀ i, I i ≠ 0) (x : Fin δ → F)
    (hx : ∀ i, x i ∈ I i) (survives : ∀ i, x i ∉ p • (I i : Submodule (𝓞 F) F)) :
    IsResidueBasis (p^e) (directSumOfIdeals I) fun i => Pi.single i (x i) := by
  let q := p^e
  let a (i : Fin δ) : Submodule (𝓞 F) F := I i
  let U := Submodule.pi Set.univ a
  change IsResidueBasis q U _
  have single {N : Fin δ → Submodule (𝓞 F) F} {i y} (hy : y ∈ N i) : Pi.single i y ∈ Submodule.pi Set.univ N :=
    fun j _ => by rcases eq_or_ne j i with rfl | h <;> simp [*]
  have smul {y : Fin δ → F} : y ∈ q • U ↔ ∀ i, y i ∈ q • a i := by
    refine ⟨fun hy i => Submodule.smul_induction_on hy (fun r hr u hu => Submodule.smul_mem_smul hr (hu i trivial))
      fun _ _ => add_mem, fun hy => Finset.univ_sum_single y ▸ sum_mem fun i _ => ?_⟩
    exact Submodule.smul_induction_on (p := fun z => Pi.single i z ∈ q • U) (hy i)
      (fun r hr u hu => Pi.single_smul' i r u ▸ Submodule.smul_mem_smul hr (single hu))
      fun _ _ h h' => by rw [Pi.single_add]; exact add_mem h h'
  have sum (r : Fin δ → 𝓞 F) : ∑ i, Ideal.Quotient.mk q (r i) •
      (Submodule.Quotient.mk ⟨_, single (hx i)⟩ : Residue q U) =
      Submodule.Quotient.mk ⟨fun i => r i • x i, fun i _ => (a i).smul_mem _ (hx i)⟩ := by
    change ∑ i, Submodule.mkQ _ (r i • _) = Submodule.mkQ _ _
    rw [← map_sum]
    exact congrArg _ (Subtype.ext (funext fun j => by simp [Pi.single_apply]))
  have data i := fractionalIdeal_lifted_generator p (I i) (nz i) (hx i) (survives i) e
  refine ⟨fun i => single (hx i), Fintype.linearIndependent_iff.2 fun g hg i => ?_, top_unique fun y _ => ?_⟩
  · choose r hr using fun i => Ideal.Quotient.mk_surjective (g i)
    obtain rfl := funext hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact ((data i).2 _).mp (smul.1 (Residue.mk_eq_zero.1 ((sum r).symm.trans hg)) i)
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have h (i : Fin δ) : ∃ r : 𝓞 F, r • x i - y.1 i ∈ q • a i := by
      have hy : y.1 i ∈ a i := y.2 i trivial
      have eq := (data i).1
      change a i = Submodule.span (𝓞 F) {x i} ⊔ q • a i at eq
      rw [eq] at hy
      obtain ⟨b,hb,c,hc,e⟩ := Submodule.mem_sup.mp hy
      obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hb
      exact ⟨r,by rw [← e,sub_add_cancel_left]; exact (q • a i).neg_mem hc⟩
    choose r hr using h
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, (sum r).trans ((Submodule.Quotient.eq _).2 ?_)⟩
    exact (Submodule.mem_smul_top_iff _ _ _).2 (smul.2 hr)

theorem writtenResidueBasis_primePower {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} (p : Ideal (𝓞 F)) [p.IsMaximal]
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (Q : Submodule ℤ (Fin δ → Fin n → ℚ))
    (rowmap : Q.map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      (p • U.lat.carrierModule).restrictScalars ℤ) (e : ℕ) :
    IsResidueBasis (p^e) U.lat.carrierModule fun i =>
      periodReadTableau θ (Equiv.refl _) (writtenResidueBasisFromLattice Q x i) := by
  classical
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let b i := read (writtenResidueBasisFromLattice Q x i)
  let a (i : Fin δ) := b i i
  have axis (i : Fin δ) : b i = Pi.single i (a i) := by
    let rows (j : Fin n) := periodParentRows x (finProdFinEquiv (i,j))
    let chosen := (List.ofFn rows).find? fun row => decide (row ∉ Q)
    have eq : b i = read (chosen.getD 0) := rfl
    cases h : chosen with
    | none =>
      rw [eq,h]
      change read 0 = Pi.single i _
      have a0 : a i = 0 := by
        change b i i = 0
        rw [eq,h]
        change read 0 i = 0
        rw [map_zero]
        rfl
      rw [a0,map_zero,Pi.single_zero]
    | some row =>
      have mr := List.mem_of_find?_eq_some (show (List.ofFn rows).find? _ = some row from h)
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mr
      have dec : b i = Pi.single i (idealVector θ x i j) := by
        rw [eq,h]
        change read (rows j) = _
        ext l
        by_cases e : l = i
        · subst l
          simp [read,rows,periodParentRows,periodReadTableau,idealVector]
        · simp [read,rows,periodParentRows,periodReadTableau,e]
      have eqA : a i = idealVector θ x i j := by
        change b i i = _
        rw [dec,Pi.single_eq_same]
      rw [eqA,dec]
  have base := writtenResidueBasisFromLattice_spec p x U hx Q rowmap
  have bm (i : Fin δ) : b i ∈ U.lat.carrierModule := base.mem i
  have good (i : Fin δ) : a i ∈ U.ideal i := mem_directSumOfIdeals.mp (bm i) i
  have one (i : Fin δ) : a i ∉ p • (U.ideal i : Submodule (𝓞 F) F) := by
    intro h
    have image : Pi.single i (a i) ∈ p • U.lat.carrierModule := by
      refine Submodule.smul_induction_on (p := fun t => Pi.single i t ∈ p • U.lat.carrierModule) h
        (fun r hr t ht => ?_) (fun v w hv hw => by rw [Pi.single_add]; exact Submodule.add_mem _ hv hw)
      rw [Pi.single_smul' i r t]
      exact Submodule.smul_mem_smul hr (single_mem_directSumOfIdeals ht)
    have zero : (Submodule.Quotient.mk ⟨b i,bm i⟩ : Residue p U.lat.carrierModule) = 0 :=
      Residue.mk_eq_zero.mpr (by change b i ∈ _; rw [axis]; exact image)
    exact base.linearIndependent.ne_zero i zero
  change IsResidueBasis (p^e) U.lat.carrierModule b
  rw [show b = fun i => Pi.single i (a i) from funext axis]
  exact isResidueBasis_primePower_pi p e U.ideal U.ne a good one

end SubexponentialFiltration
