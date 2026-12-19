import PrimeFiltration.SmoothTotientInstanceTower
import PrimeFiltration.SmoothTotientFiltrationMachine
import PrimeFiltration.SmoothTotientHermitianQuery
import PrimeFiltration.SmoothTotientHermitianWrittenSpec

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Boot Matrix Module NumberField OneField
open scoped ENNReal

namespace SmoothTotientInstance

noncomputable def block (i : SmoothTotientInstance) : SmoothTotientInput × List (List ℤ) :=
  hermitianPreprocess i.input.1 i.input.2.1 i.rank i.input.2.2.2.1 i.input.2.2.2.2

noncomputable abbrev rows (i : SmoothTotientInstance) := i.block.1.2.2.2.1.length
noncomputable abbrev ambientDegree (i : SmoothTotientInstance) := (i.origin.primitive.powerBasis ℚ).dim

noncomputable def blockCarrier (i : SmoothTotientInstance) :
    Fin i.rows → Fin (i.rank+i.rank) → Fin i.ambientDegree → ℚ :=
  readAmbientArray i.rows (i.rank+i.rank) i.ambientDegree i.block.1.2.2.2.1

noncomputable def blockGram (i : SmoothTotientInstance) :
    Matrix (Fin (i.rank+i.rank)) (Fin (i.rank+i.rank)) (Fin i.ambientDegree → ℚ) :=
  readAmbientArray (i.rank+i.rank) (i.rank+i.rank) i.ambientDegree i.block.1.2.2.2.2

abbrev count (i : SmoothTotientInstance) := i.input.2.2.2.1.length

noncomputable def realInput (i : SmoothTotientInstance) :=
  smoothRealInput (i.origin.coordinates i.stage) (i.origin.multiplication i.stage) i.blockCarrier i.blockGram

noncomputable def openRun (i : SmoothTotientInstance) :
    Alg (SamplingAndCoins ⊞ smoothTowerMachineSig i.stage) (List (List (List ℤ))) :=
  (smoothRealExact (i.origin.coordinates i.stage) (i.origin.multiplication i.stage) i.blockCarrier i.blockGram
    (smoothTowerFiltrationOpen i.origin i.stage le_rfl i.parameters)).bind fun out =>
      Alg.step [] (hermitianReadout i.count i.block.2 (out.map fun term => term.map List.ofFn))

noncomputable def closedRun (i : SmoothTotientInstance) : Alg SamplingAndCoins (List (List (List ℤ))) :=
  i.openRun.answer (smoothTowerMachineProgram.run i.stage)

theorem block_poly {Γ : Ctx} {i : Γ.ι → SmoothTotientInstance} (data : Poly Γ fun u => (i u).input) :
    Poly Γ fun u => (i u).block := by
  obtain ⟨_,_,_,_,hr⟩ := setup_poly data
  have hp := smoothTotientInput_conductor_poly data fun u => (i u).gram_width
  exact hermitianPreprocess_poly hp hr data.snd.fst data.snd.snd.snd.fst data.snd.snd.snd.snd

theorem blockCoordinates_poly {Γ : Ctx} {i : Γ.ι → SmoothTotientInstance}
    (data : Poly Γ fun u => (i u).input) :
    (PolyU Γ fun u => (i u).ambientDegree) ∧ (PolyU Γ fun u => (i u).rows) ∧
    (Poly Γ fun u => (i u).blockCarrier) ∧ (Poly Γ fun u => (i u).blockGram) ∧
    (Poly Γ fun u => (i u).origin.coordinates (i u).stage) ∧
    (Poly Γ fun u => (i u).origin.multiplication (i u).stage) := by
  obtain ⟨hp,hg,hj,hn,hr⟩ := setup_poly data
  let : ∀ u, NeZero (i u).conductor := fun _ => inferInstance
  have hN : PolyU Γ fun u => (i u).ambientDegree := (Poly.un_totient hp).congr
    fun u => congrArg UnaryNumber.mk (i u).origin.ambientDimension.symm
  have table := writtenTowerTables_poly hp hj hg
  have coords : Poly Γ fun u => (i u).origin.coordinates (i u).stage := by
    apply Poly.lam (PolyEnum.fin hN)
    apply Poly.lam (PolyEnum.fin hn.weaken)
    exact (table.fst.fst.weaken.weaken.app (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  have mult : Poly Γ fun u => (i u).origin.multiplication (i u).stage := by
    apply Poly.lam (PolyEnum.fin hn)
    apply Poly.lam (PolyEnum.fin hn.weaken)
    apply Poly.lam (PolyEnum.fin hn.weaken.weaken)
    exact ((table.fst.snd.fst.weaken.weaken.weaken.app (Poly.fin_cast Poly.var.weaken.weaken)).app
      (Poly.fin_cast Poly.var.weaken)).app (Poly.fin_cast Poly.var)
  have written := block_poly data
  have l := written.fst.snd.snd.snd.fst.un_length
  let r := hr.un_add hr
  exact ⟨hN,l,readAmbientArray_poly l r hN written.fst.snd.snd.snd.fst,
    readAmbientArray_poly r r hN written.fst.snd.snd.snd.snd,coords,mult⟩

private theorem integerBasisColumns_col_congr {n : ℕ} {xs ys : List (Fin n → ℤ)} (eq : xs = ys)
    (j : Fin ys.length) : (integerBasisColumns xs).col (j.cast (congrArg List.length eq).symm) =
      (integerBasisColumns ys).col j := by subst ys; rfl

private theorem getD_ofFn_fin {n : ℕ} {α : Type} (v : Fin n → α) (j : Fin n) (z : α) :
    (List.ofFn v).getD j.val z = v j := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]

private theorem towerOrigin_eq (x y : SmoothTowerOrigin)
    (m : x.conductor = y.conductor) (gs : x.exponents = y.exponents) : x = y := by
  cases x
  cases y
  dsimp only at m gs
  subst_vars
  rfl

private theorem towerTopField_heq {x y : SmoothTowerOrigin} (h : x = y) :
    HEq (x.field (Nat.log 2 x.conductor)) (y.field (Nat.log 2 y.conductor)) := by
  cases h
  rfl

set_option maxRecDepth 2200 in
set_option maxHeartbeats 6500000 in
theorem openRun_witness (i : SmoothTotientInstance) (cs : ℕ)
    (w : SmoothTotientWitness) (read : w.input = i.input) :
    (∀ j, Function.Injective (periodIdealPairing (i.origin.multiplication i.stage) (periodPrefixIdealRows
      (Submodule.span ℤ (Set.range fun l a => pinv (i.origin.coordinates i.stage) *ᵥ i.blockCarrier l a)) j))) ∧
    (∃ V : LatData (i.origin.field i.stage) (Fin (i.rank+i.rank)),
      IsEncodingOf (i.origin.rationalBasis i.stage) i.realInput.2 V.lat) ∧
    i.openRun.Abides ((baseAns cs).add (SmoothTowerMachineQuery.correct (j := i.stage)))
      (Sum.elim (OnInstance (periodSchedulerSamplingRank i.degree (i.rank+i.rank) (setting i.parameters).D))
        fun q => q.origin = i.origin) (IsFiltrationInBasis w.lattice w.basis) := by
  rcases i with ⟨raw,promise⟩
  change w.input = raw at read
  subst raw
  let i : SmoothTotientInstance := ⟨w.input,promise⟩
  let M := w.m.lcm 4
  let : NeZero M := ⟨(Nat.lcm_pos (NeZero.pos w.m) (by decide)).ne'⟩
  let Ω := CyclotomicField M ℚ
  let ξ := IsCyclotomicExtension.zeta M ℚ Ω
  have top : IsPrimitiveRoot ξ M := IsCyclotomicExtension.zeta_spec M ℚ Ω
  let F := cyclotomicFixedField w.K w.generators
  obtain ⟨f,hs,root,exps,field,cm,large,sz,ok,real⟩ := hermitianTowerOrigin_spec
    (Nat.dvd_lcm_left w.m 4) (Nat.dvd_lcm_right w.m 4) w.root w.generators
  let L := cyclotomicFixedField Ω hs
  let : IsCMField L := cm
  let : IsAbelianGalois ℚ Ω := IsCyclotomicExtension.isAbelianGalois {M} ℚ Ω
  have fourth : IsPrimitiveRoot (ξ^(M/4)) 4 := (cmFieldSetup_spec (Nat.dvd_lcm_left w.m 4)
    (Nat.dvd_lcm_right w.m 4) w.root top w.generators).1
  let : IsCMField Ω := isCMField_of_primitive_fourth_root fourth
  have mem (z : F) : f (z : w.K) ∈ L := by
    change f (z : w.K) ∈ cyclotomicFixedField Ω hs
    rw [field]
    change f (z : w.K) ∈ IntermediateField.adjoin (F.map f) {ξ^(M/4)}
    let a : F.map f := ⟨f z, (F.map_mem_map f).2 z.property⟩
    exact IntermediateField.adjoin.algebraMap_mem (F.map f) {ξ^(M/4)} a
  let mapF : F →ₐ[ℚ] L := (f.comp F.val).codRestrict L.toSubalgebra mem
  let : Algebra F L := mapF.toRingHom.toAlgebra
  let u : L := ⟨ξ^(M/4), by
    change ξ^(M/4) ∈ cyclotomicFixedField Ω hs
    rw [field]
    change ξ^(M/4) ∈ IntermediateField.adjoin (F.map f) {ξ^(M/4)}
    exact IntermediateField.subset_adjoin (F.map f) {ξ^(M/4)} (Set.mem_singleton _)⟩
  have hu₄ : IsPrimitiveRoot u 4 := IsPrimitiveRoot.of_map_of_injective
    (f := L.val.toMonoidHom) fourth L.val.injective
  have hu : u^2 = -1 := (show IsPrimitiveRoot (u^2) 2 from
    hu₄.pow_of_dvd (by decide : 2 ≠ 0) (by decide : 2 ∣ 4)).eq_neg_one_of_two_right
  let E := i.origin.field i.stage
  let E₀ := maximalRealSubfield L
  let e₀ := L.val.comp (IsScalarTower.toAlgHom ℚ E₀ L)
  let data := hermitianFieldData w.m M (w.generators.map fun g => g.val.val)
  have fieldsEq : i.fields = data := congrArg (hermitianFieldData w.m M) w.input_exponents
  let x₀ : SmoothTowerOrigin := ⟨M,large,data.2,sz,ok⟩
  have originEq : i.origin = x₀ := towerOrigin_eq _ _ rfl (congrArg Prod.snd fieldsEq)
  have sameTop : E = x₀.field (Nat.log 2 M) := eq_of_heq (towerTopField_heq originEq)
  have realEq : E = e₀.fieldRange := sameTop.trans real
  let embed : E₀ →ₐ[ℚ] E := e₀.codRestrict E.toSubalgebra fun z => realEq.symm ▸ ⟨z,rfl⟩
  have surj : Function.Surjective embed := by
    intro z
    have belongs (v : Ω) : v ∈ E → v ∈ e₀.fieldRange := by rw [realEq]; exact id
    have memZ := belongs z.val z.property
    obtain ⟨a,h⟩ := memZ
    exact ⟨a, Subtype.ext h⟩
  let transport := AlgEquiv.ofBijective embed ⟨embed.injective,surj⟩
  have commute (a : maximalRealSubfield L) : E.val (transport a) = L.val (a:L) := rfl
  let G := w.gram.map (algebraMap F L)
  have gramOver (v) : (w.lattice.extend L).metric.gram v = G.map v := w.gram_over (v.below F)
  let : w.lattice.Full := ⟨Submodule.eq_top_of_finrank_eq (w.full.trans (by simp))⟩
  obtain ⟨c,cols⟩ := fixedIntegerRows_basis top hs
  let old := fixedIntegerRows M (top.powerBasis ℚ).dim (hs.map fun g => g.val.val)
  let new := fixedIntegerRows M (top.powerBasis ℚ).dim data.1
  have rowsEq : old = new := congrArg (fixedIntegerRows M (top.powerBasis ℚ).dim) exps
  let b := c.reindex (finCongr (congrArg List.length rowsEq))
  let e := (top.powerBasis ℚ).basis
  have coords (j : Fin new.length) : (integerBasisColumns new).col j = e.equivFun (L.val (b j : L)) := by
    unfold b
    rw [Basis.reindex_apply]
    exact (integerBasisColumns_col_congr rowsEq j).symm.trans (cols _)
  let D := i.origin.coordinates i.stage
  let T := i.origin.multiplication i.stage
  let z := e.equivFun (L.val u)
  let C := fun j => e.equivFun (L.val (b j : L))
  let X := fun j t => e.equivFun (L.val (algebraMap F L ((w.basis j).val t)))
  let Q := G.map fun v => e.equivFun (L.val v)
  let block := blockBasisData M z (e.equivFun 1) C X
  let gram := (ambientBlockGram M z Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  let block₁ := blockBasisData M z (e.equivFun 1) (integerBasisColumns new).col X
  have blockEq : block₁ = block := congrArg (fun c => blockBasisData M z (e.equivFun 1) c X) (funext coords)
  have raw := hermitianPreprocess_matches w top f root
  change i.block = ((M,i.fields.2,i.rank+i.rank,
    block₁.1.map (fun y => List.ofFn fun j => List.ofFn (y j)),
    List.ofFn fun j => List.ofFn fun k => List.ofFn (gram j k)),block₁.2) at raw
  have arrays : i.block = ((M,i.fields.2,i.rank+i.rank,
      block.1.map (fun y => List.ofFn fun j => List.ofFn (y j)),
      List.ofFn fun j => List.ofFn fun k => List.ofFn (gram j k)),block.2) := by
    rw [← blockEq]
    exact raw
  let ans := (baseAns cs).add (SmoothTowerMachineQuery.correct (j := i.stage))
  let asks := Sum.elim (OnInstance (periodSchedulerSamplingRank i.degree (i.rank+i.rank) (setting i.parameters).D))
    (fun q : SmoothTowerMachineQuery i.stage => q.origin = i.origin)
  let solve := smoothTowerFiltrationOpen i.origin i.stage le_rfl i.parameters
  have solver := hermitianBlockExact_transport top L.val hu w.lattice w.basis b G gramOver transport E.val commute
    (i.origin.basis i.stage) D (i.origin.basis_coordinates i.stage) T (i.origin.basis_product i.stage)
    ans asks solve (fun V v enc => smoothTowerFiltrationOpen_abides cs i.origin i.stage le_rfl i.parameters V v enc)
  have query := hermitianBlockExact_query top L.val hu w.lattice w.basis b G gramOver transport E.val commute
    (i.origin.basis i.stage) D (i.origin.basis_coordinates i.stage) T (i.origin.basis_product i.stage)
  have len : i.count = w.count := List.length_ofFn
  let size := finrank ℤ (Submodule.span ℤ {v | v ∈ blockCarrierGenerators M z C X})
  have blockLen : (block.1.map (fun y => List.ofFn fun j => List.ofFn (y j))).length = size := by
    rw [List.length_map]
    exact List.length_ofFn
  have blockRead : readAmbientArray size (i.rank+i.rank) i.ambientDegree
      (block.1.map fun y => List.ofFn fun j => List.ofFn (y j)) =
      fun (j : Fin size) => block.1.getD j.val 0 := by
    unfold block blockBasisData
    simp only [List.map_ofFn,getD_ofFn_fin]
    exact readAmbientArray_ofFn _
  have gramRead : readAmbientArray (i.rank+i.rank) (i.rank+i.rank) i.ambientDegree
      (List.ofFn fun j => List.ofFn fun k => List.ofFn (gram j k)) = gram :=
    readAmbientArray_ofFn gram
  have text : i.openRun = hermitianBlockExact (M := M) z (e.equivFun 1) C X Q D T solve := by
    unfold openRun blockCarrier blockGram rows hermitianBlockExact
    rw [arrays,blockLen,blockRead,gramRead,len]
    rfl
  refine ⟨?_,?_,text.symm ▸ solver⟩
  · unfold blockCarrier rows
    rw [arrays,blockLen,blockRead]
    exact query.1
  · unfold realInput blockCarrier blockGram rows
    rw [arrays,blockLen,blockRead,gramRead]
    exact query.2

theorem openRun_abides (i : SmoothTotientInstance) (cs : ℕ) :
    i.openRun.Abides ((baseAns cs).add (SmoothTowerMachineQuery.correct (j := i.stage)))
      (Sum.elim (OnInstance (periodSchedulerSamplingRank i.degree (i.rank+i.rank) (setting i.parameters).D))
        fun q => q.origin = i.origin) i.valid := by
  refine ⟨fun out happened w read => ?_, (i.openRun_witness cs i.witness i.witness_input).2.2.asks⟩
  exact (i.openRun_witness cs w read).2.2.sure out happened

set_option maxHeartbeats 4500000 in
theorem openRun_resources (cs a : ℕ) :
    let Γ := Ctx.two SmoothTotientInstance (fun i => enc i.input) (workRoom a) (fun i => leafCount i.input)
    let ans i := SmoothTowerMachineQuery.correct (j := i.stage)
    Feas Γ (fun i => (baseAns cs).add (ans i)) openRun ∧
      ∃ E, PBd Γ E ∧ ∀ i, i.openRun.events ((QL.gaussian cs).add (ans i)).laws ≤ (E i : ℝ≥0∞) := by
  intro Γ ans
  have given : Poly Γ input := ⟨.inp,PBd.two_of_two⟩
  obtain ⟨hp,hg,hj,hn,hr⟩ := setup_poly given
  obtain ⟨hN,hRows,hX,hG,hD,hT⟩ := blockCoordinates_poly given
  let r := hr.un_add hr
  have cert (i : Γ.ι) := i.openRun_witness cs i.witness i.witness_input
  have comp : Poly Γ realInput := smoothRealInput_poly hN hn r hRows hD hT hX hG (fun i => (cert i).1)
  let U i := (cert i).2.1.choose
  have encU i := (cert i).2.1.choose_spec
  have top : PBd Γ fun i => smoothFiltrationRoom i.parameters := PBd.one_of_two.of_le fun _ => le_max_left _ _
  have room : Roomy Γ (fun i => i.rank+i.rank) (fun i => (setting i.parameters).D) :=
    top.of_le fun _ => (le_max_right _ _).trans (le_max_right _ _)
  have matrices : PBd Γ fun i => (leastCyclotomicSplitPrime i.conductor)^((i.rank+i.rank)*(i.rank+i.rank)) :=
    top.of_le fun _ => (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨solve,E,hE,events⟩ := smoothTowerFiltrationOpen_resources (Γ := Γ) (x := origin) (j := stage)
    (U := U) (w := fun i => i.realInput.2) cs (fun _ => le_rfl) encU parameters
    hp hg hj r comp.snd room matrices
  have real := smoothRealExact_feas hN hn r hRows hD hT hX hG (fun i => (cert i).1)
    (fun i => (baseAns cs).add (ans i)) (fun i => smoothTowerFiltrationOpen i.origin i.stage le_rfl i.parameters) solve
  refine ⟨?_, E,hE,?_⟩
  · unfold openRun
    refine real.bind (Feas.step [] (hermitianReadout_poly given.snd.snd.snd.fst.un_length.weaken
      (block_poly given).snd.weaken ?_))
    exact Poly.var.list_map (Poly.var.list_map Poly.var.ofFn_fun)
  · intro i
    simp only [openRun,smoothRealExact,Alg.events,Alg.wp_bind,Alg.wp_step,Pi.zero_apply]
    exact events i

end SmoothTotientInstance

end PrimeFiltration
