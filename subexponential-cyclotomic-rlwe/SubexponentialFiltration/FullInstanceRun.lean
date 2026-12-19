import SubexponentialFiltration.FullFiltrationRun
import PrimeFiltration.SmoothTotientInstanceRun

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Approx QL.Boot Matrix Module NumberField PrimeFiltration OneField
open SmoothTotientInstance

/-- The scheduler uses a polynomial plane factor with the arbitrary-conductor
service. The doubled Hermitian rank is at least two. -/
theorem fullInstanceParameters (i : SmoothTotientInstance) :
    ParOk (primePowerCalibration (schedulerCap fullPlaneExponent i.conductor) i.conductor i.degree,
      i.rank+i.rank, periodExactTolerance i.degree) :=
  ⟨primePowerCalibration_pos (NeZero.pos _) (Nat.succ_pos _),i.parameters.2.1,
    i.parameters.2.2.1,i.parameters.2.2.2⟩

noncomputable def fullInstanceReal (i : SmoothTotientInstance)
    (x : WrittenLattice i.degree (i.rank+i.rank)) : Alg SamplingAndCoins (List (List (List ℤ))) :=
  fullRealFiltration (fullInstanceParameters i) (i.origin.rationalBasis i.stage)
    (i.origin.multiplication i.stage) (i.origin.integralCoordinates i.stage)
    (tableUnit (i.origin.multiplication i.stage)) x

noncomputable def instanceFiltrationWith (i : SmoothTotientInstance)
    (solve : WrittenLattice i.degree (i.rank+i.rank) → Alg SamplingAndCoins (List (List (List ℤ)))) :
    Alg SamplingAndCoins (List (List (List ℤ))) :=
  (smoothRealExact (i.origin.coordinates i.stage) (i.origin.multiplication i.stage) i.blockCarrier i.blockGram
    solve).bind fun out =>
      Alg.step [] (hermitianReadout i.count i.block.2 (out.map fun term => term.map List.ofFn))

noncomputable def fullInstanceRun (i : SmoothTotientInstance) : Alg SamplingAndCoins (List (List (List ℤ))) :=
  instanceFiltrationWith i (fullInstanceReal i)

theorem fullInstanceReal_sure (i : SmoothTotientInstance)
    (V : LatData (i.origin.field i.stage) (Fin (i.rank+i.rank)))
    (v : WrittenLattice i.degree (i.rank+i.rank))
    (enc : IsEncodingOf (i.origin.rationalBasis i.stage) v V.lat) :
    (fullInstanceReal i v).Sure ⊤ (IsFiltrationOver (i.origin.rationalBasis i.stage) v V.lat) := by
  have unit : (i.origin.rationalBasis i.stage).equivFun.symm
      (tableUnit (i.origin.multiplication i.stage)) = 1 := by
    rw [tableUnit_correct (i.origin.basis_product i.stage), LinearEquiv.symm_apply_apply]
  have hn : i.degree ≤ i.origin.conductor.totient := by
    change i.origin.index i.stage + 1 ≤ _
    rw [i.origin.index_succ, (i.origin.dimensions i.stage).1, ← i.origin.ambientDimension,
      ← (i.origin.primitive.powerBasis ℚ).finrank]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (i.origin.field i.stage).val.toLinearMap) (i.origin.field i.stage).val.injective
  exact fullRealFiltration_sure (m := i.origin.conductor) i.origin.large hn (fullInstanceParameters i)
    i.origin.primitive (i.origin.basis i.stage) (i.origin.integralCoordinates i.stage)
    (i.origin.integralCoordinates_spec i.stage)
    (fun w k => (i.origin.basis_value i.stage k).symm ▸ i.origin.basis_short i.stage w k)
    (i.origin.basis_product i.stage) _ unit (Classical.choice inferInstance) V v enc ⊤

/- The transport below follows the Hermitian block transport in
   PrimeFiltration.SmoothTotientInstance.openRun_witness with the full real service. -/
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
set_option maxHeartbeats 8000000 in
theorem instanceFiltrationWith_witness
    (algorithm : ∀ i : SmoothTotientInstance,
      WrittenLattice i.degree (i.rank+i.rank) → Alg SamplingAndCoins (List (List (List ℤ))))
    (sound : ∀ (i : SmoothTotientInstance) (V : LatData (i.origin.field i.stage) (Fin (i.rank+i.rank)))
      (v : WrittenLattice i.degree (i.rank+i.rank)), IsEncodingOf (i.origin.rationalBasis i.stage) v V.lat →
      (algorithm i v).Sure ⊤ (IsFiltrationOver (i.origin.rationalBasis i.stage) v V.lat))
    (i : SmoothTotientInstance)
    (w : SmoothTotientWitness) (read : w.input = i.input) :
    (∀ j, Function.Injective (periodIdealPairing (i.origin.multiplication i.stage) (periodPrefixIdealRows
      (Submodule.span ℤ (Set.range fun l a => pinv (i.origin.coordinates i.stage) *ᵥ i.blockCarrier l a)) j))) ∧
    (∃ V : LatData (i.origin.field i.stage) (Fin (i.rank+i.rank)),
      IsEncodingOf (i.origin.rationalBasis i.stage) i.realInput.2 V.lat) ∧
    (instanceFiltrationWith i (algorithm i)).Sure ⊤ (IsFiltrationInBasis w.lattice w.basis) := by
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
  let solve := algorithm i
  have solver := hermitianBlockExact_transport top L.val hu w.lattice w.basis b G gramOver transport E.val commute
    (i.origin.basis i.stage) D (i.origin.basis_coordinates i.stage) T (i.origin.basis_product i.stage)
    (⊤ : AllowedAnswers SamplingAndCoins) (fun _ => True) solve
    (fun V v enc => ⟨sound i V v enc,fun _ _ => trivial⟩)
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
  have text : instanceFiltrationWith i (algorithm i) = hermitianBlockExact (M := M) z (e.equivFun 1) C X Q D T solve := by
    unfold instanceFiltrationWith blockCarrier SmoothTotientInstance.blockGram rows hermitianBlockExact
    rw [arrays,blockLen,blockRead,gramRead,len]
    rfl
  refine ⟨?_,?_,text.symm ▸ solver.sure⟩
  · unfold blockCarrier rows
    rw [arrays,blockLen,blockRead]
    exact query.1
  · unfold realInput blockCarrier SmoothTotientInstance.blockGram rows
    rw [arrays,blockLen,blockRead,gramRead]
    exact query.2

theorem fullInstanceRun_witness (i : SmoothTotientInstance) (w : SmoothTotientWitness) (read : w.input = i.input) :
    (∀ j, Function.Injective (periodIdealPairing (i.origin.multiplication i.stage) (periodPrefixIdealRows
      (Submodule.span ℤ (Set.range fun l a => pinv (i.origin.coordinates i.stage) *ᵥ i.blockCarrier l a)) j))) ∧
    (∃ V : LatData (i.origin.field i.stage) (Fin (i.rank+i.rank)),
      IsEncodingOf (i.origin.rationalBasis i.stage) i.realInput.2 V.lat) ∧
    (fullInstanceRun i).Sure ⊤ (IsFiltrationInBasis w.lattice w.basis) :=
  instanceFiltrationWith_witness fullInstanceReal fullInstanceReal_sure i w read

theorem fullInstanceRun_sure (i : SmoothTotientInstance) :
    (fullInstanceRun i).Sure ⊤ i.valid := by
  intro out trace w read
  exact (fullInstanceRun_witness i w read).2.2 out trace

end SubexponentialFiltration
