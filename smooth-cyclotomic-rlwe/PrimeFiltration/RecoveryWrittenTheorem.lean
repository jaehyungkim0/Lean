import PrimeFiltration.RecoveryLiveness

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField Crypto OneField

local notation "Rows" => List (List (List ℤ))

/-- The scalar case of the original two-sample recovery problem. The
error lifts and the secret are used only in the correctness statement. -/
structure RecoveryOriginalScalar where
  m : ℕ
  large : 2 ≤ m
  K : Type
  [field : Field K]
  [number : NumberField K]
  [cycl : IsCyclotomicExtension {m} ℚ K]
  [nonzero : NeZero m]
  ζ : K
  root : IsPrimitiveRoot ζ m
  gs : List (ZMod m)ˣ
  q : ℕ
  modulus : 2 ≤ q
  a₁ : 𝓞 (cyclotomicFixedField K gs)
  a₂ : 𝓞 (cyclotomicFixedField K gs)
  u₁ : 𝓞 (cyclotomicFixedField K gs)
  u₂ : 𝓞 (cyclotomicFixedField K gs)
  e₁ : 𝓞 (cyclotomicFixedField K gs)
  e₂ : 𝓞 (cyclotomicFixedField K gs)
  secret : PrimeResidue (cyclotomicFixedField K gs) q
  first : primeReduce _ q u₁ = primeReduce _ q a₁ * secret + primeReduce _ q e₁
  second : primeReduce _ q u₂ = primeReduce _ q a₂ * secret + primeReduce _ q e₂
  wx : ℚ
  wh : ℚ
  wy : ℚ
  hx : 0 < wx
  hh : 0 < wh
  hy : 0 < wy

attribute [instance] RecoveryOriginalScalar.field RecoveryOriginalScalar.number
  RecoveryOriginalScalar.cycl RecoveryOriginalScalar.nonzero

namespace RecoveryOriginalScalar

variable (I : RecoveryOriginalScalar)

noncomputable abbrev F := cyclotomicFixedField I.K I.gs

noncomputable def input : RecoveryScalarInput :=
  RecoveryScalarInput.ofSamples I.root I.gs I.q I.a₁ I.a₂ I.u₁ I.u₂ I.wx I.wh I.wy

instance : NeZero I.input.conductor := inferInstanceAs (NeZero I.m)

theorem input_degree : writtenFieldDegree I.input.conductor I.input.generators = finrank ℚ I.F :=
  writtenFieldDegree_eq I.root I.gs

def publicWeight : Fin 2 → ℚ := ![I.wx,I.wy]
def augmentedWeight : Fin 3 → ℚ := ![I.wx,I.wh,I.wy]

theorem publicWeight_pos (j : Fin 2) : 0 < I.publicWeight j := by
  fin_cases j
  · exact I.hx
  · exact I.hy

theorem augmentedWeight_pos (j : Fin 3) : 0 < I.augmentedWeight j := by
  fin_cases j
  · exact I.hx
  · exact I.hh
  · exact I.hy

noncomputable def homogeneous (t : 𝓞 I.F) : HermitianLattice I.F (Fin 2) ℂ :=
  recoveryGraphLattice (Matrix.map (fun (_ : Fin 1) (_ : Fin 1) => I.a₂*t) (primeReduce I.F I.q)) (finSumFinEquiv (m := 1) (n := 1)).symm (recoveryWeightMetric I.publicWeight I.publicWeight_pos)

noncomputable def augmented (t : 𝓞 I.F) : HermitianLattice I.F (Fin 3) ℂ :=
  recoveryGraphLattice (Matrix.map (fun (_ : Fin 1) (j : Fin 2) => ![I.a₂*t, I.u₂ - (I.a₂*t)*I.u₁] j)
    (primeReduce I.F I.q)) (finSumFinEquiv (m := 2) (n := 1)).symm
      (recoveryWeightMetric I.augmentedWeight I.augmentedWeight_pos)

noncomputable def point : Fin 3 → I.F := ![(I.e₁ : I.F), 1, (I.e₂ : I.F)]

noncomputable def plantedRatio (t : 𝓞 I.F) (weight : ℝ) : ℝ :=
  Real.exp (-(I.augmented t).metric.submoduleSlope (Submodule.span (𝓞 I.F) {I.point}))^2 / weight

/-- The fixed-instance support and isolation promises in the scalar recovery theorem. -/
def RecoveryPromise : Prop :=
  ∃ weight : ℝ, 0 < weight ∧ (I.wh : ℝ) = weight^2 ∧
    ∀ t : 𝓞 I.F, primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t = 1 →
      I.plantedRatio t weight ≤ 2*weight ∧
      (I.plantedRatio t weight < recoveryDeterminant (I.homogeneous t) →
        let W := (I.augmented t).degree.term 1
        I.point ∈ W.val ∧ ∀ y ∈ W.val, y 1 = 1 → y = I.point)

/-- The scalar instance is certifiable: `a₁` is invertible modulo `qR` and the
public homogeneous minimum normalized determinant strictly exceeds `2 w`. -/
def Certifiable : Prop :=
  ∃ weight : ℝ, 0 < weight ∧ (I.wh : ℝ) = weight ^ 2 ∧
    IsUnit (primeReduce I.F I.q I.a₁) ∧
    ∀ t : 𝓞 I.F, primeReduce I.F I.q I.a₁ * primeReduce I.F I.q t = 1 →
      2 * weight < recoveryDeterminant (I.homogeneous t)

theorem certifiable_prepare_isSome (cert : I.Certifiable) : I.input.prepare.isSome = true := by
  obtain ⟨_, _, _, unit, _⟩ := cert
  exact ((RecoveryScalarInput.ofSamples_queries I.root I.large I.gs
    (show I.q ≠ 0 by have := I.modulus; omega) I.a₁ I.a₂ I.u₁ I.u₂
    I.wx I.wh I.wy I.hx I.hh I.hy).1).mpr unit

/-- A successful list is the residue of its coordinate vector in the
integral basis used by the algorithm. -/
def Correct (output : List ℤ) : Prop :=
  let b := I.root.powerBasis ℚ
  let ids := I.gs.map fun g => g.val.val
  let d := (fixedIntegerRows I.m b.dim ids).length
  ∃ B : Basis (Fin d) ℤ (𝓞 I.F),
    (∀ j, (integerBasisColumns (fixedIntegerRows I.m b.dim ids)).col j =
      b.basis.equivFun (((B j : I.F) : I.K))) ∧
    ∃ z : Fin d → ℤ, output = List.ofFn z ∧ primeReduce I.F I.q (B.equivFun.symm z) = I.secret

set_option maxHeartbeats 2400000 in
private theorem exactOutputAt (promise : I.RecoveryPromise) (n : ℕ)
    (dim : n = (I.root.powerBasis ℚ).dim)
    (p : (Fin n → ℚ) × SmoothTotientInput × SmoothTotientInput)
    (prep : I.input.prepareAt n = some p) (publicRows augmentedRows : Rows)
    (publicExact : ∀ w : SmoothTotientWitness, w.input = p.2.1 →
      IsFiltrationInBasis w.lattice w.basis publicRows)
    (augmentedExact : ∀ w : SmoothTotientWitness, w.input = p.2.2 →
      IsFiltrationInBasis w.lattice w.basis augmentedRows)
    (out : List ℤ)
    (result : recoveryFinishCertifiedScalarAt I.m n I.q I.input.generators p.1
      (RecoveryScalarInput.coefficients n I.input.u₁) p.2.1 p.2.2
      I.wx I.wy I.wh publicRows augmentedRows = some out) : I.Correct out := by
  subst n
  let b := I.root.powerBasis ℚ
  have hq := (show I.q ≠ 0 by have := I.modulus; omega)
  have spec := (recoveryPrepareScalar_valid I.root I.large I.gs hq I.a₁ I.a₂ I.u₁ I.u₂
    I.wx I.wh I.wy I.hx I.hh I.hy).2
  rw [show I.input.prepareAt b.dim = _ from
    RecoveryScalarInput.ofSamples_prepareAt I.root I.gs I.q I.a₁ I.a₂ I.u₁ I.u₂ I.wx I.wh I.wy] at prep
  obtain ⟨t, invWritten, inv, queries, _⟩ := spec p.1 p.2.1 p.2.2 prep
  have exactQueries := recoveryScalarQueries_correct I.root I.gs hq (I.a₂*t)
    (I.u₂-(I.a₂*t)*I.u₁) I.wx I.wh I.wy I.hx I.hh I.hy
  obtain ⟨β,γ,encoding⟩ := exactQueries
  let X := I.homogeneous t
  let Y := I.augmented t
  let G := diagonal fun j => (I.publicWeight j : I.F)
  let H := diagonal fun j => (I.augmentedWeight j : I.F)
  have qeq : (p.2.1,p.2.2) = (smoothTotientInput I.root I.gs X β G,
      smoothTotientInput I.root I.gs Y γ H) := queries.symm.trans encoding
  have xy : X.Full := recoveryGraphLattice_full _ _ _ hq
  have yy : Y.Full := recoveryGraphLattice_full _ _ _ hq
  have gramX (v : Place I.F ℂ) : X.metric.gram v = G.map v :=
    recoveryWeightMetric_gram I.publicWeight I.publicWeight_pos v
  have gramY (v : Place I.F ℂ) : Y.metric.gram v = H.map v :=
    recoveryWeightMetric_gram I.augmentedWeight I.augmentedWeight_pos v
  let wx : SmoothTotientWitness :=
    ⟨I.m,I.large,I.K,I.ζ,I.root,I.gs,2,by decide,_,X,β,G,X.rk_fin,gramX⟩
  let wy : SmoothTotientWitness :=
    ⟨I.m,I.large,I.K,I.ζ,I.root,I.gs,3,by decide,_,Y,γ,H,Y.rk_fin,gramY⟩
  have vX := publicExact wx (congrArg Prod.fst qeq).symm
  have vY := augmentedExact wy (congrArg Prod.snd qeq).symm
  have uWritten : RecoveryScalarInput.coefficients b.dim I.input.u₁ =
      b.basis.equivFun (((I.u₁ : I.F) : I.K)) := by
    funext j
    change (List.ofFn fun i => b.basis.repr (((I.u₁ : I.F) : I.K)) i).getD j.val 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
    rfl
  rw [invWritten, uWritten, congrArg Prod.fst qeq, congrArg Prod.snd qeq] at result
  obtain ⟨weight, pos, sq, h⟩ := promise
  obtain ⟨support, isolate⟩ := h t inv
  unfold recoveryFinishCertifiedScalarAt at result
  split at result
  next accept =>
    have good : I.plantedRatio t weight < recoveryDeterminant X :=
      support.trans_lt ((recoveryPublicCheckAt_iff I.root I.gs I.publicWeight X β gramX
        (X.rk_fin.symm ▸ (by decide : 0 < 2)) vX pos sq).mp accept)
    obtain ⟨mem, alone⟩ := isolate good
    obtain ⟨B,cols,z,output,decoded⟩ := recoveryFinishScalarAt_encoded I.root I.gs Y γ H
      I.a₁ I.u₁ I.e₁ t I.secret inv I.first vY
      (isTerm_iff_library.mpr (Y.degree.isTerm_term 1)) mem (by rfl) (by rfl) alone
    exact ⟨B,cols,z,Option.some.inj (result.symm.trans output),decoded⟩
  next => contradiction

theorem exactOutput (promise : I.RecoveryPromise)
    (h : I.input.prepare.isSome = true) (publicRows augmentedRows : Rows)
    (publicExact : ∀ w : SmoothTotientWitness, w.input = (I.input.prepare.get h).2.1 →
      IsFiltrationInBasis w.lattice w.basis publicRows)
    (augmentedExact : ∀ w : SmoothTotientWitness, w.input = (I.input.prepare.get h).2.2 →
      IsFiltrationInBasis w.lattice w.basis augmentedRows)
    (out : List ℤ)
    (result : recoveryFinishCertifiedScalar I.m I.q I.input.generators (I.input.prepare.get h).1
      (RecoveryScalarInput.coefficients I.m.totient I.input.u₁)
      (I.input.prepare.get h).2.1 (I.input.prepare.get h).2.2
      I.wx I.wy I.wh publicRows augmentedRows = some out) : I.Correct out :=
  I.exactOutputAt promise I.m.totient
    ((IsCyclotomicExtension.Rat.finrank I.m I.K).symm.trans (I.root.powerBasis ℚ).finrank)
    _ (Option.some_get h).symm publicRows augmentedRows publicExact augmentedExact out result

set_option maxHeartbeats 2400000 in
private theorem exactOutputAt_complete (promise : I.RecoveryPromise) (cert : I.Certifiable) (n : ℕ)
    (dim : n = (I.root.powerBasis ℚ).dim)
    (p : (Fin n → ℚ) × SmoothTotientInput × SmoothTotientInput)
    (prep : I.input.prepareAt n = some p) (publicRows augmentedRows : Rows)
    (publicExact : ∀ w : SmoothTotientWitness, w.input = p.2.1 →
      IsFiltrationInBasis w.lattice w.basis publicRows)
    (augmentedExact : ∀ w : SmoothTotientWitness, w.input = p.2.2 →
      IsFiltrationInBasis w.lattice w.basis augmentedRows) :
    ∃ out : List ℤ,
      recoveryFinishCertifiedScalarAt I.m n I.q I.input.generators p.1
        (RecoveryScalarInput.coefficients n I.input.u₁) p.2.1 p.2.2
        I.wx I.wy I.wh publicRows augmentedRows = some out ∧ I.Correct out := by
  subst n
  let b := I.root.powerBasis ℚ
  have hq := (show I.q ≠ 0 by have := I.modulus; omega)
  have spec := (recoveryPrepareScalar_valid I.root I.large I.gs hq I.a₁ I.a₂ I.u₁ I.u₂
    I.wx I.wh I.wy I.hx I.hh I.hy).2
  rw [show I.input.prepareAt b.dim = _ from
    RecoveryScalarInput.ofSamples_prepareAt I.root I.gs I.q I.a₁ I.a₂ I.u₁ I.u₂ I.wx I.wh I.wy] at prep
  obtain ⟨t, invWritten, inv, queries, _⟩ := spec p.1 p.2.1 p.2.2 prep
  have exactQueries := recoveryScalarQueries_correct I.root I.gs hq (I.a₂*t)
    (I.u₂-(I.a₂*t)*I.u₁) I.wx I.wh I.wy I.hx I.hh I.hy
  obtain ⟨β,γ,encoding⟩ := exactQueries
  let X := I.homogeneous t
  let Y := I.augmented t
  let G := diagonal fun j => (I.publicWeight j : I.F)
  let H := diagonal fun j => (I.augmentedWeight j : I.F)
  have qeq : (p.2.1,p.2.2) = (smoothTotientInput I.root I.gs X β G,
      smoothTotientInput I.root I.gs Y γ H) := queries.symm.trans encoding
  have xy : X.Full := recoveryGraphLattice_full _ _ _ hq
  have yy : Y.Full := recoveryGraphLattice_full _ _ _ hq
  have gramX (v : Place I.F ℂ) : X.metric.gram v = G.map v :=
    recoveryWeightMetric_gram I.publicWeight I.publicWeight_pos v
  have gramY (v : Place I.F ℂ) : Y.metric.gram v = H.map v :=
    recoveryWeightMetric_gram I.augmentedWeight I.augmentedWeight_pos v
  let wx : SmoothTotientWitness :=
    ⟨I.m,I.large,I.K,I.ζ,I.root,I.gs,2,by decide,_,X,β,G,X.rk_fin,gramX⟩
  let wy : SmoothTotientWitness :=
    ⟨I.m,I.large,I.K,I.ζ,I.root,I.gs,3,by decide,_,Y,γ,H,Y.rk_fin,gramY⟩
  have vX := publicExact wx (congrArg Prod.fst qeq).symm
  have vY := augmentedExact wy (congrArg Prod.snd qeq).symm
  have uWritten : RecoveryScalarInput.coefficients b.dim I.input.u₁ =
      b.basis.equivFun (((I.u₁ : I.F) : I.K)) := by
    funext j
    change (List.ofFn fun i => b.basis.repr (((I.u₁ : I.F) : I.K)) i).getD j.val 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt), List.getElem_ofFn]
    rfl
  rw [invWritten, uWritten, congrArg Prod.fst qeq, congrArg Prod.snd qeq]
  obtain ⟨weight, pos, sq, h⟩ := promise
  obtain ⟨weight', pos', sq', _, det_gt⟩ := cert
  have hweq : weight = weight' := (sq_eq_sq₀ pos.le pos'.le).mp (sq.symm.trans sq')
  subst hweq
  have hgt : 2 * weight < recoveryDeterminant X := det_gt t inv
  have accept := (recoveryPublicCheckAt_iff I.root I.gs I.publicWeight X β gramX
    (X.rk_fin.symm ▸ (by decide : 0 < 2)) vX pos sq).mpr hgt
  obtain ⟨support, isolate⟩ := h t inv
  have good : I.plantedRatio t weight < recoveryDeterminant X := support.trans_lt hgt
  obtain ⟨mem, alone⟩ := isolate good
  obtain ⟨B,cols,z,output,decoded⟩ := recoveryFinishScalarAt_encoded I.root I.gs Y γ H
    I.a₁ I.u₁ I.e₁ t I.secret inv I.first vY
    (isTerm_iff_library.mpr (Y.degree.isTerm_term 1)) mem (by rfl) (by rfl) alone
  unfold recoveryFinishCertifiedScalarAt
  split
  · exact ⟨List.ofFn z, output, B, cols, z, rfl, decoded⟩
  · next hfalse => exact absurd accept hfalse

theorem exactOutput_complete (promise : I.RecoveryPromise) (cert : I.Certifiable)
    (h : I.input.prepare.isSome = true) (publicRows augmentedRows : Rows)
    (publicExact : ∀ w : SmoothTotientWitness, w.input = (I.input.prepare.get h).2.1 →
      IsFiltrationInBasis w.lattice w.basis publicRows)
    (augmentedExact : ∀ w : SmoothTotientWitness, w.input = (I.input.prepare.get h).2.2 →
      IsFiltrationInBasis w.lattice w.basis augmentedRows) :
    ∃ out : List ℤ,
      recoveryFinishCertifiedScalar I.m I.q I.input.generators (I.input.prepare.get h).1
        (RecoveryScalarInput.coefficients I.m.totient I.input.u₁)
        (I.input.prepare.get h).2.1 (I.input.prepare.get h).2.2
        I.wx I.wy I.wh publicRows augmentedRows = some out ∧ I.Correct out :=
  I.exactOutputAt_complete promise cert I.m.totient
    ((IsCyclotomicExtension.Rat.finrank I.m I.K).symm.trans (I.root.powerBasis ℚ).finrank)
    _ (Option.some_get h).symm publicRows augmentedRows publicExact augmentedExact

end RecoveryOriginalScalar

private theorem recoveryFiltrationNonempty : Nonempty SmoothTotientInstance := by
  let : NeZero (2 : ℕ) := ⟨by decide⟩
  obtain ⟨w,_,_,_,_,_,_,_⟩ := recoveryScalarQueries_haveWitnesses
    (IsCyclotomicExtension.zeta_spec 2 ℚ (CyclotomicField 2 ℚ)) (by decide) []
    (q := 2) (by decide) 0 0 1 1 1 (by decide) (by decide) (by decide)
  exact ⟨⟨w.input,⟨w,rfl⟩⟩⟩

private theorem RecoveryOriginalScalar.queryInstances (I : RecoveryOriginalScalar)
    (h : I.input.prepare.isSome = true) :
    let p := I.input.prepare.get h
    ∃ w : SmoothTotientInstance × SmoothTotientInstance,
      (w.1.input = p.2.1 ∧ w.1.witness.m = I.m ∧ w.1.witness.rank ≤ 3) ∧
      (w.2.input = p.2.2 ∧ w.2.witness.m = I.m ∧ w.2.witness.rank ≤ 3) := by
  intro p
  obtain ⟨u,v,eu,ev,mu,mv,ru,rv⟩ :=
    (RecoveryScalarInput.ofSamples_queries I.root I.large I.gs
      (show I.q ≠ 0 by have := I.modulus; omega) I.a₁ I.a₂ I.u₁ I.u₂
      I.wx I.wh I.wy I.hx I.hh I.hy).2 h
  let inst (x : SmoothTotientWitness) : SmoothTotientInstance := ⟨x.input,⟨x,rfl⟩⟩
  have eqM (x : SmoothTotientWitness) : (inst x).witness.m = x.m :=
    congrArg Prod.fst (inst x).witness_input
  have eqR (x : SmoothTotientWitness) : (inst x).witness.rank = x.rank :=
    congrArg (fun q : SmoothTotientInput => q.2.2.1) (inst x).witness_input
  exact ⟨(inst u,inst v),⟨eu,(eqM u).trans mu,(eqR u).le.trans (ru.le.trans (by decide))⟩,
    ⟨ev,(eqM v).trans mv,(eqR v).le.trans rv.le⟩⟩

private theorem recoveryRawQueryInstances (I : RecoveryOriginalScalar)
    (x : RecoveryScalarInput) [NeZero x.conductor] (eq : I.input = x)
    (h : x.prepare.isSome = true) :
    let p := x.prepare.get h
    ∃ w : SmoothTotientInstance × SmoothTotientInstance,
      (w.1.input = p.2.1 ∧ w.1.witness.m = x.conductor ∧ w.1.witness.rank ≤ 3) ∧
      (w.2.input = p.2.2 ∧ w.2.witness.m = x.conductor ∧ w.2.witness.rank ≤ 3) := by
  subst x
  exact I.queryInstances h

set_option maxHeartbeats 2400000 in
/-- Certified scalar recovery on the original two samples. One program
works for every represented cyclotomic subfield. Time and qubits have a
common worst-case bound in the original bit length, each positive-weight
branch reports failure or the original secret, and certifiable instances
recover the secret with probability at least `1 / 4`. -/
theorem certifiedRecovery_originalSamples :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : RecoveryOriginalScalar), I.RecoveryPromise →
      ∀ b : ℕ, 2 ≤ b → TotientSmooth I.m b →
      let κ := (wordsOf I.input).length
      let bound := Real.exp (C * periodSmoothSize I.m b ^ 2) * (1+(bitSize I.input : ℝ))^E
      QubitsOn P [κ] (wordsOf I.input) bound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ bound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (∀ r ∈ runs P [κ] T (wordsOf I.input) W, r.weight ≠ 0 →
          r.out = 0 ∨ ∃ z, I.Correct z ∧ Says r.out z) ∧
        (I.Certifiable →
          (1 / 4 : ℝ) ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  let : Nonempty SmoothTotientInstance := recoveryFiltrationNonempty
  obtain ⟨filtration,a,cutoff,solves⟩ := smoothTotientInstanceProgram
  obtain ⟨t,runner⟩ := exists_runner filtration
  let Raw := {x : RecoveryScalarInput // ∃ I : RecoveryOriginalScalar, I.input = x}
  let original (j : Raw) := j.2.choose
  have agrees (j : Raw) : (original j).input = j.val := j.2.choose_spec
  let raw (j : Raw) : RecoveryScalarInput := j.val
  have large (j : Raw) : 2 ≤ (raw j).conductor :=
    (congrArg RecoveryScalarInput.conductor (agrees j)) ▸ (original j).large
  let : ∀ j : Raw, NeZero (raw j).conductor := fun j => ⟨by have := large j; omega⟩
  have width (j : Raw) : (raw j).a₁.length = (raw j).conductor.totient := by
    change j.val.a₁.length = j.val.conductor.totient
    rw [← agrees j]
    let I := original j
    exact RecoveryScalarInput.ofSamples_width I.root I.gs I.q I.a₁ I.a₂ I.u₁ I.u₂ I.wx I.wh I.wy
  let w (j : Raw) (h : (raw j).prepare.isSome = true) :=
    (recoveryRawQueryInstances (original j) (raw j) (agrees j) h).choose
  have props (j : Raw) (h : (raw j).prepare.isSome = true) :=
    (recoveryRawQueryInstances (original j) (raw j) (agrees j) h).choose_spec
  obtain ⟨s,c,tier,compiled⟩ := recoveryScalarRun_runs raw large width
    runner a cutoff w (fun j h => (props j h).1) (fun j h => (props j h).2)
  refine ⟨s.prog,c.2,16*(c.1 : ℝ)+64*c.2+1,by positivity,?_⟩
  intro I promise b hb smooth κ bound
  let j : Raw := ⟨I.input,⟨I,rfl⟩⟩
  have proof := compiled j κ
  have valid := gives_wordsOf I.input
  obtain ⟨qubits, halts⟩ := proof.halts _ valid.1 valid.begins
  obtain ⟨W, width, answers, law⟩ := proof.out _ valid.1 valid.begins
  have budgetLe : (budgetTime c I.input.conductor (totientPrimeCap I.input.conductor) κ : ℝ) ≤ bound :=
    recoveryScalarBudget_bitSize I.input c hb smooth
  have sure := recoveryScalarRun_sure I.input runner a cutoff solves (w j)
    (fun h => ⟨(props j h).1.1,(props j h).2.1⟩) I.Correct
    (fun h pr ar pv av z result => I.exactOutput promise h pr ar
      (fun w e => pv w (e.trans (props j h).1.1.symm))
      (fun w e => av w (e.trans (props j h).2.1.symm)) z result)
  refine ⟨qubits.mono budgetLe,_,W,budgetLe,width,halts,
    fun r mem occurs => (answers r mem occurs).imp_right fun ⟨z, ran, said⟩ => ⟨z,sure _ ran z rfl,said⟩,
    ?_⟩
  intro cert
  have hprep : I.input.prepare.isSome = true := I.certifiable_prepare_isSome cert
  have hmiss := recoveryScalarRun_prob_miss I.input runner a cutoff solves (w j) hprep
    ⟨(props j hprep).1.1, (props j hprep).2.1⟩ I.Correct
    (fun pr ar pv av => I.exactOutput_complete promise cert hprep pr ar
      (fun w e => pv w (e.trans (props j hprep).1.1.symm))
      (fun w e => av w (e.trans (props j hprep).2.1.symm)))
  have h34 : (3 / 4 : ENNReal) = ENNReal.ofReal (1 - 1 / 4) := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  exact longRuns_outputWeight_ge (x := enc I.input) (levels := ∅) law (by norm_num) (by norm_num) (h34 ▸ hmiss)

set_option maxHeartbeats 2400000 in
/-- Certified scalar recovery on the original two samples. One program
works for every represented cyclotomic subfield. Time and qubits have a
common worst-case bound in the original bit length, each positive-weight
branch reports failure or the original secret, and certifiable instances
recover the secret with probability at least `1 / 4`. -/
theorem certifiedRecovery_originalSamples_degree :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : RecoveryOriginalScalar), I.RecoveryPromise →
      ∀ b : ℕ, 2 ≤ b → DegreeSmooth (finrank ℚ I.F) b →
      let κ := (wordsOf I.input).length
      let bound := Real.exp (C * periodSmoothSize I.m b ^ 2) * (1+(bitSize I.input : ℝ))^E
      QubitsOn P [κ] (wordsOf I.input) bound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ bound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (∀ r ∈ runs P [κ] T (wordsOf I.input) W, r.weight ≠ 0 →
          r.out = 0 ∨ ∃ z, I.Correct z ∧ Says r.out z) ∧
        (I.Certifiable →
          (1 / 4 : ℝ) ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  let : Nonempty SmoothTotientInstance := recoveryFiltrationNonempty
  obtain ⟨filtration,a,cutoff,solves⟩ := smoothTotientInstanceProgram
  obtain ⟨t,runner⟩ := exists_runner filtration
  let Raw := {x : RecoveryScalarInput // ∃ I : RecoveryOriginalScalar, I.input = x}
  let original (j : Raw) := j.2.choose
  have agrees (j : Raw) : (original j).input = j.val := j.2.choose_spec
  let raw (j : Raw) : RecoveryScalarInput := j.val
  have large (j : Raw) : 2 ≤ (raw j).conductor :=
    (congrArg RecoveryScalarInput.conductor (agrees j)) ▸ (original j).large
  let : ∀ j : Raw, NeZero (raw j).conductor := fun j => ⟨by have := large j; omega⟩
  have width (j : Raw) : (raw j).a₁.length = (raw j).conductor.totient := by
    change j.val.a₁.length = j.val.conductor.totient
    rw [← agrees j]
    let I := original j
    exact RecoveryScalarInput.ofSamples_width I.root I.gs I.q I.a₁ I.a₂ I.u₁ I.u₂ I.wx I.wh I.wy
  let w (j : Raw) (h : (raw j).prepare.isSome = true) :=
    (recoveryRawQueryInstances (original j) (raw j) (agrees j) h).choose
  have props (j : Raw) (h : (raw j).prepare.isSome = true) :=
    (recoveryRawQueryInstances (original j) (raw j) (agrees j) h).choose_spec
  have degrees (j : Raw) (h : (raw j).prepare.isSome = true) :
      finrank ℚ (cyclotomicFixedField (w j h).1.witness.K (w j h).1.witness.generators) =
        writtenFieldDegree (raw j).conductor (raw j).generators ∧
      finrank ℚ (cyclotomicFixedField (w j h).2.witness.K (w j h).2.witness.generators) =
        writtenFieldDegree (raw j).conductor (raw j).generators := by
    have gens := RecoveryScalarInput.prepare_generators (raw j) h
    exact ⟨recoveryWitness_degree_eq (w j h).1.witness _ (props j h).1.2.1 _
      ((congrArg (fun z : SmoothTotientInput => z.2.1)
        ((w j h).1.witness_input.trans (props j h).1.1)).trans gens.1),
      recoveryWitness_degree_eq (w j h).2.witness _ (props j h).2.2.1 _
      ((congrArg (fun z : SmoothTotientInput => z.2.1)
        ((w j h).2.witness_input.trans (props j h).2.1)).trans gens.2)⟩
  obtain ⟨s,c,tier,compiled⟩ := recoveryScalarRun_runs_degree raw large width
    runner a cutoff w (fun j h => (props j h).1) (fun j h => (props j h).2) degrees
  refine ⟨s.prog,c.2,16*(c.1 : ℝ)+64*c.2+1,by positivity,?_⟩
  intro I promise b hb smooth κ bound
  let j : Raw := ⟨I.input,⟨I,rfl⟩⟩
  have proof := compiled j κ
  have valid := gives_wordsOf I.input
  obtain ⟨qubits, halts⟩ := proof.halts _ valid.1 valid.begins
  obtain ⟨W, width, answers, law⟩ := proof.out _ valid.1 valid.begins
  have budgetLe : (budgetTime c I.input.conductor (writtenFieldPrimeCap I.input.conductor I.input.generators) κ : ℝ) ≤ bound :=
    recoveryScalarDegreeBudget_bitSize I.input c (b := b) hb (by rwa [I.input_degree])
  have sure := recoveryScalarRun_sure I.input runner a cutoff solves (w j)
    (fun h => ⟨(props j h).1.1,(props j h).2.1⟩) I.Correct
    (fun h pr ar pv av z result => I.exactOutput promise h pr ar
      (fun w e => pv w (e.trans (props j h).1.1.symm))
      (fun w e => av w (e.trans (props j h).2.1.symm)) z result)
  refine ⟨qubits.mono budgetLe,_,W,budgetLe,width,halts,
    fun r mem occurs => (answers r mem occurs).imp_right fun ⟨z, ran, said⟩ => ⟨z,sure _ ran z rfl,said⟩,
    ?_⟩
  intro cert
  have hprep : I.input.prepare.isSome = true := I.certifiable_prepare_isSome cert
  have hmiss := recoveryScalarRun_prob_miss I.input runner a cutoff solves (w j) hprep
    ⟨(props j hprep).1.1, (props j hprep).2.1⟩ I.Correct
    (fun pr ar pv av => I.exactOutput_complete promise cert hprep pr ar
      (fun w e => pv w (e.trans (props j hprep).1.1.symm))
      (fun w e => av w (e.trans (props j hprep).2.1.symm)))
  have h34 : (3 / 4 : ENNReal) = ENNReal.ofReal (1 - 1 / 4) := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  exact longRuns_outputWeight_ge (x := enc I.input) (levels := ∅) law (by norm_num) (by norm_num) (h34 ▸ hmiss)

set_option maxHeartbeats 2400000 in
/-- Two-trial-per-query certified scalar recovery on the original two samples.
Each positive-weight branch reports failure or the original secret, and
certifiable instances recover the secret with probability at least `9 / 16`. -/
theorem certifiedRecovery_originalSamples_twoTrials :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : RecoveryOriginalScalar), I.RecoveryPromise →
      ∀ b : ℕ, 2 ≤ b → TotientSmooth I.m b →
      let κ := (wordsOf I.input).length
      let bound := Real.exp (C * periodSmoothSize I.m b ^ 2) * (1+(bitSize I.input : ℝ))^E
      QubitsOn P [κ] (wordsOf I.input) bound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ bound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (∀ r ∈ runs P [κ] T (wordsOf I.input) W, r.weight ≠ 0 →
          r.out = 0 ∨ ∃ z, I.Correct z ∧ Says r.out z) ∧
        (I.Certifiable →
          (9 / 16 : ℝ) ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  let : Nonempty SmoothTotientInstance := recoveryFiltrationNonempty
  obtain ⟨filtration,a,cutoff,solves⟩ := smoothTotientInstanceProgram
  obtain ⟨t,runner⟩ := exists_runner filtration
  let Raw := {x : RecoveryScalarInput // ∃ I : RecoveryOriginalScalar, I.input = x}
  let original (j : Raw) := j.2.choose
  have agrees (j : Raw) : (original j).input = j.val := j.2.choose_spec
  let raw (j : Raw) : RecoveryScalarInput := j.val
  have large (j : Raw) : 2 ≤ (raw j).conductor :=
    (congrArg RecoveryScalarInput.conductor (agrees j)) ▸ (original j).large
  let : ∀ j : Raw, NeZero (raw j).conductor := fun j => ⟨by have := large j; omega⟩
  have width (j : Raw) : (raw j).a₁.length = (raw j).conductor.totient := by
    change j.val.a₁.length = j.val.conductor.totient
    rw [← agrees j]
    let I := original j
    exact RecoveryScalarInput.ofSamples_width I.root I.gs I.q I.a₁ I.a₂ I.u₁ I.u₂ I.wx I.wh I.wy
  let w (j : Raw) (h : (raw j).prepare.isSome = true) :=
    (recoveryRawQueryInstances (original j) (raw j) (agrees j) h).choose
  have props (j : Raw) (h : (raw j).prepare.isSome = true) :=
    (recoveryRawQueryInstances (original j) (raw j) (agrees j) h).choose_spec
  obtain ⟨s,c,tier,compiled⟩ := recoveryScalarRetryRun_runs raw large width
    runner a cutoff w (fun j h => (props j h).1) (fun j h => (props j h).2)
  refine ⟨s.prog,c.2,16*(c.1 : ℝ)+64*c.2+1,by positivity,?_⟩
  intro I promise b hb smooth κ bound
  let j : Raw := ⟨I.input,⟨I,rfl⟩⟩
  have proof := compiled j κ
  have valid := gives_wordsOf I.input
  obtain ⟨qubits, halts⟩ := proof.halts _ valid.1 valid.begins
  obtain ⟨W, width, answers, law⟩ := proof.out _ valid.1 valid.begins
  have budgetLe : (budgetTime c I.input.conductor (totientPrimeCap I.input.conductor) κ : ℝ) ≤ bound :=
    recoveryScalarBudget_bitSize I.input c hb smooth
  have sure := recoveryScalarRetryRun_sure I.input runner a cutoff solves (w j)
    (fun h => ⟨(props j h).1.1,(props j h).2.1⟩) I.Correct
    (fun h pr ar pv av z result => I.exactOutput promise h pr ar
      (fun w e => pv w (e.trans (props j h).1.1.symm))
      (fun w e => av w (e.trans (props j h).2.1.symm)) z result)
  refine ⟨qubits.mono budgetLe,_,W,budgetLe,width,halts,
    fun r mem occurs => (answers r mem occurs).imp_right fun ⟨z, ran, said⟩ => ⟨z,sure _ ran z rfl,said⟩,
    ?_⟩
  intro cert
  have hprep : I.input.prepare.isSome = true := I.certifiable_prepare_isSome cert
  have hmiss := recoveryScalarRetryRun_prob_miss I.input runner a cutoff solves (w j) hprep
    ⟨(props j hprep).1.1, (props j hprep).2.1⟩ I.Correct
    (fun pr ar pv av => I.exactOutput_complete promise cert hprep pr ar
      (fun w e => pv w (e.trans (props j hprep).1.1.symm))
      (fun w e => av w (e.trans (props j hprep).2.1.symm)))
  have h716 : (7 / 16 : ENNReal) = ENNReal.ofReal (1 - 9 / 16) := by
    rw [show (1 - 9 / 16 : ℝ) = 7 / 16 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  exact longRuns_outputWeight_ge (x := enc I.input) (levels := ∅) law (by norm_num) (by norm_num) (h716 ▸ hmiss)

set_option maxHeartbeats 2400000 in
/-- Two-trial-per-query certified scalar recovery on the original two samples,
parameterized by intrinsic degree smoothness. Each positive-weight branch
reports failure or the original secret, and certifiable instances recover
the secret with probability at least `9 / 16`. -/
theorem certifiedRecovery_originalSamples_twoTrials_degree :
    ∃ (P : Prog Empty Empty) (E : ℕ) (C : ℝ), 0 < C ∧
      ∀ (I : RecoveryOriginalScalar), I.RecoveryPromise →
      ∀ b : ℕ, 2 ≤ b → DegreeSmooth (finrank ℚ I.F) b →
      let κ := (wordsOf I.input).length
      let bound := Real.exp (C * periodSmoothSize I.m b ^ 2) * (1+(bitSize I.input : ℝ))^E
      QubitsOn P [κ] (wordsOf I.input) bound ∧
      ∃ T W : ℕ, (T : ℝ) ≤ bound ∧ W ≤ T ∧ HaltsOn P [κ] (wordsOf I.input) T ∧
        (∀ r ∈ runs P [κ] T (wordsOf I.input) W, r.weight ≠ 0 →
          r.out = 0 ∨ ∃ z, I.Correct z ∧ Says r.out z) ∧
        (I.Certifiable →
          (9 / 16 : ℝ) ≤ outputWeight P [κ] T (wordsOf I.input)
            (fun out : BitVec W => ∃ z, I.Correct z ∧ Says out z)) := by
  classical
  let : Nonempty SmoothTotientInstance := recoveryFiltrationNonempty
  obtain ⟨filtration,a,cutoff,solves⟩ := smoothTotientInstanceProgram
  obtain ⟨t,runner⟩ := exists_runner filtration
  let Raw := {x : RecoveryScalarInput // ∃ I : RecoveryOriginalScalar, I.input = x}
  let original (j : Raw) := j.2.choose
  have agrees (j : Raw) : (original j).input = j.val := j.2.choose_spec
  let raw (j : Raw) : RecoveryScalarInput := j.val
  have large (j : Raw) : 2 ≤ (raw j).conductor :=
    (congrArg RecoveryScalarInput.conductor (agrees j)) ▸ (original j).large
  let : ∀ j : Raw, NeZero (raw j).conductor := fun j => ⟨by have := large j; omega⟩
  have width (j : Raw) : (raw j).a₁.length = (raw j).conductor.totient := by
    change j.val.a₁.length = j.val.conductor.totient
    rw [← agrees j]
    let I := original j
    exact RecoveryScalarInput.ofSamples_width I.root I.gs I.q I.a₁ I.a₂ I.u₁ I.u₂ I.wx I.wh I.wy
  let w (j : Raw) (h : (raw j).prepare.isSome = true) :=
    (recoveryRawQueryInstances (original j) (raw j) (agrees j) h).choose
  have props (j : Raw) (h : (raw j).prepare.isSome = true) :=
    (recoveryRawQueryInstances (original j) (raw j) (agrees j) h).choose_spec
  have degrees (j : Raw) (h : (raw j).prepare.isSome = true) :
      finrank ℚ (cyclotomicFixedField (w j h).1.witness.K (w j h).1.witness.generators) =
        writtenFieldDegree (raw j).conductor (raw j).generators ∧
      finrank ℚ (cyclotomicFixedField (w j h).2.witness.K (w j h).2.witness.generators) =
        writtenFieldDegree (raw j).conductor (raw j).generators := by
    have gens := RecoveryScalarInput.prepare_generators (raw j) h
    exact ⟨recoveryWitness_degree_eq (w j h).1.witness _ (props j h).1.2.1 _
      ((congrArg (fun z : SmoothTotientInput => z.2.1)
        ((w j h).1.witness_input.trans (props j h).1.1)).trans gens.1),
      recoveryWitness_degree_eq (w j h).2.witness _ (props j h).2.2.1 _
      ((congrArg (fun z : SmoothTotientInput => z.2.1)
        ((w j h).2.witness_input.trans (props j h).2.1)).trans gens.2)⟩
  obtain ⟨s,c,tier,compiled⟩ := recoveryScalarRetryRun_runs_degree raw large width
    runner a cutoff w (fun j h => (props j h).1) (fun j h => (props j h).2) degrees
  refine ⟨s.prog,c.2,16*(c.1 : ℝ)+64*c.2+1,by positivity,?_⟩
  intro I promise b hb smooth κ bound
  let j : Raw := ⟨I.input,⟨I,rfl⟩⟩
  have proof := compiled j κ
  have valid := gives_wordsOf I.input
  obtain ⟨qubits, halts⟩ := proof.halts _ valid.1 valid.begins
  obtain ⟨W, width, answers, law⟩ := proof.out _ valid.1 valid.begins
  have budgetLe : (budgetTime c I.input.conductor (writtenFieldPrimeCap I.input.conductor I.input.generators) κ : ℝ) ≤ bound :=
    recoveryScalarDegreeBudget_bitSize I.input c (b := b) hb (by rwa [I.input_degree])
  have sure := recoveryScalarRetryRun_sure I.input runner a cutoff solves (w j)
    (fun h => ⟨(props j h).1.1,(props j h).2.1⟩) I.Correct
    (fun h pr ar pv av z result => I.exactOutput promise h pr ar
      (fun w e => pv w (e.trans (props j h).1.1.symm))
      (fun w e => av w (e.trans (props j h).2.1.symm)) z result)
  refine ⟨qubits.mono budgetLe,_,W,budgetLe,width,halts,
    fun r mem occurs => (answers r mem occurs).imp_right fun ⟨z, ran, said⟩ => ⟨z,sure _ ran z rfl,said⟩,
    ?_⟩
  intro cert
  have hprep : I.input.prepare.isSome = true := I.certifiable_prepare_isSome cert
  have hmiss := recoveryScalarRetryRun_prob_miss I.input runner a cutoff solves (w j) hprep
    ⟨(props j hprep).1.1, (props j hprep).2.1⟩ I.Correct
    (fun pr ar pv av => I.exactOutput_complete promise cert hprep pr ar
      (fun w e => pv w (e.trans (props j hprep).1.1.symm))
      (fun w e => av w (e.trans (props j hprep).2.1.symm)))
  have h716 : (7 / 16 : ENNReal) = ENNReal.ofReal (1 - 9 / 16) := by
    rw [show (1 - 9 / 16 : ℝ) = 7 / 16 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  exact longRuns_outputWeight_ge (x := enc I.input) (levels := ∅) law (by norm_num) (by norm_num) (h716 ▸ hmiss)

end PrimeFiltration
