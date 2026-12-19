import PrimeFiltration.RecoveryWrittenReadout
import PrimeFiltration.RecoveryWrittenSamples
import PrimeFiltration.RecoveryWrittenCertificate

namespace PrimeFiltration

open QL QL.P01 Matrix Module NumberField
open scoped nonZeroDivisors

local notation "Rows" => List (List (List ℤ))

/-- For a promised query, the array of its written basis coordinates. -/
def recoveryQueryBasis (n r : ℕ) (query : SmoothTotientInput) :
    Fin query.2.2.2.1.length → Fin r → Fin n → ℚ :=
  fun j i u => ((query.2.2.2.1.get j).getD i.val []).getD u.val 0

theorem recoveryQueryBasis_poly {Γ : Ctx} {n r : Γ.ι → ℕ} {query : Γ.ι → SmoothTotientInput}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hq : Poly Γ query) :
    Poly Γ fun i => recoveryQueryBasis (n i) (r i) (query i) := by
  let basis := hq.snd.snd.snd.fst
  apply Poly.lam (PolyEnum.fin basis.un_length)
  apply Poly.lam (PolyEnum.fin hr.weaken)
  apply Poly.lam (PolyEnum.fin hn.weaken.weaken)
  let Δ := ((Γ.all fun i => Fin (query i).2.2.2.1.length).all fun p => Fin (r p.1)).all
    fun p => Fin (n p.1.1)
  have j : QL.Poly Δ (fun p => p.1.1.2.1) := Poly.var.weaken.weaken
  have i : QL.Poly Δ (fun p => p.1.2.1) := Poly.var.weaken
  have u : QL.Poly Δ (fun p => p.2.1) := Poly.var
  have row := basis.weaken.weaken.weaken.list_get_apply j
  exact (row.list_getD i.fin_val Poly.nil).list_getD u.fin_val (QL.Poly.const (0 : ℚ))

/-- Recover the modular secret after the augmented filtration has returned
its chain, in the original scalar-sample case. -/
noncomputable def recoveryFinishScalarAt (m n q : ℕ) [NeZero m] (gs : List ℕ)
    (inverse u₁ : Fin n → ℚ) (query : SmoothTotientInput) (rows : Rows) :
    Option (List ℤ) :=
  let T := ambientProductTable m n
  let C := integerBasisColumns (fixedIntegerRows m n gs)
  (recoveryWrittenPoint (recoveryQueryBasis n 3 query) 1 (reducedPower m n 0) rows).map
    fun point => List.ofFn (recoveryWrittenSecret T C q inverse u₁ (point 0))

noncomputable def recoveryFinishScalar (m q : ℕ) [NeZero m] (gs : List ℕ)
    (inverse u₁ : Fin m.totient → ℚ) (query : SmoothTotientInput) (rows : Rows) :
    Option (List ℤ) :=
  recoveryFinishScalarAt m m.totient q gs inverse u₁ query rows

theorem recoveryFinishScalar_poly {Γ : Ctx} {m q : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {gs : Γ.ι → List ℕ} {inverse u₁ : ∀ i, Fin (m i).totient → ℚ}
    {query : Γ.ι → SmoothTotientInput} {rows : Γ.ι → Rows}
    (hm : PolyU Γ m) (hq : Poly Γ q) (hg : Poly Γ gs)
    (hi : Poly Γ inverse) (hu₁ : Poly Γ u₁) (hquery : Poly Γ query) (hr : Poly Γ rows) :
    Poly Γ fun i => recoveryFinishScalar (m i) (q i) (gs i) (inverse i) (u₁ i) (query i) (rows i) := by
  let hn := Poly.un_totient hm
  let hT := ambientProductTable_poly hm hn
  let basis := fixedIntegerRows_poly hm hn hg
  let C := integerBasisColumns_poly hn basis
  let one := reducedPower_poly hm hn (QL.Poly.const 0)
  let written := recoveryQueryBasis_poly hn (Poly.un_const 3) hquery
  unfold recoveryFinishScalar recoveryFinishScalarAt
  dsimp only
  apply (recoveryWrittenPoint_poly hn (Poly.un_const 3) hquery.snd.snd.snd.fst.un_length written
    (QL.Poly.const (1 : Fin 3)) one hr).option_map
  apply Poly.ofFn_fun
  let Δ := Γ.ext (fun i => Fin 3 → Fin (m i).totient → ℚ) (fun i y =>
    recoveryWrittenPoint (recoveryQueryBasis (m i).totient 3 (query i)) 1
      (reducedPower (m i) (m i).totient 0) (rows i) = some y)
  have decoded : QL.Poly Δ (fun p => p.2.1) := Poly.var
  exact recoveryWrittenSecret_poly hn.weaken basis.un_length.weaken hq.weaken hT.weaken C.weaken
    hi.weaken hu₁.weaken (decoded.app (QL.Poly.const (0 : Fin 3)))

/-- The exact rational separation test on the public filtration. -/
noncomputable def recoveryPublicCheck (m n : ℕ) [NeZero m] (gs : List ℕ)
    (w : Fin 2 → ℚ) (wh : ℚ) (query : SmoothTotientInput) (rows : Rows) : Bool :=
  let G := recoveryWrittenTraceGram (ambientProductTable m n) (ambientAction m n (m-1))
    w (recoveryQueryBasis n 2 query)
  let cs := recoveryWrittenScalarCovolSq (fixedProductTable m n gs)
  recoveryCheck G cs wh (fixedIntegerRows m n gs).length rows

/-- Check the homogeneous filtration before performing the secret readout.
Both inputs are written filtration outputs. -/
noncomputable def recoveryFinishCertifiedScalarAt (m n q : ℕ) [NeZero m] (gs : List ℕ)
    (inverse u₁ : Fin n → ℚ) (publicQuery augmentedQuery : SmoothTotientInput)
    (wx wy wh : ℚ) (publicRows augmentedRows : Rows) : Option (List ℤ) :=
  if recoveryPublicCheck m n gs ![wx,wy] wh publicQuery publicRows then
    recoveryFinishScalarAt m n q gs inverse u₁ augmentedQuery augmentedRows
  else none

noncomputable def recoveryFinishCertifiedScalar (m q : ℕ) [NeZero m] (gs : List ℕ)
    (inverse u₁ : Fin m.totient → ℚ) (publicQuery augmentedQuery : SmoothTotientInput)
    (wx wy wh : ℚ) (publicRows augmentedRows : Rows) : Option (List ℤ) :=
  recoveryFinishCertifiedScalarAt m m.totient q gs inverse u₁ publicQuery augmentedQuery
    wx wy wh publicRows augmentedRows

theorem recoveryFinishCertifiedScalar_poly {Γ : Ctx} {m q : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {gs : Γ.ι → List ℕ} {inverse u₁ : ∀ i, Fin (m i).totient → ℚ}
    {publicQuery augmentedQuery : Γ.ι → SmoothTotientInput} {wx wy wh : Γ.ι → ℚ}
    {publicRows augmentedRows : Γ.ι → Rows}
    (hm : PolyU Γ m) (hq : Poly Γ q) (hg : Poly Γ gs)
    (hi : Poly Γ inverse) (hu₁ : Poly Γ u₁)
    (hpub : Poly Γ publicQuery) (haug : Poly Γ augmentedQuery)
    (hx : Poly Γ wx) (hy : Poly Γ wy) (hh : Poly Γ wh)
    (hpubRows : Poly Γ publicRows) (haugRows : Poly Γ augmentedRows) :
    Poly Γ fun i => recoveryFinishCertifiedScalar (m i) (q i) (gs i) (inverse i) (u₁ i)
      (publicQuery i) (augmentedQuery i) (wx i) (wy i) (wh i) (publicRows i) (augmentedRows i) := by
  let hn := Poly.un_totient hm
  let rows := fixedIntegerRows_poly hm hn hg
  let hT := ambientProductTable_poly hm hn
  let conj := ambientAction_poly hm hn (hm.toPoly.nat_sub (QL.Poly.const 1))
  let read := recoveryQueryBasis_poly hn (Poly.un_const 2) hpub
  let G := recoveryWrittenTraceGram_poly hn (Poly.un_const 2) hpub.snd.snd.snd.fst.un_length hT conj
    (hx.vecCons (hy.vecCons Poly.vecEmpty)) read
  let cs := recoveryWrittenScalarCovolSq_poly rows.un_length (fixedProductTable_poly hm hn hg)
  exact Poly.ite' (recoveryCheck_poly hpub.snd.snd.snd.fst.un_length rows.un_length.toPoly G cs hh hpubRows).eq_true
    (recoveryFinishScalar_poly hm hq hg hi hu₁ haug haugRows) Poly.none

open Matrix Module NumberField in
/-- If the returned rows represent the exact augmented chain and the
coordinate-one fiber isolates the first error, the written readout solves
the original modular sample equation. -/
theorem recoveryFinishScalarAt_recovers_given_rows
    {F : Type} [Field F] [NumberField F] {m n q : ℕ} [NeZero m] (gs : List ℕ)
    (X : HermitianLattice F (Fin 3) ℂ) (query : SmoothTotientInput)
    (basis : Basis (Fin query.2.2.2.1.length) ℤ (X.carrierModule.restrictScalars ℤ))
    (write : F →ₗ[ℤ] (Fin n → ℚ)) (inj : Function.Injective write)
    (basis_written : recoveryQueryBasis n 3 query =
      fun j i => write ((basis j : Fin 3 → F) i))
    (one_written : reducedPower m n 0 = write 1)
    (B : Basis (Fin (fixedIntegerRows m n gs).length) ℤ (𝓞 F))
    (C_written : ∀ j, (integerBasisColumns (fixedIntegerRows m n gs)).col j = write (B j))
    (product_written : ∀ x y, periodProduct (ambientProductTable m n)
      (write x) (write y) = write (x*y))
    (a₁ u₁ v inverse : 𝓞 F) (secret : PrimeResidue F q)
    (inv : primeReduce F q a₁ * primeReduce F q inverse = 1)
    (sample : primeReduce F q u₁ = primeReduce F q a₁ * secret + primeReduce F q v)
    {rows : Rows} (valid : IsFiltrationInBasis X basis rows)
    {W : X.SaturatedSubmodule} (term : IsTerm X W) {point : Fin 3 → F}
    (mem : point ∈ W.1) (coord : point 1 = 1) (error : point 0 = v)
    (isolated : ∀ y ∈ W.1, y 1 = 1 → y = point) :
    ∃ output : Fin (fixedIntegerRows m n gs).length → ℤ,
      recoveryFinishScalarAt m n q gs (write inverse) (write u₁) query rows = some (List.ofFn output) ∧
      primeReduce F q (B.equivFun.symm output) = secret := by
  let writeInt := write.comp ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
  have injInt : Function.Injective writeInt := inj.comp Subtype.val_injective
  let T := ambientProductTable m n
  let C := integerBasisColumns (fixedIntegerRows m n gs)
  let output := recoveryWrittenSecret T C q (write inverse) (write u₁) (write v)
  refine ⟨output, ?_, ?_⟩
  · unfold recoveryFinishScalarAt
    dsimp only
    rw [basis_written, one_written, recoveryWrittenPoint_eq X basis write inj,
      recoveryReadPoint_of_isolated basis 1 valid term mem coord isolated]
    simp [output, T, C, error]
  · exact recoveryWrittenSecret_recovers writeInt injInt B T C C_written
      (fun x y => by exact product_written (x : F) (y : F)) q a₁ u₁ v inverse secret inv sample

open Matrix Module NumberField in
/-- If the returned rows represent the exact augmented chain and the
coordinate-one fiber isolates the first error, the written readout solves
the original modular sample equation. -/
theorem recoveryFinishScalar_recovers_given_rows
    {F : Type} [Field F] [NumberField F] {m q : ℕ} [NeZero m] (gs : List ℕ)
    (X : HermitianLattice F (Fin 3) ℂ) (query : SmoothTotientInput)
    (basis : Basis (Fin query.2.2.2.1.length) ℤ (X.carrierModule.restrictScalars ℤ))
    (write : F →ₗ[ℤ] (Fin m.totient → ℚ)) (inj : Function.Injective write)
    (basis_written : recoveryQueryBasis m.totient 3 query =
      fun j i => write ((basis j : Fin 3 → F) i))
    (one_written : reducedPower m m.totient 0 = write 1)
    (B : Basis (Fin (fixedIntegerRows m m.totient gs).length) ℤ (𝓞 F))
    (C_written : ∀ j, (integerBasisColumns (fixedIntegerRows m m.totient gs)).col j = write (B j))
    (product_written : ∀ x y, periodProduct (ambientProductTable m m.totient)
      (write x) (write y) = write (x*y))
    (a₁ u₁ v inverse : 𝓞 F) (secret : PrimeResidue F q)
    (inv : primeReduce F q a₁ * primeReduce F q inverse = 1)
    (sample : primeReduce F q u₁ = primeReduce F q a₁ * secret + primeReduce F q v)
    {rows : Rows} (valid : IsFiltrationInBasis X basis rows)
    {W : X.SaturatedSubmodule} (term : IsTerm X W) {point : Fin 3 → F}
    (mem : point ∈ W.1) (coord : point 1 = 1) (error : point 0 = v)
    (isolated : ∀ y ∈ W.1, y 1 = 1 → y = point) :
    ∃ output : Fin (fixedIntegerRows m m.totient gs).length → ℤ,
      recoveryFinishScalar m q gs (write inverse) (write u₁) query rows = some (List.ofFn output) ∧
      primeReduce F q (B.equivFun.symm output) = secret :=
  recoveryFinishScalarAt_recovers_given_rows gs X query basis write inj basis_written one_written B
    C_written product_written a₁ u₁ v inverse secret inv sample valid term mem coord error isolated

section ExactCertificate

variable {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {m} ℚ K] {ζ : K}

theorem recoveryQueryBasis_ofFn {d n r : ℕ}
    (B : Fin d → Fin r → Fin n → ℚ) (m rank : ℕ) (gs : List ℕ)
    (G : List (List (List ℚ))) :
    let query : SmoothTotientInput :=
      (m,gs,rank,List.ofFn fun j => List.ofFn fun i => List.ofFn (B j i),G)
    recoveryQueryBasis n r query = fun j => B (j.cast List.length_ofFn) := by
  intro query
  funext j i u
  simp [recoveryQueryBasis, query, i.isLt, u.isLt]
  rfl

/-- A basis in the indexing convention of the serialized query. -/
noncomputable def recoveryEncodedBasis (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    {r N : ℕ} (X : HermitianLattice (cyclotomicFixedField K gs) (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K gs)) :
    Basis (Fin (smoothTotientInput root gs X basis G).2.2.2.1.length) ℤ
      (X.carrierModule.restrictScalars ℤ) :=
  basis.reindex (finCongr List.length_ofFn.symm)

theorem recoveryEncodedBasis_apply (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    {r N : ℕ} (X : HermitianLattice (cyclotomicFixedField K gs) (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K gs))
    (j : Fin (smoothTotientInput root gs X basis G).2.2.2.1.length) :
    recoveryEncodedBasis root gs X basis G j = basis (j.cast List.length_ofFn) := by
  unfold recoveryEncodedBasis
  rw [Basis.reindex_apply]
  congr 1

theorem recoveryEncodedBasis_valid (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    {r N : ℕ} (X : HermitianLattice (cyclotomicFixedField K gs) (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K gs))
    {rows : Rows} (valid : IsFiltrationInBasis X basis rows) :
    IsFiltrationInBasis X (recoveryEncodedBasis root gs X basis G) rows := by
  obtain ⟨chain, written, sorted, present⟩ := valid
  refine ⟨chain, written.imp ?_, sorted, present⟩
  intro term W h
  have len : (smoothTotientInput root gs X basis G).2.2.2.1.length = N := List.length_ofFn
  refine ⟨fun rr hr => (h.1 rr hr).trans len.symm, ?_⟩
  rw [h.2]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  apply exists_congr
  intro rr
  have sumEq :
      (∑ i, rr.getD i.val 0 •
        (recoveryEncodedBasis root gs X basis G i : Fin r → cyclotomicFixedField K gs)) =
        ∑ i, rr.getD i.val 0 • (basis i : Fin r → cyclotomicFixedField K gs) := by
    apply Fintype.sum_equiv (finCongr len)
    intro j
    rw [recoveryEncodedBasis_apply, finCongr_apply]
    rfl
  rw [sumEq]

theorem recoveryQueryBasis_encoded (root : IsPrimitiveRoot ζ m) (gs : List (ZMod m)ˣ)
    {r N : ℕ} (X : HermitianLattice (cyclotomicFixedField K gs) (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K gs)) :
    let b := root.powerBasis ℚ
    let Q := smoothTotientInput root gs X basis G
    recoveryQueryBasis b.dim r Q = fun j k =>
      b.basis.equivFun (((recoveryEncodedBasis root gs X basis G j : Fin r → cyclotomicFixedField K gs) k :
        cyclotomicFixedField K gs) : K) := by
  intro b Q
  let B (j : Fin N) (k : Fin r) :=
    b.basis.equivFun (((basis j : Fin r → cyclotomicFixedField K gs) k : cyclotomicFixedField K gs) : K)
  let P : SmoothTotientInput :=
    (m, Q.2.1, r, List.ofFn fun j => List.ofFn fun k => List.ofFn (B j k), Q.2.2.2.2)
  have eq : Q = P := by simp [Q, P, B, b, smoothTotientInput, ambientPowerCoords, Basis.equivFun_apply]
  have written (Q' : SmoothTotientInput) (same : Q' = P) (len : Q'.2.2.2.1.length = N) :
      recoveryQueryBasis b.dim r Q' = fun j => B (j.cast len) := by
    subst Q'
    exact recoveryQueryBasis_ofFn B m r _ _
  rw [written Q eq List.length_ofFn]
  funext j k
  rw [recoveryEncodedBasis_apply]
  rfl

/-- An isolated coordinate-one point in the exact returned chain gives
the original secret in the computed integral basis. -/
theorem recoveryFinishScalarAt_encoded (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) {q N : ℕ}
    (X : HermitianLattice (cyclotomicFixedField K gs) (Fin 3) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (G : Matrix (Fin 3) (Fin 3) (cyclotomicFixedField K gs))
    (a₁ u₁ v inverse : 𝓞 (cyclotomicFixedField K gs))
    (secret : PrimeResidue (cyclotomicFixedField K gs) q)
    (inv : primeReduce _ q a₁ * primeReduce _ q inverse = 1)
    (sample : primeReduce _ q u₁ = primeReduce _ q a₁ * secret + primeReduce _ q v)
    {rows : Rows} (valid : IsFiltrationInBasis X basis rows)
    {W : X.SaturatedSubmodule} (term : IsTerm X W)
    {point : Fin 3 → cyclotomicFixedField K gs}
    (mem : point ∈ W.1) (coord : point 1 = 1) (error : point 0 = v)
    (isolated : ∀ y ∈ W.1, y 1 = 1 → y = point) :
    let F := cyclotomicFixedField K gs
    let b := root.powerBasis ℚ
    let ids := gs.map fun g => g.val.val
    let d := (fixedIntegerRows m b.dim ids).length
    let write (e : 𝓞 F) := b.basis.equivFun (((e : F) : K))
    ∃ B : Basis (Fin d) ℤ (𝓞 F),
      (∀ j, (integerBasisColumns (fixedIntegerRows m b.dim ids)).col j = write (B j)) ∧
      ∃ z : Fin d → ℤ,
        recoveryFinishScalarAt m b.dim q ids (write inverse) (write u₁)
          (smoothTotientInput root gs X basis G) rows = some (List.ofFn z) ∧
        primeReduce F q (B.equivFun.symm z) = secret := by
  intro F b ids d write
  let f : F →ₗ[ℤ] (Fin b.dim → ℚ) :=
    (b.basis.equivFun.toLinearMap.comp F.val.toLinearMap).restrictScalars ℤ
  have injective : Function.Injective f := b.basis.equivFun.injective.comp Subtype.val_injective
  have one : reducedPower m b.dim 0 = f 1 := by
    rw [reducedPower_correct root b.basis (fun j => by
      rw [b.basis_eq_pow, show b.gen = ζ from root.powerBasis_gen ℚ]), pow_zero]
    rfl
  have product (a b' : F) : periodProduct (ambientProductTable m b.dim) (f a) (f b') = f (a*b') := by
    apply b.basis.equivFun.symm.injective
    rw [decode_periodProduct_of_table (ambientProductTable_correct root)]
    change b.basis.equivFun.symm (b.basis.equivFun (a : K)) *
      b.basis.equivFun.symm (b.basis.equivFun (b' : K)) =
      b.basis.equivFun.symm (b.basis.equivFun ((a*b' : F) : K))
    simp only [LinearEquiv.symm_apply_apply, IntermediateField.coe_mul]
  obtain ⟨B,cols⟩ := fixedIntegerRows_basis root gs
  refine ⟨B,cols,?_⟩
  exact recoveryFinishScalarAt_recovers_given_rows ids X _ (recoveryEncodedBasis root gs X basis G)
    f injective (recoveryQueryBasis_encoded root gs X basis G) one B cols product
    a₁ u₁ v inverse secret inv sample (recoveryEncodedBasis_valid root gs X basis G valid)
    term mem coord error isolated

/-- On the precise input encoding and any exact homogeneous filtration,
the computed public certificate tests the manuscript's strict inequality. -/
theorem recoveryPublicCheckAt_iff (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) {N : ℕ} (w : Fin 2 → ℚ)
    (X : HermitianLattice (cyclotomicFixedField K gs) (Fin 2) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (gram : ∀ v, X.metric.gram v = (Matrix.diagonal fun k => (w k : cyclotomicFixedField K gs)).map v)
    (positive : 0 < X.rank) {rows : Rows} (valid : IsFiltrationInBasis X basis rows)
    {wh : ℚ} {weight : ℝ} (hw : 0 < weight) (hwSq : (wh : ℝ) = weight ^ 2) :
    recoveryPublicCheck m (root.powerBasis ℚ).dim (gs.map fun g => g.val.val) w wh
      (smoothTotientInput root gs X basis (Matrix.diagonal fun k => (w k : cyclotomicFixedField K gs)))
      rows = true ↔ 2 * weight < recoveryDeterminant X := by
  let F := cyclotomicFixedField K gs
  let b := root.powerBasis ℚ
  let ids := gs.map fun g => g.val.val
  let D := diagonal fun k => (w k : F)
  let Q := smoothTotientInput root gs X basis D
  let basis' := recoveryEncodedBasis root gs X basis D
  obtain ⟨β, table⟩ := fixedProductTable_correct root gs
  have dEq : (fixedIntegerRows m b.dim ids).length = finrank ℚ F :=
    ((finrank_eq_card_basis (β.localizationLocalization ℚ (nonZeroDivisors ℤ) F)).trans
      (Fintype.card_fin _)).symm
  unfold recoveryPublicCheck
  dsimp only
  rw (occs := .pos [2]) [dEq]
  refine recoveryCheck_iff X basis' positive (recoveryEncodedBasis_valid root gs X basis D valid) _ ?_ hw ?_ hwSq
  · rw [recoveryQueryBasis_encoded root gs X basis D]
    exact recoveryWrittenTraceGram_correct root F w X basis' gram
  · rw [recoveryWrittenScalarCovolSq_eq table, recoveryScalarCovolSq_eq]

/-- On the precise input encoding and any exact homogeneous filtration,
the computed public certificate tests the manuscript's strict inequality. -/
theorem recoveryPublicCheck_iff (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) {N : ℕ} (w : Fin 2 → ℚ)
    (X : HermitianLattice (cyclotomicFixedField K gs) (Fin 2) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (gram : ∀ v, X.metric.gram v = (Matrix.diagonal fun k => (w k : cyclotomicFixedField K gs)).map v)
    (positive : 0 < X.rank) {rows : Rows} (valid : IsFiltrationInBasis X basis rows)
    {wh : ℚ} {weight : ℝ} (hw : 0 < weight) (hwSq : (wh : ℝ) = weight ^ 2) :
    recoveryPublicCheck m m.totient (gs.map fun g => g.val.val) w wh
      (smoothTotientInput root gs X basis (Matrix.diagonal fun k => (w k : cyclotomicFixedField K gs)))
      rows = true ↔ 2 * weight < recoveryDeterminant X := by
  have dim := (root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank m K)
  rw [← dim]
  exact recoveryPublicCheckAt_iff root gs w X basis gram positive valid hw hwSq

/-- Acceptance implies separation for every planted ratio in the promised support. -/
theorem recoveryPublicCheck_separates (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) {N : ℕ} (w : Fin 2 → ℚ)
    (X : HermitianLattice (cyclotomicFixedField K gs) (Fin 2) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (gram : ∀ v, X.metric.gram v = (Matrix.diagonal fun k => (w k : cyclotomicFixedField K gs)).map v)
    (positive : 0 < X.rank) {rows : Rows} (valid : IsFiltrationInBasis X basis rows)
    {wh : ℚ} {weight : ℝ} (hw : 0 < weight) (hwSq : (wh : ℝ) = weight ^ 2)
    {plantedRatio : ℝ} (support : plantedRatio ≤ 2 * weight)
    (accept : recoveryPublicCheck m m.totient (gs.map fun g => g.val.val) w wh
      (smoothTotientInput root gs X basis (Matrix.diagonal fun k => (w k : cyclotomicFixedField K gs)))
      rows = true) :
    plantedRatio < recoveryDeterminant X :=
  support.trans_lt ((recoveryPublicCheck_iff root gs w X basis gram positive valid hw hwSq).mp accept)

/-- With exact public rows, a reported modular secret must satisfy
the separated-case readout specification. -/
theorem recoveryFinishCertifiedScalar_correct (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) {N q : ℕ} (wx wy : ℚ)
    (X : HermitianLattice (cyclotomicFixedField K gs) (Fin 2) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (gram : ∀ v, X.metric.gram v =
      (diagonal fun k => ((![wx,wy] : Fin 2 → ℚ) k : cyclotomicFixedField K gs)).map v)
    (positive : 0 < X.rank) {publicRows augmentedRows : Rows}
    (valid : IsFiltrationInBasis X basis publicRows)
    {wh : ℚ} {weight plantedRatio : ℝ} (hw : 0 < weight)
    (hwSq : (wh : ℝ) = weight ^ 2) (support : plantedRatio ≤ 2 * weight)
    (inverse u₁ : Fin m.totient → ℚ) (augmentedQuery : SmoothTotientInput)
    {good : List ℤ → Prop}
    (readout : plantedRatio < recoveryDeterminant X → ∀ out,
      recoveryFinishScalar m q (gs.map fun g => g.val.val) inverse u₁ augmentedQuery
        augmentedRows = some out → good out)
    (out : List ℤ)
    (result : recoveryFinishCertifiedScalar m q (gs.map fun g => g.val.val) inverse u₁
      (smoothTotientInput root gs X basis
        (diagonal fun k => ((![wx,wy] : Fin 2 → ℚ) k : cyclotomicFixedField K gs)))
      augmentedQuery wx wy wh publicRows augmentedRows = some out) : good out := by
  unfold recoveryFinishCertifiedScalar recoveryFinishCertifiedScalarAt at result
  split at result
  next accept =>
    exact readout
      (recoveryPublicCheck_separates root gs ![wx,wy] X basis gram positive valid hw hwSq support accept)
      out result
  next => contradiction

end ExactCertificate

end PrimeFiltration
