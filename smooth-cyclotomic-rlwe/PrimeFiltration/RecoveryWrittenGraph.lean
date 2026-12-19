import PrimeFiltration.RecoveryCongruences
import PrimeFiltration.RecoveryWrittenSamples
import PrimeFiltration.SmoothTotientInstance

namespace PrimeFiltration

open QL Matrix Module NumberField

/-- The explicit block-triangular basis constructor in ambient coordinates. -/
def recoveryWrittenGraphEntry {n l d t r : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (C : Matrix (Fin n) (Fin l) ℚ) (q : ℕ)
    (lift : Matrix (Fin t) (Fin d) (Fin n → ℚ)) (e : Fin r ≃ Fin d ⊕ Fin t)
    (s : Fin d ⊕ Fin t) (j : Fin l) (k : Fin r) : Fin n → ℚ :=
  match e k with
  | .inl p => if s = .inl p then C.col j else 0
  | .inr p => match s with
    | .inl a => periodProduct T (lift p a) (C.col j)
    | .inr a => if a = p then (q : ℚ) • C.col j else 0

/-- Each written graph column is exactly an integral basis vector of the
congruence lattice used by the filtration theorem. -/
theorem recoveryWrittenGraphEntry_eq {F : Type} [Field F] [NumberField F]
    {n l d t r q : ℕ} (write : F →ₗ[ℤ] (Fin n → ℚ))
    (T : Fin n → Fin n → Fin n → ℚ) (C : Matrix (Fin n) (Fin l) ℚ)
    (basis : Basis (Fin l) ℤ (𝓞 F)) (cols : ∀ j, C.col j = write (basis j))
    (mul : ∀ x y : F, periodProduct T (write x) (write y) = write (x*y))
    (A : Matrix (Fin t) (Fin d) (PrimeResidue F q))
    (B : Matrix (Fin t) (Fin d) (𝓞 F)) (hB : B.map (primeReduce F q) = A)
    (e : Fin r ≃ Fin d ⊕ Fin t) (metric : Metric F (Fin r) ℂ) (hq : q ≠ 0)
    (s : Fin d ⊕ Fin t) (j : Fin l) (k : Fin r) :
    recoveryWrittenGraphEntry T C q (B.map fun a => write a) e s j k =
      write ((recoveryGraphBasisFrom basis A B hB e metric hq (s,j) : Fin r → F) k) := by
  classical
  rw [recoveryGraphBasisFrom_apply]
  unfold recoveryWrittenGraphEntry
  change _ = write ((primeGraphCoordinates q B (Pi.single s (basis j)) (e k) : 𝓞 F) : F)
  cases ek : e k with
  | inl p =>
    change (if s = .inl p then C.col j else 0) = write ((Pi.single (M := fun _ => 𝓞 F) s (basis j) (.inl p) : 𝓞 F) : F)
    by_cases same : s = .inl p
    · subst s
      simp [cols]
    · simp [same]
  | inr p =>
    cases s with
    | inl a =>
      have v : (fun i => Pi.single (M := fun _ => 𝓞 F) (.inl a : Fin d ⊕ Fin t) (basis j) (.inl i)) =
          Pi.single (M := fun _ => 𝓞 F) a (basis j) := by
        ext i
        by_cases eq : i = a <;> simp [eq]
      change periodProduct T (write (B p a)) (C.col j) =
        write (((B *ᵥ (fun i => Pi.single (M := fun _ => 𝓞 F) (.inl a : Fin d ⊕ Fin t) (basis j) (.inl i))) p +
          (q : 𝓞 F) * Pi.single (M := fun _ => 𝓞 F) (.inl a : Fin d ⊕ Fin t) (basis j) (.inr p) : 𝓞 F) : F)
      rw [v, cols, mul]
      simp [mulVec, dotProduct, Pi.single_apply]
    | inr a =>
      have v : (fun i => Pi.single (M := fun _ => 𝓞 F) (.inr a : Fin d ⊕ Fin t) (basis j) (.inl i)) = 0 := by
        ext i
        simp
      change (if a = p then (q : ℚ) • C.col j else 0) =
        write (((B *ᵥ (fun i => Pi.single (M := fun _ => 𝓞 F) (.inr a : Fin d ⊕ Fin t) (basis j) (.inl i))) p +
          (q : 𝓞 F) * Pi.single (M := fun _ => 𝓞 F) (.inr a : Fin d ⊕ Fin t) (basis j) (.inr p) : 𝓞 F) : F)
      rw [v, mulVec_zero]
      by_cases eq : a = p
      · subst a
        simp only [ite_true, cols, Pi.zero_apply, Pi.single_eq_same, zero_add, map_mul,
          map_natCast, Nat.cast_smul_eq_nsmul]
        rw [← nsmul_eq_mul, map_nsmul]
      · simp [eq]

/-- Column order used by the scalar homogeneous query writer. -/
def recoveryPairIndex (l : ℕ) : Fin (l+l) ≃ (Fin 1 ⊕ Fin 1) × Fin l :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.uniqueProd (Fin l) (Fin 1)).symm
    (Equiv.uniqueProd (Fin l) (Fin 1)).symm)).trans (Equiv.sumProdDistrib _ _ _).symm

/-- Column order used by the scalar augmented query writer. -/
def recoveryTripleIndex (l : ℕ) : Fin (l+l+l) ≃ (Fin 2 ⊕ Fin 1) × Fin l :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr
    ((recoveryPairIndex l).trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)))
    (Equiv.uniqueProd (Fin l) (Fin 1)).symm)).trans (Equiv.sumProdDistrib _ _ _).symm

private theorem pairIndex_left {l : ℕ} (i : Fin l) :
    recoveryPairIndex l (i.castAdd l) = (.inl 0,i) := by
  simp [recoveryPairIndex, finSumFinEquiv_symm_apply_castAdd]

private theorem pairIndex_right {l : ℕ} (i : Fin l) :
    recoveryPairIndex l (i.natAdd l) = (.inr 0,i) := by
  unfold recoveryPairIndex
  rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

private theorem tripleIndex_left {l : ℕ} (i : Fin l) :
    recoveryTripleIndex l ((i.castAdd l).castAdd l) = (.inl 0,i) := by
  simp [recoveryTripleIndex, finSumFinEquiv_symm_apply_castAdd, pairIndex_left]
  rfl

private theorem tripleIndex_middle {l : ℕ} (i : Fin l) :
    recoveryTripleIndex l ((i.natAdd l).castAdd l) = (.inl 1,i) := by
  unfold recoveryTripleIndex
  rw [Equiv.trans_apply, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  change (Sum.inl (finSumFinEquiv (recoveryPairIndex l (i.natAdd l)).1),
    (recoveryPairIndex l (i.natAdd l)).2) = _
  rw [pairIndex_right]
  rfl

private theorem tripleIndex_right {l : ℕ} (i : Fin l) :
    recoveryTripleIndex l (i.natAdd (l+l)) = (.inr 0,i) := by
  simp [recoveryTripleIndex, finSumFinEquiv_symm_apply_natAdd]

theorem recoveryHomogeneousRows_graph {n l : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin l) ℚ) (q : ℕ) (A : Fin n → ℚ) :
    recoveryHomogeneousRows T C q A =
      List.ofFn fun i : Fin (l+l) => List.ofFn fun k : Fin 2 =>
        List.ofFn (recoveryWrittenGraphEntry T C q (fun _ _ => A) finSumFinEquiv.symm
          (recoveryPairIndex l i).1 (recoveryPairIndex l i).2 k) := by
  unfold recoveryHomogeneousRows
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left, pairIndex_left]
    simp [List.ofFn_succ, recoveryWrittenGraphEntry, show finSumFinEquiv.symm (0 : Fin 2) =
      (Sum.inl 0 : Fin 1 ⊕ Fin 1) from rfl, show finSumFinEquiv.symm (1 : Fin 2) =
      (Sum.inr 0 : Fin 1 ⊕ Fin 1) from rfl]
  · rw [Fin.append_right, pairIndex_right]
    simp [List.ofFn_succ, recoveryWrittenGraphEntry, show finSumFinEquiv.symm (0 : Fin 2) =
      (Sum.inl 0 : Fin 1 ⊕ Fin 1) from rfl, show finSumFinEquiv.symm (1 : Fin 2) =
      (Sum.inr 0 : Fin 1 ⊕ Fin 1) from rfl]
    exact (List.ofFn_const _ _).symm

theorem recoveryAugmentedRows_graph {n l : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin l) ℚ) (q : ℕ) (A u : Fin n → ℚ) :
    recoveryAugmentedRows T C q A u =
      List.ofFn fun i : Fin (l+l+l) => List.ofFn fun k : Fin 3 =>
        List.ofFn (recoveryWrittenGraphEntry T C q (fun _ j => ![A,u] j) finSumFinEquiv.symm
          (recoveryTripleIndex l i).1 (recoveryTripleIndex l i).2 k) := by
  unfold recoveryAugmentedRows
  dsimp only
  rw [← List.ofFn_fin_append, ← List.ofFn_fin_append]
  congr 1
  funext i
  have ex : finSumFinEquiv.symm (0 : Fin 3) = (Sum.inl 0 : Fin 2 ⊕ Fin 1) := rfl
  have eh : finSumFinEquiv.symm (1 : Fin 3) = (Sum.inl 1 : Fin 2 ⊕ Fin 1) := rfl
  have ey : finSumFinEquiv.symm (2 : Fin 3) = (Sum.inr 0 : Fin 2 ⊕ Fin 1) := rfl
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · rw [Fin.append_left, Fin.append_left, tripleIndex_left]
      simp [List.ofFn_succ, recoveryWrittenGraphEntry, ex, eh, ey]; exact (List.ofFn_const _ _).symm
    · rw [Fin.append_left, Fin.append_right, tripleIndex_middle]
      simp [List.ofFn_succ, recoveryWrittenGraphEntry, ex, eh, ey]; exact (List.ofFn_const _ _).symm
  · rw [Fin.append_right, tripleIndex_right]
    simp [List.ofFn_succ, recoveryWrittenGraphEntry, ex, eh, ey]; exact (List.ofFn_const _ _).symm

/-- The polynomial writer produces the filtration query on the actual
graph lattice, using the same basis for the returned integer rows. -/
theorem recoveryWrittenGraph_query {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) {l d t r q N : ℕ}
    (β : Basis (Fin l) ℤ (𝓞 (cyclotomicFixedField K gs)))
    (A : Matrix (Fin t) (Fin d) (PrimeResidue (cyclotomicFixedField K gs) q))
    (B : Matrix (Fin t) (Fin d) (𝓞 (cyclotomicFixedField K gs)))
    (lift : B.map (primeReduce (cyclotomicFixedField K gs) q) = A) (hq : q ≠ 0)
    (e : Fin r ≃ Fin d ⊕ Fin t) (idx : Fin N ≃ (Fin d ⊕ Fin t) × Fin l)
    (w : Fin r → ℚ) (wpos : ∀ i, 0 < w i)
    (C : Matrix (Fin (root.powerBasis ℚ).dim) (Fin l) ℚ)
    (hC : ∀ j, C.col j = (root.powerBasis ℚ).basis.equivFun
      (((β j : 𝓞 (cyclotomicFixedField K gs)) : cyclotomicFixedField K gs) : K)) :
    let n := (root.powerBasis ℚ).dim
    let T := ambientProductTable m n
    let coords := (root.powerBasis ℚ).basis.equivFun
    let X := recoveryGraphLattice A e (recoveryWeightMetric w wpos)
    let G : Matrix (Fin r) (Fin r) (cyclotomicFixedField K gs) := diagonal fun i => w i
    ∃ b : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ),
      smoothTotientInput root gs X b G =
        (m, gs.map fun u => u.val.val, r,
          List.ofFn fun j => List.ofFn fun k => List.ofFn
            (recoveryWrittenGraphEntry T C q (B.map fun z => coords
              (((z : 𝓞 (cyclotomicFixedField K gs)) : cyclotomicFixedField K gs) : K))
              e (idx j).1 (idx j).2 k),
          recoveryDiagonalRows (coords 1) w) := by
  intro n T coords X G
  let F := cyclotomicFixedField K gs
  let f : F →ₗ[ℤ] (Fin n → ℚ) :=
    (coords.toLinearMap.comp (cyclotomicFixedField K gs).val.toLinearMap).restrictScalars ℤ
  have hMul (x y : F) : periodProduct T (f x) (f y) = f (x*y) := by
    apply coords.symm.injective
    rw [decode_periodProduct_of_table (ambientProductTable_correct root)]
    change coords.symm (coords (x : K)) * coords.symm (coords (y : K)) =
      coords.symm (coords ((x*y : F) : K))
    simp
  let b : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ) :=
    (recoveryGraphBasisFrom β A B lift e (recoveryWeightMetric w wpos) hq).reindex idx.symm
  refine ⟨b, ?_⟩
  have rows (j : Fin N) (k : Fin r) :
      ambientPowerCoords root (((b j : Fin r → F) k) : K) =
        List.ofFn (recoveryWrittenGraphEntry T C q (B.map fun z => coords (((z : 𝓞 F) : F) : K))
          e (idx j).1 (idx j).2 k) := by
    unfold ambientPowerCoords
    dsimp only
    apply congrArg List.ofFn
    funext a
    change f ((b j : Fin r → F) k) a = _
    have eq := recoveryWrittenGraphEntry_eq f T C β hC hMul A B lift e
      (recoveryWeightMetric w wpos) hq (idx j).1 (idx j).2 k
    have coord : (b j : Fin r → F) =
        (recoveryGraphBasisFrom β A B lift e (recoveryWeightMetric w wpos) hq (idx j) :
          Fin r → F) := by
      exact congrArg Subtype.val
        ((recoveryGraphBasisFrom β A B lift e (recoveryWeightMetric w wpos) hq).reindex_apply idx.symm j)
    rw [coord]
    exact congrFun eq.symm a
  have gram (i j : Fin r) : ambientPowerCoords root (G i j : K) =
      List.ofFn (if i = j then w i • coords 1 else 0) := by
    unfold ambientPowerCoords G
    dsimp only
    apply congrArg List.ofFn
    funext k
    by_cases same : i = j
    · subst j
      have eq := congrFun (coords.map_smul (w i) (1 : K)) k
      simpa [diagonal, coords, Algebra.smul_def] using eq
    · simp [diagonal, same]
  simp [smoothTotientInput, rows, gram, recoveryDiagonalRows, ← List.map_eq_flatMap]


/-- Both scalar graph queries use the particular bases written by the
preprocessor, including the augmentation coordinate in the middle. -/
theorem recoveryScalarQueries_correct {m : ℕ} [NeZero m] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {m} ℚ K] {ζ : K} (root : IsPrimitiveRoot ζ m)
    (gs : List (ZMod m)ˣ) {q : ℕ} (hq : q ≠ 0)
    (A u : 𝓞 (cyclotomicFixedField K gs)) (wx wh wy : ℚ)
    (hx : 0 < wx) (hh : 0 < wh) (hy : 0 < wy) :
    let F := cyclotomicFixedField K gs
    let coords := (root.powerBasis ℚ).basis.equivFun
    let n := (root.powerBasis ℚ).dim
    let C := integerBasisColumns (fixedIntegerRows m n (gs.map fun g => g.val.val))
    let l := (fixedIntegerRows m n (gs.map fun g => g.val.val)).length
    let B₁ : Matrix (Fin 1) (Fin 1) (𝓞 F) := fun _ _ => A
    let B₂ : Matrix (Fin 1) (Fin 2) (𝓞 F) := fun _ j => ![A,u] j
    let w₁ : Fin 2 → ℚ := ![wx,wy]
    let w₂ : Fin 3 → ℚ := ![wx,wh,wy]
    let p₁ : ∀ i, 0 < w₁ i := by intro i; fin_cases i <;> assumption
    let p₂ : ∀ i, 0 < w₂ i := by intro i; fin_cases i <;> assumption
    let X := recoveryGraphLattice (B₁.map (primeReduce F q)) finSumFinEquiv.symm
      (recoveryWeightMetric w₁ p₁)
    let Y := recoveryGraphLattice (B₂.map (primeReduce F q)) finSumFinEquiv.symm
      (recoveryWeightMetric w₂ p₂)
    ∃ b₁ : Basis (Fin (l+l)) ℤ (X.carrierModule.restrictScalars ℤ),
    ∃ b₂ : Basis (Fin (l+l+l)) ℤ (Y.carrierModule.restrictScalars ℤ),
      recoveryScalarQueries m q (gs.map fun g => g.val.val) (ambientProductTable m n) C
        (coords 1) (coords ((A : F) : K)) (coords ((u : F) : K)) wx wh wy =
      (smoothTotientInput root gs X b₁ (diagonal fun i => (w₁ i : F)),
        smoothTotientInput root gs Y b₂ (diagonal fun i => (w₂ i : F))) := by
  intro F coords n C l B₁ B₂ w₁ w₂ p₁ p₂ X Y
  obtain ⟨β,hC⟩ := fixedIntegerRows_basis root gs
  obtain ⟨b₁, eq₁⟩ := recoveryWrittenGraph_query root gs β
    (B₁.map (primeReduce F q)) B₁ rfl hq finSumFinEquiv.symm (recoveryPairIndex l) w₁ p₁ C hC
  obtain ⟨b₂, eq₂⟩ := recoveryWrittenGraph_query root gs β
    (B₂.map (primeReduce F q)) B₂ rfl hq finSumFinEquiv.symm (recoveryTripleIndex l) w₂ p₂ C hC
  refine ⟨b₁,b₂,?_⟩
  rw [eq₁, eq₂]
  unfold recoveryScalarQueries
  rw [recoveryHomogeneousRows_graph, recoveryAugmentedRows_graph]
  have lift₂ : (B₂.map fun z => coords ((z : F) : K)) =
      fun _ j => ![coords ((A : F) : K), coords ((u : F) : K)] j := by
    ext i j
    fin_cases j <;> rfl
  rw [lift₂]
  rfl

/-- A successful scalar normal form has the two full-rank lattice witnesses
needed to invoke the filtration machine on its actual written queries. -/
theorem recoveryScalarQueries_haveWitnesses {m : ℕ} [NeZero m] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (root : IsPrimitiveRoot ζ m) (hm : 2 ≤ m)
    (gs : List (ZMod m)ˣ) {q : ℕ} (hq : q ≠ 0)
    (A u : 𝓞 (cyclotomicFixedField K gs)) (wx wh wy : ℚ)
    (hx : 0 < wx) (hh : 0 < wh) (hy : 0 < wy) :
    let F := cyclotomicFixedField K gs
    let coords := (root.powerBasis ℚ).basis.equivFun
    let n := (root.powerBasis ℚ).dim
    let ids := gs.map (fun g => g.val.val)
    let data := recoveryScalarQueries m q ids (ambientProductTable m n)
      (integerBasisColumns (fixedIntegerRows m n ids))
      (coords 1) (coords ((A : F) : K)) (coords ((u : F) : K)) wx wh wy
    ∃ x y : SmoothTotientWitness, x.input = data.1 ∧ y.input = data.2 ∧
      x.rank = 2 ∧ y.rank = 3 ∧ x.m = m ∧ y.m = m := by
  intro F coords n ids data
  obtain ⟨b₁,b₂,eq⟩ := recoveryScalarQueries_correct root gs hq A u wx wh wy hx hh hy
  have h₁ := (congrArg Prod.fst eq).symm
  have h₂ := (congrArg Prod.snd eq).symm
  let w₁ : Fin 2 → ℚ := ![wx,wy]
  let w₂ : Fin 3 → ℚ := ![wx,wh,wy]
  have p₁ : ∀ i, 0 < w₁ i := by intro i; fin_cases i <;> assumption
  have p₂ : ∀ i, 0 < w₂ i := by intro i; fin_cases i <;> assumption
  let B₁ : Matrix (Fin 1) (Fin 1) (𝓞 F) := fun _ _ => A
  let B₂ : Matrix (Fin 1) (Fin 2) (𝓞 F) := fun _ j => ![A,u] j
  let X := recoveryGraphLattice (B₁.map (primeReduce F q)) finSumFinEquiv.symm
    (recoveryWeightMetric w₁ p₁)
  let Y := recoveryGraphLattice (B₂.map (primeReduce F q)) finSumFinEquiv.symm
    (recoveryWeightMetric w₂ p₂)
  have full₁ : X.Full := recoveryGraphLattice_full _ _ _ hq
  have full₂ : Y.Full := recoveryGraphLattice_full _ _ _ hq
  exact ⟨⟨m,hm,K,ζ,root,gs,2,by decide,_,X,b₁,_,X.rk_fin,recoveryWeightMetric_gram w₁ p₁⟩,
    ⟨m,hm,K,ζ,root,gs,3,by decide,_,Y,b₂,_,Y.rk_fin,recoveryWeightMetric_gram w₂ p₂⟩,
    h₁,h₂,rfl,rfl,rfl,rfl⟩

/-- The query preprocessor on the original scalar samples succeeds precisely
when the first multiplier is a unit. Every successful result carries the
two exact filtration witnesses. -/
theorem recoveryPrepareScalar_valid {m : ℕ} [NeZero m] {K : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] {ζ : K}
    (root : IsPrimitiveRoot ζ m) (hm : 2 ≤ m)
    (gs : List (ZMod m)ˣ) {q : ℕ} (hq : q ≠ 0)
    (a₁ a₂ u₁ u₂ : 𝓞 (cyclotomicFixedField K gs)) (wx wh wy : ℚ)
    (hx : 0 < wx) (hh : 0 < wh) (hy : 0 < wy) :
    let F := cyclotomicFixedField K gs
    let coords := (root.powerBasis ℚ).basis.equivFun
    let write (x : 𝓞 F) := coords ((x : F) : K)
    let out := recoveryPrepareScalarAt m (root.powerBasis ℚ).dim q (gs.map fun g => g.val.val)
      (write a₁) (write a₂) (write u₁) (write u₂) wx wh wy
    (out.isSome ↔ IsUnit (primeReduce F q a₁)) ∧
    ∀ inv query₁ query₂, out = some (inv,query₁,query₂) →
      ∃ v : 𝓞 F, inv = write v ∧ primeReduce F q a₁ * primeReduce F q v = 1 ∧
      (let n := (root.powerBasis ℚ).dim
       let ids := gs.map fun g => g.val.val
       recoveryScalarQueries m q ids (ambientProductTable m n)
         (integerBasisColumns (fixedIntegerRows m n ids)) (coords 1)
         (write (a₂*v)) (write (u₂-(a₂*v)*u₁)) wx wh wy = (query₁,query₂)) ∧
      ∃ x y : SmoothTotientWitness, x.input = query₁ ∧ y.input = query₂ ∧
        x.rank = 2 ∧ y.rank = 3 ∧ x.m = m ∧ y.m = m := by
  intro F coords write out
  let n := (root.powerBasis ℚ).dim
  let T := ambientProductTable m n
  let ids := gs.map fun g => g.val.val
  let C := integerBasisColumns (fixedIntegerRows m n ids)
  let f : F →ₗ[ℤ] (Fin n → ℚ) := (coords.toLinearMap.comp F.val.toLinearMap).restrictScalars ℤ
  let fInt := f.comp ((Algebra.linearMap (𝓞 F) F).restrictScalars ℤ)
  have injF : Function.Injective f := coords.injective.comp Subtype.val_injective
  have injInt : Function.Injective fInt := injF.comp Subtype.val_injective
  obtain ⟨β,hC⟩ := fixedIntegerRows_basis root gs
  have hMul (x y : 𝓞 F) : periodProduct T (fInt x) (fInt y) = fInt (x*y) := by
    apply coords.symm.injective
    rw [decode_periodProduct_of_table (ambientProductTable_correct root)]
    change coords.symm (coords (((x : F) : K))) * coords.symm (coords (((y : F) : K))) =
      coords.symm (coords ((((x*y : 𝓞 F) : F) : K)))
    simp
  have one : reducedPower m n 0 = fInt 1 := by
    have powers (i : Fin n) : (root.powerBasis ℚ).basis i = ζ^i.val := by
      rw [(root.powerBasis ℚ).basis_eq_pow, show (root.powerBasis ℚ).gen = ζ from root.powerBasis_gen ℚ]
    rw [reducedPower_correct root (root.powerBasis ℚ).basis powers]
    simp [fInt, f, coords]
  have spec := recoveryWrittenNormalForm_spec fInt injInt β T C hC hMul q a₁ a₂ u₁ u₂
  have description : out = (recoveryWrittenNormalForm T C q (fInt 1)
      (fInt a₁) (fInt a₂) (fInt u₁) (fInt u₂)).map fun (t,A,u) =>
        (t, recoveryScalarQueries m q ids T C (fInt 1) A u wx wh wy) := by
    unfold out recoveryPrepareScalarAt
    rw [one]
    rfl
  rw [description, Option.isSome_map]
  refine ⟨spec.1, ?_⟩
  intro inv query₁ query₂ got
  obtain ⟨⟨t,A,u⟩, normal, eq⟩ := Option.map_eq_some_iff.mp got
  obtain ⟨v, et, invEq, eA, eu⟩ := spec.2 t A u normal
  have queries : recoveryScalarQueries m q ids T C (fInt 1) A u wx wh wy = (query₁,query₂) :=
    (Prod.mk.inj eq).2
  refine ⟨v, (Prod.mk.inj eq).1.symm.trans et, invEq, ?_⟩
  rw [eA, eu] at queries
  refine ⟨queries, ?_⟩
  obtain ⟨x,y,first,second,r₁,r₂,m₁,m₂⟩ :=
    recoveryScalarQueries_haveWitnesses root hm gs hq (a₂*v) (u₂-(a₂*v)*u₁) wx wh wy hx hh hy
  exact ⟨x,y,first.trans (congrArg Prod.fst queries),second.trans (congrArg Prod.snd queries),r₁,r₂,m₁,m₂⟩

end PrimeFiltration
