import SubexponentialFiltration.CalibratedAscent
import SubexponentialFiltration.AscendingTableCost
import SubexponentialFiltration.BinaryStageCost
import SubexponentialFiltration.StageCalibrationCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square QL.Descent PrimeFiltration OneField Matrix Module NumberField

theorem binaryInitialRows_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {L : ∀ i, StoredRow (n i) 1}
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hL : Poly Γ L) :
    Poly Γ fun i => binaryInitialRows (T i) (one i) (L i) := by
  let w : Shape 2 := ω 2 1
  let τ (i : Γ.ι) (v : Shape 2) := WrittenNormalizedMajorant (n i) (writtenShapeRank v)
  have seed : Poly Γ fun i => (⟨1 • w,L i⟩ : WrittenWeylMajorant (n i) 2) :=
    Poly.sigma_mk (τ := τ) (QL.Poly.const _) hL
  have two : Poly Γ fun i => tableWeylMajorantProduct (T i) (one i) (2 • w)
      [⟨1 • w,L i⟩,⟨1 • w,L i⟩] :=
    tableWeylMajorantProduct_poly hn hT ho (QL.Poly.const _) (seed.cons (seed.cons Poly.nil))
      (PBd.const _) (fun i a ha => by
        have z : a = (⟨1 • w,L i⟩ : WrittenWeylMajorant (n i) 2) := by simpa using ha
        subst a
        simp [w,cols_smul,cols_ω one_pos one_le_two])
  have zero : Poly Γ fun i => tableWeylMajorantProduct (T i) (one i) (0 • w) [] :=
    tableWeylMajorantProduct_poly hn hT ho (QL.Poly.const _) Poly.nil (PBd.const _) (by simp)
  let σ (i : Γ.ι) (k : ℕ) := StoredRow (n i) k
  exact (Poly.sigma_mk (τ := σ) (QL.Poly.const 2) two).cons
    ((Poly.sigma_mk (τ := σ) (QL.Poly.const 0) zero).cons Poly.nil)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5600000 in
theorem calibratedAscendingTable_feas {Γ : Ctx} {m n J A b attempts : Γ.ι → ℕ}
    (cs power : ℕ) {room : Γ.ι → ℕ} (space : PBd Γ room) [∀ i, NeZero (m i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    {D₀ : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i)) ℚ}
    (cols : ∀ i a, (D₀ i).col a = ((root i).powerBasis ℚ).basis.equivFun ((B i a : F i) : K i))
    (short : ∀ i (v : Place (F i)) a, |v (B i a : F i)| ≤ m i)
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (F i) (Fin 2)) {x : ∀ i, WrittenLattice (n i) 2}
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (hA : ∀ i, 1 ≤ A i) (dyadic : ∀ i, IsPow2 (A i : ℚ)) (hb : ∀ i, 0 < b i)
    {X : Γ.ι → ℚ} (hX : ∀ i, 1 ≤ X i) {r : Γ.ι → ℕ → ℚ}
    (rates : ∀ i k, 2 ≤ k → 1+1/(200*(n i : ℝ)) ≤ (r i k : ℝ))
    (grow : ∀ i j, 2 ≤ j → j ≤ J i → ((2*j : ℕ) : ℝ) ≤ binarySchedule (A i) (r i) (j-1))
    (advance : ∀ i j, 2 ≤ j → j ≤ J i →
      800*(stageCalibration (m i) (n i) (J i) (b i) : ℝ)^5*(A i : ℝ)^2*
        (binarySchedule (A i) (r i) (j-1) : ℝ)/√(2*(j : ℝ)) ≤ binarySchedule (A i) (r i) j)
    {L : ∀ i, StoredRow (n i) 1}
    (Lgood : ∀ i, ((U i).weylN (1 • ω 2 1)).IsMajorized (decodeWeylMajorant (θ i) ⟨_,L i⟩).2)
    (Lcap : ∀ i, (L i).2.2 ≤ 2*A i*X i)
    {det : ∀ i, BinaryDets (n i)}
    (detGood : ∀ i k, k ≤ 2*J i →
      ((U i).weylN (k • ω 2 2)).IsMajorized (decodeWeylMajorant (θ i) ⟨_,binaryDetRead (det i) k⟩).2)
    (detCap : ∀ i k, k ≤ 2*J i → ((binaryDetRead (det i) k).2.2 : ℝ) ≤ (b i : ℝ)^2)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hJ : PolyU Γ J) (hbu : PolyU Γ b) (ht : PolyU Γ attempts)
    (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hD₀ : Poly Γ D₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (hL : Poly Γ L) (hd : Poly Γ det)
    (hAp : Poly Γ A) (hXp : Poly Γ X)
    (hr : Poly (Γ.ext (fun _ => ℕ) (fun i a => a ∈ List.range' 2 (J i-1))) (fun i => r i.1 i.2.1)) :
    Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i) power (room i))) fun i =>
      ascendingTable (m i) (J i) (A i) (stageCalibration (m i) (n i) (J i) (b i)) (attempts i)
        (stageQuadricCalibration (m i) (n i)) (D₀ i) (T i) (one i) (x i) (X i)
        (stageChildCutoff (m i) (n i)) (r i) (binaryInitialRows (T i) (one i) (L i))
        (binaryDetRead (det i)) := by
  let P i := stageCalibration (m i) (n i) (J i) (b i)
  let inner i := stageChildCutoff (m i) (n i)
  let S i j := binarySchedule (A i) (r i) j
  let Inv i j rows := AscendingRows (θ i) (U i) (X i) (S i) j rows
  let Θ i j := stageQuadricCalibration (m i) (n i) j
  let Ω := Γ.ext (fun i => ℕ × BinaryRows (n i))
    (fun i a => 2 ≤ a.1 ∧ a.1 ≤ J i ∧ Inv i a.1 a.2)
  let Δ := Γ.ext (fun _ => ℕ) (fun i a => a ∈ List.range' 2 (J i-1))
  have hnpos (i : Γ.ι) : 0 < n i := by
    have dim : finrank ℚ (F i) = n i := by simpa using finrank_eq_card_basis (θ i)
    exact dim ▸ finrank_pos
  have base (i : Γ.ι) : 1+1/(200*(n i : ℝ)) ≤ 4*(A i : ℝ)^2 := by
    have nOne : (1 : ℝ) ≤ n i := by exact_mod_cast hnpos i
    have aOne : (1 : ℝ) ≤ A i := by exact_mod_cast hA i
    have frac : 1/(200*(n i : ℝ)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [nOne])
    linarith [one_le_pow₀ (n := 2) aOne]
  have shortSum (i : Γ.ι) (v : Place (F i)) : ∑ a, |v (θ i a)| ≤ ((n i*m i : ℕ) : ℝ) := calc
    _ ≤ ∑ _a : Fin (n i), (m i : ℝ) := Finset.sum_le_sum (fun a _ => hB i a ▸ short i v a)
    _ = _ := by simp
  have schedule {E : Ctx} {f : E.ι → Γ.ι} (e : E.Le Γ f) {j : E.ι → ℕ}
      (hj : PolyU E j) (cap : ∀ t, j t ≤ J (f t)) : Poly E fun t => S (f t) (j t) := by
    apply binarySchedule_poly (hAp.le e) hj
    have link : (E.ext (fun _ => ℕ) (fun t a => a ∈ List.range' 2 (j t-1))).Le Δ
        (fun t => ⟨f t.1, t.2.1, by
          have mem := List.mem_range'_1.mp t.2.2
          have hi := cap t.1
          exact List.mem_range'_1.mpr ⟨mem.1, by omega⟩⟩) :=
      e.ext.cut Poly.var _
    exact hr.le link
  have jΔ : PolyU Δ (fun a => a.2.1) :=
    PolyU.of_bd Poly.var (hJ.bd.weaken.of_le (fun a => by
      have h := List.mem_range'_1.mp a.2.2
      omega))
  have tgt := (hXp.weaken.rat_pow ((Poly.un_const 2).un_mul jΔ)).rat_mul
    (schedule (Ctx.Le.refl.ext) jΔ (fun a => by
      have h := List.mem_range'_1.mp a.2.2
      omega))
  have jΩ : PolyU Ω (fun a => a.2.1.1) :=
    PolyU.of_bd (Poly.var (Γ := Γ)).fst (hJ.bd.weaken.of_le (fun a => a.2.2.2.1))
  have current := schedule (Ctx.Le.refl.ext) jΩ (fun a => a.2.2.2.1)
  have previous := schedule (Ctx.Le.refl.ext) (jΩ.un_sub (Poly.un_const 1))
    (fun a => (Nat.sub_le _ _).trans a.2.2.2.1)
  have cal (i : Γ.ι) (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ J i) :=
    stageCalibration_bounds (b := b i) (NeZero.pos (m i)) (hnpos i) (by omega : 1 ≤ j) hi
  have asc (i : Γ.ι) (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ J i) :=
    ascendingCalibration_bounds (b := b i) (NeZero.pos (m i)) (hnpos i) lo hi
  have init i := ascendingTable_initial (table i) (one i) (unit i) (U i) (L i)
    (Lgood i) (X i) (r i) (Lcap i)
  refine ascendingTable_feas (cs := cs) (power := power) table unit shortSum B hB enc v₀
    hn hm.toPoly hT ho hx hJ (binaryInitialRows_poly hn hT ho hL) ht init ?_ tgt ?_
  · intro i j rows lo hi inv
    obtain ⟨hp,hΘ,inMax,wide,_⟩ := cal i j lo hi
    obtain ⟨rb,sb,tb,quality⟩ := asc i j lo hi
    obtain ⟨inPow,inOne,inMin,_⟩ := stageChildCutoff_spec (NeZero.pos (m i)) (hnpos i)
    have spec := binaryStage_spec_withRaw (D := (4*j+1)*n i) (root i) (B i) (hB i) (D₀ i)
      (cols i) (short i) (table i) (one i) (unit i) (U i) (x i) (enc i) (v₀ i) lo (hX i)
      inPow (by exact_mod_cast inOne) (by exact_mod_cast inMin) (by exact_mod_cast inMax)
      (hA i) (dyadic i) hp hΘ (r i) (base i) (rates i) (grow i j lo hi) (advance i j lo hi)
      (binaryRowRead rows) (binaryDetRead (det i)) (fun k hk => (inv k hk).1)
      (fun k hk => by exact_mod_cast (inv k hk).2)
      (fun k hk => detGood i k (by omega)) (Nat.cast_pos.mpr (hb i))
      (fun k hk => detCap i k (by omega))
      (by rw [binaryShapeRank_row]; gcongr; omega)
      (fun a _ => Nat.mul_le_mul_right _ (binaryAscent_rankBound a.1)) rb sb wide tb quality
      (fun _ => ∅) (ε := 0) (by simp)
      ((baseAns cs).add (sizedPlaneAnswers (n i) power (room i)))
    exact spec.2.2.1
  · have raw := binaryStage_resources (Γ := Ω) (D := fun a => (4*a.2.1.1+1)*n a.1)
      (Xinner := fun a => inner a.1) cs power space.weaken
      (fun a => root a.1) (fun a => B a.1) (fun a => hB a.1) (fun a => cols a.1) (fun a => short a.1)
      (fun a => table a.1) (fun a => unit a.1) (fun a => U a.1) (fun a => enc a.1)
      (fun a => v₀ a.1) (fun a => a.2.2.1)
      (fun a => hX a.1) (fun a => by exact_mod_cast (cal a.1 _ a.2.2.1 a.2.2.2.1).2.2.1)
      (fun a => hA a.1) (fun a => dyadic a.1)
      (fun a => (cal a.1 _ a.2.2.1 a.2.2.2.1).1) (fun a => (cal a.1 _ a.2.2.1 a.2.2.2.1).2.1)
      (fun a => r a.1) (fun a => base a.1) (fun a => rates a.1)
      (fun a => grow a.1 _ a.2.2.1 a.2.2.2.1)
      (fun a k hk => (a.2.2.2.2 k hk).1) (fun a k hk => by exact_mod_cast (a.2.2.2.2 k hk).2)
      (fun a k hk => detGood a.1 k (by have := a.2.2.2.1; omega)) (fun a => Nat.cast_pos.mpr (hb a.1))
      (fun a k hk => detCap a.1 k (by have := a.2.2.2.1; omega))
      (fun a => (asc a.1 _ a.2.2.1 a.2.2.2.1).1)
      (fun a => (asc a.1 _ a.2.2.1 a.2.2.2.1).2.1)
      (fun a => (cal a.1 _ a.2.2.1 a.2.2.2.1).2.2.2.1)
      (fun a => by rw [binaryShapeRank_row]; gcongr; omega)
      (fun _ a _ => Nat.mul_le_mul_right _ (binaryAscent_rankBound a.1))
      hm.weaken hn.weaken jΩ hN.weaken
      (binarySketchBatch_polyU hm.weaken hn.weaken jΩ.toPoly hJ.toPoly.weaken hbu.weaken
        (fun a => NeZero.pos (m a.1)) (fun a => hnpos a.1) (fun a => a.2.2.1) (fun a => a.2.2.2.1))
      hD₀.weaken hT.weaken ho.weaken hx.weaken (Poly.var (Γ := Γ)).snd hd.weaken hAp.weaken
      (stageCalibration_polyU hm hn hJ.toPoly hbu).toPoly.weaken
      (stageQuadricCalibration_poly hm.toPoly.weaken hn.toPoly.weaken jΩ.toPoly) hXp.weaken
      (stageChildCutoff_poly hm.toPoly hn.toPoly).rat_natCast.weaken previous current
    exact raw.2

end SubexponentialFiltration
