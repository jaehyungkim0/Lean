import PrimeFiltration.PrimePowerModification
import PrimeFiltration.PrimePowerIdealArithmetic
import QL.Lattice.Hermitian.Module.PseudoBasis

namespace PrimeFiltration

open QL QL.P01 OneField Matrix Module NumberField
open scoped Pointwise

/-- The columns of the written frame, and the modified lattice in that frame. -/
noncomputable def primePowerModificationRecode {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (X : Submodule ℤ (Fin δ → Fin n → ℚ)) :
    Matrix (Fin δ) (Fin δ) (Fin n → ℚ) × WrittenLattice n δ :=
  let R := (Matrix.of (fun i => primePowerPrefixVector T X i))ᵀ
  (R, (fun i => periodCanonicalIdeal (.of (periodPrefixIdealRows X i))),
    periodFieldMatMul T Rᵀ (periodFieldMatMul T G R))

/-- A modification contains the conductor multiple of each coordinate
ideal, so every projected prefix ideal is nonzero. -/
theorem modificationPrefixIdeal_ne_zero_of_mem {p δ : ℕ} {F : Type} [Field F] [NumberField F]
    (hp : 0 < p) (q : Ideal (𝓞 F)) (hpq : (p : 𝓞 F) ∈ q)
    (U : LatData F (Fin δ))
    (S : Submodule (𝓞 F ⧸ q)
      (Residue (q) U.lat.carrierModule)) (i : Fin δ) :
    periodPrefixIdeal (Residue.preimage (q) U.lat.carrierModule S) i ≠ 0 := by
  classical
  let Y := Residue.preimage q U.lat.carrierModule S
  obtain ⟨a, ha, na⟩ := exists_mem_ne_zero (U.ne i)
  have u : Pi.single i a ∈ U.lat.carrierModule := by
    change Pi.single i a ∈ Submodule.pi Set.univ (fun j => (U.ideal j : Submodule (𝓞 F) F))
    intro j _
    change (Pi.single i a : Fin δ → F) j ∈ (U.ideal j : Submodule (𝓞 F) F)
    rcases eq_or_ne j i with rfl | ne
    · rw [Pi.single_eq_same]
      exact ha
    · simpa only [Pi.single_eq_of_ne ne] using ((U.ideal j : Submodule (𝓞 F) F).zero_mem)
  let z : Fin δ → F := (p : 𝓞 F) • Pi.single i a
  have mem : z ∈ periodPrefix Y (i.val+1) := by
    refine periodPrefix_mem.2 ⟨Residue.smul_le_preimage (Submodule.smul_mem_smul hpq u), ?_⟩
    intro j hj
    have e : j ≠ i := fun e => by subst j; omega
    simp [z, Pi.smul_apply, Pi.single_eq_of_ne e]
  have fg : Y.FG := U.lat.fg_of_le Residue.preimage_le
  have zi : z i ∈ (periodPrefixIdeal Y i : Submodule (𝓞 F) F) := by
    rw [periodPrefixIdeal_eq fg]
    exact ⟨z,mem,rfl⟩
  intro e
  rw [e, FractionalIdeal.coe_zero, Submodule.mem_bot] at zi
  have nz : z i ≠ 0 := by
    simp only [z, Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, map_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) na
  exact nz zi

theorem periodFieldMatMul_decode_of_table {n d : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B C : Matrix (Fin d) (Fin d) (Fin n → ℚ)) :
    (periodFieldMatMul T B C).map θ.equivFun.symm =
      B.map θ.equivFun.symm * C.map θ.equivFun.symm := by
  apply Matrix.ext
  intro i j
  simp only [periodFieldMatMul, Matrix.map_apply, Matrix.of_apply, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => decode_periodProduct_of_table hT (B i a) (C a j)

variable {p a n δ : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ F}
    {cells : Fin n → Finset (ZMod (p ^ (a + 1)))} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 2400000 in
/-- The recoding of an elementary modification is an encoding of its
metric pullback along the frame computed by the written procedure. -/
theorem primePowerModificationRecode_spec
    (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (data : PrimePowerRealTraceData p a θ) (hT : IsMultiplicationTable θ T)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat)
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) (v₀ : Place F) :
    let q := primePowerResiduePrime root F
    let counts := fun a => (cells a).card
    let read := periodReadTableau θ (Equiv.refl (Fin δ))
    let basis := writtenResidueBasisFromLattice (primePowerWrittenResidueLattice p counts T x) x
    let S := periodRowSubspace q U.lat.carrierModule (fun i => read (basis i)) M
    let X := primePowerWrittenModification counts T x M
    let R := primePowerModificationRecode T x.2 X
    let B := R.1.map θ.equivFun.symm
    ∃ (hB : Function.Injective B.mulVec) (U' : LatData F (Fin δ)),
      U'.lat = (U.lat.modif q S).pull B hB ∧ IsEncodingOf θ R.2 U'.lat := by
  intro q counts read basis S X R B
  let Y := Residue.preimage q U.lat.carrierModule S
  have decodeX : X.map read = Y.restrictScalars ℤ := primePowerWrittenModification_map root pres data hT x U hx M
  have fgY : Y.FG := U.lat.fg_of_le Residue.preimage_le
  have fgX : X.FG := (Submodule.fg_map_iff read (periodReadTableau_injective θ (Equiv.refl _))).1
    (decodeX.symm ▸ fgY.restrictScalars)
  obtain ⟨B₀, hB₀⟩ := pres.2.1
  let I := periodPrefixIdeal Y
  have hpq : (p : 𝓞 F) ∈ q := by
    change primePowerResidueMap root F (p : 𝓞 F) = 0
    rw [map_natCast, ZMod.natCast_self]
  have nz (i : Fin δ) : I i ≠ 0 := modificationPrefixIdeal_ne_zero_of_mem hp.out.pos q hpq U S i
  let v (i : Fin δ) := read (primePowerPrefixVector T X i)
  have pb : IsPseudoBasis Y I v := primePowerPrefixVector_isPseudoBasis hT B₀ hB₀ (primePowerUnitRow_eq hT data) decodeX fgX fgY nz
  have frame : B = (Matrix.of v)ᵀ := rfl
  have unit := (Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of v)).1 pb.indep
  have hB : Function.Injective B.mulVec := by
    rw [frame]
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_transpose _).2 unit)
  have oldGram : x.2.map θ.equivFun.symm = U.T := by
    apply Matrix.ext
    intro i j
    apply v₀.injective
    have e := (hx.2.2 v₀).symm.trans (U.over v₀)
    exact congrFun₂ e i j
  have pull : R.2.2.map θ.equivFun.symm = Bᵀ * U.T * B := by
    change (periodFieldMatMul T R.1ᵀ (periodFieldMatMul T x.2 R.1)).map θ.equivFun.symm = _
    rw [periodFieldMatMul_decode_of_table hT, periodFieldMatMul_decode_of_table hT,
      oldGram, Matrix.transpose_map, Matrix.mul_assoc]
  let H := (U.lat.modif q S).metric.pullBack B hB
  have gram : H.Over (R.2.2.map θ.equivFun.symm) := by
    rw [pull]
    exact U.over.pullBack B hB
  let U' : LatData F (Fin δ) := ⟨I,nz,R.2.2.map θ.equivFun.symm,gram.totPos⟩
  have canonical (i : Fin δ) :=
    writtenCanonicalIdeal_spec_of_basis B₀ hB₀ (Matrix.of (periodPrefixIdealRows X i)) (nz i)
      (periodPrefixIdealRows_span θ decodeX fgX fgY i)
  refine ⟨hB,U',?_,?_,?_,U'.over⟩
  · refine HermitianLattice.ext ?_ (Metric.ext (funext fun w => (gram w).symm))
    change directSumOfIdeals I = preimageUnder B Y
    rw [frame, pb.preimageUnder_eq]
  · exact fun i => (canonical i).1
  · intro y
    change y ∈ directSumOfIdeals I ↔ _
    rw [mem_directSumOfIdeals]
    exact forall_congr' fun i => (SetLike.ext_iff.1 (canonical i).2 (y i)).symm

theorem periodIdealPairing_injective_of_table {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (b : Fin n → Fin n → ℚ) {I : FractionalIdealOf F} (nz : I ≠ 0)
    (span : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (b j)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) :
    Function.Injective (periodIdealPairing T b) := by
  have nonzero : ∃ j, θ.equivFun.symm (b j) ≠ 0 := by
    by_contra! h
    apply nz
    apply FractionalIdeal.coeToSubmodule_injective
    have hb : Submodule.span ℤ (Set.range fun j => θ.equivFun.symm (b j)) = ⊥ :=
      Submodule.span_eq_bot.2 (by rintro _ ⟨j,rfl⟩; exact h j)
    ext y
    change y ∈ (I : Submodule (𝓞 F) F).restrictScalars ℤ ↔
      y ∈ ((0 : FractionalIdealOf F) : Submodule (𝓞 F) F)
    rw [← span, hb, FractionalIdeal.coe_zero]
    rfl
  obtain ⟨j,hj⟩ := nonzero
  intro x y eq
  apply θ.equivFun.symm.injective
  apply mul_left_cancel₀ hj
  have e := congrArg θ.equivFun.symm (congrFun eq j)
  change θ.equivFun.symm (periodProduct T (b j) x) = θ.equivFun.symm (periodProduct T (b j) y) at e
  simpa only [decode_periodProduct_of_table hT] using e

set_option maxHeartbeats 1500000 in
theorem primePowerModificationRecode_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hG : Poly Γ G) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG)
    (inj : ∀ i j, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) j))) :
    Poly Γ fun i => primePowerModificationRecode (T i) (G i) (X i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  let E := Γ.all fun i => Fin (δ i)
  have pivot : Poly E fun u => u.2.1 := Poly.var
  have vecs : Poly E fun u => primePowerPrefixVector (T u.1) (X u.1) u.2.1 :=
    primePowerPrefixVector_poly (Γ := E) (T := fun u => T u.1) (X := fun u => X u.1) hn.weaken hδ.weaken
      hT.weaken pivot hX.weaken (fun u => fg u.1) (fun u => inj u.1 u.2.1)
  let R i := (Matrix.of (fun j => primePowerPrefixVector (T i) (X i) j))ᵀ
  have rows : Poly Γ (fun i => (Matrix.of (fun j => primePowerPrefixVector (T i) (X i) j))) :=
    Poly.lam ed vecs
  have hR : Poly Γ R := Poly.transpose ed rows ed
  have hRt : Poly Γ fun i => (R i)ᵀ := Poly.transpose ed hR ed
  have b : Poly E fun u => Matrix.of (periodPrefixIdealRows (X u.1) u.2.1) :=
    (periodPrefixIdealWritten_poly (Γ := E) (X := fun u => X u.1) hn.weaken hδ.weaken pivot
      hX.weaken (fun u => fg u.1)).rankBasis en.weaken
  exact hR.mk ((Poly.lam ed (periodCanonicalIdeal_poly hn.weaken b)).mk
    (periodFieldMatMul_poly hn hδ hT hRt (periodFieldMatMul_poly hn hδ hT hG hR)))

set_option maxHeartbeats 1800000 in
theorem primePowerModificationRecode_from_input_poly {Γ : Ctx} {p a n δ : Γ.ι → ℕ}
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Fact (p i).Prime] [∀ i, IsCyclotomicExtension {p i ^ (a i + 1)} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)}
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {A : ∀ i, Fin (n i) → Finset (ZMod (p i ^ (a i + 1)))}
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {M : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i ^ (a i + 1)))
    (pres : ∀ i, IsPrimePowerPeriodPresentation (ζ i) (F i) (θ i) (A i))
    (data : ∀ i, PrimePowerRealTraceData (p i) (a i) (θ i))
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (correct : ∀ i, IsMultiplicationTable (θ i) (T i))
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hcount : Poly Γ fun i j => (A i j).card) (hT : Poly Γ T) (hx : Poly Γ x) (hM : Poly Γ M) :
    Poly Γ fun i =>
      primePowerModificationRecode (T i) (x i).2
        (primePowerWrittenModification (fun a => (A i a).card) (T i) (x i) (M i)) := by
  let counts i (a : Fin (n i)) := (A i a).card
  let X i := primePowerWrittenModification (counts i) (T i) (x i) (M i)
  let q i := primePowerResiduePrime (hz i) (F i)
  let read i := periodReadTableau (θ i) (Equiv.refl (Fin (δ i)))
  let basis i a := read i (writtenResidueBasisFromLattice (primePowerWrittenResidueLattice (p i) (counts i) (T i) (x i)) (x i) a)
  let S i := periodRowSubspace (q i) (U i).lat.carrierModule (basis i) (M i)
  let Y i := Residue.preimage (q i) (U i).lat.carrierModule (S i)
  have hX : Poly Γ X := primePowerWrittenModification_poly hp.toPoly hn hδ hcount hT hx hM
  have decode (i : Γ.ι) : (X i).map (read i) = (Y i).restrictScalars ℤ :=
    primePowerWrittenModification_map (hz i) (pres i) (data i) (correct i) (x i) (U i) (enc i) (M i)
  have fgY (i : Γ.ι) : (Y i).FG := (U i).lat.fg_of_le Residue.preimage_le
  have fgX (i : Γ.ι) : (X i).FG :=
    (Submodule.fg_map_iff (read i) (periodReadTableau_injective (θ i) (Equiv.refl _))).1
      ((decode i).symm ▸ (fgY i).restrictScalars)
  have hpq (i : Γ.ι) : (p i : 𝓞 (F i)) ∈ q i := by
    change primePowerResidueMap (hz i) (F i) (p i : 𝓞 (F i)) = 0
    rw [map_natCast, ZMod.natCast_self]
  have inj (i : Γ.ι) (j : Fin (δ i)) :
      Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) j)) :=
    periodIdealPairing_injective_of_table (correct i) _
      (modificationPrefixIdeal_ne_zero_of_mem (Fact.out : (p i).Prime).pos (q i) (hpq i) (U i) (S i) j)
      (periodPrefixIdealRows_span (θ i) (decode i) (fgX i) (fgY i) j)
  exact primePowerModificationRecode_poly hn hδ hT hx.snd hX fgX inj

end PrimeFiltration
