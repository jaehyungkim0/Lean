import PrimeFiltration.TableModificationCarrier
import PrimeFiltration.PrimePowerModificationRecode

namespace PrimeFiltration

open QL QL.P01 OneField Matrix Module NumberField
open scoped Pointwise

/-- The columns of the written frame, and the modified lattice in that frame. -/
noncomputable def tableModificationRecode {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ)
    (G : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (X : Submodule ℤ (Fin δ → Fin n → ℚ)) :
    Matrix (Fin δ) (Fin δ) (Fin n → ℚ) × WrittenLattice n δ :=
  let R := (Matrix.of (fun i => tablePrefixVector T one X i))ᵀ
  (R, (fun i => periodCanonicalIdeal (.of (periodPrefixIdealRows X i))),
    periodFieldMatMul T Rᵀ (periodFieldMatMul T G R))

variable {p n δ : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 2400000 in
/-- The recoding of an elementary modification is an encoding of its
metric pullback along the frame computed by the written procedure. -/
theorem tableModificationRecode_spec
    (q : Ideal (𝓞 F)) (hpq : (p : 𝓞 F) ∈ q) (hT : IsMultiplicationTable θ T)
    (B₀ : Basis (Fin n) ℤ (𝓞 F)) (hB₀ : ∀ i, (B₀ i : F) = θ i)
    (one : Fin n → ℚ) (unit_eq : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat)
    (S : Submodule (𝓞 F ⧸ q) (U.lat.Residue q))
    (X : Submodule ℤ (Fin δ → Fin n → ℚ))
    (decodeX : X.map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      (Residue.preimage q U.lat.carrierModule S).restrictScalars ℤ) (v₀ : Place F) :
    let R := tableModificationRecode T one x.2 X
    let B := R.1.map θ.equivFun.symm
    ∃ (hB : Function.Injective B.mulVec) (U' : LatData F (Fin δ)),
      U'.lat = (U.lat.modif q S).pull B hB ∧ IsEncodingOf θ R.2 U'.lat := by
  intro R B
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let Y := Residue.preimage q U.lat.carrierModule S
  have fgY : Y.FG := U.lat.fg_of_le Residue.preimage_le
  have fgX : X.FG := (Submodule.fg_map_iff read (periodReadTableau_injective θ (Equiv.refl _))).1
    (decodeX.symm ▸ fgY.restrictScalars)
  let I := periodPrefixIdeal Y
  have nz (i : Fin δ) : I i ≠ 0 := modificationPrefixIdeal_ne_zero_of_mem hp.out.pos q hpq U S i
  let v (i : Fin δ) := read (tablePrefixVector T one X i)
  have pb : IsPseudoBasis Y I v := tablePrefixVector_isPseudoBasis hT B₀ hB₀ one unit_eq decodeX fgX fgY nz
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

theorem tableModificationRecode_poly {Γ : Ctx} {n δ : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {G : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (Fin (n i) → ℚ)}
    {X : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hT : Poly Γ T) (hOne : Poly Γ one) (hG : Poly Γ G) (hX : Poly Γ X)
    (fg : ∀ i, (X i).FG)
    (inj : ∀ i j, Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) j))) :
    Poly Γ fun i => tableModificationRecode (T i) (one i) (G i) (X i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hδ
  let E := Γ.all fun i => Fin (δ i)
  have pivot : Poly E fun u => u.2.1 := Poly.var
  have vecs : Poly E fun u => tablePrefixVector (T u.1) (one u.1) (X u.1) u.2.1 :=
    tablePrefixVector_poly (Γ := E) (T := fun u => T u.1) (X := fun u => X u.1) hn.weaken hδ.weaken
      hT.weaken hOne.weaken pivot hX.weaken (fun u => fg u.1) (fun u => inj u.1 u.2.1)
  let R i := (Matrix.of (fun j => tablePrefixVector (T i) (one i) (X i) j))ᵀ
  have rows : Poly Γ (fun i => (Matrix.of (fun j => tablePrefixVector (T i) (one i) (X i) j))) :=
    Poly.lam ed vecs
  have hR : Poly Γ R := Poly.transpose ed rows ed
  have hRt : Poly Γ fun i => (R i)ᵀ := Poly.transpose ed hR ed
  have b : Poly E fun u => Matrix.of (periodPrefixIdealRows (X u.1) u.2.1) :=
    (periodPrefixIdealWritten_poly (Γ := E) (X := fun u => X u.1) hn.weaken hδ.weaken pivot
      hX.weaken (fun u => fg u.1)).rankBasis en.weaken
  exact hR.mk ((Poly.lam ed (periodCanonicalIdeal_poly hn.weaken b)).mk
    (periodFieldMatMul_poly hn hδ hT hRt (periodFieldMatMul_poly hn hδ hT hG hR)))

/-- Cost of recoding a residue modification with the field unit and the residue lattice supplied. -/
theorem tableModificationRecode_from_input_poly {Γ : Ctx} {p n δ : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    [∀ i, Fact (p i).Prime] [∀ i, NeZero (p i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {q : ∀ i, Ideal (𝓞 (F i))} [∀ i, (q i).IsMaximal]
    {U : ∀ i, LatData (F i) (Fin (δ i))} {x : ∀ i, WrittenLattice (n i) (δ i)}
    {M : ∀ i, Matrix (Fin (δ i)) (Fin (δ i)) (ZMod (p i))}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {Q : ∀ i, Submodule ℤ (Fin (δ i) → Fin (n i) → ℚ)}
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (hpq : ∀ i, (p i : 𝓞 (F i)) ∈ q i)
    (correct : ∀ i, IsMultiplicationTable (θ i) (T i))
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    (kernel : ∀ i, (Q i).map (periodReadTableau (θ i) (Equiv.refl (Fin (δ i)))) =
      (q i • (U i).lat.carrierModule).restrictScalars ℤ)
    (hn : PolyU Γ n) (hδ : PolyU Γ δ)
    (hOne : Poly Γ one) (hQ : Poly Γ Q) (fgQ : ∀ i, (Q i).FG)
    (hT : Poly Γ T) (hx : Poly Γ x) (hM : Poly Γ M) :
    Poly Γ fun i => tableModificationRecode (T i) (one i) (x i).2
      (tableWrittenModification (Q i) (T i) (x i) (M i)) := by
  let X i := tableWrittenModification (Q i) (T i) (x i) (M i)
  let read i := periodReadTableau (θ i) (Equiv.refl (Fin (δ i)))
  let basis i a := read i (writtenResidueBasisFromLattice (Q i) (x i) a)
  let S i := periodRowSubspace (q i) (U i).lat.carrierModule (basis i) (M i)
  let Y i := Residue.preimage (q i) (U i).lat.carrierModule (S i)
  have hX : Poly Γ X := tableWrittenModification_poly hn hδ hQ fgQ hT hx hM
  have decode (i : Γ.ι) : (X i).map (read i) = (Y i).restrictScalars ℤ :=
    tableWrittenModification_map (q i) (correct i) (B i) (hB i) (x i) (U i) (enc i) (Q i) (kernel i) (M i)
  have fgY (i : Γ.ι) : (Y i).FG := (U i).lat.fg_of_le Residue.preimage_le
  have fgX (i : Γ.ι) : (X i).FG :=
    (Submodule.fg_map_iff (read i) (periodReadTableau_injective (θ i) (Equiv.refl _))).1
      ((decode i).symm ▸ (fgY i).restrictScalars)
  have inj (i : Γ.ι) (j : Fin (δ i)) :
      Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) j)) :=
    periodIdealPairing_injective_of_table (correct i) _
      (modificationPrefixIdeal_ne_zero_of_mem (Fact.out : (p i).Prime).pos (q i) (hpq i) (U i) (S i) j)
      (periodPrefixIdealRows_span (θ i) (decode i) (fgX i) (fgY i) j)
  exact tableModificationRecode_poly hn hδ hT hOne hx.snd hX fgX inj

end PrimeFiltration
