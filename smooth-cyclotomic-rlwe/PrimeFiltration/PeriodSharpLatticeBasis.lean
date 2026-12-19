import PrimeFiltration.PeriodLineSharpBasis
import PrimeFiltration.PeriodWrittenWeylLattice

namespace PrimeFiltration.OneField
open QL QL.P01 QL.Shape RankOne Matrix Module NumberField Submodule

/-- Compute a basis of the sharp module one fractional ideal at a time. -/
noncomputable def writtenSharpLatticeRows {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (y : WrittenLattice n r) :
    Fin r → Matrix (Fin n) (Fin n) ℚ :=
  fun a => periodSharpLineBasis T (fun i j => (y.1 a).2 i j / (y.1 a).1) D

theorem writtenSharpLatticeRows_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {D : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {y : ∀ i, WrittenLattice (n i) (r i)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hT : Poly Γ T) (hD : Poly Γ D) (hy : Poly Γ y) :
    Poly Γ fun i => writtenSharpLatticeRows (T i) (D i) (y i) := by
  apply Poly.lam (PolyEnum.fin hr)
  apply periodSharpLineBasis_poly hn.weaken hT.weaken _ hD.weaken
  have h : Poly (Γ.all (fun i => Fin (r i))) (fun i => (y i.1).1 i.2.1) :=
    hy.weaken.fst.app Poly.var
  apply Poly.lam (PolyEnum.fin hn.weaken)
  apply Poly.lam (PolyEnum.fin hn.weaken.weaken)
  poly

/-- Place each ideal row in its pseudo-basis coordinate, with the
consecutive indexing used by the Gaussian query. -/
def writtenSharpLatticeBasis {n r : ℕ} (B : Fin r → Matrix (Fin n) (Fin n) ℚ) :
    Fin (r * n) → Fin r → Fin n → ℚ := fun k =>
  let j := finProdFinEquiv.symm k
  Pi.single j.1 (B j.1 j.2)

theorem writtenSharpLatticeBasis_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {B : ∀ i, Fin (r i) → Matrix (Fin (n i)) (Fin (n i)) ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hB : Poly Γ B) :
    Poly Γ fun i => writtenSharpLatticeBasis (B i) := by
  apply Poly.lam (PolyEnum.fin (hr.un_mul hn))
  let Ω := Γ.all fun i => Fin (r i * n i)
  have k : Poly Ω fun p => p.2.1 := Poly.var
  have a : Poly Ω fun p => (finProdFinEquiv.symm p.2.1).1 :=
    Poly.fin_mk (k.fin_val.nat_div hn.toPoly.weaken)
  have j : Poly Ω fun p => (finProdFinEquiv.symm p.2.1).2 :=
    Poly.fin_mk (k.fin_val.nat_mod hn.toPoly.weaken)
  exact Poly.pi_single (PolyEnum.fin hr).weaken a ((hB.weaken.app a).app j)
    (Poly.lam (PolyEnum.fin hn).weaken (Poly.const (0 : ℚ)))

variable {p n r : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- Decoding and placing the rows in their pseudo-basis coordinates gives
a genuine integral basis of the sharp module. -/
theorem writtenSharpLatticeRows_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (y : WrittenLattice n r) (I : Fin r → FractionalIdealOf F) (ne : ∀ a, I a ≠ 0)
    (basis : ∀ a, span ℤ (Set.range (idealVector θ y a)) =
      (I a : Submodule (𝓞 F) F).restrictScalars ℤ) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin n) (Fin n) ℚ := Matrix.of (periodSharpRows p n (writeCells A))
    let rows := writtenSharpLatticeRows T D y
    IsZBasis (sharpMod (directSumOfIdeals I))
      (fun j : Fin r × Fin n => Pi.single j.1 (θ.equivFun.symm (rows j.1 j.2))) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let D : Matrix (Fin n) (Fin n) ℚ := Matrix.of (periodSharpRows p n (writeCells A))
  let b (a : Fin r) (j : Fin n) := θ.equivFun.symm (writtenSharpLatticeRows T D y a j)
  have line (a : Fin r) := periodSharpLineBasis_spec hz pres size
    (fun i j => (y.1 a).2 i j / (y.1 a).1) (I a) (ne a) (basis a)
  have hind (a : Fin r) : LinearIndependent ℚ (b a) := by
    have l : LinearIndependent ℚ (fun j : Fin n => fun _ : Fin 1 => b a j) := (line a).indep
    exact l.map' (LinearEquiv.funUnique (Fin 1) ℚ F).toLinearMap
      (LinearEquiv.ker _)
  have hspan (a : Fin r) : span ℤ (Set.range (b a)) =
      (I a * sharp F : FractionalIdealOf F).1.restrictScalars ℤ := by
    let ev := ((LinearEquiv.funUnique (Fin 1) ℚ F).restrictScalars ℤ).toLinearMap
    have ls : span ℤ (Set.range (fun j : Fin n => fun _ : Fin 1 => b a j)) =
        (sharpMod (directSumOfIdeals fun _ : Fin 1 => I a)).restrictScalars ℤ := (line a).spannedLattice_eq
    have ms := congrArg (fun S : Submodule ℤ (Fin 1 → F) => S.map ev) ls
    rw [Submodule.map_span, ← Set.range_comp] at ms
    refine ms.trans ?_
    ext x
    constructor
    · rintro ⟨a', ha', rfl⟩
      exact mem_sharpLine_iff (I a) |>.mp ha'
    · intro hx
      exact ⟨fun _ => x, (mem_sharpLine_iff (I a)).2 hx, rfl⟩
  have ind := (Pi.linearIndependent_single b hind).comp _
    (Equiv.sigmaEquivProd (Fin r) (Fin n)).symm.injective
  refine ⟨ind, ?_⟩
  change span ℤ (Set.range fun j : Fin r × Fin n => Pi.single j.1 (b j.1 j.2)) =
    (sharpMod (directSumOfIdeals I)).restrictScalars ℤ
  rw [sharpMod_eq, idealSmul_idealPi]
  simp only [mul_comm (sharp F)]
  refine .trans ?_ (Submodule.iSup_map_single (R := ℤ)
    (p := fun j => ((I j * sharp F : FractionalIdealOf F) : Submodule (𝓞 F) F).restrictScalars ℤ))
  refine .trans ?_ (iSup_congr fun j => congrArg (Submodule.map _) (hspan j))
  simp only [Submodule.map_span, ← Submodule.span_iUnion]
  exact congrArg _ (Set.ext fun _ => by simp)

/-- The basis indexed by consecutive sampler coordinates decodes to the
sharp module of the actual reindexed Weyl lattice. -/
theorem writtenWeylSharpBasis_spec {d : ℕ} (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (hd : 0 < d) (ν : QL.Shape d) (e : Fin r ≃ SST ν) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin n) (Fin n) ℚ := Matrix.of (periodSharpRows p n (writeCells A))
    let rows := writtenSharpLatticeRows T D (writtenWeylLattice T x ν e)
    let L := (U.weyl ν).lat.reindex e.symm
    IsZBasis (sharpMod L.carrierModule) (fun k : Fin (r * n) =>
      let j := finProdFinEquiv.symm k
      Pi.single j.1 (θ.equivFun.symm (rows j.1 j.2))) := by
  let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
  let y := writtenWeylLattice T x ν e
  let I (j : Fin r) := (U.weyl ν).ideal (e j)
  let L := (U.weyl ν).lat.reindex e.symm
  have carrier : L.carrierModule = directSumOfIdeals I := by
    ext z
    rw [HermitianLattice.mem_reindex]
    change (z ∘ e.symm) ∈ directSumOfIdeals (U.weyl ν).ideal ↔
      z ∈ directSumOfIdeals I
    simp only [mem_directSumOfIdeals, Function.comp_apply, I]
    exact (e.forall_congr (fun j => by rw [e.symm_apply_apply])).symm
  have span (j : Fin r) : Submodule.span ℤ (Set.range (idealVector θ y j)) =
      (I j : Submodule (𝓞 F) F).restrictScalars ℤ :=
    writtenWeightIdeal_eq hz pres size x U hx hd (e j).1.wt
  have b := writtenSharpLatticeRows_spec hz pres size y I
    (fun j => (U.weyl ν).ne (e j)) span
  change IsZBasis (sharpMod L.carrierModule) _
  rw [carrier]
  refine ⟨b.indep.comp _ finProdFinEquiv.symm.injective, ?_⟩
  let v (j : Fin r × Fin n) : Fin r → F :=
    Pi.single j.1 (θ.equivFun.symm (writtenSharpLatticeRows T
      (Matrix.of (periodSharpRows p n (writeCells A))) y j.1 j.2))
  change spannedLattice (v ∘ finProdFinEquiv.symm) = _
  rw [spannedLattice_comp_of_surjective _ finProdFinEquiv.symm.surjective]
  exact b.spannedLattice_eq

/-- The flat written basis used in the query has the exact intrinsic
sharp-module semantics. -/
theorem writtenWeylSharpBasis_decode {d : ℕ} (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (hd : 0 < d) (ν : Shape d) (e : Fin r ≃ SST ν) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    let D : Matrix (Fin n) (Fin n) ℚ := Matrix.of (periodSharpRows p n (writeCells A))
    let rows := writtenSharpLatticeRows T D (writtenWeylLattice T x ν e)
    let E := writtenSharpLatticeBasis rows
    let L := (U.weyl ν).lat.reindex e.symm
    IsZBasis (sharpMod L.carrierModule) (fun k a => θ.equivFun.symm (E k a)) := by
  dsimp only
  have coordinate (B : Fin r → Matrix (Fin n) (Fin n) ℚ) :
      (fun (k : Fin (r * n)) a => θ.equivFun.symm (writtenSharpLatticeBasis B k a)) =
        (fun k => let j := finProdFinEquiv.symm k
          Pi.single j.1 (θ.equivFun.symm (B j.1 j.2))) := by
    funext k a
    unfold writtenSharpLatticeBasis
    rw [Pi.single_apply, Pi.single_apply]
    split <;> simp
  rw [coordinate]
  exact writtenWeylSharpBasis_spec hz pres size x U hx hd ν e

end PrimeFiltration.OneField
