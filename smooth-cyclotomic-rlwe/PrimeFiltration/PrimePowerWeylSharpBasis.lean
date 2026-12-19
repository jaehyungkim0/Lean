import PrimeFiltration.PrimePowerWrittenWeyl
import PrimeFiltration.PeriodSharpLatticeBasis

namespace PrimeFiltration

open QL QL.P01 QL.Shape Matrix Module NumberField OneField RankOne Submodule
open scoped Pointwise

variable {n r : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

private theorem primePowerMemSharpLine_iff (I : FractionalIdealOf F) (u : Fin 1 → F) :
    u ∈ sharpMod (directSumOfIdeals fun _ : Fin 1 => I) ↔ u 0 ∈ I * sharp F := by
  rw [sharpMod_eq, idealSmul_idealPi, mem_directSumOfIdeals]
  simp only [mul_comm (sharp F), Fin.forall_fin_one]

private theorem primePowerSharpLineGroup_eq
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (C : Matrix (Fin n) (Fin n) ℚ) (I : FractionalIdealOf F)
    (basis : span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) :
    let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
    (periodSharpLineGroup T C (primePowerSharpRows T)).map read =
      ((I * sharp F : FractionalIdealOf F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
  let D := primePowerSharpRows T
  let read := θ.equivFun.symm.toLinearMap.restrictScalars ℤ
  change (periodSharpLineGroup T C D).map read = _
  rw [periodSharpLineGroup, Submodule.map_span, FractionalIdeal.coe_mul, Submodule.restrictScalars_mul,
    ← basis, ← primePowerSharpRows_span hT B hB, Submodule.span_mul_span]
  congr 1
  ext a
  constructor
  · rintro ⟨_, ⟨⟨j,k⟩,rfl⟩,rfl⟩
    rw [show read (periodProduct T (C j) (D k)) = read (C j) * read (D k) from
      decode_periodProduct_of_table hT (C j) (D k)]
    exact Set.mul_mem_mul ⟨j,rfl⟩ ⟨k,rfl⟩
  · rintro ⟨_,⟨j,rfl⟩,_,⟨k,rfl⟩,rfl⟩
    exact ⟨_,⟨(j,k),rfl⟩,decode_periodProduct_of_table hT (C j) (D k)⟩

theorem primePowerSharpLineBasis_spec
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (C : Matrix (Fin n) (Fin n) ℚ) (I : FractionalIdealOf F) (hne : I ≠ 0)
    (basis : span ℤ (Set.range fun j => θ.equivFun.symm (C j)) =
      (I : Submodule (𝓞 F) F).restrictScalars ℤ) :
    let rows := periodSharpLineBasis T C (primePowerSharpRows T)
    IsZBasis (sharpMod (directSumOfIdeals fun _ : Fin 1 => I)) (fun j _ => θ.equivFun.symm (rows j)) := by
  let D := primePowerSharpRows T
  let X := periodSharpLineGroup T C D
  let J : FractionalIdealOf F := I * sharp F
  let read := θ.equivFun.symm
  let e : (Fin n → ℚ) ≃ₗ[ℚ] (Fin 1 → F) := read.trans (LinearEquiv.funUnique (Fin 1) ℚ F).symm
  have modEq : X.map (read.restrictScalars ℤ).toLinearMap = (J : Submodule (𝓞 F) F).restrictScalars ℤ :=
    primePowerSharpLineGroup_eq hT B hB C I basis
  have nz : J ≠ 0 := mul_ne_zero hne sharp_ne_zero
  have dimF : finrank ℚ F = n := by simpa using Module.finrank_eq_card_basis θ
  have rank : finrank ℤ X = n := by
    rw [← (read.restrictScalars ℤ).finrank_map_eq X, modEq]
    change finrank ℤ J = n
    exact (fractionalIdeal_rank F (Units.mk0 J nz)).trans ((RingOfIntegers.rank F).trans dimF)
  have fg : X.FG := Submodule.fg_span (Set.finite_range _)
  have sourceIndependent : LinearIndependent ℚ (rankBasis n X) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 (linearIndependent_rankBasis fg rank)
  refine ⟨sourceIndependent.map' e.toLinearMap (LinearMap.ker_eq_bot.2 e.injective), ?_⟩
  let f := (e.restrictScalars ℤ).toLinearMap
  change Submodule.span ℤ (Set.range (f ∘ rankBasis n X)) = _
  have rangeEq : Set.range (f ∘ rankBasis n X) = f '' Set.range (rankBasis n X) := by
    ext u
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨rankBasis n X j,⟨j,rfl⟩,rfl⟩
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨j,rfl⟩
  rw [rangeEq, ← Submodule.map_span, span_rankBasis fg rank.le]
  ext u
  change u ∈ X.map f ↔ u ∈ sharpMod (directSumOfIdeals fun _ : Fin 1 => I)
  rw [primePowerMemSharpLine_iff]
  change u ∈ X.map f ↔ u 0 ∈ (J : Submodule (𝓞 F) F).restrictScalars ℤ
  rw [← modEq]
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c,hc,rfl⟩
  · rintro ⟨c,hc,eq⟩
    exact ⟨c,hc,funext fun i => by
      have qi : i = 0 := Subsingleton.elim _ _
      subst i
      exact eq⟩

private theorem primePowerSharpLatticeRows_spec
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (y : WrittenLattice n r) (I : Fin r → FractionalIdealOf F) (ne : ∀ a, I a ≠ 0)
    (basis : ∀ a, span ℤ (Set.range (idealVector θ y a)) =
      (I a : Submodule (𝓞 F) F).restrictScalars ℤ) :
    let rows := writtenSharpLatticeRows T (primePowerSharpRows T) y
    IsZBasis (sharpMod (directSumOfIdeals I))
      (fun j : Fin r × Fin n => Pi.single j.1 (θ.equivFun.symm (rows j.1 j.2))) := by
  let D := primePowerSharpRows T
  let b (a : Fin r) (j : Fin n) := θ.equivFun.symm (writtenSharpLatticeRows T D y a j)
  have line (a : Fin r) := primePowerSharpLineBasis_spec hT B hB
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
      exact (primePowerMemSharpLine_iff (I a) a').mp ha'
    · intro hx
      exact ⟨fun _ => x, (primePowerMemSharpLine_iff (I a) fun _ => x).2 hx, rfl⟩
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

private theorem primePowerWeylSharpBasis_spec {d : ℕ}
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (ν : Shape d) (e : Fin r ≃ SST ν) :
    let rows := writtenSharpLatticeRows T (primePowerSharpRows T) (primePowerWrittenWeylLattice T x ν e)
    let L := (U.weyl ν).lat.reindex e.symm
    IsZBasis (sharpMod L.carrierModule) (fun k : Fin (r * n) =>
      let j := finProdFinEquiv.symm k
      Pi.single j.1 (θ.equivFun.symm (rows j.1 j.2))) := by
  let y := primePowerWrittenWeylLattice T x ν e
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
    writtenWeightIdeal_eq_of_table hT (primePowerIntegerBasis_span B hB) x U hx (e j).1.wt
  have b := primePowerSharpLatticeRows_spec hT B hB y I
    (fun j => (U.weyl ν).ne (e j)) span
  change IsZBasis (sharpMod L.carrierModule) _
  rw [carrier]
  refine ⟨b.indep.comp _ finProdFinEquiv.symm.injective, ?_⟩
  let v (j : Fin r × Fin n) : Fin r → F :=
    Pi.single j.1 (θ.equivFun.symm (writtenSharpLatticeRows T
      (primePowerSharpRows T) y j.1 j.2))
  change spannedLattice (v ∘ finProdFinEquiv.symm) = _
  rw [spannedLattice_comp_of_surjective _ finProdFinEquiv.symm.surjective]
  exact b.spannedLattice_eq

/-- The flat sampler coordinates form an integer basis of the exact sharp
module of the reindexed prime-power Weyl lattice. -/
theorem primePowerWeylSharpBasis_decode {d : ℕ}
    (hT : IsMultiplicationTable θ T) (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (ν : Shape d) (e : Fin r ≃ SST ν) :
    let rows := writtenSharpLatticeRows T (primePowerSharpRows T) (primePowerWrittenWeylLattice T x ν e)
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
  exact primePowerWeylSharpBasis_spec hT B hB x U hx ν e

end PrimeFiltration
