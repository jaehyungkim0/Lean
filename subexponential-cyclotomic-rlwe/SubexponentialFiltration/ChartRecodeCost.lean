import SubexponentialFiltration.ChartArithmeticCost
import SubexponentialFiltration.ScheduledChart
import PrimeFiltration.PeriodResidueBasisCost
import PrimeFiltration.PeriodFullGroupRecode

namespace SubexponentialFiltration

open QL QL.P01 Module NumberField PrimeFiltration OneField Matrix

theorem writtenLiftedModification_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {Q₁ Qe : ∀ i, Submodule ℤ (Fin 2 → Fin (n i) → ℚ)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {chart : Γ.ι → Bool} {digit : Γ.ι → ℕ}
    (hn : PolyU Γ n) (hQ₁ : Poly Γ Q₁) (hQe : Poly Γ Qe)
    (fg₁ : ∀ i, (Q₁ i).FG) (fge : ∀ i, (Qe i).FG)
    (hT : Poly Γ T) (hx : Poly Γ x) (hchart : Poly Γ chart) (hdigit : Poly Γ digit) :
    Poly Γ fun i => writtenLiftedModification (Q₁ i) (Qe i) (T i) (x i) (chart i) (digit i) := by
  classical
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let e₂ := PolyEnum.fin two
  let en := PolyEnum.fin hn
  let B := writtenResidueBasisFromLattice_poly hn two hx hQ₁ fg₁
  let y i : Fin 2 → Fin (n i) → ℚ :=
    if chart i then digit i • writtenResidueBasisFromLattice (Q₁ i) (x i) 0 + writtenResidueBasisFromLattice (Q₁ i) (x i) 1
    else writtenResidueBasisFromLattice (Q₁ i) (x i) 0 + digit i • writtenResidueBasisFromLattice (Q₁ i) (x i) 1
  have hy : Poly Γ y := by
    let K := (Γ.all (fun _ => Fin 2)).all fun i => Fin (n i.1)
    have left : Poly K (fun i => writtenResidueBasisFromLattice (Q₁ i.1.1) (x i.1.1) 0 i.1.2.1 i.2.1) :=
      (((B.app (QL.Poly.const (0 : Fin 2))).weaken.weaken.app Poly.var.weaken).app Poly.var)
    have right : Poly K (fun i => writtenResidueBasisFromLattice (Q₁ i.1.1) (x i.1.1) 1 i.1.2.1 i.2.1) :=
      (((B.app (QL.Poly.const (1 : Fin 2))).weaken.weaken.app Poly.var.weaken).app Poly.var)
    have c : Poly K (fun i => (digit i.1.1 : ℚ)) := hdigit.rat_natCast.weaken.weaken
    have hFlag : Poly K (fun i => chart i.1.1 = true) :=
      hchart.weaken.weaken.eq (QL.Poly.const true)
    apply Poly.lam e₂
    apply Poly.lam en.weaken
    have val := hFlag.ite' ((c.rat_mul left).rat_add right) (left.rat_add (c.rat_mul right))
    exact val.congr (fun i => by cases h : chart i.1.1 <;> simp [y,h,nsmul_eq_mul])
  let J := Γ.all fun i => Fin (n i)
  have col : Poly J fun i => (Pi.single i.2.1 (1 : ℚ) : Fin (n i.1) → ℚ) :=
    Poly.pi_single en.weaken Poly.var (QL.Poly.const 1) (QL.Poly.const 0)
  have rows : Poly J fun i j => periodProduct (T i.1) (Pi.single i.2.1 1) (y i.1 j) := by
    apply Poly.lam e₂.weaken
    exact periodProduct_poly hT.weaken.weaken col.weaken (hy.weaken.weaken.app Poly.var)
  have zero : Poly Γ fun i => (0 : Fin 2 → Fin (n i) → ℚ) :=
    Poly.fun_const e₂ (Poly.fun_const en (QL.Poly.const (0 : ℚ)))
  exact (Poly.zspan_range zero (Poly.lam en rows)).zsup hQe
    (fun _ => Submodule.fg_span (Set.finite_range _)) fge

theorem writtenLiftedModification_fg {n : ℕ} (Q₁ Qe : Submodule ℤ (Fin 2 → Fin n → ℚ))
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n 2) (chart : Bool) (d : ℕ) (fg : Qe.FG) :
    (writtenLiftedModification Q₁ Qe T x chart d).FG :=
  (Submodule.fg_span (Set.finite_range _)).sup fg

theorem writtenLiftedModification_pairing {n p q : ℕ} [NeZero q]
    {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (unit : Fin n → ℤ) (hUnit : unit = B.equivFun 1)
    (base : Fin n → ℕ) (eval : 𝓞 F →+* ZMod q)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (t : ResidueLine) :
    let Q₁ := tableWrittenResidueLattice (residueKernelRows p unit base) T x
    let Qe := tableWrittenResidueLattice (residueKernelRows q unit (fun j => (eval (B j)).val)) T x
    let X := writtenLiftedModification Q₁ Qe T x t.1 t.2
    ∀ i, Function.Injective (periodIdealPairing T (periodPrefixIdealRows X i)) := by
  intro Q₁ Qe X i
  let read := periodReadTableau θ (Equiv.refl (Fin 2))
  let b i := read (writtenResidueBasisFromLattice Q₁ x i)
  let w := if t.1 then t.2 • b 0 + b 1 else b 0 + t.2 • b 1
  let W := Submodule.span (𝓞 F) {w} ⊔ RingHom.ker eval • U.lat.carrierModule
  have deep : Qe.map read = (RingHom.ker eval • U.lat.carrierModule).restrictScalars ℤ :=
    tableResidueKernelLattice_map hT B hB eval unit hUnit hx
  have map : X.map read = W.restrictScalars ℤ :=
    writtenLiftedModification_map hT B hB x U.lat.carrierModule _ Q₁ Qe deep t.1 t.2
  have fg : X.FG := writtenLiftedModification_fg _ _ _ _ _ _ (Submodule.fg_span (Set.finite_range _))
  have fgW : W.FG := .of_restrictScalars ℤ (map ▸ fg.map read)
  have full : Submodule.span F (W : Set (Fin 2 → F)) = ⊤ := by
    apply top_unique
    rw [← HermitianLattice.Full.span_eq (M := U.lat)]
    apply Submodule.span_le.mpr
    intro z hz
    have qzero : (q : 𝓞 F) ∈ RingHom.ker eval := by
      change eval (q : 𝓞 F) = 0
      rw [map_natCast,ZMod.natCast_self]
    have mul : (q : F) • z ∈ W :=
      (show RingHom.ker eval • U.lat.carrierModule ≤ W from le_sup_right) (Submodule.smul_mem_smul qzero hz)
    have v := Submodule.smul_mem (Submodule.span F (W : Set (Fin 2 → F))) ((q : F)⁻¹) (Submodule.subset_span mul)
    rwa [smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne q)),one_smul] at v
  exact periodIdealPairing_injective_of_table hT _ (periodPrefixIdeal_ne_zero_of_span W fgW full i)
    (periodPrefixIdealRows_span θ map fg fgW i)

set_option maxHeartbeats 3500000 in
theorem writtenChartAt_poly {Γ : Ctx} {m p a j n : Γ.ι → ℕ}
    [∀ i, NeZero (m i)] [∀ i, Fact (p i).Prime]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hT : Poly Γ T) (table : ∀ i, IsMultiplicationTable (θ i) (T i))
    (embed : ∀ i, F i →+* K i) (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (coprime : ∀ i, ¬p i ∣ m i) (lt : ∀ i, a i < p i)
    (base : ∀ i, IsPrimitiveRoot (a i : ZMod (p i)) (m i))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i z, (B i z : F i) = θ i z)
    {unit : ∀ i, Fin (n i) → ℤ} (hu : Poly Γ unit) (hUnit : ∀ i, unit i = (B i).equivFun 1)
    {c : ∀ i, Fin (n i) → List ℤ} (hc : Poly Γ c)
    (expands : ∀ i z, RingOfIntegers.mapRingHom (embed i) (B i z) =
      ∑ t ∈ Finset.range (c i z).length, ((c i z).getD t 0 : 𝓞 (K i)) * (root i).toInteger^t)
    {one : ∀ i, Fin (n i) → ℚ} (hone : Poly Γ one)
    {x : ∀ i, WrittenLattice (n i) 2} (hx : Poly Γ x)
    {U : ∀ i, LatData (F i) (Fin 2)} (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    {t : Γ.ι → ResidueLine} (ht : Poly Γ t)
    (hm : Poly Γ m) (hp : PolyU Γ p) (ha : Poly Γ a) (hj : PolyU Γ j) (hn : PolyU Γ n) :
    Poly Γ fun i => writtenChartAt (m i) (p i) (a i) (j i) (c i) (unit i) (T i) (one i) (x i) (t i) := by
  let en := PolyEnum.fin hn
  let two : PolyU Γ fun _ => 2 := Poly.un_const 2
  let q i := p i^(j i+1)
  let aq i := writtenTowerRoot (p i) (m i) (a i) (j i)
  let : ∀ i, NeZero (p i) := fun i => ⟨(Fact.out : (p i).Prime).ne_zero⟩
  let : ∀ i, NeZero (q i) := fun i => ⟨pow_ne_zero _ (NeZero.ne (p i))⟩
  have hq : Poly Γ q := hp.toPoly.nat_pow hj.un_succ
  have hroot : Poly Γ aq := (rootTower_poly hp hm ha hj lt).option_getD (QL.Poly.const 0)
  let b i k := (writtenResidueEval (p i) (a i) (c i k)).val
  let d i k := (writtenResidueEval (q i) (aq i) (c i k)).val
  have hBase : Poly Γ b := Poly.lam en
    (writtenResidueEval_poly hp.toPoly.weaken ha.weaken (hc.weaken.app Poly.var)).zmod_val
  have hDeep : Poly Γ d := Poly.lam en
    (writtenResidueEval_poly hq.weaken hroot.weaken (hc.weaken.app Poly.var)).zmod_val
  let Q₁ i := tableWrittenResidueLattice (residueKernelRows (p i) (unit i) (b i)) (T i) (x i)
  let Qe i := tableWrittenResidueLattice (residueKernelRows (q i) (unit i) (d i)) (T i) (x i)
  have pQ₁ : Poly Γ Q₁ := tableWrittenResidueLattice_poly hn two (residueKernelRows_poly hn hp.toPoly hu hBase) hT hx
  have pQe : Poly Γ Qe := tableWrittenResidueLattice_poly hn two (residueKernelRows_poly hn hq hu hDeep) hT hx
  have fg₁ (i : Γ.ι) : (Q₁ i).FG := Submodule.fg_span (Set.finite_range _)
  have fge (i : Γ.ι) : (Qe i).FG := Submodule.fg_span (Set.finite_range _)
  let X i := writtenLiftedModification (Q₁ i) (Qe i) (T i) (x i) (t i).1 (t i).2
  have hX : Poly Γ X := writtenLiftedModification_poly hn pQ₁ pQe fg₁ fge hT hx ht.fst ht.snd
  have inj i z : Function.Injective (periodIdealPairing (T i) (periodPrefixIdealRows (X i) z)) := by
    let f := towerFieldResidue (coprime i) (lt i) (base i) (root i) (embed i) (j i)
    have read : d i = (fun k => (f (B i k)).val) := by
      funext k
      apply congrArg ZMod.val
      change _ = writtenTowerHom (coprime i) (lt i) (base i) (root i) (j i) (RingOfIntegers.mapRingHom (embed i) (B i k))
      rw [expands i k,writtenTowerHom_eval]
    unfold X Qe
    rw [read]
    exact writtenLiftedModification_pairing (table i) (B i) (hB i) (unit i) (hUnit i) (b i) f
      (x i) (U i) (enc i) (t i) z
  exact tableModificationRecode_poly hn two hT hone hx.snd hX
    (fun i => writtenLiftedModification_fg _ _ _ _ _ _ (fge i)) inj

end SubexponentialFiltration
