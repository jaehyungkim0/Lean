import SubexponentialFiltration.ChartIntersection
import SubexponentialFiltration.ChartRecodeCost
import SubexponentialFiltration.ChartFoldSize

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Module NumberField Matrix

theorem writtenChartPreimage_poly {Γ : Ctx} {m p a j n : Γ.ι → ℕ}
    {c : ∀ i, Fin (n i) → List ℤ} {unit : ∀ i, Fin (n i) → ℤ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {t : Γ.ι → ResidueLine}
    (hm : Poly Γ m) (hp : PolyU Γ p) (ha : Poly Γ a) (hj : PolyU Γ j) (hn : PolyU Γ n)
    (hc : Poly Γ c) (hu : Poly Γ unit) (hT : Poly Γ T) (hx : Poly Γ x) (ht : Poly Γ t)
    (lt : ∀ i, a i < p i) :
    Poly Γ fun i => writtenChartPreimage (m i) (p i) (a i) (j i) (c i) (unit i) (T i) (x i) (t i) := by
  let en := PolyEnum.fin hn
  let two : PolyU Γ fun _ => 2 := Poly.un_const 2
  let q i := p i^(j i+1)
  let aq i := writtenTowerRoot (p i) (m i) (a i) (j i)
  let : ∀ i, NeZero (p i) := fun i => ⟨by have := lt i; omega⟩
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
  exact writtenLiftedModification_poly hn pQ₁ pQe
    (fun _ => Submodule.fg_span (Set.finite_range _)) (fun _ => Submodule.fg_span (Set.finite_range _))
    hT hx ht.fst ht.snd

theorem writtenChartPreimage_fg {m p a j n : ℕ}
    (c : Fin n → List ℤ) (unit : Fin n → ℤ) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) (t : ResidueLine) :
    (writtenChartPreimage m p a j c unit T x t).FG :=
  writtenLiftedModification_fg _ _ _ _ _ _ (Submodule.fg_span (Set.finite_range _))

theorem writtenChartPreimage_contains {m p a n : ℕ} [NeZero m] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hp : ¬ p ∣ m) (ha : a < p) (split : m ∣ p-1)
    (base : IsPrimitiveRoot (a : ZMod p) m) (root : IsPrimitiveRoot ζ m)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (c : Fin n → List ℤ) (hc : ∀ i,
      RingOfIntegers.mapRingHom F.val.toRingHom (B i) =
        ∑ j ∈ Finset.range (c i).length, ((c i).getD j 0 : 𝓞 K) * root.toInteger^j)
    (unit : Fin n → ℤ) (hUnit : unit = B.equivFun 1) (hT : IsMultiplicationTable θ T)
    (U : LatData F (Fin 2)) (x : WrittenLattice n 2) (hx : IsEncodingOf θ x U.lat)
    (j : ℕ) (t : ResidueLine) (v : Fin 2 → Fin n → ℚ) (hv : v ∈ writtenLatticeCarrier x) :
    (p^(j+1) : ℕ) • v ∈ writtenChartPreimage m p a j c unit T x t := by
  let r := periodReadTableau θ (Equiv.refl (Fin 2))
  let q := p^(j+1)
  let chi := towerFieldResidue hp ha base root F.val.toRingHom j
  let P := RingHom.ker (baseFieldResidue base root F.val.toRingHom split)
  have parent : (writtenLatticeCarrier x).map r = U.lat.carrierModule.restrictScalars ℤ :=
    writtenLatticeCarrier_map θ (Equiv.refl _) x U.lat (fun y => hx.2.1 y)
  have mem : r v ∈ U.lat.carrierModule := parent.le (Submodule.mem_map_of_mem hv)
  have zero : (q : 𝓞 F) ∈ RingHom.ker chi := by
    change chi (q : 𝓞 F) = 0
    rw [map_natCast,ZMod.natCast_self]
  have eq : RingHom.ker chi = P^(j+1) :=
    (writtenChartSystem hp ha base root hT B hB F.val.toRingHom split x U hx).kernel j
  have contained := Submodule.smul_mem_smul (eq ▸ zero : (q : 𝓞 F) ∈ P^(j+1)) mem
  rw [Nat.cast_smul_eq_nsmul,← map_nsmul] at contained
  have decode := writtenChartPreimage_map hp ha split base root B hB c hc unit hUnit hT U x hx j t
  have image : r (q • v) ∈ (writtenChartPreimage m p a j c unit T x t).map r :=
    decode.ge (show _ ∈ Submodule.span (𝓞 F) _ ⊔ P^(j+1) • U.lat.carrierModule from (show P^(j+1) • U.lat.carrierModule ≤ _ ⊔ P^(j+1) • U.lat.carrierModule from le_sup_right) contained)
  obtain ⟨v',hv',eq'⟩ := image
  exact (periodReadTableau_injective θ (Equiv.refl (Fin 2)) eq') ▸ hv'

set_option maxHeartbeats 3000000 in
theorem intersectWrittenCharts_poly {Γ : Ctx} {m p j n : Γ.ι → ℕ}
    {c : ∀ i, Fin (n i) → List ℤ} {unit : ∀ i, Fin (n i) → ℤ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {charts : Γ.ι → List ResidueLine}
    (hm : PolyU Γ m) (hp : PolyU Γ p) (hj : PolyU Γ j) (hn : PolyU Γ n)
    (hc : Poly Γ c) (hu : Poly Γ unit) (hT : Poly Γ T) (hx : Poly Γ x) (ht : Poly Γ charts)
    (pos : ∀ i, p i ≠ 0)
    (large : ∀ i a, a ∈ splitRootList (m i) (p i) → ∀ t v, v ∈ writtenLatticeCarrier (x i) →
      ((p i)^(j i+1) : ℕ) • v ∈ writtenChartPreimage (m i) (p i) a (j i) (c i) (unit i) (T i) (x i) t) :
    Poly Γ fun i => intersectWrittenCharts (m i) (p i) (j i) (c i) (unit i) (T i) (x i) (charts i) := by
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let V (i : Γ.ι) := Fin 2 → Fin (n i) → ℚ
  let X (i : Γ.ι) := writtenLatticeCarrier (x i)
  let q (i : Γ.ι) := (p i)^(j i+1)
  let l (i : Γ.ι) := (splitRootList (m i) (p i)).zip (charts i)
  let cut (i : Γ.ι) (a : ℕ × ResidueLine) :=
    writtenChartPreimage (m i) (p i) a.1 (j i) (c i) (unit i) (T i) (x i) a.2
  let I (i : Γ.ι) (_ : List (ℕ × ResidueLine)) (Y : Submodule ℤ (V i)) :=
    Y ≤ X i ∧ ∀ v ∈ X i, q i • v ∈ Y
  have zero : Poly Γ (fun i => (0 : V i)) :=
    Poly.fun_const (PolyEnum.fin two) (Poly.fun_const (PolyEnum.fin hn) (QL.Poly.const (0 : ℚ)))
  have size : PBd Γ (fun i => QCoord.dim (V i)) := by
    simpa only [V,QCoord.dim,Enumeration.card_fin,mul_one] using (two.bd.mul hn.bd)
  have hX : Poly Γ X := writtenLatticeCarrier_poly hn two hx
  have hq : Poly Γ q := hp.toPoly.nat_pow hj.un_succ
  have packs : Poly Γ l := (splitRootList_poly hm hp pos).list_zip ht
  have member (i : Γ.ι) (a : ℕ × ResidueLine) (ha : a ∈ l i) : a.1 ∈ splitRootList (m i) (p i) := by
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp ha
    have hRoot : k < (splitRootList (m i) (p i)).length := by
      have len := hk
      simp only [l,List.length_zip,lt_min_iff] at len
      exact len.1
    rw [show (l i)[k].1 = (splitRootList (m i) (p i))[k] from by simp [l,List.getElem_zip]]
    exact List.getElem_mem hRoot
  unfold intersectWrittenCharts
  refine Poly.foldl_inv (f := fun i Y a => Y ⊓ cut i a) I packs hX ?_ ?_ ?_ ?_
  · exact fun i => ⟨le_rfl,fun v hv => (X i).nsmul_mem hv (q i)⟩
  · intro i u a v Y eq inv
    refine ⟨inf_le_left.trans inv.1,fun z hz => ⟨inv.2 z hz,?_⟩⟩
    exact large i a.1 (member i a (by change a ∈ (splitRootList (m i) (p i)).zip (charts i); rw [eq]; simp)) a.2 z hz
  · exact (boundedIndexGroup_small zero size hX (fun i => writtenLatticeCarrier_fg (x i)) hq
      (fun i => pow_pos (Nat.pos_of_ne_zero (pos i)) _)).mono (fun _ _ ⟨_,_,h⟩ => h)
  · let Δ := Γ.ext (fun i => Submodule ℤ (V i) × (ℕ × ResidueLine)) fun i p =>
      ∃ u v, l i = u ++ p.2 :: v ∧ I i u p.1
    have z : Poly Δ (fun i => i.2.1) := Poly.var
    have ha (i : Δ.ι) : i.2.1.2.1 ∈ splitRootList (m i.1) (p i.1) := by
      obtain ⟨u,v,e,_⟩ := i.2.2
      exact member i.1 _ (e.symm ▸ by simp)
    have next : Poly Δ (fun i => cut i.1 i.2.1.2) :=
      writtenChartPreimage_poly hm.toPoly.weaken hp.weaken z.snd.fst hj.weaken hn.weaken
        hc.weaken hu.weaken hT.weaken hx.weaken z.snd.snd (fun i => List.mem_range.mp (List.mem_filter.mp (ha i)).1)
    exact z.fst.zinf next (fun i => by
      obtain ⟨_,_,_,h,_⟩ := i.2.2
      exact (writtenLatticeCarrier_fg (x i.1)).of_le h)
      (fun i => writtenChartPreimage_fg (m := m i.1) (p := p i.1) (a := i.2.1.2.1) (j := j i.1) _ _ _ _ _) zero.weaken

end SubexponentialFiltration
