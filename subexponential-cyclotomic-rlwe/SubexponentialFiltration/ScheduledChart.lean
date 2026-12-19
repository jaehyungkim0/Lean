import SubexponentialFiltration.ChartRecode
import SubexponentialFiltration.ChartTransport
import SubexponentialFiltration.ChartGapSchedule
import SubexponentialFiltration.ScheduledValue
import SubexponentialFiltration.ValueAmplification

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped ENNReal

/-- Written chart carrier recoded in its prefix pseudo-basis. -/
noncomputable def writtenChartAt {n : ℕ} (m p a j : ℕ)
    (c : Fin n → List ℤ) (unit : Fin n → ℤ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n 2) (t : ResidueLine) :=
  let q := p^(j+1)
  recodeResidueChart T one unit p q
    (fun i => (writtenResidueEval p a (c i)).val)
    (fun i => (writtenResidueEval q (writtenTowerRoot p m a j) (c i)).val) x t

/-- Score a chart by repeated calls to the closed value algorithm. -/
noncomputable def scheduledChart [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k p a tries : ℕ) [NeZero m] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (c : Fin (n+1) → List ℤ) (unit : Fin (n+1) → ℤ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (x : WrittenLattice (n+1) 2) (e : ℕ) (t : ResidueLine) : Alg SamplingAndCoins (Option ℚ) :=
  amplifyValue (scheduledValue N m k D₀ T one (writtenChartAt m p a (e-1) c unit T one x t).2) tries

section

variable {m p a n : ℕ} [NeZero m] [Fact p.Prime]
variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
variable {ζ : K} {F : IntermediateField ℚ K}
variable {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}

set_option maxHeartbeats 1800000 in
theorem writtenChartAt_spec (hp : ¬ p ∣ m) (ha : a < p) (split : m ∣ p-1)
    (base : IsPrimitiveRoot (a : ZMod p) m) (root : IsPrimitiveRoot ζ m)
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (c : Fin (n+1) → List ℤ) (hc : ∀ i,
      RingOfIntegers.mapRingHom F.val.toRingHom (B i) =
        ∑ j ∈ Finset.range (c i).length, ((c i).getD j 0 : 𝓞 K) * root.toInteger^j)
    (unit : Fin (n+1) → ℤ) (hUnit : unit = B.equivFun 1)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (j : ℕ) (t : ResidueLine) :
    let P := RingHom.ker (baseFieldResidue base root F.val.toRingHom split)
    let S := writtenChartSystem hp ha base root hT B hB F.val.toRingHom split x U hx
    let X := writtenChartAt m p a j c unit T one x t
    let D := X.1.map θ.equivFun.symm
    ∃ (M' : HermitianLattice F (Fin 2)) (_full : M'.Full)
      (inj : Function.Injective D.mulVec) (U' : LatData F (Fin 2)),
      M'.carrierModule = Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(j+1) • U.lat.carrierModule ∧
      M'.carrierModule ≤ U.lat.carrierModule ∧ M'.metric = U.lat.metric ∧
      (∀ v ∈ U.lat.carrierModule, p^(j+1) • v ∈ M'.carrierModule) ∧
      U'.lat = M'.pull D inj ∧ IsEncodingOf θ X.2 U'.lat := by
  intro P S X D
  let f := F.val.toRingHom
  let χ := baseFieldResidue base root f split
  let χj := towerFieldResidue hp ha base root f j
  have eq₀ (i : Fin (n+1)) : writtenResidueEval p a (c i) = χ (B i) := by
    change writtenResidueEval p a (c i) = splitResidueHom root split base (RingOfIntegers.mapRingHom f (B i))
    rw [hc i,writtenResidueEval_spec root split base]
  have eqj (i : Fin (n+1)) : writtenResidueEval (p^(j+1)) (writtenTowerRoot p m a j) (c i) = χj (B i) := by
    change _ = writtenTowerHom hp ha base root j (RingOfIntegers.mapRingHom f (B i))
    rw [hc i,writtenTowerHom_eval]
  have same : X = recodeResidueChart T one unit p (p^(j+1))
      (fun i => (χ (B i)).val) (fun i => (χj (B i)).val) x t := by
    simp only [X,writtenChartAt,eq₀,eqj]
  have data := recodeResidueChart_spec hT one hOne B hB unit hUnit χ χj x U.lat hx t
  dsimp only at data
  obtain ⟨M',full,inj,U',eq,sub,metric,kill,lat,enc⟩ := data
  have ker : RingHom.ker χj = P^(j+1) := S.kernel j
  rw [ker] at eq
  have frame : (fun i => periodReadTableau θ (Equiv.refl _)
      (writtenResidueBasisFromLattice (tableWrittenResidueLattice
        (residueKernelRows p unit (fun l => (χ (B l)).val)) T x) x i)) = S.frame := by
    rw [hUnit]
    rfl
  rw [frame] at eq
  refine ⟨M',full,?_,U',eq,sub,metric,kill,?_,?_⟩
  · simpa only [D,same] using inj
  · simpa only [D,same] using lat
  · simpa only [same] using enc

set_option maxHeartbeats 5500000 in
theorem scheduledChart_tracking [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    [IsTotallyReal F] {N k tries : ℕ}
    (hN : 2 ≤ N) (hn : n+1 ≤ N) (hm : m ≤ 2*N^2)
    (hp : ¬ p ∣ m) (ha : a < p) (split : m ∣ p-1)
    (base : IsPrimitiveRoot (a : ZMod p) m) (root : IsPrimitiveRoot ζ m)
    (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (c : Fin (n+1) → List ℤ) (hc : ∀ i,
      RingOfIntegers.mapRingHom F.val.toRingHom (B i) =
        ∑ j ∈ Finset.range (c i).length, ((c i).getD j 0 : 𝓞 K) * root.toInteger^j)
    (unit : Fin (n+1) → ℤ) (hUnit : unit = B.equivFun 1)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin 2)) (x : WrittenLattice (n+1) 2) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (degree : U.lat.deg ≤ 0) (W : U.lat.Saturated)
    (rank : moduleRank W.1 = 1) (large : Real.log 2 ≤ U.lat.metric.degree W.1) (depth : ℕ) :
    let P := RingHom.ker (baseFieldResidue base root F.val.toRingHom split)
    let S := writtenChartSystem hp ha base root hT B hB F.val.toRingHom split x U hx
    let run := trackResidueLine p (scheduledChart N m k p a tries D₀ c unit T one x) depth
    ∃ t, ValidResidueLine p (depth+1) t ∧
      W.1 ≤ Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(depth+1) • U.lat.carrierModule ∧
      run.prob gauss (· ≠ some t) ≤ (((depth+1)*p+1 : ℕ) : ℝ≥0∞)*(1/4)^tries := by
  classical
  intro P S run
  have prime : p.Prime := Fact.out
  let inst : P.IsMaximal := residueRingHom_maximal (baseFieldResidue base root F.val.toRingHom split)
  obtain ⟨best,valid,follows,correct⟩ := exists_saturatedLine_charts S W rank
  let u := U.lat.metric.degree W.1
  have upos : 0 < u := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).trans_le large
  let χ := scheduledChart N m k p a tries D₀ c unit T one x
  let val (j : ℕ) (t : ResidueLine) :=
    planeMaximum (Classical.choose (writtenChartAt_spec hp ha split base root B hB c hc
      unit hUnit hT one hOne U x hx (j-1) t))
  have each (j : ℕ) (t : ResidueLine) (ht : ValidResidueLine p (j+1) t) :
      (best j = t → val (j+1) t = u) ∧
      (best j ≠ t → val (j+1) t ≤ max 0 (u - Real.log (p : ℝ)/((n+1 : ℕ) : ℝ))) ∧
      (χ (j+1) t).prob gauss (fun o => ¬ ∃ v ∈ o, CertifiedValue (n+1) (val (j+1) t) v) ≤ (1/4)^tries := by
    have select := Classical.choose_spec (writtenChartAt_spec hp ha split base root B hB c hc
      unit hUnit hT one hOne U x hx j t)
    let L := Classical.choose (writtenChartAt_spec hp ha split base root B hB c hc unit hUnit hT one hOne U x hx j t)
    obtain ⟨full,inj,V,carrier,sub,metric,kill,pull,enc⟩ := select
    have modDeg : L.deg ≤ 0 := by
      change L.metric.degree L.carrierModule ≤ 0
      rw [metric]
      exact (U.lat.metric.deg_le_of_rk_eq U.lat.finitelyGenerated sub (L.rk_fin.trans U.lat.rk_fin.symm)).trans degree
    have dV : V.lat.deg ≤ 0 := by rw [pull,planeDegree_pull]; exact modDeg
    have valEq : val (j+1) t = planeMaximum V.lat := by
      rw [pull,planeMaximum_pull]
    have sep := chartDegreeGap U.lat L sub metric degree W rank upos prime kill
    have dec := scheduledValue_spec (k := k) hN hn hm root B hB D₀ cols short hT one hOne V _ enc v₀ dV
    have dim : finrank ℚ F = n+1 := (finrank_eq_card_basis θ).trans (Fintype.card_fin _)
    refine ⟨fun eq => ?_,fun ne => ?_,?_⟩
    · rw [valEq,pull,planeMaximum_pull]
      apply sep.1
      rw [carrier]
      exact (correct j t ht).mpr eq
    · rw [valEq,pull,planeMaximum_pull]
      have lose : ¬ W.1 ≤ L.carrierModule := by
        rw [carrier]
        exact fun keep => ne ((correct j t ht).mp keep)
      simpa only [dim] using sep.2 lose
    · rw [valEq]
      exact (amplifyValue_spec dec.1 dec.2 tries).2
  refine ⟨best depth,valid _,(correct depth _ (valid _)).mpr rfl,?_⟩
  exact trackResidueLine_probability (n := n+1) gauss prime.one_lt χ val best depth
    (fun j _ => valid j) (fun j _ => follows j)
    (fun j _ t ht ne => by
      rw [(each j (best j) (valid j)).1 rfl]
      exact residue_score_gap prime.one_lt (Nat.succ_pos n) large ((each j t ht).2.1 (Ne.symm ne)))
    (fun j _ t ht => (each j t ht).2.2)

end

end SubexponentialFiltration
