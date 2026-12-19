import SubexponentialFiltration.PackedEvents
import SubexponentialFiltration.FullEventMultiplier
import SubexponentialFiltration.PackedValueSampling

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix NumberField Module
open scoped ENNReal

set_option maxHeartbeats 6300000 in
theorem packedPlaneEventMultiplier {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {w : ∀ i, WrittenShearQuery (weakTowerDegree (o i))}
    (origin : Poly Γ o) (query : Poly Γ w) (valid : ∀ i, ValidShear (w i)) :
    ∃ P, PBd Γ P ∧ ∀ i, (packedPlaneAttempt (o i) (w i)).events (.on ⊤) ≤
      (P i*(weakTowerEventBound (o i) (weakInstanceDepth (o i))+1) : ℕ) := by
  let s i := weakTowerStage (o i)
  let m i := (o i).conductor
  let n i := weakTowerDegree (o i)
  let T i := (o i).multiplication (s i)
  let one i := (o i).unit (s i)
  let C i := (o i).integralCoordinates (s i)
  let c i := writtenAmbientColumns (C i)
  let unit i := writtenUnitCoordinates (T i)
  let p i := leastCyclotomicSplitPrime (m i)
  let : ∀ i, Fact (p i).Prime := fun i => ⟨(leastCyclotomicSplitPrime_spec (m i)).1⟩
  let x i := tableWrittenFreePlane (T i) (one i) (w i)
  let d i := reconstructionDepth (writtenMinorHeight (m i) (T i) (x i))
  let tries i := chartRetryCount (m i) (p i) (d i)
  let b i := valueProbeEvents (n i) (m i) (valueLastIndex (m i).totient valueDegreeExponent)
  have ⟨hm,hN,hn,hD,hT,ho⟩ := weakTowerOrigin_fields_poly origin
  have hC : Poly Γ C := hD.matrix_map (φ := fun _ => Rat.num) Poly.var.rat_num
  have hc := writtenAmbientColumns_poly hN hn hC
  have hu := writtenUnitCoordinates_poly hn hT
  have hx : Poly Γ x := tableWrittenFreePlane_poly hn hT ho query
  have psize : PolyU Γ p := PolyU.of_bd (cyclotomic_splitPrime_poly hm (fun i => (o i).large.le)) (by
    obtain ⟨e,le⟩ := cyclotomic_splitPrime_polynomial
    exact (hm.bd.pow e).of_le (fun i => le _ (o i).large.le))
  have hdepth := reconstructionDepth_poly (writtenMinorHeight_poly hn hm.toPoly hT hx)
  have htry : PolyU Γ tries :=
    ((QL.Poly.const 8).nat_mul ((Poly.un_totient hm).toPoly.nat_mul
      (((hdepth.un_succ.toPoly.nat_mul psize.toPoly).nat_add (QL.Poly.const 1))))).un_log2.un_succ
  have hlist := (splitRootList_poly hm psize (fun i => (Fact.out : (p i).Prime).ne_zero)).un_length
  let U i := (decodeShear ((o i).rationalBasis (s i)) (w i) (valid i)).data
  have enc i : IsEncodingOf ((o i).rationalBasis (s i)) (x i) (U i).lat :=
    decodeShear_freePlane ((o i).basis_product (s i)) ((o i).basis (s i)) ((o i).basis_value (s i))
      (one i) ((o i).basis_unit (s i)) _ (valid i)
  obtain ⟨H,hH,grid⟩ := writtenChartHorizon_bound hT (fun i => (o i).basis_product (s i))
    (fun i => ((o i).field (s i)).val.toRingHom) (fun i => (o i).primitive)
    (fun i => leastCyclotomicSplitPrime_coprime (m i)) (fun i => (o i).basis (s i))
    (fun i => (o i).basis_value (s i)) hu
    (fun i => writtenUnitCoordinates_spec ((o i).basis_product (s i)) ((o i).basis (s i)) ((o i).basis_value (s i)))
    hc (fun i => writtenAmbientColumns_spec (o i).primitive ((o i).basis (s i)) (C i)
      ((o i).integralCoordinates_spec (s i))) ho hx enc hm.toPoly psize hdepth hn
  obtain ⟨e,eBound⟩ := valueProbeEvents_polynomial
  have hb : PBd Γ b := (((PBd.const 4).mul (Poly.un_totient hm).bd).pow e).of_le (fun i =>
    eBound (weakTowerOrigin_arithmetic (o i)).1 (weakTowerOrigin_arithmetic (o i)).2.1
      (weakTowerOrigin_arithmetic (o i)).2.2)
  let probe i := 1+2*b i
  let value i := 2+(H i+1)*probe i
  let chart i := 2+tries i*value i
  let digit i := 2+(p i+1)*chart i
  let track i := 1+(d i+1)*digit i
  let g i := 2+(splitRootList (m i) (p i)).length*track i
  have hProbe : PBd Γ probe := (PBd.const 1).add ((PBd.const 2).mul hb)
  have hValue : PBd Γ value := (PBd.const 2).add ((hH.add (.const 1)).mul hProbe)
  have hChart : PBd Γ chart := (PBd.const 2).add (htry.bd.mul hValue)
  have hDigit : PBd Γ digit := (PBd.const 2).add (psize.un_succ.bd.mul hChart)
  have hTrack : PBd Γ track := (PBd.const 1).add (hdepth.un_succ.bd.mul hDigit)
  have hg : PBd Γ g := (PBd.const 2).add (hlist.bd.mul hTrack)
  refine ⟨g,hg,?_⟩
  intro i
  let B := weakTowerEventBound (o i) (weakInstanceDepth (o i))
  let L := (splitRootList (m i) (p i)).length
  have pPrime : (p i).Prime := Fact.out
  have charts := packedWrittenCharts_events (o i) (p i) (tries i) (d i) pPrime.one_lt (x i)
    (H := H i) (grid i)
  dsimp only at charts
  rw [← add_assoc (1 : ℝ≥0∞) 1, one_add_one_eq_two] at charts
  have attempt : (packedPlaneAttempt (o i) (w i)).events (.on ⊤) ≤
      B+ (1+(L : ℝ≥0∞)*(1+(d i+1 : ℝ≥0∞)*(2+(p i+1 : ℝ≥0∞)*
        (2+(tries i : ℝ≥0∞)*(2+(H i+1 : ℝ≥0∞)*(1+(B+2 : ℝ≥0∞)* b i)))))) := by
    unfold packedPlaneAttempt
    apply events_bind (packedScheduledPlane_events _ _)
    intro result
    cases result with
    | some _ => simp [Alg.events]
    | none =>
      have line := events_bind_step (f := packedLinePost (o i) (p i) (w i)) charts
      change (Alg.bind (packedLine (o i) (p i) (w i)) _).events (.on ⊤) ≤ _
      exact (events_bind (s := 0) line (fun _ => by simp [Alg.events])).trans_eq (add_zero _)
  refine attempt.trans ?_
  have scale (K X Y : ℕ) (le : X ≤ Y*(B+1)) :
      K*X ≤ (K*Y)*(B+1) :=
    (Nat.mul_le_mul_left K le).trans_eq (Nat.mul_assoc ..).symm
  have sum (K X Y : ℕ) (le : X ≤ Y*(B+1)) :
      K+X ≤ (K+Y)*(B+1) := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos B)) le
  have core : (B+2)*b i ≤ (2*b i)*(B+1) := by nlinarith only [Nat.zero_le (B*b i)]
  have piece₁ := sum 1 _ _ core
  have piece₂ := sum 2 _ _ (scale (H i+1) _ _ piece₁)
  have piece₃ := sum 2 _ _ (scale (tries i) _ _ piece₂)
  have piece₄ := sum 2 _ _ (scale (p i+1) _ _ piece₃)
  have piece₅ := sum 1 _ _ (scale (d i+1) _ _ piece₄)
  have whole := scale L _ _ piece₅
  have main : B+(1+L*(1+(d i+1)*(2+(p i+1)*(2+tries i*(2+(H i+1)*(1+(B+2)*b i)))))) ≤ g i*(B+1) := by
    change L*(1+(d i+1)*(2+(p i+1)*(2+tries i*(2+(H i+1)*(1+(B+2)*b i))))) ≤
      (L*track i)*(B+1) at whole
    change _ ≤ (2+L*track i)*(B+1)
    rw [Nat.add_mul 2 (L*track i) (B+1)]
    have bplus : B+1 ≤ 2*(B+1) := Nat.le_mul_of_pos_left _ (by decide)
    rw [← Nat.add_assoc B 1]
    exact Nat.add_le_add bplus whole
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] using
    (Nat.cast_le.2 main : (↑(_ : ℕ) : ℝ≥0∞) ≤ ↑(_ : ℕ))

end SubexponentialFiltration
