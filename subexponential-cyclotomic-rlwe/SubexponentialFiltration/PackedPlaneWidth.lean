import SubexponentialFiltration.PackedLineWidth
import SubexponentialFiltration.PackedPlaneAttempt

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 4200000 in
theorem packedPlaneReply_width {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {w : ∀ i, WrittenShearQuery (weakTowerDegree (o i))} (cs : ℕ)
    (origin : Poly Γ o) (input : Poly Γ w) (valid : ∀ i, ValidShear (w i)) :
    ∃ Z, PBd Γ Z ∧ ∀ i, (packedPlaneReply (o i) (w i)).Asks (baseAns cs)
      (fun q => (InterfaceCode.q q).size ≤ Z i) := by
  let s i := weakTowerStage (o i)
  let m i := (o i).conductor
  let T i := (o i).multiplication (s i)
  let one i := (o i).unit (s i)
  let p i := leastCyclotomicSplitPrime (m i)
  let : ∀ i, Fact (p i).Prime := fun i => ⟨(leastCyclotomicSplitPrime_spec (m i)).1⟩
  let x i := tableWrittenFreePlane (T i) (one i) (w i)
  let X i := 4*(w i).2.2
  let depth i := reconstructionDepth (writtenMinorHeight (m i) (T i) (x i))
  let tries i := chartRetryCount (m i) (p i) (depth i)
  have ⟨hm,_,hn,_,hT,ho⟩ := weakTowerOrigin_fields_poly origin
  have hx : Poly Γ x := tableWrittenFreePlane_poly hn hT ho input
  have hX : Poly Γ X := (QL.Poly.const (4 : ℚ)).rat_mul input.snd.snd
  have psize : PolyU Γ p := PolyU.of_bd (cyclotomic_splitPrime_poly hm (fun i => (o i).large.le))
    (by
      obtain ⟨e,le⟩ := cyclotomic_splitPrime_polynomial
      exact (hm.bd.pow e).of_le (fun i => le _ ((o i).large.le)))
  have hdepth := reconstructionDepth_poly (writtenMinorHeight_poly hn hm.toPoly hT hx)
  let q i := decodeShear ((o i).rationalBasis (s i)) (w i) (valid i)
  have good i : ∃ U : LatData ((o i).field (s i)) (Fin 2),
      IsEncodingOf ((o i).rationalBasis (s i)) (x i) U.lat ∧ U.lat.deg ≤ 0 := ⟨(q i).data,decodeShear_freePlane ((o i).basis_product (s i)) ((o i).basis (s i))
    ((o i).basis_value (s i)) _ ((o i).basis_unit (s i)) _ (valid i), (deg_plane (q i).r_pos (q i).t).le⟩
  obtain ⟨A,hA,form⟩ := packedScheduledPlane_width cs origin (hx.mk hX)
  obtain ⟨B,hB,line⟩ := packedWrittenCharts_width (tries := tries) cs origin hx good psize hdepth
    (fun i => leastCyclotomicSplitPrime_coprime (m i)) (fun i => (leastCyclotomicSplitPrime_spec (m i)).2)
  refine ⟨fun i => max (A i) (B i), hA.max hB, fun i => ?_⟩
  unfold packedPlaneReply packedPlaneAttempt
  apply Alg.Asks.retry
  refine Alg.Asks.bind ((form i).mono fun _ h => h.trans (le_max_left ..)) ?_
  rintro (_ | _) _
  · exact (((line i).mono fun _ h => h.trans (le_max_right ..)).bind (fun _ _ => .step)).bind (fun _ _ => .pure)
  · exact .pure

end SubexponentialFiltration
