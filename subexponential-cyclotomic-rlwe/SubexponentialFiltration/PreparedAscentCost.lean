import SubexponentialFiltration.BinaryAscentDataCost
import PrimeFiltration.PeriodQuadricFlagFunctionalCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix

theorem binarySharpBasis_poly {Γ : Ctx} {n j : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2}
    (hn : PolyU Γ n) (hj : PolyU Γ j) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) :
    Poly Γ fun i => binarySharpBasis (j i) (T i) (one i) (x i) := by
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let f := binaryFlags (two.un_mul hj).toPoly (two.un_mul hj).bd 1
  let h := tableWrittenWeylLattice_poly hn two f hT ho hx
  exact writtenSharpLatticeBasis_poly hn f.enum.enumCard
    (writtenSharpLatticeRows_poly hn f.enum.enumCard hT (primePowerSharpRows_poly hn hT) h)

set_option maxHeartbeats 1900000 in
theorem binaryPreparedAscent_feas {Γ : Ctx} {m n j : Γ.ι → ℕ}
    (cs power : ℕ) {replyRoom : Γ.ι → ℕ} (space : PBd Γ replyRoom)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {R X A s ρ b : Γ.ι → ℚ}
    (hm : Poly Γ m) (hn : PolyU Γ n) (hj : PolyU Γ j) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hR : Poly Γ R) (hX : Poly Γ X) (hA : Poly Γ A) (hs : Poly Γ s) (hρ : Poly Γ ρ) (hb : Poly Γ b) :
    let r (i : Γ.ι) := writtenShapeRank ((2*j i) • ω 2 1)
    ∀ {q G : ∀ i, WrittenCovariance (n := n i) (r := r i)}
      {χ : ∀ i, Fin (r i) → Fin (n i) → ℚ},
    Poly Γ q → Poly Γ G → Poly Γ χ →
    Feas Γ (fun i => (baseAns cs).add (sizedPlaneAnswers (n i) power (replyRoom i))) fun i =>
      let e := Enumeration.equiv (SST ((2*j i) • ω 2 1))
      let f := Enumeration.equiv (SST (j i • ω 2 1))
      independentAscentTrial (m i) (R i) (X i) (A i) (s i) (b i) (T i) (one i)
        (binarySharpBasis (j i) (T i) (one i) (x i))
        (rationalTableauFlagLift e f) (ρ i • tableWrittenWeylMetric (T i) (one i) (x i).2 (j i • ω 2 1) f)
        (q i) (G i) (χ i) := by
  intro r q G χ hq hG hχ
  let two : PolyU Γ (fun _ => 2) := Poly.un_const 2
  let h2j := two.un_mul hj
  let hi := binaryFlags h2j.toPoly h2j.bd 1
  let lo := binaryFlags hj.toPoly hj.bd 1
  let rk := hi.enum.enumCard
  let sk := lo.enum.enumCard
  have roomBound : PBd Γ (fun i => room 2 (2*j i)) := by
    simpa only [cols_smul,cols_ω one_pos one_le_two,mul_one] using binaryRoomDouble hj.bd
  have lift := rationalTableauFlagLift_poly (fun _ => binaryInterior) two (QL.Poly.const 1) hj roomBound
  have geom := tableWrittenWeylMetric_poly hn two lo hT ho hx.snd
  exact independentAscentTrial_feas cs power space hn rk sk (rk.un_mul hn) hm hR hX hA hs hb hT ho
    (binarySharpBasis_poly hn hj hT ho hx) lift (periodRationalFormScale_poly hn sk geom hρ) hq hG hχ

end SubexponentialFiltration
