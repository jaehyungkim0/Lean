import SubexponentialFiltration.FullPlaneEvents
import SubexponentialFiltration.ChartHorizonCost
import PrimeFiltration.SmoothTotientSplitBound

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField NumberField Matrix Module
open scoped ENNReal

theorem valueProbeEvents_polynomial :
    ∃ c : ℕ, ∀ {N n m : ℕ}, 2 ≤ N → n ≤ N → m ≤ 2*N^2 →
      valueProbeEvents n m (valueLastIndex N valueDegreeExponent) ≤ (4*N)^c := by
  let d := 4*valueDegreeExponent
  have budget : PolynomialNodeBudget d (fun _ n m J => valueProbeEvents n m J) :=
    (PolynomialNodeBudget.const 5).add
      ((PolynomialNodeBudget.const 2).mul (PolynomialNodeBudget.determinants.add PolynomialNodeBudget.ascent.pass))
  obtain ⟨c,cap⟩ := budget
  refine ⟨c,?_⟩
  intro N n m hN hn hm
  let l := Nat.clog 2 (2*N)
  let J := valueLastIndex N valueDegreeExponent
  have capJ : J ≤ 2^(d*l) := by
    unfold J valueLastIndex gainDyadicBase d
    rw [← pow_mul,Nat.mul_comm l]
  have h2 : 2^l ≤ 4*N := by
    have l1 : 1 ≤ l := by
      have b := Nat.le_pow_clog (by decide : 1 < 2) (2*N)
      change 2*N ≤ 2^l at b
      by_contra! h
      rw [show l = 0 by omega,pow_zero] at b
      omega
    have b := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < 2*N)
    change (2 : ℕ)^(l-1) < 2*N at b
    rw [show l = (l-1)+1 by omega,pow_succ]
    omega
  refine (cap N n m J hN hn hm capJ).trans ?_
  rw [Nat.mul_comm c l,pow_mul]
  exact Nat.pow_le_pow_left h2 c

set_option maxHeartbeats 5100000 in
theorem fullPlaneEventMultiplier {Γ : Ctx} {m n k : Γ.ι → ℕ}
    [∀ i, NeZero (m i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)]
    {ζ : ∀ i, K i} {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i))
    (large : ∀ i, 3 ≤ m i) (dim : ∀ i, n i+1 ≤ (m i).totient)
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (same : ∀ i z, (B i z : F i) = θ i z)
    {C : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i+1)) ℤ}
    (coords : ∀ i z, (∑ j, (C i j z : K i)*(ζ i)^j.val) = ((B i z : F i) : K i))
    (table : ∀ i, IsMultiplicationTable (θ i) (T i))
    {one : ∀ i, Fin (n i+1) → ℚ} (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    {Θ : Γ.ι → ℕ} (pow : ∀ i, IsPow2 (Θ i : ℚ))
    {t : ∀ i, Fin (n i+1) → ℚ}
    (hm : PolyU Γ m) (hn : PolyU Γ fun i => n i+1) (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hC : Poly Γ C) (hT : Poly Γ T) (hone : Poly Γ one) (hΘ : Poly Γ Θ) (ht : Poly Γ t) :
    ∃ P, PBd Γ P ∧ ∀ i,
      (fullPlaneAttempt (m i) (k i) (C i) (T i) (one i) (writtenImprovementPlaneQuery (Θ i) (t i))).events
        (.on ⊤) ≤ (P i * (scheduledPlaneEvents (m i).totient (n i+1) (m i) (k i)+1) : ℕ) := by
  let p i := leastCyclotomicSplitPrime (m i)
  let : ∀ i, Fact (p i).Prime := fun i => ⟨(leastCyclotomicSplitPrime_spec (m i)).1⟩
  let w i := writtenImprovementPlaneQuery (Θ i) (t i)
  let x i := tableWrittenFreePlane (T i) (one i) (w i)
  let c i := writtenAmbientColumns (C i)
  let u i := writtenUnitCoordinates (T i)
  let depth i := reconstructionDepth (writtenMinorHeight (m i) (T i) (x i))
  let tries i := chartRetryCount (m i) (p i) (depth i)
  let J i := valueLastIndex (m i).totient valueDegreeExponent
  have hw := writtenImprovementPlaneQuery_poly hΘ ht
  have hx := tableWrittenFreePlane_poly hn hT hone hw
  have psize : PolyU Γ p := PolyU.of_bd
    (cyclotomic_splitPrime_poly hm (fun i => (by decide : 2 ≤ 3).trans (large i)))
    (by
      obtain ⟨e,le⟩ := cyclotomic_splitPrime_polynomial
      exact (hm.bd.pow e).of_le (fun i => le _ ((by decide : 2 ≤ 3).trans (large i))))
  have hdepth := reconstructionDepth_poly (writtenMinorHeight_poly hn hm.toPoly hT hx)
  have htry : PolyU Γ tries :=
    ((QL.Poly.const 8).nat_mul ((Poly.un_totient hm).toPoly.nat_mul
      (((hdepth.un_succ.toPoly.nat_mul psize.toPoly).nat_add (QL.Poly.const 1))))).un_log2.un_succ
  have hlist := (splitRootList_poly hm psize (fun i => (Fact.out : (p i).Prime).ne_zero)).un_length
  have coprime (i : Γ.ι) : ¬ p i ∣ m i := by
    intro h
    have prime : (p i).Prime := Fact.out
    have dv := h.trans (leastCyclotomicSplitPrime_spec (m i)).2
    exact (not_le_of_gt (Nat.sub_lt prime.pos (by decide)))
      (Nat.le_of_dvd (by have := prime.two_le; omega) dv)
  have coeff i z : RingOfIntegers.mapRingHom (F i).val.toRingHom (B i z) =
      ∑ j ∈ Finset.range (c i z).length, ((c i z).getD j 0 : 𝓞 (K i)) * (root i).toInteger^j :=
    writtenAmbientColumns_spec (root i) (B i) (C i) (coords i) z
  let U i := (writtenImprovementPlaneRead (θ i) (Θ i) (pow i) (t i)).data
  have enc i : IsEncodingOf (θ i) (x i) (U i).lat :=
    tableWrittenFreePlane_spec (table i) (B i) (same i) (one i) (unit i) (Θ i) (pow i) (t i)
  obtain ⟨H,hH,bound⟩ := writtenChartHorizon_bound hT table (fun i => (F i).val.toRingHom)
    root coprime B same (writtenUnitCoordinates_poly hn hT)
    (fun i => writtenUnitCoordinates_spec (table i) (B i) (same i)) (writtenAmbientColumns_poly hN hn hC)
    coeff hone hx (U := U) enc hm.toPoly psize hdepth hn
  let b i := valueProbeEvents (n i+1) (m i) (J i)
  obtain ⟨d,dom⟩ := valueProbeEvents_polynomial
  have hN₂ i : 2 ≤ (m i).totient := Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos (m i)))
    (even_iff_two_dvd.mp (Nat.totient_even (by have := large i; omega)))
  have hb : PBd Γ b := (((PBd.const 4).mul (Poly.un_totient hm).bd).pow d).of_le
    (fun i => dom (hN₂ i) (dim i) (conductor_le_two_totient_sq _))
  let g i := 1+(splitRootList (m i) (p i)).length*
    (1+(depth i+1)*(1+(p i+1)*(1+tries i*(H i+1)*(2+3*b i))))
  have hg : PBd Γ g := by
    unfold g
    exact (PBd.const 1).add (hlist.bd.mul ((PBd.const 1).add
      (hdepth.un_succ.bd.mul ((PBd.const 1).add (psize.un_succ.bd.mul ((PBd.const 1).add
        ((htry.bd.mul (hH.add (PBd.const 1))).mul ((PBd.const 2).add ((PBd.const 3).mul hb)))))))))
  refine ⟨fun i => 1+g i,(PBd.const 1).add hg,?_⟩
  intro i
  refine (fullPlaneAttempt_events (m i) (k i) (C i) (T i) (one i) (w i) (H i) (bound i)).trans ?_
  apply Nat.cast_le.mpr
  let E := scheduledPlaneEvents (m i).totient (n i+1) (m i) (k i)
  have e1 : E+2 ≤ 3*(E+1) := by omega
  have h1 : 1+(H i+1)*(1+(E+2)*b i) ≤ ((H i+1)*(2+3*b i))*(E+1) := by
    calc
      _ ≤ (H i+1)*(2+(E+2)*b i) := by nlinarith only [Nat.zero_le (H i)]
      _ ≤ (H i+1)*(2+3*(E+1)*b i) := by gcongr
      _ ≤ _ := by nlinarith only [Nat.zero_le (2*(H i+1)*E)]
  unfold fullPlaneEventBudget scheduledValueEvents
  change E + (1+(splitRootList (m i) (p i)).length*
    (1+(depth i+1)*(1+(p i+1)*(1+tries i*(1+(H i+1)*(1+(E+2)*b i)))))) ≤ (1+g i)*(E+1)
  have scale (A X : ℕ) : 1+A*(X*(E+1)) ≤ (1+A*X)*(E+1) := by
    rw [← Nat.mul_assoc,add_mul,one_mul]
    omega
  have scaled : 1+(splitRootList (m i) (p i)).length*
     (1+(depth i+1)*(1+(p i+1)*(1+tries i*(1+(H i+1)*(1+(E+2)*b i))))) ≤ g i*(E+1) := by
    unfold g
    have lift (A X Y : ℕ) (h : X ≤ Y*(E+1)) :
        1+A*X ≤ (1+A*Y)*(E+1) :=
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) 1).trans (scale _ _)
    simpa only [Nat.mul_assoc] using (lift _ _ _ (lift _ _ _ (lift _ _ _ (lift _ _ _ h1))))
  rw [Nat.add_mul 1 (g i) (E+1),one_mul]
  exact Nat.add_le_add (Nat.le_succ E) scaled

end SubexponentialFiltration
