import SubexponentialFiltration.IndependentQuadric
import PrimeFiltration.SmoothTotientQuadricCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField PrimeFiltration OneField
open scoped MatrixOrder

section Preparation
variable {n r u δ g j : ℕ} {hg : g ∈ Set.Ioo 0 δ} {s : AlphaEven hg (2*j) → ℕ}

noncomputable def independentQuadricFormData
    (I : ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (χ : Fin r → Fin n → ℚ) :
    let M := WrittenCovariance (n := n) (r := r)
    M × M :=
  let B := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  writtenQuadricForms T B e f I χ

noncomputable def independentQuadricLow [Part3.Apps] [Pow2Rule]
    (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (I lam : ℚ) (pieces : WrittenTableauMajorants n s) (scales : AlphaEven hg (2*j) → ℚ)
    (χ : Fin r → Fin n → ℚ) : Alg SamplingAndCoins (Option (WrittenTableauFunctionals n s)) :=
  let forms := independentQuadricFormData I T one x e f χ
  smoothTableauRoundingLoop p T one x e part (writtenQuadricLowSet hg j)
    (lam • (forms.1 - forms.2)) pieces (writtenQuadricTolerances (n*p) n hg j scales)

noncomputable def independentQuadricPreparedData
    (I lam : ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (χ : Fin r → Fin n → ℚ) (η : WrittenTableauFunctionals n s) :
    let M := WrittenCovariance (n := n) (r := r)
    M × M × M :=
  let forms := independentQuadricFormData I T one x e f χ
  writtenQuadricLowData e part lam forms.1 forms.2 η

variable {p D : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
  [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
  {θ : Basis (Fin n) ℚ E}
  {T : Fin n → Fin n → Fin n → ℚ}
  [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1500000 in
/-- Every accepted preparation of the written quadric supplies the
covariance sandwich required by the feasibility proof of the high stage. -/
theorem independentQuadricPreparedData_between (hz : IsPrimitiveRoot ζ p)
    (B₀ : Basis (Fin n) ℤ (𝓞 E)) (hB₀ : ∀ i, (B₀ i : E) = θ i)
    (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place E) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (f : Fin u ≃ SST (j • ω δ g))
    (part : (a : AlphaEven hg (2*j)) → Fin (s a) ≃ SST a.1.nu)
    (a₀ G : WrittenCovariance (n := n) (r := r))
    (m₀ : MForm E (SST ((2*j) • ω δ g))) (pieces : WrittenTableauMajorants n s)
    (major : (a : AlphaEven hg (2*j)) → MForm E (SST a.1.nu))
    {I lam : ℚ} (IPos : 0 < I) (lamPos : 0 < lam)
    {μ : ℝ} (μR : 0 < μ)
    (good₀ : (calculus U hg j).L.IsMajorized m₀)
    (good : ∀ a, a ≠ ⊥ → ((calculus U hg j).fil.L a).IsMajorized (major a))
    (h₀ : a₀.map θ.equivFun.symm = m₀.φ.submatrix e e)
    (hG : G.map θ.equivFun.symm = m₀.G.submatrix e e)
    (hp₀ : ∀ a, a ≠ ⊥ → (pieces a).1.map θ.equivFun.symm = (major a).φ.submatrix (part a) (part a))
    (hpG : ∀ a, a ≠ ⊥ → (pieces a).2.map θ.equivFun.symm = (major a).G.submatrix (part a) (part a))
    (topDim : r*n ≤ D)
    (subDim : ∀ a, a ≠ ⊥ → s a * n ≤ D)
    (weighted : ∑ a with a ≠ ⊥, ((calculus U hg j).w a : ℝ) * Real.sqrt (major a).s ≤ μ)
    (refBudget : let C := calculus U hg j
      latticeRoundingTheta (n*p) (finrank ℚ E) C.nZ * Real.sqrt m₀.s * (2 : ℝ)^C.t ≤ (I/4 : ℚ))
    (shapeBudget : let C := calculus U hg j
      32 * periodQuadricErrorFactor (n*p) (finrank ℚ E) C.nZ * μ ≤ (lam : ℝ))
    (answers : AllowedAnswers SamplingAndCoins)
    (χ : Fin r → Fin n → ℚ) (η : WrittenTableauFunctionals n s) :
    let first := Alg.tries 3 (smoothQuadricFlagFunctional p T one x e f I a₀ G)
    let low := independentQuadricLow p T one x e f part I lam pieces (fun a => (major a).s) χ
    let d := independentQuadricPreparedData I lam T one x e f part χ η
    first.Out answers (some χ) → low.Out answers (some η) →
      ∀ v : Place E, let T := (calculus U hg j).L.T.map v
      let B := (decodeTableauForm θ e d.2.2).map v
      ((lam : ℝ)/2) • T ≤ B ∧ B ≤ (2*(lam : ℝ)) • T := by
  intro first low d firstOut lowOut
  let C := calculus U hg j
  let valid := valid_calculus U hg j hj
  let ρ := writtenQuadricTolerances (n*p) n hg j (fun a => (major a).s)
  let B := tableWrittenWeylMetric T one x.2 (j • ω δ g) f
  let χ₀ := fun t => θ.equivFun.symm (χ (e.symm t))
  let forms := writtenQuadricForms T B e f I χ
  let X := periodQuadricVanishing C I lam χ₀
  let Y := lam • (forms.1 - forms.2)
  let lowSet := writtenQuadricLowSet hg j
  have metric : B.map θ.equivFun.symm = C.L'.T.submatrix f f := by
    have h := tableWrittenWeylMetric_eq hT one hOne x.2 (j • ω δ g) f
    rw [primePowerLatDataMetric_eq x U hx v₀] at h
    exact h
  have ρEq : ρ = periodQuadricTolerance C (n*p) (fun a => (major a).s) :=
    writtenQuadricTolerances_eq θ U hg _
  have budgets := periodQuadricTolerance_spec valid μR (fun a ha => (good a ha).s_pos) weighted shapeBudget
  rw [← ρEq] at budgets
  obtain ⟨rhoLower, lowCap, _⟩ := budgets
  have flag := smoothQuadricFlagFunctional_spec hz B₀ hB₀ hT one hOne x U hx v₀ hg hj e f
    I a₀ G m₀ topDim good₀ h₀ hG refBudget answers
  change (Alg.tries 3 (smoothQuadricFlagFunctional p T one x e f I a₀ G)).Out
    answers (some χ) at firstOut
  have rounded := flag.1.sure _ (Alg.out_tries firstOut) χ rfl
  have lowEq : lowSet = periodQuadricLowSet C := writtenQuadricLowSet_eq U hg hj
  have lowNe (a : AlphaEven hg (2*j)) (ha : a ∈ lowSet) : a ≠ ⊥ := by
    rw [lowEq] at ha
    exact (Finset.mem_filter.1 ha).2.1
  have formEq := writtenQuadricForms_eq_of_table hT U hg e f B metric I χ
  have written : Y.map θ.equivFun.symm = X.submatrix e e :=
    writtenQuadricVanishing_eq θ e formEq.1 formEq.2 lam
  dsimp only [low, independentQuadricLow, independentQuadricFormData] at lowOut
  change (smoothTableauRoundingLoop p T one x e part lowSet Y pieces ρ).Out answers (some η) at lowOut
  have passed := (smoothTableauRoundingLoop_spec hz B₀ hB₀ hT one hOne x U hx v₀ hj e part lowSet
    Y X written pieces ρ major (fun a ha => subDim a (lowNe a ha)) (fun a ha => good a (lowNe a ha))
    (fun a ha => hp₀ a (lowNe a ha)) (fun a ha => hpG a (lowNe a ha)) (fun a ha => rhoLower a (lowNe a ha))
    answers).1.sure _ lowOut η rfl
  rw [lowEq] at passed
  obtain ⟨_, _, _, _, bounds⟩ := periodQuadricLowInput_correct valid IPos lamPos rounded passed lowCap
  have eq := (writtenQuadricLowData_eq θ U hj e part lam I χ₀ forms.1 forms.2 η formEq.1 formEq.2).2.2
  intro v
  dsimp only [d, independentQuadricPreparedData, independentQuadricFormData]
  change _ ≤ (decodeTableauForm θ e (writtenQuadricLowData e part lam forms.1 forms.2 η).2.2).map v ∧
    (decodeTableauForm θ e (writtenQuadricLowData e part lam forms.1 forms.2 η).2.2).map v ≤ _
  rw [eq]
  exact bounds v

end Preparation

variable {Γ : Ctx} {p n δ g j Θ D : Γ.ι → ℕ} [∀ i, NeZero (p i)] {hg : ∀ i, g i ∈ Set.Ioo 0 (δ i)}
  {K₀ : Γ.ι → Type} [∀ i, Field (K₀ i)] [∀ i, NumberField (K₀ i)]
  [∀ i, IsCyclotomicExtension {p i} ℚ (K₀ i)]
  {ζ : ∀ i, K₀ i} {E : ∀ i, IntermediateField ℚ (K₀ i)} [∀ i, IsTotallyReal (E i)]
  {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
  {θ : ∀ i, Basis (Fin (n i)) ℚ (E i)}

private abbrev α (i : Γ.ι) := AlphaEven (hg i) (2*j i)
private noncomputable abbrev r (i : Γ.ι) := Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev s (i : Γ.ι) (a : α (hg := hg) (j := j) i) := Enumeration.card (SST a.1.nu)
private noncomputable abbrev upper (i : Γ.ι) := Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))
private noncomputable abbrev lower (i : Γ.ι) := Enumeration.equiv (SST (j i • ω (δ i) (g i)))
private noncomputable abbrev cov (i : Γ.ι) :=
  WrittenCovariance (n := n i) (r := r (δ := δ) (g := g) (j := j) i)

set_option maxHeartbeats 2200000 in
/-- Polynomial feasibility of the actual bounded written quadric,
including the transition between all three accepted stages. -/
theorem independentQuadric_feas (cs : ℕ)
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    {basis : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (E i))}
    (hBasis : ∀ i j, (basis i j : E i) = θ i j)
    {cols₀ : ∀ i, Matrix (Fin ((hz i).powerBasis ℚ).dim) (Fin (n i)) ℚ}
    (cols : ∀ i j, (cols₀ i).col j = ((hz i).powerBasis ℚ).basis.equivFun ((basis i j : E i) : K₀ i))
    (short : ∀ i (v : Place (E i)) j, |v (basis i j : E i)| ≤ p i)
    (hTable : ∀ i, IsMultiplicationTable (θ i) (T i))
    {one : ∀ i, Fin (n i) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (U : ∀ i, LatData (E i) (Fin (δ i))) (v₀ : ∀ i, Place (E i)) (hjMin : ∀ i, 2 ≤ j i)
    {x : ∀ i, WrittenLattice (n i) (δ i)} (hxU : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat)
    {a₀ G : ∀ i, cov (n := n) (δ := δ) (g := g) (j := j) i}
    {pieces : ∀ i, WrittenTableauMajorants (n i) (s (hg := hg) (j := j) i)}
    (m₀ : ∀ i, MForm (E i) (SST ((2*j i) • ω (δ i) (g i))))
    (major : ∀ i (a : α (hg := hg) (j := j) i), MForm (E i) (SST a.1.nu))
    {I₀ lam : Γ.ι → ℚ} (hiPos : ∀ i, 0 < I₀ i) (hlPos : ∀ i, 0 < lam i)
    {μ : Γ.ι → ℝ} (hmPos : ∀ i, 0 < μ i)
    (good₀ : ∀ i, (calculus (U i) (hg i) (j i)).L.IsMajorized (m₀ i))
    (good : ∀ i a, a ≠ ⊥ → ((calculus (U i) (hg i) (j i)).fil.L a).IsMajorized (major i a))
    (h₀ : ∀ i, (a₀ i).map (θ i).equivFun.symm = (m₀ i).φ.submatrix (upper i) (upper i))
    (hG : ∀ i, (G i).map (θ i).equivFun.symm = (m₀ i).G.submatrix (upper i) (upper i))
    (hp₀ : ∀ i a, a ≠ ⊥ → (pieces i a).1.map (θ i).equivFun.symm =
      (major i a).φ.submatrix (Enumeration.equiv (SST a.1.nu)) (Enumeration.equiv (SST a.1.nu)))
    (hpG : ∀ i a, a ≠ ⊥ → (pieces i a).2.map (θ i).equivFun.symm =
      (major i a).G.submatrix (Enumeration.equiv (SST a.1.nu)) (Enumeration.equiv (SST a.1.nu)))
    (topDim : ∀ i, r (δ := δ) (g := g) (j := j) i * n i ≤ D i)
    (subDim : ∀ i a, a ≠ ⊥ → s (hg := hg) (j := j) i a * n i ≤ D i)
    (weighted : ∀ i, let C := calculus (U i) (hg i) (j i)
      ∑ a with a ≠ ⊥, (C.w a : ℝ) * Real.sqrt (major i a).s ≤ μ i)
    (refBudget : ∀ i, let C := calculus (U i) (hg i) (j i)
      latticeRoundingTheta (n i*p i) (finrank ℚ (E i)) C.nZ * Real.sqrt (m₀ i).s * (2 : ℝ)^C.t ≤ (I₀ i/4 : ℚ))
    (shapeBudget : ∀ i, let C := calculus (U i) (hg i) (j i)
      32 * periodQuadricErrorFactor (n i*p i) (finrank ℚ (E i)) C.nZ * μ i ≤ (lam i : ℝ))
    (hp : PolyU Γ p) (hN : PolyU Γ fun i => ((hz i).powerBasis ℚ).dim) (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (hI : Poly Γ I₀) (hLam : Poly Γ lam) (roomBound : PBd Γ fun i => room (δ i) (2*(2*j i)))
    (hBatch : PolyU Γ fun i => sketchBatchSize (n i) (3*nZ (δ i) (2*j i)) (tg (δ i) (g i)) (cLow (δ i)))
    (hCols : Poly Γ cols₀) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (ha₀ : Poly Γ a₀) (hG' : Poly Γ G) (hPieces : Poly Γ pieces)
    (hScales : Poly Γ fun i a => (major i a).s) :
    Feas Γ (fun _ => baseAns cs) fun i => independentQuadric (p i) (cols₀ i) (T i) (one i) (x i)
      (upper (δ := δ) (g := g) (j := j) i) (lower (δ := δ) (g := g) (j := j) i)
      (fun a => Enumeration.equiv (SST a.1.nu)) (a₀ i) (G i) (I₀ i) (lam i) (pieces i) (fun a => (major i a).s) := by
  let e := upper (δ := δ) (g := g) (j := j)
  let f := lower (δ := δ) (g := g) (j := j)
  let width := r (δ := δ) (g := g) (j := j)
  let fibre := s (hg := hg) (j := j)
  let Ta := α (hg := hg) (j := j)
  let V i := Fin (width i) → Fin (n i) → ℚ
  let W i := WrittenTableauFunctionals (n i) (fibre i)
  let part (i : Γ.ι) (a : Ta i) := Enumeration.equiv (SST a.1.nu)
  let ρ i := writtenQuadricTolerances (n i*p i) (n i) (hg i) (j i) (fun a => (major i a).s)
  let first i := Alg.tries 3 (smoothQuadricFlagFunctional (p i) (T i) (one i) (x i)
    (e i) (f i) (I₀ i) (a₀ i) (G i))
  let low i χ := independentQuadricLow (p i) (T i) (one i) (x i)
    (e i) (f i) (part i) (I₀ i) (lam i) (pieces i) (fun a => (major i a).s) χ
  let Δ := Γ.ext V fun i χ => (first i).Out (baseAns cs) (some χ)
  let Ω := Δ.ext (fun q => W q.1) fun q η => (low q.1 q.2.1).Out (baseAns cs) (some η)
  have mainRoom : PBd Γ fun i => room (δ i) (2*j i) := roomBound.of_le fun i => room_mono (δ i) (by omega)
  have h2j : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have hr : PolyU Γ width := (Maps.Family.alpha (hg := hg) hδ hg' h2j roomBound).base.enum.enumCard
  let lowerFrame := Flags.power hδ hg' hj.toPoly mainRoom fun _ => by omega
  have hB := tableWrittenWeylMetric_poly hn hδ lowerFrame hT ho hx.snd
  have wide := hn.toPoly.nat_mul hp.toPoly
  have hρ : Poly Γ ρ := writtenQuadricTolerances_poly hg wide hn.toPoly hδ hg' hj roomBound hScales
  have hFirst : Feas Γ (fun _ => baseAns cs) first := Feas.tries (Poly.un_const 3)
    (smoothQuadricFlagFunctional_feas cs hg hp.toPoly hn hδ hg' hj mainRoom hT ho hx hI ha₀ hG')
  let forms (q : Δ.ι) := independentQuadricFormData (I₀ q.1) (T q.1) (one q.1) (x q.1)
    (e q.1) (f q.1) q.2.1
  have hForms : Poly Δ forms := writtenQuadricForms_poly (Γ := Δ) (fun q => hg q.1) hn.weaken hδ.weaken
    hg'.weaken hj.weaken mainRoom.weaken hT.weaken hB.weaken hI.weaken Poly.var
  have pre := periodRationalFormScale_poly hn.weaken hr.weaken
    (periodWrittenFormSub_poly hn.weaken hr.weaken hForms.fst hForms.snd) hLam.weaken
  have hLow : Feas Δ (fun _ => baseAns cs) fun q => low q.1 q.2.1 :=
    smoothTableauRoundingLoop_feas (Γ := Δ) (hg := fun q => hg q.1) cs
      (fun q => hTable q.1) (fun q => hOne q.1) (fun q => U q.1) (fun q => hjMin q.1)
      hp.toPoly.weaken hn.weaken hδ.weaken hg'.weaken hj.weaken roomBound.weaken hT.weaken ho.weaken hx.weaken
      (writtenQuadricLowSet_poly hg hδ hg' hj roomBound).weaken pre hPieces.weaken hρ.weaken
  let d (q : Ω.ι) := independentQuadricPreparedData (I₀ q.1.1) (lam q.1.1) (T q.1.1) (one q.1.1) (x q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) q.1.2.1 q.2.1
  have hd : Poly Ω d :=
    writtenQuadricLowData_poly (Γ := Ω) (hg := fun q => hg q.1.1) hn.weaken.weaken hδ.weaken.weaken
      hg'.weaken.weaken hj.weaken.weaken roomBound.weaken.weaken hLam.weaken.weaken
      hForms.fst.weaken hForms.snd.weaken Poly.var
  have bounds (q : Ω.ι) := independentQuadricPreparedData_between (hz q.1.1) (basis q.1.1) (hBasis q.1.1)
    (hTable q.1.1) (one q.1.1) (hOne q.1.1) (x q.1.1) (U q.1.1) (hxU q.1.1) (v₀ q.1.1) (hjMin q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) (a₀ q.1.1) (G q.1.1) (m₀ q.1.1) (pieces q.1.1) (major q.1.1)
    (hiPos q.1.1) (hlPos q.1.1) (hmPos q.1.1) (good₀ q.1.1) (good q.1.1) (h₀ q.1.1) (hG q.1.1) (hp₀ q.1.1) (hpG q.1.1)
    (topDim q.1.1) (subDim q.1.1) (weighted q.1.1) (refBudget q.1.1) (shapeBudget q.1.1)
    (baseAns cs) q.1.2.1 q.2.1 q.1.2.2 q.2.2
  have positive (q : Ω.ι) : 0 < lam q.1.1 :=
    hlPos q.1.1
  let high (q : Ω.ι) := smoothTableauLowRank (p q.1.1) (cols₀ q.1.1) (T q.1.1) (one q.1.1) (x q.1.1)
    (e q.1.1) (f q.1.1) (part q.1.1) (lam q.1.1) (d q).1 (d q).2.1 (d q).2.2 (pieces q.1.1) (ρ q.1.1)
  have hHigh : Feas Ω (fun _ => baseAns cs) high :=
    smoothTableauLowRank_feas (Γ := Ω) (hg := fun q => hg q.1.1) cs (fun q => hz q.1.1) (fun q => hBasis q.1.1)
      (fun q => cols q.1.1) (fun q => short q.1.1) (fun q => hTable q.1.1) (fun q => hOne q.1.1) (fun q => U q.1.1) (fun q => v₀ q.1.1) (fun q => hjMin q.1.1)
      (fun q => hxU q.1.1) positive (fun q v => (bounds q v).1) (fun q v => (bounds q v).2)
      hp.weaken.weaken hN.weaken.weaken hn.weaken.weaken hδ.weaken.weaken hg'.weaken.weaken hj.weaken.weaken roomBound.weaken.weaken
      hBatch.weaken.weaken hCols.weaken.weaken hT.weaken.weaken ho.weaken.weaken hx.weaken.weaken hLam.weaken.weaken hd.fst hd.snd.fst hd.snd.snd
      hPieces.weaken.weaken hρ.weaken.weaken
  let last (q : Ω.ι) := Alg.tries 3 (high q)
  have hLast : Feas Ω (fun _ => baseAns cs) last := Feas.tries (Poly.un_const 3) hHigh
  let M (q : Ω.ι) := cov (n := n) (δ := δ) (g := g) (j := j) q.1.1
  let Ξ := Ω.all fun q => Option (M q × M q)
  have attach : Poly Ξ fun q => q.2.1.map (fun b => (q.1.1.2.1, b)) := by
    apply Poly.option_map Poly.var
    exact Poly.var.weaken.weaken.weaken.mk Poly.var
  let Ξ' := Ω.ext (fun q => Option (M q × M q)) fun q => (last q).Out (baseAns cs)
  have finishPoly : Poly Ξ' fun q => q.2.1.map (fun b => (q.1.1.2.1, b)) :=
    attach.extMono (fun _ _ _ => trivial)
  have finishing := hLast.bind (k := fun q o => Alg.step [] (o.map fun b => (q.1.2.1,b)))
    (Feas.step [] finishPoly)
  let finish (i : Γ.ι) (χ : V i) (η : W i) :=
    let data := independentQuadricPreparedData (I₀ i) (lam i) (T i) (one i) (x i)
      (e i) (f i) (part i) χ η
    let stage := smoothTableauLowRank (p i) (cols₀ i) (T i) (one i) (x i) (e i) (f i) (part i)
      (lam i) data.1 data.2.1 data.2.2 (pieces i) (ρ i)
    (Alg.tries 3 stage).bind fun o => Alg.step [] (o.map fun b => (χ,b))
  change Feas Γ (fun _ => baseAns cs) fun i => (first i).andThen fun χ =>
    (low i χ).andThen (finish i χ)
  exact hFirst.andThen (hLow.andThen finishing)

end SubexponentialFiltration
