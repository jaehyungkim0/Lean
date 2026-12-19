import PrimeFiltration.PeriodTowerLineHeight
import PrimeFiltration.SmoothTotientSketchBounds
import PrimeFiltration.PrimePowerPlaneAccept
import PrimeFiltration.SmoothTotientPlaneOracle
import PrimeFiltration.PeriodImprovementTrialProb

namespace PrimeFiltration

open QL QL.RankTwo Matrix Module NumberField OneField

theorem smoothTowerCoordinate_abs_le {n p : ℕ} [NeZero p] {F : Type}
    [Field F] [NumberField F] [IsTotallyReal F]
    (B : Basis (Fin n) ℤ (𝓞 F)) (places : Fin n ≃ Place F)
    (short : ∀ (v : Place F) j, |v (B j : F)| ≤ (p : ℝ))
    (s : F) {M : ℝ} (bounds : ∀ v : Place F, |v s| ≤ M) (i : Fin n) :
    let c := B.localizationLocalization ℚ (nonZeroDivisors ℤ) F
    |(c.repr s i : ℝ)| ≤ n*(n*p)^n*M := by
  intro c
  have one : (1 : ℝ) ≤ p := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos p)
  have coord : (c.repr s i : ℝ) = ∑ j, places j (c.traceDual i) * places j s := by
    have eq := c.traceDual.traceDual_repr_apply s i
    rw [c.traceDual_traceDual, Algebra.traceForm_apply] at eq
    rw [eq, QL.trace_eq_sum, ← places.sum_comp]
    simp only [map_mul, mul_comm]
  have bound (j : Fin n) : |places j (c.traceDual i) * places j s| ≤ (n*p)^n*M := by
    rw [abs_mul]
    exact mul_le_mul (smoothTraceDual_place_bound B places one short i j) (bounds (places j))
      (abs_nonneg _) (by positivity)
  rw [coord, mul_assoc]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_sum (fun j _ => bound j)).trans_eq (by simp [nsmul_eq_mul]))

/-- Every correct plane reply has polynomial written size in a short integral basis. -/
theorem smoothTowerCorrect_small {Γ : Ctx} {p n Θ : Γ.ι → ℕ} [∀ i, NeZero (p i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    (B₀ : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (places : ∀ i, Fin (n i) ≃ Place (F i))
    (short : ∀ i (v : Place (F i)) j, |v (B₀ i j : F i)| ≤ (p i : ℝ))
    {t : ∀ i, Fin (n i) → ℚ} {a : Γ.ι → ℚ}
    (hΘ : ∀ i, IsPow2 (Θ i : ℚ)) (hq : Poly Γ fun i => writtenImprovementPlaneQuery (Θ i) (t i))
    (hn : PolyU Γ n)
    (smallT : ∀ i j, |t i j| ≤ 1) (pΘ : ∀ i, n i*p i ≤ Θ i)
    (a0 : ∀ i, 0 ≤ a i) (aΘ : ∀ i, a i ≤ Θ i) :
    let θ i := (B₀ i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)
    QL.Small Γ (fun i => WrittenPlaneReply (n i)) (fun i => WrittenPlaneReply.Correct (θ i) (Θ i) (hΘ i) (a i) (t i)) := by
  intro θ
  have hB₀ i j : (B₀ i j : F i) = θ i j := (Basis.localizationLocalization_apply ..).symm
  let r i := (Θ i)^11
  have rpoly : Poly Γ r := (hq.fst.rat_num.int_natAbs).congr fun i => by
    change ((((Θ i)^11 : ℕ) : ℚ).num).natAbs = _
    simp [r]
  let B i := n i*(r i)^(n i)*((r i)^(n i) + r i + (r i)^3*(1+(r i)^2)) + 1
  have hB : Poly Γ B := by
    have pN := rpoly.nat_pow hn
    have p2 := rpoly.nat_pow (Poly.un_const 2)
    have p3 := rpoly.nat_pow (Poly.un_const 3)
    exact ((hn.toPoly.nat_mul pN).nat_mul
      ((pN.nat_add rpoly).nat_add (p3.nat_mul ((QL.Poly.const 1).nat_add p2)))).nat_add (QL.Poly.const 1)
  let P (i : Γ.ι) (s : ℚ) := s.den ≤ 2^(B i).size ∧ |s| ≤ 2^(B i).size
  have entry : Small Γ (fun _ => ℚ) P := Small.rat hB.un_size.bd hB.un_size.bd
  have pp := Small.finPi hn.bd entry
  have e₂ : PolyEnum Γ (fun _ => Fin 2) := PolyEnum.const
  refine ((Small.matrix e₂ e₂ pp).sum pp).mono ?_
  intro i answer correct
  let q := writtenImprovementPlaneRead (θ i) (Θ i) (hΘ i) (t i)
  have r0 : (0 : ℝ) < r i := by
    have pos : 0 < Θ i := by exact_mod_cast (hΘ i).pos
    exact Nat.cast_pos.2 (pow_pos pos _)
  have θr : Θ i ≤ r i := Nat.le_self_pow (by decide) _
  have pR : ((n i*p i : ℕ) : ℝ) ≤ r i := Nat.cast_le.2 ((pΘ i).trans θr)
  have aR : (a i : ℝ) ≤ r i :=
    (by exact_mod_cast aΘ i : (a i : ℝ) ≤ Θ i).trans (Nat.cast_le.2 θr)
  have xr : (q.x : ℝ) ≤ r i := by
    change ((↑((Θ i)^4 : ℕ) : ℚ) : ℝ) ≤ _
    exact_mod_cast Nat.pow_le_pow_right (by
      have t := (hΘ i).pos
      exact_mod_cast t) (show 4 ≤ 11 by decide)
  have qr : (q.r : ℝ) = r i := by change ((↑((Θ i)^11 : ℕ) : ℚ) : ℝ) = _; rw [Rat.cast_natCast]
  have qr1 : 1 ≤ q.r := by
    have s : 0 < r i := Nat.cast_pos.1 r0
    change (1 : ℚ) ≤ ((r i : ℕ) : ℚ)
    exact_mod_cast s
  have shear (v : Place (F i)) : |v q.t| ≤ (r i : ℝ) :=
    calc
      _ ≤ ∑ j, |v (θ i j)| := by
        change |v ((θ i).equivFun.symm (t i))| ≤ _
        rw [Basis.equivFun_symm_apply, map_sum]
        refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (fun j _ => ?_))
        rw [Rat.smul_def,map_mul,map_ratCast,abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (by exact_mod_cast smallT i j)
      _ ≤ ∑ _ : Fin (n i), (p i : ℝ) := Finset.sum_le_sum fun j _ => by
        rw [← hB₀]
        exact short i v j
      _ ≤ _ := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] using pR
  have dim : finrank ℚ (F i) = n i := by rw [finrank_eq_card_basis (θ i),Fintype.card_fin]
  have n0 : 0 < n i := dim ▸ finrank_pos
  have toB : (B i : ℝ) ≤ 2^(B i).size := by exact_mod_cast (Nat.lt_size_self (B i)).le
  have nB : (r i)^(n i) ≤ B i := by
    let V := (r i)^(n i) + r i + (r i)^3*(1+(r i)^2)
    have v : (r i)^(n i) ≤ V := by dsimp [V]; omega
    have rpos : 0 < r i := Nat.cast_pos.mp r0
    exact v.trans ((Nat.le_mul_of_pos_left V (Nat.mul_pos n0 (Nat.pow_pos rpos))).trans (Nat.le_succ _))
  have pack (s : ℚ) (ds : s.den ≤ B i) (vs : |(s : ℝ)| ≤ B i) : P i s := by
    refine ⟨ds.trans (Nat.lt_size_self _).le,?_⟩
    exact_mod_cast vs.trans toB
  cases answer with
  | inl H =>
    intro j k c
    let G := H.map (θ i).equivFun.symm
    have valid : q.IsForm (a i) G := correct
    have ints := periodTowerFormEntries_integral q valid.integral j k
    have den := (primePowerCoordinateDenominators_eq_one (B₀ i) (hB₀ i) (H j k)).2 ints c
    apply pack _ (by rw [den]; exact Nat.succ_le_succ (Nat.zero_le _))
    have gBound (v : Place (F i)) : |v (G j k)| ≤ (r i : ℝ)^3*(1+(r i : ℝ)^2) := by
      have h := periodTowerFormEntries_bound q valid (a0 i) qr1 shear v j k
      rw [qr] at h
      refine h.trans ?_
      rw [show (r i : ℝ)^3 = (r i : ℝ)*(r i : ℝ)*(r i : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul aR xr (by exact_mod_cast zero_le_one.trans q.one_le_x)
          r0.le) r0.le) (by positivity)
    have vBound := smoothTowerCoordinate_abs_le (B₀ i) (places i) (short i) (G j k) gBound c
    have equiv : (θ i).repr (G j k) c = H j k c := congrFun ((θ i).equivFun.apply_symm_apply _) c
    dsimp only at vBound
    change |((θ i).repr _ c : ℝ)| ≤ _ at vBound
    rw [equiv] at vBound
    refine vBound.trans ?_
    push_cast [B]
    have le : (r i : ℝ)^3*(1+(r i : ℝ)^2) ≤
        (r i : ℝ)^(n i) + r i + (r i : ℝ)^3*(1+(r i : ℝ)^2) :=
      le_add_of_nonneg_left (by positivity)
    have scalar : (n i : ℝ)*((n i : ℝ)*p i)^(n i) ≤ (n i : ℝ)*(r i : ℝ)^(n i) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by simpa only [Nat.cast_mul] using pR) _) (Nat.cast_nonneg _)
    have big := mul_le_mul scalar le (by positivity : (0 : ℝ) ≤ _) (by positivity : (0 : ℝ) ≤ _)
    linarith
  | inr z =>
    intro c
    let w := (θ i).equivFun.symm z
    have valid : q.IsLine (Submodule.span (F i) {![w,1]}) := correct
    obtain ⟨D,d0,dle,integ,wBound⟩ := periodTowerLineHeight q qr1 w shear valid
    rw [dim,qr] at dle wBound
    have coords : ∀ c, ((D : ℚ) * z c).den = 1 := by
      have e : (θ i).equivFun.symm (fun c => (D : ℚ)*z c) = (D : F i)*w := by
        change (θ i).equivFun.symm ((D : ℚ) • z) = _
        rw [map_smul,Rat.smul_def,Rat.cast_natCast]
      exact (primePowerCoordinateDenominators_eq_one (B₀ i) (hB₀ i) _).2 (e.symm ▸ integ)
    have den : (z c).den ≤ D := Rat.den_le_of_mul_eq (z := ((D : ℚ)*z c).num) d0
      (Rat.den_eq_one_iff _ |>.1 (coords c)).symm
    apply pack _ (den.trans ((by exact_mod_cast dle : D ≤ (r i)^(n i)).trans nB))
    have vBound := smoothTowerCoordinate_abs_le (B₀ i) (places i) (short i) w wBound c
    have equiv : (θ i).repr w c = z c := congrFun ((θ i).equivFun.apply_symm_apply _) c
    dsimp only at vBound
    change |((θ i).repr _ c : ℝ)| ≤ _ at vBound
    rw [equiv] at vBound
    refine vBound.trans ?_
    push_cast [B]
    have le : (r i : ℝ)^(n i) + r i ≤ (r i : ℝ)^(n i) + r i +
        (r i : ℝ)^3*(1+(r i : ℝ)^2) := le_add_of_nonneg_right (by positivity)
    have scalar : (n i : ℝ)*((n i : ℝ)*p i)^(n i) ≤ (n i : ℝ)*(r i : ℝ)^(n i) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by simpa only [Nat.cast_mul] using pR) _) (Nat.cast_nonneg _)
    have big := mul_le_mul scalar le (by positivity : (0 : ℝ) ≤ _) (by positivity : (0 : ℝ) ≤ _)
    linarith


/-- One exponent controls the size of every valid reply throughout an
indexed family of fields, using only the written shear query length. -/
theorem smoothTowerCorrect_uniform {ι : Type} {p cap n : ι → ℕ} [∀ i, NeZero (p i)]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i)))
    (short : ∀ i (v : Place (F i)) j, |v (B i j : F i)| ≤ (p i : ℝ))
    (degree : ∀ i, n i ≤ p i) :
    ∃ power, ∀ i (q : SmoothPlaneQuery (p i) (cap i) (n i)) a,
      smoothPlaneCorrect ((B i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)) q a →
      writtenPlaneAnswers (n i) power (writtenImprovementPlaneQuery q.1.1 q.1.2) a := by
  let J := Σ i, SmoothPlaneQuery (p i) (cap i) (n i)
  let W (x : J) := writtenImprovementPlaneQuery x.2.1.1 x.2.1.2
  let Γ := Ctx.given W
  let unit (i : ι) := (B i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)
  let v (i : ι) : Fin (n i) ≃ Place (F i) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, AllPlaces.card_eq, finrank_eq_card_basis (unit i), Fintype.card_fin])
  have hq : Poly Γ W := Poly.given
  have hn : PolyU Γ (fun x => n x.1) := hq.snd.fst.un_dim
  have quality (x : J) : n x.1 * p x.1 ≤ x.2.1.1 := by
    apply le_trans _ x.2.2.2.1
    have left : n x.1 * p x.1 ≤ (p x.1)^64 := calc
      _ ≤ (p x.1)^2 := by rw [pow_two]; gcongr; exact degree x.1
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_le_of_lt (NeZero.pos _)) (by decide)
    unfold primePowerTowerQuality
    exact left.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  obtain ⟨bound,poly,reply⟩ := smoothTowerCorrect_small (Γ := Γ) (p := fun x => p x.1)
    (fun x => B x.1) (fun x => v x.1) (fun x => short x.1)
    (fun x => x.2.2.1) hq hn (fun x j => (x.2.2.2.2.coord j).1) quality
    (fun _ => Nat.cast_nonneg _) (fun x => by exact_mod_cast x.2.2.2.1)
  obtain ⟨⟨c,e⟩,ce⟩ := poly.exists_lt
  refine ⟨c+e,fun i q a correct => ?_⟩
  let x : J := ⟨i,q⟩
  have start := (reply x a correct).trans (ce x).le
  have pos : 2 ≤ 1+leafCount (W x) := by
    have l := BinaryTree.size_pos (QL.enc (W x))
    change 0 < leafCount (W x) at l
    omega
  exact start.trans (by
    change 2^c * (leafCount (W x)+1)^e ≤ (1+leafCount (W x))^(c+e)
    rw [add_comm (leafCount (W x)) 1, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left pos _))

end PrimeFiltration
