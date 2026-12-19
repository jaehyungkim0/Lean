import PrimeFiltration.PrimePowerLatticeRounding
import PrimeFiltration.PeriodRoundingErrorSize
import PrimeFiltration.PeriodSamplerAnswerGrid

namespace PrimeFiltration

open QL Matrix Module NumberField OneField

/-- The uniform coordinate error includes the size of the actual field-unit
coordinates used to recover individual coordinates from the trace Gram. -/
noncomputable def primePowerRoundingErrorEnvelope {n r k : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ)) : ℚ :=
  (∑ j, ∑ q, |roundingLiftLeftInverse L j q|) *
    ((∑ a, |(primePowerUnitRow T a : ℚ)|) *
      (∑ t, ∑ b, |primePowerSharpRows T t b / n|) * (2*|(periodTraceGram T cap).trace|))

theorem primePowerRoundingErrorEnvelope_poly {Γ : Ctx} {n r k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {L : ∀ i, Fin (k i) → Fin (k i) → Fin (r i) → ℚ}
    {cap : ∀ i, Matrix (Fin (k i)) (Fin (k i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hk : PolyU Γ k) (hT : Poly Γ T)
    (hL : Poly Γ L) (hcap : Poly Γ cap) :
    Poly Γ fun i => primePowerRoundingErrorEnvelope (T i) (L i) (cap i) := by
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  let ek := PolyEnum.fin hk
  have left : Poly Γ fun i => ∑ j, ∑ q, |roundingLiftLeftInverse (L i) j q| := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ er)
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (ek.prod ek).weaken)
    exact (((roundingLiftLeftInverse_poly hr hk hL).weaken.weaken.app Poly.var.weaken).app Poly.var).rat_abs
  have unit : Poly Γ fun i => ∑ a, |(primePowerUnitRow (T i) a : ℚ)| := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en)
    exact (((primePowerUnitRow_poly hn hT).weaken.app Poly.var).rat_intCast).rat_abs
  have dual : Poly Γ fun i => ∑ t, ∑ b, |primePowerSharpRows (T i) t b / n i| := by
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en)
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en.weaken)
    exact ((((primePowerSharpRows_poly hn hT).weaken.weaken.app Poly.var.weaken).app Poly.var).rat_div
      hn.toPoly.weaken.weaken.rat_natCast).rat_abs
  have trace := (Poly.trace (Poly.const (1 : ℚ)) (periodTraceGram_poly hT hcap)).rat_abs
  exact left.rat_mul ((unit.rat_mul dual).rat_mul ((Poly.const 2).rat_mul trace))

section
variable {n r k : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

private theorem primePowerTraceGram_entry (hT : IsMultiplicationTable θ T)
    (B : WrittenCovariance (n := n) (r := r)) (i j : Fin r) (a b : Fin n) :
    periodTraceGram T B (i,a) (j,b) =
      Algebra.trace ℚ F (θ a * θ b * θ.equivFun.symm (B i j)) := by
  have col : θ.equivFun.symm (fun t => T t a b) = θ a * θ b :=
    θ.equivFun.injective (by rw [LinearEquiv.apply_symm_apply]; exact funext fun t => hT t a b)
  simp only [periodTraceGram, Matrix.of_apply]
  rw [periodRegular_eq_of_table hT, ← Algebra.trace_eq_matrix_trace θ,
    decode_periodProduct_of_table hT, col]

private theorem primePowerTraceGram_recover (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : WrittenCovariance (n := n) (r := r)) (i j : Fin r) (t : Fin n) :
    B i j t = ∑ a, ∑ b, ((primePowerUnitRow T a : ℚ) * (primePowerSharpRows T t b / n)) *
      periodTraceGram T B (i,a) (j,b) := by
  let w := θ.equivFun.symm (B i j)
  let e (a : Fin n) : ℚ := primePowerUnitRow T a
  let d (b : Fin n) : ℚ := primePowerSharpRows T t b / n
  have dim : 0 < n := by
    rw [← Fintype.card_fin n, ← finrank_eq_card_basis θ]
    exact finrank_pos
  have unity : ∑ a, e a • θ a = 1 := by
    rw [Basis.equivFun_symm_apply] at hOne
    exact hOne
  have dual : ∑ b, d b • θ b = θ.traceDual t := by
    have decoded := primePowerSharpRows_eq hT t
    rw [Basis.equivFun_symm_apply] at decoded
    symm
    calc
      _ = ((n : ℚ)⁻¹ : ℚ) • ((n : ℚ) • θ.traceDual t) := (inv_smul_smul₀ (by positivity) _).symm
      _ = ((n : ℚ)⁻¹ : ℚ) • ∑ b, primePowerSharpRows T t b • θ b := by rw [← decoded]
      _ = _ := by simp [d, Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_comm]
  have tr : B i j t = Algebra.trace ℚ F (w * θ.traceDual t) := by
    have repr := θ.traceDual.traceDual_repr_apply w t
    rw [θ.traceDual_traceDual] at repr
    change (θ.equivFun w) t = _ at repr
    simpa only [w, θ.equivFun.apply_symm_apply, Algebra.traceForm_apply] using repr
  have inner (a : Fin n) :
      (∑ b, (e a * d b) * periodTraceGram T B (i,a) (j,b)) =
        Algebra.trace ℚ F ((e a • θ a) * θ.traceDual t * w) := by
    rw [← dual, Finset.mul_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [primePowerTraceGram_entry hT, smul_mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]
  change B i j t = ∑ a, ∑ b, (e a * d b) * periodTraceGram T B (i,a) (j,b)
  rw [Finset.sum_congr rfl (fun a _ => inner a), ← map_sum, ← Finset.sum_mul, ← Finset.sum_mul,
    unity, one_mul, tr, mul_comm w]

private theorem primePowerRoundingCoordinate_bound (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B C : WrittenCovariance (n := n) (r := r)) (pass : periodAbsLe T B C)
    (i j : Fin r) (t : Fin n) :
    |B i j t| ≤ (∑ a, |(primePowerUnitRow T a : ℚ)|) *
      (∑ b, |primePowerSharpRows T t b / n|) * (2*(periodTraceGram T C).trace) := by
  have sub : periodTraceGram T (C-B) = periodTraceGram T C - periodTraceGram T B := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.sub_apply, primePowerTraceGram_entry hT, map_sub, mul_sub]
  have add : periodTraceGram T (C+B) = periodTraceGram T C + periodTraceGram T B := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.add_apply, primePowerTraceGram_entry hT, map_add, mul_add]
  have lo : (periodTraceGram T C - periodTraceGram T B).PosSemidef := sub ▸ pass.1
  have hi : (periodTraceGram T C + periodTraceGram T B).PosSemidef := add ▸ pass.2
  rw [primePowerTraceGram_recover hT hOne B i j t]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ a, ∑ b, (|(primePowerUnitRow T a : ℚ)| * |primePowerSharpRows T t b / n|) *
        (2*(periodTraceGram T C).trace) := by
      refine Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs ..).trans ?_
      refine Finset.sum_le_sum fun b _ => ?_
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_entry_le_trace_of_period_tests _ _ lo hi (i,a) (j,b)) (by positivity)
    _ = _ := by simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]

set_option maxHeartbeats 900000 in
/-- A successful test bounds the rounding error independently of the center
and both forms in the sampler query. -/
theorem primePowerRoundingErrorEnvelope_bound (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (L : Fin k → Fin k → Fin r → ℚ) (hinj : Function.Injective (roundingLiftMatrix L).mulVec)
    (cap : WrittenCovariance (n := n) (r := k)) (c x : Fin r → Fin n → ℚ)
    (pass : periodRoundingAccept T L cap c x) (j : Fin r) (t : Fin n) :
    |x j t-c j t| ≤ primePowerRoundingErrorEnvelope T L cap := by
  let B := periodRoundingLift L (x-c)
  let R := roundingLiftLeftInverse L
  let v (i : Fin r) := x i t-c i t
  have proj : roundingLiftMatrix L *ᵥ v = fun q => B q.1 q.2 t := rfl
  have inv : R *ᵥ (fun q => B q.1 q.2 t) = v := by
    rw [← proj, mulVec_mulVec, roundingLiftLeftInverse_mul L hinj, one_mulVec]
  change |v j| ≤ _
  rw [← inv]
  change |∑ q, R j q * B q.1 q.2 t| ≤ _
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  let U := ∑ a, |(primePowerUnitRow T a : ℚ)|
  let D := ∑ a, ∑ b, |primePowerSharpRows T a b / n|
  let M := 2*|(periodTraceGram T cap).trace|
  have dual : (∑ b, |primePowerSharpRows T t b / n|) ≤ D :=
    Finset.single_le_sum (f := fun a => ∑ b, |primePowerSharpRows T a b / n|)
      (fun i _ => by positivity) (Finset.mem_univ t)
  have rep (q : Fin k × Fin k) : |B q.1 q.2 t| ≤ U*D*M := by
    refine (primePowerRoundingCoordinate_bound hT hOne B cap pass q.1 q.2 t).trans ?_
    let row := ∑ b, |primePowerSharpRows T t b / n|
    have tr : 2*(periodTraceGram T cap).trace ≤ M :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)
    have traced : (U*row)*(2*(periodTraceGram T cap).trace) ≤ (U*row)*M :=
      mul_le_mul_of_nonneg_left tr (by dsimp [U,row]; positivity)
    have left : U*row ≤ U*D := mul_le_mul_of_nonneg_left dual (by dsimp [U]; positivity)
    exact traced.trans (mul_le_mul_of_nonneg_right left (by dsimp [M]; positivity))
  calc
    _ ≤ ∑ q, |R j q| * (U*D*M) := Finset.sum_le_sum fun q _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (rep q) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ q, |R i q|)
        (fun i _ => by positivity) (Finset.mem_univ j)) (by dsimp [U,D,M]; positivity)

end

/-- The fixed rational matrix that maps integral sampler coordinates to
period coordinates. Its common denominator is independent of the answer. -/
noncomputable def primePowerLatticeAnswerMatrix {n r D : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ) :
    Matrix (Fin r × Fin n) (Fin D) ℚ :=
  fun q j => primePowerLatticeAnswer T E (Pi.single j 1) q.1 q.2

theorem primePowerLatticeAnswerMatrix_poly {Γ : Ctx} {n r D : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hT : Poly Γ T) (hE : Poly Γ E) :
    Poly Γ fun i => primePowerLatticeAnswerMatrix (T i) (E i) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hD
  apply Poly.lam (er.prod en)
  apply Poly.lam ed.weaken
  let Ω := (Γ.all fun i => Fin (r i) × Fin (n i)).all fun p => Fin (D p.1)
  have q : Poly Ω fun p => p.1.2.1 := Poly.var.weaken
  have j : Poly Ω fun p => p.2.1 := Poly.var
  have unit := Poly.pi_single ed.weaken.weaken j (Poly.const (1 : ℤ)) (Poly.const (0 : ℤ))
  exact ((primePowerLatticeAnswer_poly hn.weaken.weaken hr.weaken.weaken hD.weaken.weaken
    hT.weaken.weaken hE.weaken.weaken unit).app q.fst).app q.snd

theorem primePowerLatticeAnswer_eq_mulVec {n r D : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (y : Fin D → ℤ) (u : Fin r) (a : Fin n) :
    primePowerLatticeAnswer T E y u a = (primePowerLatticeAnswerMatrix T E *ᵥ fun i => (y i : ℚ)) (u,a) := by
  unfold primePowerLatticeAnswerMatrix primePowerLatticeAnswer
  simp only [mulVec, dotProduct, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem primePowerLatticeAnswer_on_den {n r D : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (y : Fin D → ℤ) (u : Fin r) (a : Fin n) :
    (primePowerLatticeAnswer T E y u a).den ∣ (primePowerLatticeAnswerMatrix T E).den := by
  let M := primePowerLatticeAnswerMatrix T E
  rw [← Rat.exists_int_mul_iff, primePowerLatticeAnswer_eq_mulVec]
  refine ⟨∑ j, M.num (u,a) j * y j, ?_⟩
  change (M.den : ℚ) * (∑ j, M (u,a) j * (y j : ℚ)) = _
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M.cast_num, mul_assoc]

theorem primePowerLatticeRoundingAlg_grid {n r k D : ℕ} (p : ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (a G : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ)
    (L : Fin k → Fin k → Fin r → ℚ) (cap : Matrix (Fin k) (Fin k) (Fin n → ℚ))
    (answers : AllowedAnswers SamplingAndCoins) :
    (primePowerLatticeRoundingAlg p T E a G c L cap).Sure answers fun o => ∀ x ∈ o,
      (∀ j t, (x j t).den ∣ (primePowerLatticeAnswerMatrix T E).den) ∧ periodRoundingAccept T L cap c x := by
  intro opt out x get
  obtain ⟨y,_,hy⟩ := Alg.out_bind.mp out
  have e := (Alg.out_step.mp hy).symm.trans get
  change primePowerLatticeRoundingOutput T E L cap c y = some x at e
  dsimp only [primePowerLatticeRoundingOutput] at e
  split at e
  · rename_i ok
    have eq := Option.some.inj e
    subst x
    exact ⟨fun j t => primePowerLatticeAnswer_on_den T E y j t, ok⟩
  · contradiction

end PrimeFiltration
