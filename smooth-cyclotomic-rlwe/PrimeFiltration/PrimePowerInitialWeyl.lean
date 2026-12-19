import PrimeFiltration.PrimePowerWrittenWeyl
import PrimeFiltration.TableWrittenWeyl
import PrimeFiltration.PeriodInitialWeylMajorant

namespace PrimeFiltration

open QL QL.P01 QL.Shape Matrix Module NumberField Submodule OneField
open scoped MatrixOrder

section
variable {n d : ℕ} {F : Type} [Field F] [NumberField F] {θ : Basis (Fin n) ℚ F}

private def writtenGramEntries {n d : ℕ} (x : WrittenLattice n d) :
    Matrix (Fin d × Fin d) (Fin n) ℚ :=
  Matrix.of fun ij a => x.2 ij.1 ij.2 a

private def writtenIdealDenominators {n d : ℕ} (x : WrittenLattice n d) : ℕ :=
  ∏ i : Fin d, (x.1 i).1

private theorem integralCoordinate (x : WrittenLattice n d) (U : LatData F (Fin d))
    (hx : IsEncodingOf θ x U.lat) {y : Fin d → F} (hy : y ∈ U.lat.carrierModule) (i : Fin d) :
    IsIntegral ℤ ((writtenIdealDenominators x : F) * y i) := by
  let D := writtenIdealDenominators x
  have divides : (x.1 i).1 ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  obtain ⟨c,hc⟩ := divides
  have mem := (hx.2.1 y).1 hy i
  change IsIntegral ℤ ((D : F) * y i)
  generalize y i = f at mem ⊢
  induction mem using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    have clear := (hx.1 i).2.1.2 j
    rw [hc, Nat.cast_mul, mul_comm ((x.1 i).1 : F), mul_assoc]
    exact (isIntegral_natCast c).mul clear
  | zero => simpa only [mul_zero] using (isIntegral_zero : IsIntegral ℤ (0 : F))
  | add a b _ _ ha hb => simpa only [mul_add] using ha.add hb
  | smul k a _ ha =>
    simpa only [zsmul_eq_mul, mul_left_comm (D : F)] using (isIntegral_intCast k).mul ha

set_option maxHeartbeats 1000000 in
/-- The written scale makes the original metric positive definite and
integral on the original pseudo-basis lattice. -/
theorem writtenIntegralMetricScale_spec_of_basis [IsTotallyReal F]
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    0 < writtenIntegralMetricScale x ∧ U.lat.IsIntegralForm ((writtenIntegralMetricScale x : F) • U.T) := by
  let D := writtenIdealDenominators x
  let R := writtenGramEntries x
  let b := writtenIntegralMetricScale x
  have dpos : 0 < D := Finset.prod_pos fun i _ => (hx.1 i).2.1.1
  have bpos : 0 < b := Nat.mul_pos (pow_pos dpos _) R.den_pos
  have H := primePowerLatDataMetric_eq x U hx v₀
  have entries (i j : Fin d) : IsIntegral ℤ ((R.den : F) * U.T i j) := by
    have eq : (R.den : F) * U.T i j = θ.equivFun.symm (fun a => (R.num (i,j) a : ℚ)) := by
      rw [← Rat.cast_natCast, ← Rat.smul_def, ← H]
      change (R.den : ℚ) • θ.equivFun.symm (x.2 i j) = _
      rw [← map_smul]
      apply congrArg θ.equivFun.symm
      funext a
      exact (R.cast_num (i,j) a).symm
    rw [eq, Basis.equivFun_symm_apply]
    apply IsIntegral.sum
    intro a _
    rw [← hB a, Algebra.smul_def, eq_ratCast, Rat.cast_intCast]
    exact (isIntegral_intCast _).mul (B a).2
  have symm : ((b : F) • U.T).IsSymm := U.pos.isSymm.smul _
  refine ⟨bpos,⟨symm, ?_, ?_⟩⟩
  · intro y hy z hz'
    have eq : y ⬝ᵥ ((b : F) • U.T) *ᵥ z =
        ∑ i, ∑ j, ((D : F) * y i) * ((R.den : F) * U.T i j) * ((D : F) * z j) := by
      simp only [dotProduct, mulVec, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change y i * (((D^2 * R.den : ℕ) : F) * U.T i j * z j) = _
      push_cast
      ring
    rw [eq]
    exact IsIntegral.sum _ fun i _ => IsIntegral.sum _ fun j _ =>
      ((integralCoordinate x U hx hy i).mul (entries i j)).mul (integralCoordinate x U hx hz' j)
  · intro v u _ hu
    have pos : ((((b : F) • U.T).map v)).PosDef := by
      have mapEq : (((b : F) • U.T).map v) = (b : ℝ) • U.T.map v := by ext i j; simp
      rw [mapEq]
      exact (U.pos v).smul (by exact_mod_cast bpos)
    exact pos.dotProduct_mulVec_pos hu

end

/-- An integral initial form, its trace majorant, and its bound, in the
written tableau coordinates. The trace bound uses the tableau dimension. -/
noncomputable def tableInitialWeylMajorant {n d r : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n d) (ν : Shape d) (e : Fin r ≃ SST ν) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) × Matrix (Fin r) (Fin r) (Fin n → ℚ) × ℚ :=
  let H := tableWrittenWeylMetric T one x.2 ν e
  let σ := (writtenIntegralMetricScale x : ℚ) ^ ν.size
  let s := (r : ℚ) * σ
  (σ • H, s • H, s)

/-- An integral initial form, its trace majorant, and its bound, in the
written tableau coordinates. The trace bound uses the tableau dimension. -/
noncomputable def primePowerInitialWeylMajorant {n d r : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n d) (ν : Shape d) (e : Fin r ≃ SST ν) :
    Matrix (Fin r) (Fin r) (Fin n → ℚ) × Matrix (Fin r) (Fin r) (Fin n → ℚ) × ℚ :=
  tableInitialWeylMajorant T (fun i => (primePowerUnitRow T i : ℚ)) x ν e

private theorem scaledWrittenForm_poly {Γ : Ctx} {n r : Γ.ι → ℕ} {s : Γ.ι → ℚ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyEnum Γ fun i => Fin (n i)) (hr : PolyEnum Γ fun i => Fin (r i))
    (hs : Poly Γ s) (hH : Poly Γ H) :
    Poly Γ fun i => s i • H i := by
  apply Poly.lam hr
  apply Poly.lam hr.weaken
  apply Poly.lam hn.weaken.weaken
  let Ω := ((Γ.all fun i => Fin (r i)).all fun p => Fin (r p.1)).all fun p => Fin (n p.1.1)
  have a : Poly Ω fun p => p.1.1.2.1 := Poly.var.weaken.weaken
  have b : Poly Ω fun p => p.1.2.1 := Poly.var.weaken
  have k : Poly Ω fun p => p.2.1 := Poly.var
  exact hs.weaken.weaken.weaken.rat_mul (((hH.weaken.weaken.weaken.app a).app b).app k)

theorem tableInitialWeylMajorant_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {ν : ∀ i, Shape (d i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (d i)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (frame : Flags Γ ν) (hT : Poly Γ T) (hOne : Poly Γ one) (hx : Poly Γ x) :
    Poly Γ fun i => tableInitialWeylMajorant (T i) (one i) (x i) (ν i) (Enumeration.equiv (SST (ν i))) := by
  let hr := frame.enum.enumCard
  have hSize : PolyU Γ fun i => (ν i).size :=
    PolyU.of_bd frame.shape.shape_size ((hd.bd.mul frame.bd_cols).of_le fun i => by
      rw [Shape.size]
      simpa using (Finset.univ : Finset (Fin (d i))).sum_le_card_nsmul _ _ (fun a _ => (ν i).le_cols a))
  have b := writtenIntegralMetricScale_poly hn hd hx
  have σ := b.rat_natCast.rat_pow hSize
  have s := hr.toPoly.rat_natCast.rat_mul σ
  have H := tableWrittenWeylMetric_poly hn hd frame hT hOne hx.snd
  let en := PolyEnum.fin hn
  let er := PolyEnum.fin hr
  exact (scaledWrittenForm_poly en er σ H).mk ((scaledWrittenForm_poly en er s H).mk s)

theorem primePowerInitialWeylMajorant_poly {Γ : Ctx} {n d : Γ.ι → ℕ} {ν : ∀ i, Shape (d i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (d i)}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (frame : Flags Γ ν) (hT : Poly Γ T) (hx : Poly Γ x) :
    Poly Γ fun i => primePowerInitialWeylMajorant (T i) (x i) (ν i) (Enumeration.equiv (SST (ν i))) := by
  have one := primePowerUnitRow_poly hn hT
  have coeff : Poly Γ fun i j => (primePowerUnitRow (T i) j : ℚ) :=
    Poly.lam (PolyEnum.fin hn) (one.weaken.app Poly.var).rat_intCast
  exact tableInitialWeylMajorant_poly hn hd frame hT coeff hx

variable {n d r : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 1300000 in
/-- The initial triple satisfies the actual Weyl lattice majorization
predicate on every shape, with the form and comparison decoded from the
written pseudo-basis. -/
theorem tableInitialWeylMajorant_spec (hT : IsMultiplicationTable θ T)
    (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (ν : Shape d) (e : Fin r ≃ SST ν) :
    let out := tableInitialWeylMajorant T one x ν e
    (U.weylN ν).IsMajorized ⟨decodeTableauForm θ e out.1, decodeTableauForm θ e out.2.1, out.2.2⟩ := by
  let H := tableWrittenWeylMetric T one x.2 ν e
  let b := writtenIntegralMetricScale x
  let σ : ℚ := (b : ℚ) ^ ν.size
  let s : ℚ := (r : ℚ) * σ
  let S := U.weylN ν
  have metric : H.map θ.equivFun.symm = S.T.submatrix e e := by
    have h := tableWrittenWeylMetric_eq hT one hOne x.2 ν e
    rw [primePowerLatDataMetric_eq x U hx v₀] at h
    exact h
  have readScaled (c : ℚ) : decodeTableauForm θ e (c • H) = ((c : F) • S.T) := by
    apply Matrix.ext
    intro i j
    have h := congrFun₂ metric (e.symm i) (e.symm j)
    simp only [Matrix.map_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] at h
    change θ.equivFun.symm (c • H (e.symm i) (e.symm j)) = (c : F) • S.T i j
    rw [map_smul, ← Rat.cast_smul_eq_qsmul F, h]
  obtain ⟨bpos, initial⟩ := writtenIntegralMetricScale_spec_of_basis B hB x U hx v₀
  have rEq : Fintype.card (SST ν) = r := by simpa using (Fintype.card_congr e).symm
  have rPos : 0 < r := rEq ▸ Fintype.card_pos_iff.2 ⟨ssTop ν⟩
  have φ_eq : ssForm ν ((b : F) • U.T) = ((σ : F) • S.T) := by
    rw [ssForm_smul]
    simp only [σ, Rat.cast_pow, Rat.cast_natCast]
    rfl
  have hφ : S.IsIntegralForm ((σ : F) • S.T) := φ_eq ▸ U.isIntegralForm_ssForm initial ν
  have sPos : 0 < s := by dsimp [s, σ]; positivity
  have scale : (σ : ℝ) * Fintype.card (SST ν) ≤ s := by rw [rEq]; simp [s, mul_comm]
  change S.IsMajorized ⟨decodeTableauForm θ e (σ • H), decodeTableauForm θ e (s • H),s⟩
  rw [readScaled, readScaled]
  apply NLat.IsMajorized.ofForm hφ (x := (σ : ℝ)) _ scale sPos
  intro v
  rw [QL.map_ratCast_smul]

theorem primePowerInitialWeylMajorant_spec (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (x : WrittenLattice n d) (U : LatData F (Fin d)) (hx : IsEncodingOf θ x U.lat)
    (v₀ : Place F) (ν : Shape d) (e : Fin r ≃ SST ν) :
    let out := primePowerInitialWeylMajorant T x ν e
    (U.weylN ν).IsMajorized ⟨decodeTableauForm θ e out.1, decodeTableauForm θ e out.2.1, out.2.2⟩ :=
  tableInitialWeylMajorant_spec hT _ hOne B hB x U hx v₀ ν e

end PrimeFiltration
