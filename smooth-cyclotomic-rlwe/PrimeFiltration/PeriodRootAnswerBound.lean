import PrimeFiltration.PeriodRankOneWrittenTrial

namespace PrimeFiltration.RankOne
open QL OneField Module NumberField Matrix Finset

/-- A bound on the absolute value of a written field element at every real place. -/
def periodCoeffBound {n : ℕ} (p : ℕ) (x : Fin n → ℚ) : ℚ :=
  (p : ℚ) * ∑ j, |x j|

theorem periodCoeffBound_poly {Γ : Ctx} {p n : Γ.ι → ℕ} {x : ∀ i, Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hx : Poly Γ x) :
    Poly Γ fun i => periodCoeffBound (p i) (x i) := by
  have en := PolyEnum.fin hn
  exact hp.rat_natCast.rat_mul (Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ en)
    ((hx.weaken.app Poly.var).rat_abs))

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodCoeffBound_spec (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (x : Fin n → ℚ) (v : Place F) : |v (θ.equivFun.symm x)| ≤ periodCoeffBound p x := by
  obtain ⟨a,_,_,σ,ex,_⟩ := exists_cosineLabel hz v
  have normRoot : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((hz.map_of_injective σ.injective).pow_eq_one) (Fact.out : p.Prime).ne_zero
  have card (j : Fin n) : ((A j).card : ℝ) ≤ p := by
    exact_mod_cast ((A j).card_le_univ.trans_eq (ZMod.card p))
  have size (j : Fin n) : |v (θ j)| ≤ p := by
    have eval := ex (θ j)
    rw [pres.2.2.2 j] at eval
    simp only [period, map_sum, map_pow] at eval
    calc
      _ = ‖∑ t ∈ A j, (σ ζ)^t.val‖ := by rw [eval, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ t ∈ A j, ‖(σ ζ)^t.val‖ := norm_sum_le _ _
      _ = (A j).card := by simp [norm_pow, normRoot]
      _ ≤ _ := card j
  rw [Basis.equivFun_symm_apply, map_sum]
  unfold periodCoeffBound
  push_cast
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [Rat.smul_def, map_mul, map_ratCast, abs_mul, mul_comm (p : ℝ)]
  exact mul_le_mul_of_nonneg_left (size j) (abs_nonneg _)

end PrimeFiltration.RankOne

namespace PrimeFiltration.RankOne
open QL Module NumberField Matrix Finset

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

/-- Every sample meeting the all-place acceptance bound has bounded
integer coordinates in the supplied sharp-module basis. -/
theorem periodRootAnswerBound (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    {M : HermitianLattice F (Fin 1)} [M.Full] (E : Matrix (Fin n) (Fin n) ℚ)
    (he : IsZBasis (sharpMod M.carrierModule) (fun j _ => θ.equivFun.symm (E j)))
    (h : Fin n → ℚ) (y : Fin n → ℤ) (ρ : ℚ) (hρ : 0 ≤ ρ)
    (hH : ∀ v : Place F, 0 ≤ v (θ.equivFun.symm h))
    (close : ∀ v : Place F,
      |v (ofCoordsOn (fun j (_ : Fin 1) => θ.equivFun.symm (E j)) y 0) -
        4*(ρ : ℝ)*v (θ.equivFun.symm h)| ≤ (ρ : ℝ)*v (θ.equivFun.symm h))
    (j : Fin n) :
    |(y j : ℝ)| ≤ 5*(ρ : ℝ)*(periodCoeffBound p h : ℝ)*(periodCoeffBound p (E j) : ℝ) := by
  let e (i : Fin n) (_ : Fin 1) := θ.equivFun.symm (E i)
  let χ := ofCoordsOn e y 0
  let H := θ.equivFun.symm h
  let rhs := 5*(ρ : ℝ)*(periodCoeffBound p h : ℝ)*(periodCoeffBound p (E j) : ℝ)
  have coord := congrFun (he.trVal_ofCoordsOn y) j
  change tr (ofCoordsOn e y ⬝ᵥ e j) = (y j : ℚ) at coord
  simp only [dotProduct, Fin.sum_univ_one, e] at coord
  have idealCoord : (tr (χ * θ.equivFun.symm (E j)) : ℝ) = y j := by exact_mod_cast coord
  rw [← idealCoord, tr_eq_mean]
  have ρ0 : (0 : ℝ) ≤ ρ := Rat.cast_nonneg.2 hρ
  have χBound (v : Place F) : |v χ| ≤ 5*(ρ : ℝ)*(periodCoeffBound p h : ℝ) := by
    have near : |v χ - 4*(ρ : ℝ)*v H| ≤ (ρ : ℝ)*v H := close v
    have mid : 0 ≤ (ρ : ℝ)*v H := mul_nonneg ρ0 (hH v)
    have value : |v χ| ≤ 5*(ρ : ℝ)*v H := by
      rcases abs_le.1 near with ⟨lo,hi⟩
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have Hbound : v H ≤ (periodCoeffBound p h : ℝ) :=
      (le_abs_self _).trans (periodCoeffBound_spec hz pres h v)
    exact value.trans (mul_le_mul_of_nonneg_left Hbound (by positivity))
  have absolute (v : Place F) : |v (χ * θ.equivFun.symm (E j))| ≤ rhs := by
    rw [map_mul, abs_mul]
    exact mul_le_mul (χBound v) (periodCoeffBound_spec hz pres (E j) v)
      (abs_nonneg _) ((abs_nonneg _).trans (χBound v))
  apply abs_le.2
  constructor
  · apply neg_le.mp
    rw [← mean_neg]
    exact mean_le_of_le fun v => (neg_le_abs _).trans (absolute v)
  · exact mean_le_of_le fun v => (le_abs_self _).trans (absolute v)

end PrimeFiltration.RankOne
