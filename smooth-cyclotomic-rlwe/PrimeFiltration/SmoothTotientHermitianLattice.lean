import PrimeFiltration.SmoothTotientHermitianDegree
import PrimeFiltration.SmoothTotientHermitianMetric

namespace PrimeFiltration

open QL NumberField Module Matrix
open scoped ComplexOrder

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
    {ι : Type} [Fintype ι] {i : L}
local notation "E" => maximalRealSubfield L

/-- Restrict the integral carrier to the maximal real subfield in block coordinates. -/
noncomputable def cmRealModule (hi : i^2 = -1) (X : Submodule (𝓞 L) (ι → L)) :
    Submodule (𝓞 E) (ι ⊕ ι → E) :=
  (X.restrictScalars (𝓞 E)).map (((cmBlockEquiv hi).symm.restrictScalars (𝓞 E)).toLinearMap)

omit [Fintype ι] in
theorem cmRealModule_fg (hi : i^2 = -1) {X : Submodule (𝓞 L) (ι → L)} (fg : X.FG) :
    (cmRealModule hi X).FG := (fg.restrictScalars (R := 𝓞 E)).map _

/-- The realified lattice has the restricted integral carrier and the half-trace metric. -/
noncomputable def cmRealLattice (hi : i^2 = -1) (U : HermitianLattice L ι ℂ)
    (G : Matrix ι ι L) (over : ∀ w, U.metric.gram w = G.map w) :
    HermitianLattice E (ι ⊕ ι) ℝ :=
  ⟨cmRealModule hi U.carrierModule, cmRealModule_fg hi U.finitelyGenerated,
    Metric.ofE _ (cmBlockGram_totPos hi G fun w => over w ▸ U.metric.posDef w)⟩

/-- Equation for the degree of every restricted submodule, using the lattice
metrics and integral carriers on both sides. -/
theorem cmRealLattice_rank_degree (hi : i^2 = -1) (U : HermitianLattice L ι ℂ)
    (G : Matrix ι ι L) (over : ∀ w, U.metric.gram w = G.map w)
    (X : Submodule (𝓞 L) (ι → L)) (fg : X.FG) :
    moduleRank (cmRealModule hi X) = 2 * moduleRank X ∧
      (cmRealLattice hi U G over).metric.degree (cmRealModule hi X) =
        2 * (U.metric.degree X + moduleRank X *
          (Real.log (intCovol E) / finrank ℚ E - Real.log (intCovol L) / finrank ℚ L)) := by
  let e := (cmBlockEquiv (ι := ι) hi).symm.restrictScalars (𝓞 E)
  let f : X ≃ₗ[ℤ] cmRealModule hi X := (e.submoduleMap (X.restrictScalars (𝓞 E))).restrictScalars ℤ
  apply quadratic_restriction_rank_degree U.metric _ fg (cmRealModule_fg hi fg) f
  exact fun x y => cmBlockGram_inner hi G U.metric over _ (fun _ => rfl) x y

omit [Fintype ι] in
theorem mem_cmRealModule_iff (hi : i^2 = -1) (X : Submodule (𝓞 L) (ι → L))
    (x : ι ⊕ ι → E) : x ∈ cmRealModule hi X ↔ cmFromBlocks i x ∈ X := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    change (cmBlockEquiv hi) ((cmBlockEquiv hi).symm y) ∈ X
    rwa [LinearEquiv.apply_symm_apply]
  · intro hx
    exact ⟨cmFromBlocks i x, hx, (cmBlockEquiv hi).symm_apply_apply x⟩

omit [Fintype ι] [NumberField L] [IsCMField L] in
theorem cmFromBlocks_quarterTurn (hi : i^2 = -1) (x : ι ⊕ ι → E) :
    cmFromBlocks i (blockQuarterTurn x) = i • cmFromBlocks i x := by
  funext j
  change ↑(-x (.inr j)) + i * (x (.inl j) : L) = i * ((x (.inl j) : L) + i * (x (.inr j) : L))
  push_cast
  linear_combination -(x (.inr j) : L) * hi

open Matrix in
private theorem blockGram_quarterTurn_pair (i : L) (G : Matrix ι ι L) (x : ι ⊕ ι → E) :
    blockQuarterTurn x ⬝ᵥ (cmBlockGram i G *ᵥ blockQuarterTurn x) = x ⬝ᵥ (cmBlockGram i G *ᵥ x) := by
  let a := x ∘ Sum.inl
  let b := x ∘ Sum.inr
  have e : x = Sum.elim a b := by funext j; cases j <;> rfl
  rw [e]
  change Sum.elim (-b) a ⬝ᵥ (_ *ᵥ Sum.elim (-b) a) = Sum.elim a b ⬝ᵥ (_ *ᵥ Sum.elim a b)
  simp only [cmBlockGram, fromBlocks_mulVec, sumElim_dotProduct_sumElim, Sum.elim_comp_inl,
    Sum.elim_comp_inr, mulVec_neg, neg_mulVec, neg_dotProduct, dotProduct_add, dotProduct_neg]
  abel

/-- Multiplication by the chosen fourth root fixes every canonical term of the real lattice. -/
theorem cmRealLattice_term_stable (hi : i^2 = -1) (U : HermitianLattice L ι ℂ)
    (G : Matrix ι ι L) (over : ∀ w, U.metric.gram w = G.map w)
    (W : (cmRealLattice hi U G over).Saturated) (term : (cmRealLattice hi U G over).IsTerm W)
    {x : ι ⊕ ι → E} (hx : x ∈ W.1) : blockQuarterTurn x ∈ W.1 := by
  classical
  let R := cmRealLattice hi U G over
  let T : (ι ⊕ ι → E) →ₗ[E] (ι ⊕ ι → E) :=
    { toFun := blockQuarterTurn
      map_add' := fun x y => by funext j; cases j <;> simp [blockQuarterTurn, add_comm]
      map_smul' := fun c x => by funext j; cases j <;> simp [blockQuarterTurn] }
  let A := LinearMap.toMatrix' T
  have act (x : ι ⊕ ι → E) : A *ᵥ x = blockQuarterTurn x := LinearMap.toMatrix'_mulVec T x
  have integ : IsIntegral ℤ i := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hi]
    exact isIntegral_one.neg
  have keep (x : ι ⊕ ι → E) (hx : x ∈ R.carrierModule) : blockQuarterTurn x ∈ R.carrierModule := by
    change x ∈ cmRealModule hi U.carrierModule at hx
    change blockQuarterTurn x ∈ cmRealModule hi U.carrierModule
    rw [mem_cmRealModule_iff] at hx ⊢
    rw [cmFromBlocks_quarterTurn hi]
    exact U.carrierModule.smul_mem (⟨i, integ⟩ : 𝓞 L) hx
  have onto : imageUnder A R.carrierModule = R.carrierModule := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      change A *ᵥ x ∈ R.carrierModule
      rw [act]
      exact keep x hx
    · intro hy
      refine ⟨blockQuarterTurn (-y), keep _ (R.carrierModule.neg_mem hy), ?_⟩
      change A *ᵥ blockQuarterTurn (-y) = y
      rw [act, blockQuarterTurn_sq, neg_neg]
  obtain ⟨s, hs⟩ := term
  have eq := R.imageUnder_ge_eq onto (fun v y _ => by
    rw [act]
    change atPlace v _ ⬝ᵥ ((cmBlockGram i G).map v *ᵥ atPlace v _) =
      atPlace v _ ⬝ᵥ ((cmBlockGram i G).map v *ᵥ atPlace v _)
    rw [← map_form, ← map_form, blockGram_quarterTurn_pair]) s
  rw [hs] at hx ⊢
  rw [← act, ← eq]
  exact ⟨x, hx, rfl⟩

end PrimeFiltration
