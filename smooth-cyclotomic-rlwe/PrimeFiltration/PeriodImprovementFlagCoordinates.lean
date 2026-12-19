import PrimeFiltration.PeriodWrittenLinear
import QL.P01.Maps.Under

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Maps QL.Weyl Matrix NumberField Module

/-- Read a single tableau coefficient. Only the requested row of the
coordinate map is used. -/
noncomputable def writtenFlagCoordinate {δ n r : ℕ} {ν : Shape δ}
    (e : Fin r ≃ SST ν) (y : Fin r → Fin n → ℚ) (a : Tab ν) : Fin n → ℚ :=
  periodRatLinear (Matrix.of fun (_ : Unit) i => yM ν ℚ a (e i)) y ()

theorem writtenFlagCoordinate_eq {δ n r : ℕ} {ν : Shape δ} {E : Type} [Field E] [NumberField E]
    (θ : Basis (Fin n) ℚ E) (e : Fin r ≃ SST ν) (y : Fin r → Fin n → ℚ) (a : Tab ν) :
    θ.equivFun.symm (writtenFlagCoordinate e y a) =
      (yM ν E *ᵥ periodReadTableau θ e y) a := by
  let M := Matrix.of fun (_ : Unit) (i : Fin r) => yM ν ℚ a (e i)
  let u := periodReadTableau θ e y
  have d := congrFun (decode_periodRatLinear θ M y) ()
  have reindex : (fun i => θ.equivFun.symm (y i)) = u ∘ e := by
    funext i
    change θ.equivFun.symm (y i) = θ.equivFun.symm (y (e.symm (e i)))
    rw [e.symm_apply_apply]
  rw [reindex] at d
  change θ.equivFun.symm (writtenFlagCoordinate e y a) =
    (fun i => (yM ν ℚ a (e i) : E)) ⬝ᵥ (u ∘ e) at d
  have row : (fun i => (yM ν ℚ a (e i) : E)) = (yM ν E a) ∘ e := by
    funext i
    exact congrFun₂ (yM_map (ν := ν) (Rat.castHom E)) a (e i)
  rwa [row, periodDot_reindex] at d

/-- The written pivot is selected by exact zero tests on the diagonal
coordinates. Selection has the same semantics as the intrinsic pivot. -/
noncomputable def writtenFlagFirstColumn {δ g m n r : ℕ} (hg : g ≤ δ)
    (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ) : IndexSubset δ g := by
  classical
  exact ((Enumeration.list : List (IndexSubset δ g)).find?
    fun S => writtenFlagCoordinate e y (lastTab m S S) ≠ 0).getD (head hg)

theorem writtenFlagFirstColumn_eq {δ g m n r : ℕ} (hg : g ≤ δ)
    {E : Type} [Field E] [NumberField E] (θ : Basis (Fin n) ℚ E)
    (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ) :
    writtenFlagFirstColumn hg e y = firstCol hg (yM _ E *ᵥ periodReadTableau θ e y) := by
  classical
  unfold writtenFlagFirstColumn firstCol
  congr 2
  funext S
  apply decide_eq_decide.2
  rw [← writtenFlagCoordinate_eq θ e y]
  exact not_congr (θ.equivFun.symm.map_eq_zero_iff).symm

/-- Ratios of the written tableau coordinates giving the Plücker vector
used in the exterior-power kernel. -/
noncomputable def writtenFlagRatios {n r δ g m : ℕ} (hg : g ≤ δ)
    (T : Fin n → Fin n → Fin n → ℚ)
    (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ) (S : IndexSubset δ g) : Fin n → ℚ :=
  let pivot := writtenFlagFirstColumn hg e y
  periodProduct T (periodInverse T (writtenFlagCoordinate e y (lastTab m pivot pivot)))
    (writtenFlagCoordinate e y (lastTab m pivot S))

theorem writtenFlagFirstColumn_nonzero {δ g m n r : ℕ}
    (hg : g ∈ Set.Ioo 0 δ) (hm : 1 ≤ m)
    {E : Type} [Field E] [NumberField E] (θ : Basis (Fin n) ℚ E)
    (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ)
    (nonzero : periodReadTableau θ e y ≠ 0) (flag : IsFlagSS _ (periodReadTableau θ e y)) :
    let pivot := writtenFlagFirstColumn hg.2.le e y
    writtenFlagCoordinate e y (lastTab m pivot pivot) ≠ 0 := by
  intro pivot h
  let u := periodReadTableau θ e y
  have col : ∃ S, (yM _ E *ᵥ u) (lastTab m S S) ≠ 0 := by
    obtain ⟨z, M, unit, eq⟩ := flag
    have hz : z ≠ 0 := fun zero => nonzero (by rw [eq, zero, zero_smul])
    let w := wedge fun r : Fin g => M.col (r.castLE hg.2.le)
    have wnz : w ≠ 0 := by
      dsimp only [w]
      rw [wedge_col_castLE, ← mulVec_single_one, ← mulVec_zero (compound g M)]
      exact (injective_compound_mulVec (mulVec_injective_of_isUnit unit) g).ne (by simp)
    obtain ⟨S, hs⟩ := Function.ne_iff.1 wnz
    refine ⟨S, ?_⟩
    change (yM _ E *ᵥ periodReadTableau θ e y) (lastTab m S S) ≠ 0
    rw [eq, mulVec_smul, yM_mulVec_ssVal, wordVal_eq_powVec hg.2.le,
      smul_powVec_lastTab_self hm hg.1 hg.2.le]
    exact mul_ne_zero hz (pow_ne_zero _ hs)
  have coord := writtenFlagCoordinate_eq θ e y (lastTab m pivot pivot)
  rw [h, map_zero] at coord
  have eq := writtenFlagFirstColumn_eq hg.2.le θ e y
  change pivot = firstCol hg.2.le (yM _ E *ᵥ u) at eq
  rw [eq] at coord
  exact firstCol_spec hg.2.le col coord.symm

variable {n r δ g m p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {E : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ E} {A : Fin n → Finset (ZMod p)}

theorem writtenFlagRatios_eq (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ E θ A) (size : ∀ i, (A i).card = finrank E K)
    (hg : g ≤ δ) (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ)
    (nz : writtenFlagCoordinate e y
      (lastTab m (writtenFlagFirstColumn hg e y) (writtenFlagFirstColumn hg e y)) ≠ 0) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let u := yM _ E *ᵥ periodReadTableau θ e y
    (fun S => θ.equivFun.symm (writtenFlagRatios hg T e y S)) = ratios m (firstCol hg u) u := by
  intro T u
  funext S
  unfold writtenFlagRatios
  rw [decode_periodProduct hz pres size, decode_periodInverse hz pres size _ nz,
    writtenFlagCoordinate_eq θ e y, writtenFlagCoordinate_eq θ e y, writtenFlagFirstColumn_eq hg θ e y]
  change (u (lastTab m (firstCol hg u) (firstCol hg u)))⁻¹ *
    u (lastTab m (firstCol hg u) S) = _
  exact (div_eq_inv_mul ..).symm

end PrimeFiltration.OneField
