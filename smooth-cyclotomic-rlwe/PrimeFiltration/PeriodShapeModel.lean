import PrimeFiltration.PeriodShapeKit
import PrimeFiltration.PeriodShapeSubmodule
import QL.P01.Maps.Root

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx QL.Boot QL.Weyl Matrix Module NumberField

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

theorem periodShapeProduct_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (U : LatData F (Fin δ)) (ν : Shape δ) (l : List (WrittenWeylMajorant n δ))
    (shape : (l.map Sigma.fst).sum = ν)
    (good : ∀ a ∈ l, (U.weylN a.1).IsMajorized (decodeWeylMajorant θ a).2) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let w := periodShapeProduct T ν l
    let c := (decodeWeylMajorant θ ⟨ν,w⟩).2
    (U.weylN ν).IsMajorized c ∧
      c.logBound = (l.map fun a => (decodeWeylMajorant θ a).2.logBound).sum := by
  cases l with
  | nil =>
    exact writtenWeylMajorantProduct_spec hz pres size U ν [] shape good
  | cons a l =>
    cases l with
    | nil =>
      have same : a.1 = ν := by simpa using shape
      clear shape
      subst ν
      rcases a with ⟨ν,m⟩
      intro T w c
      have eq : w = m := periodShapeProduct_singleton T ν m
      change (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,w⟩).2 ∧ _
      rw [eq]
      refine ⟨good ⟨ν,m⟩ (List.mem_singleton_self _), ?_⟩
      change (decodeWeylMajorant θ ⟨ν,w⟩).2.logBound = _
      rw [eq]
      simp
    | cons b l =>
      exact writtenWeylMajorantProduct_spec hz pres size U ν (a :: b :: l) shape good

set_option maxHeartbeats 1700000 in
/-- Supply the scheduler's adjoint and product semantics over the actual
period field. The numerical polygon and weight contracts are explicit. -/
noncomputable def periodShapeModel {C : Consts} {N : ℕ} {η : ℝ} (P : Setting C N δ η)
    (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (polygon : List (WrittenSaturated θ U.lat) → List (ℕ × ℚ))
    (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ)
    (w : ℕ → ℕ → Shape δ → ℝ)
    (wcert : ∀ g j, 0 < g → g < δ → 2 ^ δ ^ 2 ≤ 2 * j →
      (∀ a ∈ Pset δ g j, 0 < w g j a) ∧ WeightBound δ g j (w g j))
    (near : ∀ W (a : ℚ) g m, ⊥ ∈ chainOf WrittenSaturated.read W →
      ⊤ ∈ chainOf WrittenSaturated.read W → g < δ →
      Near (bound (polygon W) a g m)
        (Real.exp (P.B (U.lat.degree.polygonOf (chainOf WrittenSaturated.read W)) a g m - P.cQ - 2))) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    Model (periodShapeKit p T x (WrittenSaturated θ U.lat) WrittenSaturated.rank polygon bound)
      P U.lat.degree := by
  let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  let R := periodShapeKit p T x (WrittenSaturated θ U.lat) WrittenSaturated.rank polygon bound
  let dec {ν : Shape δ} (c : R.Form ν) := (decodeWeylMajorant θ ⟨ν,c⟩).2
  change Model R P U.lat.degree
  refine {
    Maj := fun {ν} c => (U.weylN ν).IsMajorized (dec c)
    lb := fun {_} c => (dec c).logBound
    Root := fun {ν} c => (dec c).G = ((dec c).s : F) • (U.weylN ν).T
    sat := WrittenSaturated.read
    w := w
    rk_top := U.lat.rk_fin
    rank_eq := fun Y => Y.rank_eq
    lb_unit := by simp [dec, R, periodShapeKit, writtenWeylMajorantProduct, decodeWeylMajorant, MForm.logBound]
    prod := ?_
    normal := ?_
    weak := ?_
    lam_le := ?_
    finite_ix := fun ν => inferInstanceAs (Finite (Path ν ν))
    nonempty_ix := fun ν => inferInstanceAs (Nonempty (Path ν ν))
    weights := wcert
    near := ?_
    mem_shapes := ?_ }
  · intro ν l shape good
    rw [periodShapeKit_product]
    exact periodShapeProduct_spec hz pres size U ν l shape good
  · intro ν c hc
    rw [periodShapeKit_normal]
    obtain ⟨hm, log⟩ := writtenWeylNormalize_spec hz pres size realField x U hx v₀ ν c hc
    refine ⟨hm, log.trans_le ?_⟩
    change (dec c).logBound + Real.log 4 ≤ (dec c).logBound + 3
    gcongr
    have bound := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    norm_num at bound
    exact bound
  · intro g m c W hg hδ _ hForm hW
    exact LatData.rule_weak hg hδ hForm hW
  · intro ν a _
    exact two_smul ℕ ν ▸ a.shape_le
  · intro W a g m h0 h1 hg
    unfold Kit.sumBound
    have plain : (R.polygonText (S := noInterface) W).Plain (polygon W) := .step
    have polEq : R.polygon W = polygon W := plain.value_eq _
    rw [polEq]
    exact near W a g m h0 h1 hg
  · intro D ν hν
    exact List.mem_map.2 ⟨⟨ν, mem_upTo.2 hν⟩, Enumeration.complete _, rfl⟩

end PrimeFiltration.OneField
