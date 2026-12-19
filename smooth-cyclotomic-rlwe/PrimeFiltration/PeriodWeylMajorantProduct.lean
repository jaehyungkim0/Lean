import PrimeFiltration.PeriodWeylFormProduct
import QL.P01.MajorRules
import PrimeFiltration.PeriodImprovementAdvance

namespace PrimeFiltration.OneField

open QL QL.Shape QL.Weyl Matrix Module NumberField

abbrev WrittenWeylMajorant (n δ : ℕ) : Type :=
  Σ ν : Shape δ, WrittenNormalizedMajorant n (writtenShapeRank ν)

noncomputable def decodeWeylMajorant {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    (θ : Basis (Fin n) ℚ F) (a : WrittenWeylMajorant n δ) : Σ ν : Shape δ, MForm F (SST ν) :=
  let e := Enumeration.equiv (SST a.1)
  ⟨a.1, ⟨decodeTableauForm θ e a.2.1, decodeTableauForm θ e a.2.2.1, a.2.2.2⟩⟩

noncomputable def writtenWeylMajorantProduct {n δ : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (ν : Shape δ) (l : List (WrittenWeylMajorant n δ)) :
    WrittenNormalizedMajorant n (writtenShapeRank ν) :=
  (writtenWeylFormProduct T ν (l.map fun a => ⟨a.1, a.2.1⟩),
    writtenWeylFormProduct T ν (l.map fun a => ⟨a.1, a.2.2.1⟩),
    (l.map fun a => a.2.2.2).prod)

private theorem exists_weylMajorantProduct {δ : ℕ} {F : Type} [Field F] [NumberField F]
    [IsTotallyReal F] (U : LatData F (Fin δ)) (l : List (Σ ν : Shape δ, MForm F (SST ν)))
    (good : ∀ a ∈ l, (U.weylN a.1).IsMajorized a.2) :
    ∃ c : MForm F (SST (l.map Sigma.fst).sum),
      Weyl.IsProduct l c ∧ (U.weylN (l.map Sigma.fst).sum).IsMajorized c ∧
        c.logBound = (l.map fun a => a.2.logBound).sum := by
  induction l with
  | nil =>
    exact ⟨⟨1,1,1⟩, by constructor <;> simp [dotProduct, ssVal, wordVal],
      U.isMajorized_unit, by simp [MForm.logBound]⟩
  | cons a l ih =>
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 good
    obtain ⟨m,hProd,hM,hLog⟩ := ih rest
    let ν := (l.map Sigma.fst).sum
    let c := a.2.prod m ((ssAdd a.1 ν).map Int.cast)
    refine ⟨c, ⟨fun x y => (ssVal_form_add ..).trans (congrArg _ (hProd.φ x y)),
      fun x y => (ssVal_form_add ..).trans (congrArg _ (hProd.G x y)), congrArg _ hProd.s⟩,
      (LatData.rule_product first hM).imp_right (·.trans (congrArg _ hLog))⟩

variable {p n δ : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)} [IsTotallyReal F]

set_option maxHeartbeats 2050000 in
theorem writtenWeylMajorantProduct_spec (hz : IsPrimitiveRoot ζ p)
    (pres : IsPeriodPresentation ζ F θ A) (size : ∀ i, (A i).card = finrank F K)
    (U : LatData F (Fin δ)) (ν : Shape δ) (l : List (WrittenWeylMajorant n δ))
    (shape : (l.map Sigma.fst).sum = ν)
    (good : ∀ a ∈ l, (U.weylN a.1).IsMajorized (decodeWeylMajorant θ a).2) :
    let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
    let w := writtenWeylMajorantProduct T ν l
    let c := (decodeWeylMajorant θ ⟨ν,w⟩).2
    (U.weylN ν).IsMajorized c ∧
      c.logBound = (l.map fun a => (decodeWeylMajorant θ a).2.logBound).sum := by
  have shapeRead : ((l.map (decodeWeylMajorant θ)).map Sigma.fst).sum = ν := by
    rw [List.map_map]
    exact shape
  clear shape
  subst ν
  let L := l.map (decodeWeylMajorant θ)
  let ν := (L.map Sigma.fst).sum
  let T := periodMultiplicationTable p (fun a => (A a).image ZMod.val)
  let w := writtenWeylMajorantProduct T ν l
  let c : MForm F (SST ν) := (decodeWeylMajorant θ ⟨ν,w⟩).2
  obtain ⟨m,prod,cert,bound⟩ := exists_weylMajorantProduct U L (fun a ha => by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha
    exact good b hb)
  have phi : c.φ = m.φ := by
    change decodeTableauForm θ (Enumeration.equiv (SST ν))
      (writtenWeylFormProduct T ν (l.map fun a => ⟨a.1, a.2.1⟩)) = m.φ
    apply writtenWeylFormProduct_characterize hz pres size ν
    intro γ γ'
    rw [prod.φ, List.map_map, List.map_map]
    rfl
  have cmp : c.G = m.G := by
    change decodeTableauForm θ (Enumeration.equiv (SST ν))
      (writtenWeylFormProduct T ν (l.map fun a => ⟨a.1, a.2.2.1⟩)) = m.G
    apply writtenWeylFormProduct_characterize hz pres size ν
    intro γ γ'
    rw [prod.G, List.map_map, List.map_map]
    rfl
  have scale : c.s = m.s := by
    rw [prod.s, List.map_map]
    rfl
  have eq : c = m := by
    calc
      c = ⟨c.φ,c.G,c.s⟩ := rfl
      _ = ⟨m.φ,m.G,m.s⟩ := by rw [phi,cmp,scale]
      _ = m := rfl
  change (U.weylN ν).IsMajorized c ∧ c.logBound = _
  rw [eq]
  refine ⟨cert, ?_⟩
  simpa only [L, List.map_map, Function.comp_def] using bound

end PrimeFiltration.OneField
