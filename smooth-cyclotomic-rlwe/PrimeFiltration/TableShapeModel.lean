import PrimeFiltration.TableImprovementNormalize
import PrimeFiltration.TableWrittenWeyl
import PrimeFiltration.TableWeylProduct
import PrimeFiltration.PrimePowerShapeModel

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Shape QL.Boot Matrix Module NumberField OneField

/-- Round the certified bound itself in addition to resetting the
comparison matrix. The old scale may be any positive written rational. -/
noncomputable def tableWeylDyadicNormalize {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    WrittenNormalizedMajorant n (writtenShapeRank ν) :=
  tableImprovementNormalize p table (tableWrittenWeylMetric table one x.2 ν (Enumeration.equiv (SST ν)))
    (periodDyadicAbove (4*m.2.2)) m

theorem tableWeylDyadicNormalize_poly {Γ : Ctx} {n δ p : Γ.ι → ℕ} {ν : ∀ i, Shape (δ i)}
    {table : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {m : ∀ i, WrittenNormalizedMajorant (n i) (writtenShapeRank (ν i))}
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hp : Poly Γ p) (frame : Flags Γ ν)
    (hT : Poly Γ table) (ho : Poly Γ one) (hx : Poly Γ x) (hm : Poly Γ m) :
    Poly Γ fun i => tableWeylDyadicNormalize (p i) (table i) (one i) (x i) (ν i) (m i) :=
  tableImprovementNormalize_poly hn frame.enum.enumCard hp
    (tableWrittenWeylMetric_poly hn hδ frame hT ho hx.snd) hT hm.fst hm.snd.fst hm.snd.snd
    (periodDyadicAbove_poly ((Poly.const 4).rat_mul hm.snd.snd))

/-- A single factor on the requested shape already has its product coordinates. -/
noncomputable def tableShapeProduct {n δ : ℕ} (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (ν : Shape δ) (l : List (WrittenWeylMajorant n δ)) :
    WrittenNormalizedMajorant n (writtenShapeRank ν) :=
  match l with
  | [a] => if h : a.1 = ν then
      cast (congrArg (fun sh => WrittenNormalizedMajorant n (writtenShapeRank sh)) h) a.2
    else tableWeylMajorantProduct table one ν l
  | _ => tableWeylMajorantProduct table one ν l

@[simp] theorem tableShapeProduct_singleton {n δ : ℕ} (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    tableShapeProduct table one ν [⟨ν,m⟩] = m := by
  simp [tableShapeProduct]

/-- The period-coordinate forms and computations used by the generic
two-stage scheduler. The polygon and its bound are supplied independently
of the representation of a Weyl form. -/
@[reducible] noncomputable def tableShapeKit {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (Sub : Type) (rank : Sub → ℕ)
    (polygon : List Sub → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) : Kit δ where
  Form ν := WrittenNormalizedMajorant n (writtenShapeRank ν)
  Sub := Sub
  rank := rank
  Ix ν := Path ν ν
  lam _ a := a.shape
  blank _ := (0,0,0)
  unit := tableWeylMajorantProduct table one 0 []
  prodText shape factors := Alg.step [] fun j => tableShapeProduct table one (shape j) (factors j)
  normalText ν factors := Alg.step [] (tableWeylDyadicNormalize p table one x ν
    (tableShapeProduct table one ν factors))
  polygonText W := Alg.step [] (polygon W)
  sum := bound
  shapes D := (Enumeration.list : List (upTo δ D)).map Subtype.val

noncomputable instance tableShapeKit_coded {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (Sub : Type) [Enc Sub] (rank : Sub → ℕ)
    (polygon : List Sub → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) :
    (tableShapeKit p table one x Sub rank polygon bound).Coded where
  form ν := inferInstanceAs (Enc (WrittenNormalizedMajorant n (writtenShapeRank ν)))
  sub := inferInstanceAs (Enc Sub)
  ix ν := inferInstanceAs (Enc (Path ν ν))
  enum ν := inferInstanceAs (Enumeration (Path ν ν))

theorem tableShapeKit_product {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (S : Type) (rank : S → ℕ)
    (polygon : List S → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ)
    (ν : Shape δ) (l : List (WrittenWeylMajorant n δ)) :
    (tableShapeKit p table one x S rank polygon bound).product ν l =
      tableShapeProduct table one ν l := by
  unfold Kit.product
  let R := tableShapeKit p table one x S rank polygon bound
  have plain : (R.prodText (S := noInterface) (fun _ : Unit => ν) (fun _ => l)).Plain
      (fun _ => tableShapeProduct table one ν l) := .step
  exact congrFun (plain.value_eq _) ()

theorem tableShapeKit_normal {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (S : Type) (rank : S → ℕ)
    (polygon : List S → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ)
    (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    (tableShapeKit p table one x S rank polygon bound).normal m =
      tableWeylDyadicNormalize p table one x ν m := by
  unfold Kit.normal
  have h : ((tableShapeKit p table one x S rank polygon bound).normalText (S := noInterface) ν
      [⟨ν,m⟩]).Plain (tableWeylDyadicNormalize p table one x ν (tableShapeProduct table one ν [⟨ν,m⟩])) :=
    Alg.Plain.step
  exact (h.value_eq _).trans (congrArg _ (tableShapeProduct_singleton table one ν m))

instance tableShapeKit_plain {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (x : WrittenLattice n δ) (Sub : Type) (rank : Sub → ℕ)
    (polygon : List Sub → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) :
    (tableShapeKit p table one x Sub rank polygon bound).Plain where
  normal {S ν l} _ := by
    rw [tableShapeKit_product, tableShapeKit_normal]
    exact Alg.Plain.step
  prod {S J _ _ ν l} shape := by
    simp only [tableShapeKit_product]
    exact Alg.Plain.step
  polygon S W := by
    unfold Kit.polygon
    exact Alg.Plain.step.congr (Alg.Plain.step.value_eq _).symm

variable {m₁ n δ : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {table : Fin n → Fin n → Fin n → ℚ}

set_option maxHeartbeats 1100000 in
theorem tableWeylDyadicNormalize_spec (rowBound : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (m₁ : ℝ))
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (x : WrittenLattice n δ) (U : LatData F (Fin δ)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν))
    (good : (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,m⟩).2) :
    let out := tableWeylDyadicNormalize m₁ table one x ν m
    let c := (decodeWeylMajorant θ ⟨ν,out⟩).2
    (U.weylN ν).IsMajorized c ∧ c.logBound ≤ (decodeWeylMajorant θ ⟨ν,m⟩).2.logBound + 3 := by
  let e := Enumeration.equiv (SST ν)
  let H := tableWrittenWeylMetric table one x.2 ν e
  have metric : decodeTableauForm θ e H = (U.weylN ν).T := by
    apply decodeTableauForm_of_matrix θ e
    have write := tableWrittenWeylMetric_eq hT one hOne x.2 ν e
    rw [primePowerLatDataMetric_eq x U hx v₀] at write
    exact write
  let s := m.2.2
  let s' := periodDyadicAbove (4*s)
  obtain ⟨lo,hi⟩ := periodDyadicAbove_bounds (mul_pos four_pos good.s_pos)
  refine ⟨tableImprovementNormalize_spec rowBound hT e (U.weylN ν)
    H m.1 m.2.1 metric s s' lo good, ?_⟩
  have spos : (0 : ℝ) < s := by exact_mod_cast good.s_pos
  have castlo : (4 : ℝ)*s ≤ (s' : ℝ) := by exact_mod_cast lo
  have casthi : (s' : ℝ) ≤ 8*s := by
    change s' < 2*(4*s) at hi
    exact_mod_cast (show s' ≤ 8*s by linarith)
  change Real.log (s' : ℝ) ≤ Real.log (s : ℝ) + 3
  have hlog : Real.log 8 ≤ 3 := by
    rw [show (8 : ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  calc
    _ ≤ Real.log (8*(s : ℝ)) := Real.log_le_log (by linarith) casthi
    _ = Real.log (s : ℝ) + Real.log 8 := by rw [Real.log_mul (by norm_num) spos.ne', add_comm]
    _ ≤ _ := by linarith

theorem tableShapeProduct_spec (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (ν : Shape δ) (l : List (WrittenWeylMajorant n δ))
    (shape : (l.map Sigma.fst).sum = ν)
    (good : ∀ a ∈ l, (U.weylN a.1).IsMajorized (decodeWeylMajorant θ a).2) :
    let w := tableShapeProduct table one ν l
    let c := (decodeWeylMajorant θ ⟨ν,w⟩).2
    (U.weylN ν).IsMajorized c ∧
      c.logBound = (l.map fun a => (decodeWeylMajorant θ a).2.logBound).sum := by
  cases l with
  | nil =>
    exact tableWeylMajorantProduct_spec hT one hOne U ν [] shape good
  | cons a l =>
    cases l with
    | nil =>
      have same : a.1 = ν := by simpa using shape
      clear shape
      subst ν
      rcases a with ⟨ν,m⟩
      intro w c
      have eq : w = m := tableShapeProduct_singleton table one ν m
      change (U.weylN ν).IsMajorized (decodeWeylMajorant θ ⟨ν,w⟩).2 ∧ _
      rw [eq]
      refine ⟨good ⟨ν,m⟩ (List.mem_singleton_self _), ?_⟩
      change (decodeWeylMajorant θ ⟨ν,w⟩).2.logBound = _
      rw [eq]
      simp
    | cons b l =>
      exact tableWeylMajorantProduct_spec hT one hOne U ν (a :: b :: l) shape good

set_option maxHeartbeats 1700000 in
/-- Supply the scheduler's adjoint and product semantics over the actual
period field. The numerical polygon and weight contracts are explicit. -/
noncomputable def tableShapeModel {C : Consts} {N : ℕ} {η : ℝ} (P : Setting C N δ η)
    (rowBound : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (m₁ : ℝ))
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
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
    Model (tableShapeKit m₁ table one x (WrittenSaturated θ U.lat) WrittenSaturated.rank polygon bound)
      P U.lat.degree := by
  let R := tableShapeKit m₁ table one x (WrittenSaturated θ U.lat) WrittenSaturated.rank polygon bound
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
    lb_unit := by simp [dec, R, tableShapeKit, tableWeylMajorantProduct, decodeWeylMajorant, MForm.logBound]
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
    rw [tableShapeKit_product]
    exact tableShapeProduct_spec hT one hOne U ν l shape good
  · intro ν c hc
    rw [tableShapeKit_normal]
    exact tableWeylDyadicNormalize_spec rowBound hT one hOne x U hx v₀ ν c hc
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

/-- The scheduler model for a prime-power period table and its dyadic reset. -/
noncomputable def tableComputedShapeModel [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
    {N : ℕ} {η : ℝ} {Θ : ℚ} (P : Setting Const.boot N δ η)
    (calibration : P.cQ = 22 * Real.log Θ)
    (rowBound : ∀ v : Place F, ∑ j, |v (θ j)| ≤ (m₁ : ℝ))
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (hT : IsMultiplicationTable θ table) (one : Fin n → ℚ) (hOne : θ.equivFun.symm one = 1)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :=
  tableShapeModel P rowBound hT one hOne U x hx v₀
    (fun W => writtenDegreeCorners table x.2 (W.map Subtype.val))
    (periodPolygonBound n N δ P.M Θ) (periodSchedulerWeight δ)
    (fun _ _ => periodSchedulerWeight_spec)
    (fun W a g m h₀ h₁ hg => by
      exact periodPolygonBound_near_of_table P calibration hT
        (writtenPeriodDiscriminant_eq_of_table hT B hB) x U hx W a g m h₀ h₁ hg)

end PrimeFiltration
