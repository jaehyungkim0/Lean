import PrimeFiltration.PeriodWeylMajorantNormalize
import QL.P01.Approx.Rules

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Shape QL.Approx

/-- A single factor on the requested shape already has its product coordinates. -/
noncomputable def periodShapeProduct {n δ : ℕ} (table : Fin n → Fin n → Fin n → ℚ)
    (ν : Shape δ) (l : List (WrittenWeylMajorant n δ)) :
    WrittenNormalizedMajorant n (writtenShapeRank ν) :=
  match l with
  | [a] => if h : a.1 = ν then
      cast (congrArg (fun sh => WrittenNormalizedMajorant n (writtenShapeRank sh)) h) a.2
    else writtenWeylMajorantProduct table ν l
  | _ => writtenWeylMajorantProduct table ν l

@[simp] theorem periodShapeProduct_singleton {n δ : ℕ} (table : Fin n → Fin n → Fin n → ℚ)
    (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    periodShapeProduct table ν [⟨ν,m⟩] = m := by
  simp [periodShapeProduct]

/-- The period-coordinate forms and computations used by the generic
two-stage scheduler. The polygon and its bound are supplied independently
of the representation of a Weyl form. -/
@[reducible] noncomputable def periodShapeKit {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (Sub : Type) (rank : Sub → ℕ)
    (polygon : List Sub → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) : Kit δ where
  Form ν := WrittenNormalizedMajorant n (writtenShapeRank ν)
  Sub := Sub
  rank := rank
  Ix ν := Path ν ν
  lam _ a := a.shape
  blank _ := (0,0,0)
  unit := writtenWeylMajorantProduct table 0 []
  prodText shape factors := Alg.step [] fun j => periodShapeProduct table (shape j) (factors j)
  normalText ν factors := Alg.step [] (writtenWeylNormalize p table x ν
    (periodShapeProduct table ν factors))
  polygonText W := Alg.step [] (polygon W)
  sum := bound
  shapes D := (Enumeration.list : List (upTo δ D)).map Subtype.val

noncomputable instance periodShapeKit_coded {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (Sub : Type) [Enc Sub] (rank : Sub → ℕ)
    (polygon : List Sub → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) :
    (periodShapeKit p table x Sub rank polygon bound).Coded where
  form ν := inferInstanceAs (Enc (WrittenNormalizedMajorant n (writtenShapeRank ν)))
  sub := inferInstanceAs (Enc Sub)
  ix ν := inferInstanceAs (Enc (Path ν ν))
  enum ν := inferInstanceAs (Enumeration (Path ν ν))

theorem periodShapeKit_product {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (S : Type) (rank : S → ℕ)
    (polygon : List S → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ)
    (ν : Shape δ) (l : List (WrittenWeylMajorant n δ)) :
    (periodShapeKit p table x S rank polygon bound).product ν l =
      periodShapeProduct table ν l := by
  unfold Kit.product
  let R := periodShapeKit p table x S rank polygon bound
  have plain : (R.prodText (S := noInterface) (fun _ : Unit => ν) (fun _ => l)).Plain
      (fun _ => periodShapeProduct table ν l) := .step
  exact congrFun (plain.value_eq _) ()

theorem periodShapeKit_normal {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (S : Type) (rank : S → ℕ)
    (polygon : List S → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ)
    (ν : Shape δ) (m : WrittenNormalizedMajorant n (writtenShapeRank ν)) :
    (periodShapeKit p table x S rank polygon bound).normal m =
      writtenWeylNormalize p table x ν m := by
  unfold Kit.normal
  have h : ((periodShapeKit p table x S rank polygon bound).normalText (S := noInterface) ν
      [⟨ν,m⟩]).Plain (writtenWeylNormalize p table x ν (periodShapeProduct table ν [⟨ν,m⟩])) :=
    Alg.Plain.step
  exact (h.value_eq _).trans (congrArg _ (periodShapeProduct_singleton table ν m))

instance periodShapeKit_plain {n δ : ℕ} (p : ℕ) (table : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n δ) (Sub : Type) (rank : Sub → ℕ)
    (polygon : List Sub → List (ℕ × ℚ)) (bound : List (ℕ × ℚ) → ℚ → ℕ → ℕ → ℚ) :
    (periodShapeKit p table x Sub rank polygon bound).Plain where
  normal {S ν l} _ := by
    rw [periodShapeKit_product, periodShapeKit_normal]
    exact Alg.Plain.step
  prod {S J _ _ ν l} shape := by
    simp only [periodShapeKit_product]
    exact Alg.Plain.step
  polygon S W := by
    unfold Kit.polygon
    exact Alg.Plain.step.congr (Alg.Plain.step.value_eq _).symm

end PrimeFiltration.OneField
