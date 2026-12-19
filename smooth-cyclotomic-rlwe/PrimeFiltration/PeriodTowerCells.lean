import PrimeFiltration.PeriodTowerFields
import QL.Data.Number.Fin
import QL.Data.Sets.Finset
import QL.Data.Index.List
import QL.Data.Ring.Sum

namespace PrimeFiltration.OneField

open QL Finset

/-- Written modular powers giving the subgroup for one tower degree. -/
def periodPowerExponents (p d : ℕ) : Finset ℕ :=
  ((Finset.range p).erase 0).image (fun a => a^d % p)

/-- The coset at a written nonzero residue. -/
def periodPowerCell (p d a : ℕ) : Finset ℕ :=
  (periodPowerExponents p d).image (fun b => (a*b) % p)

/-- Each coset is represented by its smallest exponent. -/
def periodTowerRepresentatives (p d : ℕ) : Finset ℕ :=
  ((Finset.range p).erase 0).filter (fun a => ∀ b ∈ periodPowerCell p d a, a ≤ b)

/-- The precisely ordered exponent cells supplied to a recursive call. -/
def periodTowerCells (p d : ℕ) : List (List ℕ) :=
  ((periodTowerRepresentatives p d).sort (· ≤ ·)).map fun a => (periodPowerCell p d a).sort (· ≤ ·)

theorem periodPowerExponents_poly {Γ : Ctx} {p d : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hd : PolyU Γ d) :
    Poly Γ fun i => periodPowerExponents (p i) (d i) := by
  unfold periodPowerExponents
  exact ((Poly.finset_range hp).finset_erase (Poly.const (0 : ℕ))).finset_image
    ((Poly.var.nat_pow hd.weaken).nat_mod hp.toPoly.weaken)

theorem periodPowerCell_poly {Γ : Ctx} {p d a : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hd : PolyU Γ d) (ha : Poly Γ a) :
    Poly Γ fun i => periodPowerCell (p i) (d i) (a i) := by
  unfold periodPowerCell
  exact (periodPowerExponents_poly hp hd).finset_image
    ((ha.weaken.nat_mul Poly.var).nat_mod hp.toPoly.weaken)

set_option maxHeartbeats 1000000 in
theorem periodTowerRepresentatives_poly {Γ : Ctx} {p d : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hd : PolyU Γ d) :
    Poly Γ fun i => periodTowerRepresentatives (p i) (d i) := by
  let U i := (Finset.range (p i)).erase 0
  let D := Γ.ext (fun _ => ℕ) fun i a => a ∈ U i
  let C (q : D.ι) := periodPowerCell (p q.1) (d q.1) q.2.1
  let Q := D.ext (fun _ => ℕ) fun q b => b ∈ C q
  have enumerated : Poly Γ U := (Poly.finset_range hp).finset_erase (Poly.const (0 : ℕ))
  have elem : Poly D fun q => q.2.1 := Poly.var
  have cell : Poly D C := periodPowerCell_poly hp.weaken hd.weaken elem
  have comparison : Poly Q fun q => q.1.2.1 ≤ q.2.1 :=
    Poly.nat_le (Γ := Q) elem.weaken Poly.var
  have test : Poly D fun q => ∀ b ∈ C q, q.2.1 ≤ b :=
    Poly.finset_forall (s := C) (P := fun i j => i.2.1 ≤ j) cell comparison
  exact Poly.finset_filter (s := U) (P := fun i a => ∀ b ∈ periodPowerCell (p i) (d i) a, a ≤ b)
    enumerated test

theorem periodTowerCells_poly {Γ : Ctx} {p d : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hd : PolyU Γ d) :
    Poly Γ fun i => periodTowerCells (p i) (d i) := by
  have sort {Δ : Ctx} {S : Δ.ι → Finset ℕ} (hS : Poly Δ S) :
      Poly Δ fun i => (S i).sort (· ≤ ·) := by
    have compare : Poly (Δ.all fun _ => ℕ × ℕ) fun i => i.2.1.1 ≤ i.2.1.2 :=
      Poly.var.fst.nat_le Poly.var.snd
    exact hS.finset_sort compare
  exact (sort (periodTowerRepresentatives_poly hp hd)).list_map
    (sort (periodPowerCell_poly hp.weaken hd.weaken Poly.var))

end PrimeFiltration.OneField
