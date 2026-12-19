import PrimeFiltration.PeriodModifications
import QL.Data.Index.Choices

namespace PrimeFiltration.OneField

open QL QL.P01 Matrix Module NumberField

attribute [local instance] enumZMod

/-- Enumerating the full square matrices includes representatives of all
proper subspaces. Its cost in a fixed lattice rank is governed by p^(δ²). -/
noncomputable def periodModificationMatrices (p δ : ℕ) [NeZero p] : List (Matrix (Fin δ) (Fin δ) (ZMod p)) :=
  (Enumeration.list : List (Fin δ → Fin δ → ZMod p))

theorem periodModificationMatrices_mem {p δ : ℕ} [NeZero p]
    (M : Matrix (Fin δ) (Fin δ) (ZMod p)) : M ∈ periodModificationMatrices p δ :=
  Enumeration.complete (show Fin δ → Fin δ → ZMod p from M)

theorem periodModificationMatrices_length (p δ : ℕ) [NeZero p] :
    (periodModificationMatrices p δ).length = p ^ (δ * δ) := by
  change Enumeration.card (Fin δ → Fin δ → ZMod p) = _
  rw [Enumeration.card_eq, ← Nat.card_eq_fintype_card]
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_zmod, pow_mul]

theorem periodModificationMatrices_poly {Γ : Ctx} {p δ : Γ.ι → ℕ}
    [∀ i, NeZero (p i)] (hp : PolyU Γ p) (hδ : PolyU Γ δ)
    (room : PBd Γ fun i => p i ^ (δ i * δ i)) :
    Poly Γ fun i => periodModificationMatrices (p i) (δ i) := by
  let en := PolyEnum.fin hδ
  have subroom : PBd Γ fun i => p i ^ δ i := (hp.bd.add room).of_le fun i => by
    by_cases d : δ i = 0
    · simp [d]
    · have q : 0 < p i := Nat.pos_of_ne_zero (NeZero.ne (p i))
      exact (Nat.pow_le_pow_right q (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero d))).trans
        (Nat.le_add_left _ _)
  have rows : PolyEnum Γ fun i => Fin (δ i) → ZMod (p i) :=
    en.pi (polyEnum_zmod (Γ := Γ.all fun i => Fin (δ i)) hp.weaken) (subroom.of_le fun i => by
      rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod])
  let E := Γ.all fun i => Fin (δ i)
  have row : PolyEnum E fun u => Fin (δ u.1) → ZMod (p u.1) := rows.weaken
  exact en.pi row (room.of_le fun i => by
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_zmod,pow_mul])

end PrimeFiltration.OneField
