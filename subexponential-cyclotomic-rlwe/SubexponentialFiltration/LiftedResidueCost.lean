import SubexponentialFiltration.WrittenResidueInput
import SubexponentialFiltration.HenselRoot

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField

theorem liftRootDigit_poly {Γ : Ctx} {p e m a : Γ.ι → ℕ}
    (hp : PolyU Γ p) (he : PolyU Γ e) (hm : Poly Γ m) (ha : Poly Γ a)
    (pos : ∀ i, p i ≠ 0) :
    Poly Γ fun i => liftRootDigit (p i) (e i) (m i) (a i) := by
  unfold liftRootDigit
  apply (Poly.list_range hp).list_find?
  have power := hp.toPoly.nat_pow he
  have modulus := hp.toPoly.nat_pow (he.un_add (Poly.un_const 1))
  let Δ := Γ.ext (fun _ => ℕ) (fun i x => x ∈ List.range (p i))
  have index : Poly Δ (fun i => i.2.1) := Poly.var
  have arg := ha.weaken.nat_add (index.nat_mul power.weaken)
  have residue := arg.nat_pow_mod hm.weaken modulus.weaken (fun i => pow_ne_zero _ (pos i.1))
  exact (residue.eq (QL.Poly.const 1)).decide

set_option maxHeartbeats 1800000 in
theorem residueKernelRows_poly {Γ : Ctx} {n modulus : Γ.ι → ℕ}
    {unit : ∀ i, Fin (n i) → ℤ} {values : ∀ i, Fin (n i) → ℕ}
    (hn : PolyU Γ n) (hmod : Poly Γ modulus) (hu : Poly Γ unit) (hv : Poly Γ values) :
    Poly Γ fun i => residueKernelRows (modulus i) (unit i) (values i) := by
  let en := PolyEnum.fin hn
  let eu := PolyEnum.const (ι := Unit) (Γ := Γ)
  have case₁ : Poly (Γ.all fun i => Fin (n i)) (fun j =>
    Pi.single j.2.1 (1 : ℤ) - (values j.1 j.2.1 : ℤ) • unit j.1) := by
    let Δ := Γ.all fun i => Fin (n i)
    have index : Poly Δ (fun j => j.2.1) := Poly.var
    have single := Poly.pi_single en.weaken index (QL.Poly.const (1 : ℤ))
      (QL.Poly.const (Int.ofNat 0))
    have vs : Poly Δ (fun j => (values j.1 j.2.1 : ℤ)) := (hv.weaken.app index).int_natCast
    apply Poly.lam en.weaken
    exact (single.weaken.app Poly.var).int_sub
      (vs.weaken.int_mul (hu.weaken.weaken.app Poly.var))
  have case₂ : Poly (Γ.all fun _ => Unit) (fun j => (modulus j.1 : ℤ) • unit j.1) := by
    apply Poly.lam en.weaken
    exact hmod.weaken.weaken.int_natCast.int_mul (hu.weaken.weaken.app Poly.var)
  have right : Poly Γ (fun i => fun (_ : Unit) => (modulus i : ℤ) • unit i) :=
    Poly.lam eu case₂
  have left : Poly Γ (fun i => fun j : Fin (n i) =>
      Pi.single j (1 : ℤ) - (values i j : ℤ) • unit i) := Poly.lam en case₁
  exact (left.fun_sum_elim right).congr fun i => by
    funext j
    cases j <;> rfl

end SubexponentialFiltration
