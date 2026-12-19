import PrimeFiltration.SmoothTotientResidueSearch
import QL.Algo.Field.Order.Products

namespace PrimeFiltration

open Module NumberField QL

/-- The split ideal is generated over the integers by p and one corrected
vector for each integral basis element. This uses integral residues throughout. -/
theorem splitIdeal_span {p n : ℕ} [NeZero p] {A : Type} [CommRing A]
    (f : A →+* ZMod p) (b : Basis (Fin n) ℤ A) :
    (RingHom.ker f).restrictScalars ℤ = Submodule.span ℤ
      (insert (p : A) (Set.range fun i => b i - ((f (b i)).val : A))) := by
  classical
  let s := insert (p : A) (Set.range fun i => b i - ((f (b i)).val : A))
  apply le_antisymm
  · intro x hx
    have zero : f x = 0 := hx
    let t : ℤ := ∑ i, b.repr x i * ((f (b i)).val : ℤ)
    have forResidue : (t : ZMod p) = 0 := by
      rw [← zero, ← b.sum_repr x, map_sum]
      simp [t, zsmul_eq_mul]
    have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd t p).mp forResidue
    obtain ⟨d, hd⟩ := dvd
    have pMem : (p : A) ∈ Submodule.span ℤ s := Submodule.subset_span (Set.mem_insert _ _)
    have tMem : (t : A) ∈ Submodule.span ℤ s := by
      rw [hd, Int.cast_mul, Int.cast_natCast, mul_comm, ← zsmul_eq_mul]
      exact Submodule.smul_mem _ d pMem
    have correction : ∑ i, b.repr x i • (b i - ((f (b i)).val : A)) ∈ Submodule.span ℤ s :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    have identity : ∑ i, b.repr x i • (b i - ((f (b i)).val : A)) + (t : A) = x := by
      simp [smul_sub, Finset.sum_sub_distrib, t, zsmul_eq_mul]
      simpa only [zsmul_eq_mul] using b.sum_repr x
    exact identity ▸ Submodule.add_mem _ correction tMem
  · apply Submodule.span_le.mpr
    rintro y (rfl | ⟨i, rfl⟩)
    · change f (p : A) = 0
      simp
    · change f _ = 0
      simp

/-- Products with the input lattice basis generate the full modified carrier.
The input vectors can have fractional field coordinates. -/
theorem splitIdeal_smul_span {p n N : ℕ} [NeZero p] {A V : Type}
    [CommRing A] [AddCommGroup V] [Module A V]
    (f : A →+* ZMod p) (b : Basis (Fin n) ℤ A) (U : Submodule A V)
    (c : Basis (Fin N) ℤ (U.restrictScalars ℤ)) :
    let g : Option (Fin n) → A := fun j => j.elim (p : A) (fun i => b i - ((f (b i)).val : A))
    Submodule.span ℤ (Set.range fun j : Option (Fin n) × Fin N => g j.1 • (c j.2 : V)) =
      (RingHom.ker f • U).restrictScalars ℤ := by
  intro g
  apply span_smul_eq (O := A) (A := A) (I := RingHom.ker f) (X := U) (u := g) (v := fun j => (c j : V))
  · rw [splitIdeal_span f b]
    congr 1
    ext y
    constructor
    · rintro ⟨_ | j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j,rfl⟩
    · rintro (rfl | ⟨j,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some j,rfl⟩
  · apply span_eq_of_span_int
    have h := congrArg (Submodule.map (U.restrictScalars ℤ).subtype) c.span_eq
    simpa only [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype,
      Function.comp_def, Submodule.subtype_apply] using h

/-- In an arbitrary integral basis, the prime generator and corrected basis
generators require only the coordinates of one and the residues of the basis. -/
def splitIdealRows {n : ℕ} (p : ℕ) (unit : Fin n → ℤ) (res : Fin n → ℕ) :
    (Fin n → ℤ) × (Fin n → Fin n → ℤ) :=
  (fun j => (p : ℤ) * unit j, fun i j => (if j = i then 1 else 0) - (res i : ℤ) * unit j)

set_option maxHeartbeats 1500000 in
theorem splitIdealRows_poly {Γ : Ctx} {n p : Γ.ι → ℕ} {unit : ∀ i, Fin (n i) → ℤ}
    {res : ∀ i, Fin (n i) → ℕ} (hp : Poly Γ p) (hu : Poly Γ unit) (hr : Poly Γ res) :
    Poly Γ fun i => splitIdealRows (p i) (unit i) (res i) := by
  let e := hu.enum_of_fun
  apply Poly.mk
  · apply Poly.lam e
    exact hp.weaken.int_natCast.int_mul (hu.weaken.app Poly.var)
  · apply Poly.lam e
    apply Poly.lam e.weaken
    let Δ := Γ.all fun i => Fin (n i)
    let Ω := Δ.all fun i => Fin (n i.1)
    have j : Poly Ω (fun v => v.2.1) := Poly.var
    have i : Poly Δ (fun v => v.2.1) := Poly.var
    have coeff : Poly Δ (fun v => (res v.1 v.2.1 : ℤ)) := (hr.weaken.app i).int_natCast
    have unitCoord : Poly Ω (fun v => unit v.1.1 v.2.1) := hu.weaken.weaken.app j
    exact (Poly.ite' (j.eq i.weaken) (QL.Poly.const (1 : ℤ)) (QL.Poly.const 0)).int_sub
      (coeff.weaken.int_mul unitCoord)

theorem splitIdealRows_correct {p n : ℕ} [NeZero p] {A : Type} [CommRing A]
    (f : A →+* ZMod p) (b : Basis (Fin n) ℤ A) :
    let rows := splitIdealRows p (b.equivFun 1) fun i => (f (b i)).val
    b.equivFun.symm rows.1 = (p : A) ∧
      ∀ i, b.equivFun.symm (rows.2 i) = b i - ((f (b i)).val : A) := by
  intro rows
  have nat (a : ℕ) : b.equivFun (a : A) = (a : ℤ) • b.equivFun 1 := by
    rw [← map_smul]
    simp
  constructor
  · apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply, nat]
    rfl
  · intro i
    apply b.equivFun.injective
    rw [LinearEquiv.apply_symm_apply, map_sub, nat]
    ext j
    change (if j = i then (1 : ℤ) else 0) - _ = b.equivFun (b i) j - _
    rw [b.equivFun_self]
    by_cases h : i = j <;> simp [h, eq_comm, Pi.smul_apply]

end PrimeFiltration
