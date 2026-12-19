import PrimeFiltration.PrimePowerTarget
import PrimeFiltration.PrimePowerTrace
import PrimeFiltration.PeriodMatrixArithmetic

namespace PrimeFiltration

open QL Module Matrix NumberField

/-- Compute the trace of a power by two exact residue tests. -/
def primePowerTraceQ (m r v : ℕ) : ℚ :=
  (if v % m = 0 then (m : ℚ) else 0) - (if v % r = 0 then (r : ℚ) else 0)

def primePowerPairQ (m r : ℕ) (s t : Finset ℕ) : ℚ :=
  ∑ y ∈ t, ∑ x ∈ s, primePowerTraceQ m r (x + y)

def primePowerTripleQ (m r : ℕ) (s t u : Finset ℕ) : ℚ :=
  ∑ z ∈ u, ∑ y ∈ t, ∑ x ∈ s, primePowerTraceQ m r (x + y + z)

/-- Recover multiplication by solving the trace Gram system over the
rationals. It suffices to use full-field traces in both sides. -/
noncomputable def primePowerMultiplicationTable {n : ℕ} (m r : ℕ)
    (cells : Fin n → Finset ℕ) : Fin n → Fin n → Fin n → ℚ :=
  fun i j k =>
    let G : Matrix (Fin n) (Fin n) ℚ :=
      fun x y => primePowerPairQ m r (cells x) (cells y)
    (G⁻¹ *ᵥ fun x => primePowerTripleQ m r (cells j) (cells k) (cells x)) i

private theorem primePowerTraceQ_poly {Γ : Ctx} {m r v : Γ.ι → ℕ}
    (hm : Poly Γ m) (hr : Poly Γ r) (hv : Poly Γ v) :
    Poly Γ fun i => primePowerTraceQ (m i) (r i) (v i) := by
  unfold primePowerTraceQ
  poly

private theorem primePowerPairQ_poly {Γ : Ctx} {m r : Γ.ι → ℕ}
    {s t : Γ.ι → Finset ℕ} (hm : Poly Γ m) (hr : Poly Γ r)
    (hs : Poly Γ s) (ht : Poly Γ t) :
    Poly Γ fun i => primePowerPairQ (m i) (r i) (s i) (t i) := by
  unfold primePowerPairQ
  apply Poly.finset_sum (Poly.const (1 : ℚ)) ht
  apply Poly.finset_sum (Poly.const (1 : ℚ)) hs.weaken
  apply primePowerTraceQ_poly hm.weaken.weaken hr.weaken.weaken
  poly

private theorem primePowerTripleQ_poly {Γ : Ctx} {m r : Γ.ι → ℕ}
    {s t u : Γ.ι → Finset ℕ} (hm : Poly Γ m) (hr : Poly Γ r)
    (hs : Poly Γ s) (ht : Poly Γ t) (hu : Poly Γ u) :
    Poly Γ fun i => primePowerTripleQ (m i) (r i) (s i) (t i) (u i) := by
  unfold primePowerTripleQ
  apply Poly.finset_sum (Poly.const (1 : ℚ)) hu
  apply Poly.finset_sum (Poly.const (1 : ℚ)) ht.weaken
  apply Poly.finset_sum (Poly.const (1 : ℚ)) hs.weaken.weaken
  apply primePowerTraceQ_poly hm.weaken.weaken.weaken hr.weaken.weaken.weaken
  poly

/-- The full table is obtainable by polynomial written computation. -/
theorem primePowerMultiplicationTable_poly {Γ : Ctx} {m r n : Γ.ι → ℕ}
    {cells : ∀ i, Fin (n i) → Finset ℕ} (hm : Poly Γ m) (hr : Poly Γ r)
    (hc : Poly Γ cells) :
    Poly Γ fun i => primePowerMultiplicationTable (m i) (r i) (cells i) := by
  let en := hc.enum_of_fun
  have G : Poly Γ fun i => (fun x y => primePowerPairQ (m i) (r i) (cells i x) (cells i y) :
      Matrix (Fin (n i)) (Fin (n i)) ℚ) := by
    apply Poly.lam en
    apply Poly.lam en.weaken
    exact primePowerPairQ_poly hm.weaken.weaken hr.weaken.weaken
      (hc.weaken.weaken.app (Poly.var.weaken)) (hc.weaken.weaken.app Poly.var)
  apply Poly.lam en
  apply Poly.lam en.weaken
  apply Poly.lam en.weaken.weaken
  let Δ₁ := Γ.all fun i => Fin (n i)
  let Δ₂ := Δ₁.all fun i => Fin (n i.1)
  let Δ₃ := Δ₂.all fun i => Fin (n i.1.1)
  have c : Poly Δ₃ fun i => cells i.1.1.1 := hc.weaken.weaken.weaken
  have j : Poly Δ₃ (fun i => i.1.2.1) := Poly.var.weaken
  have k : Poly Δ₃ (fun i => i.2.1) := Poly.var
  have pos : Poly Δ₃ (fun i => i.1.1.2.1) := Poly.var.weaken.weaken
  have rhs : Poly Δ₃ (fun i x => primePowerTripleQ (m i.1.1.1) (r i.1.1.1)
      (cells i.1.1.1 i.1.2.1) (cells i.1.1.1 i.2.1) (cells i.1.1.1 x)) := by
    apply Poly.lam en.weaken.weaken.weaken
    exact primePowerTripleQ_poly hm.weaken.weaken.weaken.weaken hr.weaken.weaken.weaken.weaken
      (c.weaken.app j.weaken) (c.weaken.app k.weaken) (c.weaken.app Poly.var)
  exact (Poly.mulVec (Poly.const (1 : ℚ)) G.matrix_inv.weaken.weaken.weaken rhs).app pos

variable {p a n : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p ^ (a + 1)} ℚ K] {ζ : K}

private theorem primePowerPairQ_eq (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (s t : Finset (ZMod (p ^ (a + 1)))) :
    primePowerPairQ (p ^ (a + 1)) (p ^ a) (s.image ZMod.val) (t.image ZMod.val) =
      Algebra.trace ℚ K (period ζ s * period ζ t) := by
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  unfold primePowerPairQ
  rw [Finset.sum_image (fun _ _ _ _ h => ZMod.val_injective _ h)]
  simp only [Finset.sum_image (fun _ _ _ _ h => ZMod.val_injective _ h), period,
    Finset.sum_mul, Finset.mul_sum, ← pow_add, map_sum, primePower_trace_pow root,
    primePowerTraceQ, Nat.dvd_iff_mod_eq_zero, Nat.cast_pow]

private theorem primePowerTripleQ_eq (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (s t u : Finset (ZMod (p ^ (a + 1)))) :
    primePowerTripleQ (p ^ (a + 1)) (p ^ a) (s.image ZMod.val) (t.image ZMod.val) (u.image ZMod.val) =
      Algebra.trace ℚ K (period ζ s * period ζ t * period ζ u) := by
  let : NeZero (p ^ (a + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  unfold primePowerTripleQ
  rw [Finset.sum_image (fun _ _ _ _ h => ZMod.val_injective _ h)]
  simp only [Finset.sum_image (fun _ _ _ _ h => ZMod.val_injective _ h), period,
    Finset.sum_mul, Finset.mul_sum, ← pow_add, map_sum, primePower_trace_pow root,
    primePowerTraceQ, Nat.dvd_iff_mod_eq_zero, Nat.cast_pow]

/-- Every computed entry is the true multiplication structure constant
in the supplied period basis. -/
theorem primePowerMultiplicationTable_eq (root : IsPrimitiveRoot ζ (p ^ (a + 1)))
    (F : IntermediateField ℚ K) (θ : Basis (Fin n) ℚ F)
    (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells) (i j k : Fin n) :
    primePowerMultiplicationTable (p ^ (a + 1)) (p ^ a)
      (fun x => (cells x).image ZMod.val) i j k = θ.repr (θ j * θ k) i := by
  classical
  let m := p ^ (a + 1)
  let r := p ^ a
  let G : Matrix (Fin n) (Fin n) ℚ :=
    fun x y => primePowerPairQ m r ((cells x).image ZMod.val) ((cells y).image ZMod.val)
  let v : Fin n → ℚ := fun x =>
    primePowerTripleQ m r ((cells j).image ZMod.val) ((cells k).image ZMod.val) ((cells x).image ZMod.val)
  let D := Algebra.traceMatrix ℚ θ
  let h : ℚ := finrank F K
  have hne : h ≠ 0 := by
    dsimp [h]
    exact_mod_cast (finrank_pos (R := F) (M := K)).ne'
  have liftTrace (x : F) : Algebra.trace ℚ K (x : K) =
      h * Algebra.trace ℚ F x := by
    rw [← IntermediateField.algebraMap_apply, ← Algebra.trace_trace (S := F) (T := K),
      Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  have hG : G = h • D := by
    ext x y
    change primePowerPairQ m r _ _ = _
    rw [primePowerPairQ_eq root, ← pres.1 x, ← pres.1 y]
    change Algebra.trace ℚ K ((θ x * θ y : F) : K) = h * Algebra.traceMatrix ℚ θ x y
    rw [liftTrace, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  have hv : v = G *ᵥ θ.equivFun (θ j * θ k) := by
    rw [hG, Matrix.smul_mulVec, Algebra.traceMatrix_of_basis_mulVec]
    funext x
    change primePowerTripleQ m r _ _ _ = _
    rw [primePowerTripleQ_eq root, ← pres.1 j, ← pres.1 k, ← pres.1 x]
    exact liftTrace (θ j * θ k * θ x)
  have unit : IsUnit G.det := by
    rw [hG, Matrix.det_smul]
    apply IsUnit.mul ((isUnit_iff_ne_zero.2 hne).pow _)
    exact Algebra.discr_isUnit_of_basis ℚ θ
  change (G⁻¹ *ᵥ v) i = _
  rw [hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ unit, Matrix.one_mulVec]
  rfl

/-- Cross-pairing via the full-field trace computes inclusion of
written period coordinates for any two nested intermediate fields. -/
noncomputable def primePowerInclusionMatrix {u v : ℕ} (m r : ℕ)
    (small : Fin u → Finset ℕ) (large : Fin v → Finset ℕ) : Matrix (Fin v) (Fin u) ℚ :=
  let G : Matrix (Fin v) (Fin v) ℚ := fun i j => primePowerPairQ m r (large i) (large j)
  let C : Matrix (Fin v) (Fin u) ℚ := fun i j => primePowerPairQ m r (large i) (small j)
  G⁻¹ * C

theorem primePowerInclusionMatrix_poly {Γ : Ctx} {m r u v : Γ.ι → ℕ}
    {small : ∀ i, Fin (u i) → Finset ℕ} {large : ∀ i, Fin (v i) → Finset ℕ}
    (hm : Poly Γ m) (hr : Poly Γ r) (hs : Poly Γ small) (hl : Poly Γ large) :
    Poly Γ (fun i => primePowerInclusionMatrix (m i) (r i) (small i) (large i)) := by
  let eu := hs.enum_of_fun
  let ev := hl.enum_of_fun
  have G : Poly Γ (fun i => (fun j k => primePowerPairQ (m i) (r i) (large i j) (large i k) :
      Matrix (Fin (v i)) (Fin (v i)) ℚ)) := by
    apply Poly.lam ev
    apply Poly.lam ev.weaken
    exact primePowerPairQ_poly hm.weaken.weaken hr.weaken.weaken
      (hl.weaken.weaken.app Poly.var.weaken) (hl.weaken.weaken.app Poly.var)
  have C : Poly Γ (fun i => (fun j k => primePowerPairQ (m i) (r i) (large i j) (small i k) :
      Matrix (Fin (v i)) (Fin (u i)) ℚ)) := by
    apply Poly.lam ev
    apply Poly.lam eu.weaken
    exact primePowerPairQ_poly hm.weaken.weaken hr.weaken.weaken
      (hl.weaken.weaken.app Poly.var.weaken) (hs.weaken.weaken.app Poly.var)
  exact Poly.matrix_mul (Poly.const (1 : ℚ)) eu G.matrix_inv C

theorem primePowerInclusionMatrix_eq {u v : ℕ}
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) {F L : IntermediateField ℚ K} (incl : F ≤ L)
    (θ : Basis (Fin u) ℚ F) (β : Basis (Fin v) ℚ L)
    (A : Fin u → Finset (ZMod (p ^ (a + 1)))) (B : Fin v → Finset (ZMod (p ^ (a + 1))))
    (pF : IsPrimePowerPeriodPresentation ζ F θ A)
    (pL : IsPrimePowerPeriodPresentation ζ L β B) :
    primePowerInclusionMatrix (p ^ (a + 1)) (p ^ a)
      (fun j => (A j).image ZMod.val) (fun i => (B i).image ZMod.val) =
    LinearMap.toMatrix θ β (IntermediateField.inclusion incl).toLinearMap := by
  classical
  let m := p ^ (a + 1)
  let r := p ^ a
  let G : Matrix (Fin v) (Fin v) ℚ := fun i j =>
    primePowerPairQ m r ((B i).image ZMod.val) ((B j).image ZMod.val)
  let C : Matrix (Fin v) (Fin u) ℚ := fun i j =>
    primePowerPairQ m r ((B i).image ZMod.val) ((A j).image ZMod.val)
  let E := LinearMap.toMatrix θ β (IntermediateField.inclusion incl).toLinearMap
  let D := Algebra.traceMatrix ℚ β
  let h : ℚ := finrank L K
  have hn : h ≠ 0 := by
    dsimp [h]
    exact_mod_cast (Module.finrank_pos (R := L) (M := K)).ne'
  have upTrace (x : L) : Algebra.trace ℚ K (x : K) = h * Algebra.trace ℚ L x := by
    rw [← IntermediateField.algebraMap_apply, ← Algebra.trace_trace (S := L) (T := K),
      Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  have hG : G = h • D := by
    ext i j
    change primePowerPairQ m r _ _ = _
    rw [primePowerPairQ_eq root, ← pL.1 i, ← pL.1 j]
    change Algebra.trace ℚ K ((β i * β j : L) : K) = h * Algebra.traceMatrix ℚ β i j
    rw [upTrace, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  have cross : C = G * E := by
    apply Matrix.ext
    intro i j
    have column : E.col j = β.equivFun (IntermediateField.inclusion incl (θ j)) := by
      funext k
      exact LinearMap.toMatrix_apply θ β _ k j
    change C i j = (G *ᵥ E.col j) i
    rw [column, hG, Matrix.smul_mulVec, Algebra.traceMatrix_of_basis_mulVec]
    change primePowerPairQ m r _ _ =
      h * Algebra.trace ℚ L ((IntermediateField.inclusion incl (θ j)) * β i)
    rw [primePowerPairQ_eq root, ← pL.1 i, ← pF.1 j, ← upTrace]
    exact congrArg (Algebra.trace ℚ K) (mul_comm _ _)
  have unit : IsUnit G.det := by
    rw [hG, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hn).pow _).mul (Algebra.discr_isUnit_of_basis ℚ β)
  change G⁻¹ * C = E
  rw [cross, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ unit, Matrix.one_mul]

set_option maxHeartbeats 1800000 in
/-- The reverse cross-pairing solves for the normalized trace projection.
The projected element has the same full-field pairing with every
element of the smaller field. -/
theorem primePowerProjection_trace {u v : ℕ}
    (root : IsPrimitiveRoot ζ (p ^ (a + 1))) {F L : IntermediateField ℚ K}
    (θ : Basis (Fin u) ℚ F) (β : Basis (Fin v) ℚ L)
    (A : Fin u → Finset (ZMod (p ^ (a + 1)))) (B : Fin v → Finset (ZMod (p ^ (a + 1))))
    (pF : IsPrimePowerPeriodPresentation ζ F θ A)
    (pL : IsPrimePowerPeriodPresentation ζ L β B) (w : L) (z : F) :
    let P := primePowerInclusionMatrix (p ^ (a + 1)) (p ^ a)
      (fun j => (B j).image ZMod.val) (fun i => (A i).image ZMod.val)
    let y := θ.equivFun.symm (P *ᵥ β.equivFun w)
    Algebra.trace ℚ K ((z : K) * (y : K)) = Algebra.trace ℚ K ((z : K) * (w : K)) := by
  classical
  intro P y
  let m := p ^ (a + 1)
  let r := p ^ a
  let G : Matrix (Fin u) (Fin u) ℚ := fun i j =>
    primePowerPairQ m r ((A i).image ZMod.val) ((A j).image ZMod.val)
  let C : Matrix (Fin u) (Fin v) ℚ := fun i j =>
    primePowerPairQ m r ((A i).image ZMod.val) ((B j).image ZMod.val)
  let D := Algebra.traceMatrix ℚ θ
  let h : ℚ := finrank F K
  have hn : h ≠ 0 := by
    dsimp [h]
    exact_mod_cast (Module.finrank_pos (R := F) (M := K)).ne'
  have upTrace (x : F) : Algebra.trace ℚ K (x : K) = h * Algebra.trace ℚ F x := by
    rw [← IntermediateField.algebraMap_apply, ← Algebra.trace_trace (S := F) (T := K),
      Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
  have hG : G = h • D := by
    ext i j
    change primePowerPairQ m r _ _ = _
    rw [primePowerPairQ_eq root, ← pF.1 i, ← pF.1 j]
    change Algebra.trace ℚ K ((θ i * θ j : F) : K) = h * Algebra.traceMatrix ℚ θ i j
    rw [upTrace, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  have unit : IsUnit G.det := by
    rw [hG, Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hn).pow _).mul (Algebra.discr_isUnit_of_basis ℚ θ)
  have GP : G * P = C := by
    change G * (G⁻¹ * C) = C
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ unit, Matrix.one_mul]
  have vec : G *ᵥ θ.equivFun y = C *ᵥ β.equivFun w := by
    dsimp only [y]
    rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, GP]
  have pair (i : Fin u) :
      Algebra.trace ℚ K ((θ i : K) * (y : K)) =
        Algebra.trace ℚ K ((θ i : K) * (w : K)) := by
    have entry := congrFun vec i
    rw [hG, Matrix.smul_mulVec, Algebra.traceMatrix_of_basis_mulVec] at entry
    change Algebra.trace ℚ K ((θ i * y : F) : K) = _
    rw [mul_comm, upTrace]
    change h * Algebra.trace ℚ F (y * θ i) = _
    rw [show h * Algebra.trace ℚ F (y * θ i) = (C *ᵥ β.equivFun w) i from entry]
    have expansion : (w : K) = ∑ j, β.repr w j • (β j : K) := by
      calc
        _ = L.val (∑ j, β.repr w j • β j) := congrArg L.val (β.sum_repr w).symm
        _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl (fun j _ => L.val.toLinearMap.map_smul _ _)
    rw [expansion]
    change (C *ᵥ β.equivFun w) i =
      Algebra.trace ℚ K ((θ i : K) * (∑ j, β.repr w j • (β j : K)))
    rw [Finset.mul_sum, map_sum, Matrix.mulVec_apply, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    change primePowerPairQ m r _ _ * β.repr w j = _
    rw [primePowerPairQ_eq root, ← pF.1 i, ← pL.1 j, mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have expansion : (z : K) = ∑ j, θ.repr z j • (θ j : K) := by
    calc
      _ = F.val (∑ j, θ.repr z j • θ j) := congrArg F.val (θ.sum_repr z).symm
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun j _ => F.val.toLinearMap.map_smul _ _)
  rw [expansion]
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, pair]

end PrimeFiltration
