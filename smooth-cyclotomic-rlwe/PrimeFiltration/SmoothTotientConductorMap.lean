import PrimeFiltration.SmoothTotientPowerCoordinates
import PrimeFiltration.SmoothTotientHermitianExtension

namespace PrimeFiltration

open QL Module Matrix NumberField

/-- Re-express the source powers in the ambient power basis at the enlarged conductor. -/
noncomputable def conductorMatrix (M n d stride : ℕ) [NeZero M] : Matrix (Fin n) (Fin d) ℚ :=
  of fun i j => reducedPower M n (stride * j.val) i

theorem conductorMatrix_poly {Γ : Ctx} {M n d stride : Γ.ι → ℕ} [∀ i, NeZero (M i)]
    (hM : PolyU Γ M) (hn : PolyU Γ n) (hd : PolyU Γ d) (hs : Poly Γ stride) :
    Poly Γ fun i => conductorMatrix (M i) (n i) (d i) (stride i) := by
  apply Poly.lam (PolyEnum.fin hn)
  apply Poly.lam (PolyEnum.fin hd).weaken
  exact (reducedPower_poly hM.weaken.weaken hn.weaken.weaken
    (hs.weaken.weaken.nat_mul Poly.var.fin_val)).app Poly.var.weaken

/-- A specified primitive root is sent to a specified primitive root of the
same order. This fixes the embedding used by the numerical matrix. -/
theorem exists_cyclotomic_embed_root {m : ℕ} [NeZero m] {K L : Type}
    [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K] [Field L] [Algebra ℚ L]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) {z : L} (hz : IsPrimitiveRoot z m) :
    ∃ f : K →ₐ[ℚ] L, f ζ = z := by
  let irr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)
  have eq := (hζ.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans
    (hz.minpoly_eq_cyclotomic_of_irreducible irr)
  have h : Polynomial.aeval z (minpoly ℚ (hζ.powerBasis ℚ).gen) = 0 := by
    rw [hζ.powerBasis_gen ℚ, eq]
    exact minpoly.aeval ℚ _
  refine ⟨(hζ.powerBasis ℚ).lift z h, ?_⟩
  simpa only [IsPrimitiveRoot.powerBasis_gen] using (hζ.powerBasis ℚ).lift_gen z h

/-- Every entry of the caller's basis and Gram matrix is converted by the
same rational matrix, including in the Hermitian extension at lcm(m,4). -/
theorem conductorMatrix_spec {m M : ℕ} [NeZero m] [NeZero M] (div : m ∣ M)
    {K L : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L]
    {ζ : K} {ξ : L} (root : IsPrimitiveRoot ζ m) (top : IsPrimitiveRoot ξ M) :
    let b := root.powerBasis ℚ
    let c := top.powerBasis ℚ
    ∃ f : K →ₐ[ℚ] L, f ζ = ξ^(M/m) ∧ ∀ x : K,
      conductorMatrix M c.dim b.dim (M/m) *ᵥ b.basis.equivFun x = c.basis.equivFun (f x) := by
  let b := root.powerBasis ℚ
  let c := top.powerBasis ℚ
  obtain ⟨s, hs⟩ := div
  have pos : s ≠ 0 := fun h => NeZero.ne M (by simp [hs, h])
  have quot : M/m = s := by rw [hs, Nat.mul_div_cancel_left _ (NeZero.pos m)]
  have prim : IsPrimitiveRoot (ξ^s) m := by
    have h := top.pow_of_dvd pos (hs ▸ dvd_mul_left s m)
    simpa [hs, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero pos)] using h
  obtain ⟨f, hf⟩ := exists_cyclotomic_embed_root root prim
  refine ⟨f, quot ▸ hf, ?_⟩
  have pow (j : Fin c.dim) : c.basis j = ξ^j.val := by
    rw [c.basis_eq_pow, show c.gen = ξ from top.powerBasis_gen ℚ]
  have mat : conductorMatrix M c.dim b.dim (M/m) = LinearMap.toMatrix b.basis c.basis f.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change reducedPower M c.dim _ i = c.basis.repr (f (b.basis j)) i
    rw [b.basis_eq_pow, show b.gen = ζ from root.powerBasis_gen ℚ, map_pow, hf, ← pow_mul, quot,
      reducedPower_correct top c.basis pow]
    rfl
  intro x
  rw [mat]
  exact f.toLinearMap.toMatrix_mulVec_repr b.basis c.basis x

end PrimeFiltration
