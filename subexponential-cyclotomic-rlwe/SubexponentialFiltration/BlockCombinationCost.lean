import SubexponentialFiltration.ClassicalPlaneVector
import SubexponentialFiltration.BlockVectorSize
import PrimeFiltration.PeriodLatticeSamplerWrite

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix

/-- The translation of a block reply back to the plane coordinates is
polynomial in the original basis and the written reply length. -/
theorem classicalBlockCombine_poly {Γ : Ctx} {n D : Γ.ι → ℕ}
    {basis : ∀ i, Fin (D i) → Fin 2 → Fin (n i) → ℚ} {z : ∀ i, Fin (D i) → ℤ}
    (hn : PolyU Γ n) (hD : PolyU Γ D) (hb : Poly Γ basis) (hz : Poly Γ z) :
    Poly Γ fun i => ∑ j, z i j • basis i j := by
  let e₂ := PolyEnum.fin (Poly.un_const (Γ := Γ) 2)
  let en := PolyEnum.fin hn
  let eD := PolyEnum.fin hD
  let Δ := Γ.all fun _ => Fin 2
  let Ω := Δ.all fun i => Fin (n i.1)
  let Ξ := Ω.ext (fun i => Fin (D i.1.1)) (fun _ a => a ∈ Finset.univ)
  have a : Poly Ξ (fun i => i.2.1) := Poly.var
  have b : Poly Δ (fun i => i.2.1) := Poly.var
  have c : Poly Ω (fun i => i.2.1) := Poly.var
  let addend (i : Ω.ι) (j : Fin (D i.1.1)) : ℚ :=
    z i.1.1 j * basis i.1.1 j i.1.2.1 i.2.1
  have val : Poly Ξ (fun i => addend i.1 i.2.1) :=
    (hz.weaken.weaken.weaken.app a).rat_intCast.rat_mul
      (((hb.weaken.weaken.weaken.app a).app b.weaken.weaken).app c.weaken)
  apply Poly.lam e₂
  apply Poly.lam en.weaken
  exact (Poly.finset_sum (f := addend) (QL.Poly.const (1:ℚ))
    (Poly.finset_univ eD.weaken.weaken) val).congr fun i => by
      simp only [addend,Finset.sum_apply,Pi.mul_apply,Pi.intCast_apply,zsmul_eq_mul]

theorem classicalPlaneVector_poly {Γ : Ctx} {n D k : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {basis : ∀ i, Fin (D i) → Fin 2 → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hD : PolyU Γ D) (hk : PolyU Γ k) (hT : Poly Γ T) (hb : Poly Γ basis) (hG : Poly Γ G)
    (exp : PBd Γ fun i => 2^(k i+1)) (pd : ∀ i, (periodLatticeTrGram (T i) (basis i) (G i)).PosDef)
    (pos : ∀ i, 1 ≤ k i) :
    Poly Γ fun i => classicalPlaneVector (k i) (T i) (basis i) (G i) :=
  classicalBlockCombine_poly hn hD hb
    (gramBlockVector_poly hD hk exp (periodLatticeTrGram_poly hn (Poly.un_const 2) hD hT hb hG) pd pos)

theorem classicalPlaneVector_small {Γ : Ctx} {n D : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {basis : ∀ i, Fin (D i) → Fin 2 → Fin (n i) → ℚ}
    {G : ∀ i, Matrix (Fin 2) (Fin 2) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hD : PolyU Γ D) (hT : Poly Γ T) (hb : Poly Γ basis) (hG : Poly Γ G)
    (pos : ∀ i, 0 < D i) (pd : ∀ i, (periodLatticeTrGram (T i) (basis i) (G i)).PosDef) :
    Small Γ (fun i => Fin 2 → Fin (n i) → ℚ)
      (fun i v => ∃ k, v = classicalPlaneVector k (T i) (basis i) (G i)) := by
  let A (i : Γ.ι) := Fin (D i) → ℤ
  let Q (i : Γ.ι) := periodLatticeTrGram (T i) (basis i) (G i)
  let P (i : Γ.ι) (z : A i) := ∃ k, z = gramBlockVector k (Q i)
  let Δ := Γ.ext A P
  have reply : Small Γ A P := gramBlockVector_small hD
    (periodLatticeTrGram_poly hn (Poly.un_const 2) hD hT hb hG) pos pd
  let transform (i : Γ.ι) (z : A i) : Fin 2 → Fin (n i) → ℚ := ∑ j, z j • basis i j
  have written : Poly Δ (fun i => transform i.1 i.2.1) :=
    classicalBlockCombine_poly hn.weaken hD.weaken hb.weaken Poly.var
  refine (reply.image (f := transform) written).mono ?_
  rintro i _ ⟨k,rfl⟩
  exact ⟨gramBlockVector k (Q i),⟨k,rfl⟩,rfl⟩

end SubexponentialFiltration
