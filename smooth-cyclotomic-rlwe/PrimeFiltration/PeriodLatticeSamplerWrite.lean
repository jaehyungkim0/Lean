import PrimeFiltration.PeriodLineSamplerWrite

namespace PrimeFiltration.OneField
open QL QL.P01 RankOne Matrix Module NumberField

/-- A normalized trace Gram matrix in an arbitrary written basis. -/
def periodLatticeTrGram {n r D : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (a : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    Matrix (Fin D) (Fin D) ℚ :=
  of fun j k => ∑ u, ∑ v, periodNormalizedTrace T
    (periodProduct T (E j u) (periodProduct T (a u v) (E k v)))

/-- Gaussian query over a written lattice with arbitrary rank. -/
def periodLatticeSampler {n r D : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (E : Fin D → Fin r → Fin n → ℚ) (a S : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (c : Fin r → Fin n → ℚ) (eighth : Bool) : QL.SamplingInstance :=
  ⟨D, of fun j k => ((p : ℚ)^2 * periodLatticeTrGram T E a j k).num,
    periodLatticeTrGram T E S,
    fun j => ∑ u, periodNormalizedTrace T (periodProduct T (c u) (E j u)), eighth⟩

theorem periodLatticeTrGram_poly {Γ : Ctx} {n r D : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {a : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hT : Poly Γ T)
    (hE : Poly Γ E) (ha : Poly Γ a) :
    Poly Γ fun i => periodLatticeTrGram (T i) (E i) (a i) := by
  let ed := PolyEnum.fin hD
  let er := PolyEnum.fin hr
  apply Poly.lam ed
  apply Poly.lam ed.weaken
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ er.weaken.weaken)
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ er.weaken.weaken.weaken)
  exact periodNormalizedTrace_poly hn.toPoly.weaken.weaken.weaken.weaken
    hT.weaken.weaken.weaken.weaken
    (periodProduct_poly hT.weaken.weaken.weaken.weaken
      ((hE.weaken.weaken.weaken.weaken.app Poly.var.weaken.weaken.weaken).app Poly.var.weaken)
      (periodProduct_poly hT.weaken.weaken.weaken.weaken
        ((ha.weaken.weaken.weaken.weaken.app Poly.var.weaken).app Poly.var)
        ((hE.weaken.weaken.weaken.weaken.app Poly.var.weaken.weaken).app Poly.var)))

theorem periodLatticeSampler_poly {Γ : Ctx} {n r D p : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    {a S : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {c : ∀ i, Fin (r i) → Fin (n i) → ℚ} {eighth : Γ.ι → Bool}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hp : Poly Γ p) (hT : Poly Γ T)
    (hE : Poly Γ E) (ha : Poly Γ a) (hS : Poly Γ S) (hc : Poly Γ c) (heighth : Poly Γ eighth) :
    Poly Γ fun i => periodLatticeSampler (p i) (T i) (E i) (a i) (S i) (c i) (eighth i) := by
  let ed := PolyEnum.fin hD
  have b : Poly Γ fun i => (of fun j k => ((p i : ℚ)^2 * periodLatticeTrGram (T i) (E i) (a i) j k).num :
      Matrix (Fin (D i)) (Fin (D i)) ℤ) := by
    apply Poly.lam ed
    apply Poly.lam ed.weaken
    exact ((hp.weaken.weaken.rat_natCast.rat_pow (Poly.un_const 2)).rat_mul
      (((periodLatticeTrGram_poly hn hr hD hT hE ha).weaken.weaken.app Poly.var.weaken).app Poly.var)).rat_num
  have center : Poly Γ fun i j => ∑ u, periodNormalizedTrace (T i)
      (periodProduct (T i) (c i u) (E i j u)) := by
    apply Poly.lam ed
    apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ (PolyEnum.fin hr).weaken)
    exact periodNormalizedTrace_poly hn.toPoly.weaken.weaken hT.weaken.weaken
      (periodProduct_poly hT.weaken.weaken (hc.weaken.weaken.app Poly.var)
        ((hE.weaken.weaken.app Poly.var.weaken).app Poly.var))
  exact Poly.samplingInstance b (periodLatticeTrGram_poly hn hr hD hT hE hS) center heighth

variable {p n r D : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

theorem periodLatticeTrGram_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K)
    (E : Fin D → Fin r → Fin n → ℚ) (a : Matrix (Fin r) (Fin r) (Fin n → ℚ)) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodLatticeTrGram T E a = trGram (a.map θ.equivFun.symm) (fun j u => θ.equivFun.symm (E j u)) := by
  ext j k
  simp only [periodLatticeTrGram, trGram, Matrix.of_apply, dotProduct, mulVec,
    Matrix.map_apply, Finset.mul_sum, map_sum, periodNormalizedTrace_eq hz pres size,
    decode_periodProduct hz pres size]

theorem periodLatticeSampler_eq (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (size : ∀ i, (A i).card = finrank F K) (E : Fin D → Fin r → Fin n → ℚ)
    (a S : Matrix (Fin r) (Fin r) (Fin n → ℚ)) (c : Fin r → Fin n → ℚ) (eighth : Bool) :
    let T := periodMultiplicationTable p (fun i => (A i).image ZMod.val)
    periodLatticeSampler p T E a S c eighth =
      periodInstOn p (fun j u => θ.equivFun.symm (E j u)) (a.map θ.equivFun.symm)
        (S.map θ.equivFun.symm) (fun u => θ.equivFun.symm (c u)) eighth := by
  dsimp only [periodLatticeSampler, periodInstOn]
  rw [periodLatticeTrGram_eq hz pres size, periodLatticeTrGram_eq hz pres size]
  congr 1
  funext j
  simp only [trVal, dotProduct, map_sum, periodNormalizedTrace_eq hz pres size,
    decode_periodProduct hz pres size]

end PrimeFiltration.OneField
