import PrimeFiltration.PrimePowerRelativePlaneInput
import PrimeFiltration.PrimePowerFrameInverse
import PrimeFiltration.PeriodRelativeLiftWrittenCost

namespace PrimeFiltration

open QL Matrix Module NumberField OneField

/-- Evaluate the doubled trace-dual lift using the computed cleared
dual rows in the upper period basis. -/
noncomputable def primePowerRelativeLiftWritten {n m d : ℕ}
    (T : Fin m → Fin m → Fin m → ℚ) (U : Fin n → Fin n → Fin n → ℚ)
    (E : Matrix (Fin m) (Fin n) ℚ) (P : Matrix (Fin (d*n)) (Fin m) ℚ)
    (D : Matrix (Fin m) (Fin m) ℚ) (H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :
    Matrix (Fin 2) (Fin 2) (Fin m → ℚ) :=
  Matrix.of fun a c => (2 : ℚ) • ∑ i, ∑ j,
    let x := periodRelativePlaneWrite P (Pi.single a (D i))
    let y := periodRelativePlaneWrite P (Pi.single c (D j))
    periodProduct T (Pi.single i 1) (periodProduct T (Pi.single j 1)
      (E *ᵥ periodWrittenBilinear U H x y))

theorem primePowerRelativeLiftWritten_poly {Γ : Ctx} {n m d : Γ.ι → ℕ}
    {T : ∀ i, Fin (m i) → Fin (m i) → Fin (m i) → ℚ}
    {U : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℚ}
    {P : ∀ i, Matrix (Fin (d i*n i)) (Fin (m i)) ℚ}
    {D : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ}
    {H : ∀ i, Matrix (Fin (2*d i)) (Fin (2*d i)) (Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hm : PolyU Γ m) (hd : PolyU Γ d) (hT : Poly Γ T)
    (hU : Poly Γ U) (hE : Poly Γ E) (hP : Poly Γ P) (hD : Poly Γ D)
    (hH : Poly Γ H) :
    Poly Γ fun i => primePowerRelativeLiftWritten (T i) (U i) (E i) (P i) (D i) (H i) := by
  let e₂ : PolyEnum Γ (fun _ => Fin 2) := PolyEnum.const
  let em := PolyEnum.fin hm
  apply Poly.lam e₂
  apply Poly.lam e₂.weaken
  apply Poly.lam em.weaken.weaken
  unfold primePowerRelativeLiftWritten
  simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  apply (Poly.const (2 : ℚ)).rat_mul
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ em.weaken.weaken.weaken)
  apply Poly.finset_sum (Poly.const (1 : ℚ)) (Poly.finset_univ em.weaken.weaken.weaken.weaken)
  let Δ₁ := Γ.all fun _ => Fin 2
  let Δ₂ := Δ₁.all fun _ => Fin 2
  let Δ₃ := Δ₂.all fun i => Fin (m i.1.1)
  let Δ₄ := Δ₃.ext (fun i => Fin (m i.1.1.1)) fun _ j => j ∈ Finset.univ
  let Δ := Δ₄.ext (fun i => Fin (m i.1.1.1.1)) fun _ j => j ∈ Finset.univ
  let root (i : Δ.ι) := i.1.1.1.1.1
  have tab : Poly Δ (fun i => T (root i)) := hT.weaken.weaken.weaken.weaken.weaken
  have hp : Poly Δ (fun i => P (root i)) := hP.weaken.weaken.weaken.weaken.weaken
  have hm' : PolyU Δ (fun i => m (root i)) := hm.weaken.weaken.weaken.weaken.weaken
  have hd' : PolyU Δ (fun i => d (root i)) := hd.weaken.weaken.weaken.weaken.weaken
  have hn' : PolyU Δ (fun i => n (root i)) := hn.weaken.weaken.weaken.weaken.weaken
  have dual : Poly Δ (fun i => D (root i)) := hD.weaken.weaken.weaken.weaken.weaken
  let en := PolyEnum.fin hm'
  let er : PolyEnum Δ (fun _ => Fin 2) := PolyEnum.const
  have a : Poly Δ (fun i => i.1.1.1.1.2.1) := Poly.var.weaken.weaken.weaken.weaken
  have c : Poly Δ (fun i => i.1.1.1.2.1) := Poly.var.weaken.weaken.weaken
  have row : Poly Δ (fun i => i.1.2.1) := Poly.var.weaken
  have col : Poly Δ (fun i => i.2.1) := Poly.var
  have x := dual.app row
  have y := dual.app col
  have z : Poly Δ (fun i => fun _ : Fin (m (root i)) => (0 : ℚ)) := Poly.lam en (Poly.const (0 : ℚ))
  have lowX := periodRelativePlaneWrite_poly hd' hn' hp
    (Poly.pi_single er a x z)
  have lowY := periodRelativePlaneWrite_poly hd' hn' hp
    (Poly.pi_single er c y z)
  have bil := periodWrittenBilinear_poly hn' ((Poly.un_const 2).un_mul hd')
    hU.weaken.weaken.weaken.weaken.weaken hH.weaken.weaken.weaken.weaken.weaken lowX lowY
  have incl := Poly.mulVec (Poly.const (1 : ℚ)) hE.weaken.weaken.weaken.weaken.weaken bil
  have left := Poly.pi_single en row (Poly.const (1 : ℚ)) (Poly.const (0 : ℚ))
  have right := Poly.pi_single en col (Poly.const (1 : ℚ)) (Poly.const (0 : ℚ))
  exact (periodProduct_poly tab left (periodProduct_poly tab right incl)).app Poly.var.weaken.weaken

private theorem basisCoordinate_single {k : ℕ} {E : Type} [Field E] [Algebra ℚ E]
    (θ : Basis (Fin k) ℚ E) (i : Fin k) :
    θ.equivFun.symm (Pi.single i (1 : ℚ)) = θ i := by
  rw [Basis.equivFun_symm_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

private theorem primePowerWrittenBilinear_spec {n δ : ℕ} {F : Type} [Field F] [NumberField F]
    {α : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable α T)
    (H : Matrix (Fin δ) (Fin δ) (Fin n → ℚ)) (x y : Fin δ → Fin n → ℚ) :
    α.equivFun.symm (periodWrittenBilinear T H x y) =
      (fun i => α.equivFun.symm (x i)) ⬝ᵥ H.map α.equivFun.symm *ᵥ (fun i => α.equivFun.symm (y i)) := by
  unfold periodWrittenBilinear
  simp_rw [map_sum, decode_periodProduct_of_table hT]
  simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum]

theorem primePowerRelativeLiftWritten_spec {n m d : ℕ}
    {K : Type} [Field K] [NumberField K] {F L : IntermediateField ℚ K}
    {α : Basis (Fin n) ℚ F} {β : Basis (Fin m) ℚ L} (incl : F ≤ L)
    {T : Fin m → Fin m → Fin m → ℚ} {U : Fin n → Fin n → Fin n → ℚ}
    {E : Matrix (Fin m) (Fin n) ℚ} {D : Matrix (Fin m) (Fin m) ℚ}
    (hT : IsMultiplicationTable β T) (hU : IsMultiplicationTable α U)
    (hE : ∀ i j, E i j = β.repr (IntermediateField.inclusion incl (α j)) i)
    (c : ℕ) (hD : ∀ i, β.equivFun.symm (D i) = (c : L) * β.traceDual i)
    (ids : Fin d → Fin m) (H : Matrix (Fin (2*d)) (Fin (2*d)) (Fin n → ℚ)) :
    letI : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
    ∀ (b : Basis (Fin d) F L), (∀ j, b j = β (ids j)) →
    let P := periodRelativeFrameInv (periodRelativeBlocks T E) ids
    (primePowerRelativeLiftWritten T U E P D H).map β.equivFun.symm =
      (2 : L) • periodRelativeLiftForm (periodRelativePlaneBasis b) β c (H.map α.equivFun.symm) := by
  intro b idSpec P
  let : Algebra F L := (IntermediateField.inclusion incl).toRingHom.toAlgebra
  let : IsScalarTower ℚ F L := IsScalarTower.of_algHom (IntermediateField.inclusion incl)
  have rowSpec (j : Fin m) (a : Fin n) :
      β.equivFun.symm (periodRelativeBlocks T E (finProdFinEquiv (j,a))) = (α a) • β j := by
    rw [Algebra.smul_def]
    exact primePowerRelativeBlocks_spec incl hT hE j a
  have coord (a : Fin 2) (i : Fin m) :
      (fun j => α.equivFun.symm (periodRelativePlaneWrite P
        (Pi.single a (D i)) j)) =
      (periodRelativePlaneBasis b).equivFun (((c : L) * β.traceDual i) • Pi.single a 1) := by
    rw [periodRelativePlaneWrite_spec α β b (periodRelativeBlocks T E) ids idSpec rowSpec]
    congr 1
    funext j
    rcases eq_or_ne j a with rfl | ne
    · simpa only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul, mul_one] using hD i
    · simp [Pi.single_eq_of_ne ne, Pi.smul_apply]
  apply Matrix.ext
  intro a j
  simp only [primePowerRelativeLiftWritten, periodRelativeLiftForm, Matrix.map_apply, Matrix.of_apply,
    Matrix.smul_apply, map_smul, Rat.smul_def, Rat.cast_ofNat, smul_eq_mul, periodRelativeLiftValue]
  simp_rw [map_sum, decode_periodProduct_of_table hT, basisCoordinate_single,
    primePowerInclusion_mulVec hE, primePowerWrittenBilinear_spec hU, coord]
  apply congrArg (fun z : L => 2 * z)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  rfl


end PrimeFiltration
