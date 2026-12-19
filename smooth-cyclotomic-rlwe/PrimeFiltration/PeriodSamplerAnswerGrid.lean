import PrimeFiltration.PeriodLatticeSamplerAnswer
import QL.LinAlg.Matrix.Denominator

namespace PrimeFiltration.OneField
open QL Matrix

/-- The fixed rational matrix that maps integral sampler coordinates to
period coordinates. Its common denominator is independent of the answer. -/
noncomputable def periodLatticeAnswerMatrix {n r D : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ) :
    Matrix (Fin r × Fin n) (Fin D) ℚ :=
  fun q j => periodLatticeAnswer T E (Pi.single j 1) q.1 q.2

theorem periodLatticeAnswerMatrix_poly {Γ : Ctx} {n r D : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {E : ∀ i, Fin (D i) → Fin (r i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hD : PolyU Γ D) (hT : Poly Γ T) (hE : Poly Γ E) :
    Poly Γ fun i => periodLatticeAnswerMatrix (T i) (E i) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hD
  apply Poly.lam (er.prod en)
  apply Poly.lam ed.weaken
  let Ω := (Γ.all fun i => Fin (r i) × Fin (n i)).all fun p => Fin (D p.1)
  have q : Poly Ω fun p => p.1.2.1 := Poly.var.weaken
  have j : Poly Ω fun p => p.2.1 := Poly.var
  have unit := Poly.pi_single ed.weaken.weaken j (Poly.const (1 : ℤ)) (Poly.const (0 : ℤ))
  exact ((periodLatticeAnswer_poly hn.weaken.weaken hr.weaken.weaken hD.weaken.weaken
    hT.weaken.weaken hE.weaken.weaken unit).app q.fst).app q.snd

theorem periodLatticeAnswer_eq_mulVec {n r D : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (y : Fin D → ℤ) (u : Fin r) (a : Fin n) :
    periodLatticeAnswer T E y u a = (periodLatticeAnswerMatrix T E *ᵥ fun i => (y i : ℚ)) (u,a) := by
  unfold periodLatticeAnswerMatrix periodLatticeAnswer
  simp only [mulVec, dotProduct, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem periodLatticeAnswer_on_den {n r D : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (E : Fin D → Fin r → Fin n → ℚ)
    (y : Fin D → ℤ) (u : Fin r) (a : Fin n) :
    (periodLatticeAnswer T E y u a).den ∣ (periodLatticeAnswerMatrix T E).den := by
  let M := periodLatticeAnswerMatrix T E
  rw [← Rat.exists_int_mul_iff, periodLatticeAnswer_eq_mulVec]
  refine ⟨∑ j, M.num (u,a) j * y j, ?_⟩
  change (M.den : ℚ) * (∑ j, M (u,a) j * (y j : ℚ)) = _
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M.cast_num, mul_assoc]

end PrimeFiltration.OneField
