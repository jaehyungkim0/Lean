import PrimeFiltration.PeriodImprovementWrittenShear

namespace PrimeFiltration.OneField
open QL QL.Descent Module

def periodShearMesh (p : ℕ) (r : ℚ) : ℚ := 1/(16*(p : ℚ)*r)

def periodShearInteger {n : ℕ} (t : Fin n → ℚ) : Fin n → ℤ :=
  fun a => ⌈t a - 1/2⌉

def periodShearRound {n : ℕ} (p : ℕ) (r : ℚ) (t : Fin n → ℚ) : Fin n → ℚ :=
  let h := periodShearMesh p r
  fun a => h * (round (t a / h) : ℤ)

def periodWrittenFieldScale {n r : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (c : Fin n → ℚ) (f : Fin r → Fin n → ℚ) : Fin r → Fin n → ℚ :=
  fun i => periodProduct T c (f i)

/-- Exact reduction along the integral flag functional and rounding of
the rank-two query's shear parameter. -/
def writtenImprovementReduction {n r : ℕ} (p : ℕ) (shearR : ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (χ u ξ : Fin r → Fin n → ℚ) :
    (Fin r → Fin n → ℚ) × (Fin r → Fin n → ℚ) × (Fin n → ℚ) :=
  let t := periodDotProduct T ξ u
  let z : Fin n → ℚ := fun a => (periodShearInteger t a : ℚ)
  (ξ - periodWrittenFieldScale T z χ,
    ξ - periodWrittenFieldScale T t χ,
    periodShearRound p shearR (t-z))

theorem periodShearReduced_mem {n : ℕ} (t : Fin n → ℚ) (a : Fin n) :
    -(1/2) < t a - (periodShearInteger t a : ℚ) ∧ t a - (periodShearInteger t a : ℚ) ≤ 1/2 := by
  have h1 := Int.ceil_lt_add_one (t a - 1/2)
  have h2 := Int.le_ceil (t a - 1/2)
  dsimp only [periodShearInteger]
  constructor <;> linarith

theorem periodShearRound_dist {n : ℕ} {p : ℕ} (hp : 0 < p) {r : ℚ} (hr : 0 < r)
    (t : Fin n → ℚ) (a : Fin n) : |periodShearRound p r t a - t a| ≤ periodShearMesh p r / 2 := by
  let h := periodShearMesh p r
  have pos : 0 < h := by dsimp [h, periodShearMesh]; positivity
  have e : (periodShearRound p r t a - t a) / h = (round (t a / h) : ℤ) - t a / h := by
    change (h * (round (t a / h) : ℤ) - t a) / h = _
    rw [sub_div, mul_comm h, mul_div_cancel_right₀ _ pos.ne']
  have abs := abs_sub_round (t a / h)
  rw [abs_sub_comm, ← e, abs_div, abs_of_pos pos] at abs
  exact (div_le_iff₀ pos).1 abs |>.trans_eq (by ring)

theorem periodWrittenFieldScale_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {c : ∀ i, Fin (n i) → ℚ}
    {f : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hr : PolyU Γ r) (hT : Poly Γ T) (hc : Poly Γ c) (hf : Poly Γ f) :
    Poly Γ fun i => periodWrittenFieldScale (T i) (c i) (f i) := by
  apply Poly.lam (PolyEnum.fin hr)
  exact periodProduct_poly hT.weaken hc.weaken (hf.weaken.app Poly.var)

set_option maxHeartbeats 1000000 in
theorem writtenImprovementReduction_poly {Γ : Ctx} {p n r : Γ.ι → ℕ} {shearR : Γ.ι → ℚ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {χ u ξ : ∀ i, Fin (r i) → Fin (n i) → ℚ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hr : PolyU Γ r) (hR : Poly Γ shearR)
    (hT : Poly Γ T) (hχ : Poly Γ χ) (hu : Poly Γ u) (hξ : Poly Γ ξ) :
    Poly Γ fun i => writtenImprovementReduction (p i) (shearR i) (T i) (χ i) (u i) (ξ i) := by
  let en := PolyEnum.fin hn
  let t i := periodDotProduct (T i) (ξ i) (u i)
  let z (i : Γ.ι) (a : Fin (n i)) := (periodShearInteger (t i) a : ℚ)
  have ht : Poly Γ t := periodDotProduct_poly hn hr hT hξ hu
  have hz : Poly Γ z := by
    apply Poly.lam en
    exact ((ht.weaken.app Poly.var).rat_sub (Poly.const (1/2 : ℚ))).rat_ceil.rat_intCast
  have h : Poly Γ fun i => periodShearMesh (p i) (shearR i) :=
    (Poly.const 1).rat_div (((Poly.const 16).rat_mul hp.rat_natCast).rat_mul hR)
  have rounded : Poly Γ fun i => periodShearRound (p i) (shearR i) (t i-z i) := by
    apply Poly.lam en
    exact h.weaken.rat_mul ((((ht.weaken.app Poly.var).rat_sub
      (hz.weaken.app Poly.var)).rat_div h.weaken).rat_round.rat_intCast)
  exact (periodWrittenVectorSub_poly hn hr hξ (periodWrittenFieldScale_poly hr hT hz hχ)).mk
    ((periodWrittenVectorSub_poly hn hr hξ (periodWrittenFieldScale_poly hr hT ht hχ)).mk rounded)

end PrimeFiltration.OneField
