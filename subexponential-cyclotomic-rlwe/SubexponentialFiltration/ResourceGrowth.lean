import SubexponentialFiltration.HostEnvelope
import SubexponentialFiltration.SamplerCaps
import SubexponentialFiltration.Ambient

namespace SubexponentialFiltration

open QL QL.Sampler

/-- A natural resource is bounded by a fixed exponential in the first
argument and a fixed polynomial in the second. -/
def ResourceGrowth {ι : Type} (x b : ι → ℝ) (u : ι → ℕ) : Prop :=
  ∃ A : ℝ, ∃ e : ℕ, 0 ≤ A ∧ ∀ i, (u i : ℝ) ≤ Real.exp (A*x i) * (1+b i)^e

namespace ResourceGrowth

variable {ι : Type} {x b : ι → ℝ} {u v : ι → ℕ}

theorem mono (h : ResourceGrowth x b u) (le : ∀ i, v i ≤ u i) :
    ResourceGrowth x b v :=
  h.imp fun _ => Exists.imp fun _ ⟨pos,bound⟩ => ⟨pos,fun i => (Nat.cast_le.2 (le i)).trans (bound i)⟩

theorem changeExponent {y : ι → ℝ} (h : ResourceGrowth x b u) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i, 0 ≤ b i) (le : ∀ i, x i ≤ c*y i) : ResourceGrowth y b u := by
  obtain ⟨A,e,pos,bound⟩ := h
  refine ⟨A*c,e,by positivity,fun i => (bound i).trans (mul_le_mul_of_nonneg_right ?_ ?_)⟩
  · rw [mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le i) pos)
  · have := hb i
    positivity

variable (hx : ∀ i, 1 ≤ x i) (hb : ∀ i, 0 ≤ b i)

include hx in
theorem const (c : ℕ) : ResourceGrowth x b (fun _ => c) := by
  refine ⟨c,0,by positivity,fun i => ?_⟩
  rw [pow_zero,mul_one]
  have lin := Real.add_one_le_exp ((c : ℝ)*x i)
  nlinarith only [lin, mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg (α := ℝ) c)]

theorem length (B : ι → ℕ) (le : ∀ i, (B i : ℝ) ≤ b i) :
    ResourceGrowth x b B :=
  ⟨0,1,le_rfl,fun i => by simp only [zero_mul,Real.exp_zero,pow_one,one_mul]; linarith [le i]⟩

theorem mul (hu : ResourceGrowth x b u) (hv : ResourceGrowth x b v) :
    ResourceGrowth x b (fun i => u i * v i) := by
  obtain ⟨A,e,hA,hu⟩ := hu
  obtain ⟨C,d,hC,hv⟩ := hv
  refine ⟨A+C,e+d,by positivity,fun i => ?_⟩
  rw [Nat.cast_mul,add_mul,Real.exp_add,pow_add]
  simpa only [mul_mul_mul_comm] using mul_le_mul (hu i) (hv i)
    (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hu i))

theorem pow (hu : ResourceGrowth x b u) (d : ℕ) :
    ResourceGrowth x b (fun i => u i ^ d) := by
  obtain ⟨A,e,hA,hu⟩ := hu
  refine ⟨d*A,e*d,by positivity,fun i => ?_⟩
  rw [Nat.cast_pow,mul_assoc,Real.exp_nat_mul,pow_mul]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (hu i) d).trans_eq (mul_pow ..)

include hx hb in
theorem add (hu : ResourceGrowth x b u) (hv : ResourceGrowth x b v) :
    ResourceGrowth x b (fun i => u i + v i) := by
  obtain ⟨A,e,hA,hu⟩ := hu
  obtain ⟨C,d,hC,hv⟩ := hv
  let Z := max A C
  let D := max e d
  have up i (a : ℝ) (r : ℕ) (ha : a ≤ Z) (hr : r ≤ D) :
      Real.exp (a*x i)*(1+b i)^r ≤ Real.exp (Z*x i)*(1+b i)^D := by
    have h₁ := hx i
    have h₂ := hb i
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha (by positivity)))
      (pow_le_pow_right₀ (by linarith) hr) (by positivity) (by positivity)
  refine ⟨Z+1,D,by dsimp [Z]; linarith [le_max_left A C],fun i => ?_⟩
  calc
    _ ≤ 2*(Real.exp (Z*x i)*(1+b i)^D) := by
      rw [Nat.cast_add,two_mul]
      exact add_le_add ((hu i).trans (up i A e (le_max_left ..) (le_max_left ..)))
        ((hv i).trans (up i C d (le_max_right ..) (le_max_right ..)))
    _ ≤ _ := by
      rw [add_mul,one_mul,Real.exp_add,← mul_assoc,mul_comm (Real.exp (Z*x i)) (Real.exp (x i))]
      have h₁ := hx i
      have h₂ := hb i
      have two : 2 ≤ Real.exp (x i) := by linarith [Real.add_one_le_exp (x i)]
      gcongr

theorem pbd {Γ : Ctx} {w : Γ.ι → ℕ} {f g : Γ.ι → ℝ}
    (h : PBd Γ w) (hf : ∀ i, 1 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (size : ResourceGrowth f g Γ.sz) :
    ResourceGrowth f g w := by
  obtain ⟨⟨c,d⟩,le⟩ := h.exists_lt
  exact (mul (const hf (2^c)) (pow (add hf hg size (const hf 1)) d)).mono (fun i => (le i).le)

end ResourceGrowth

end SubexponentialFiltration
