import QL.P01.Oracle.VegasFamily
import QL.P01.Zero.Trusted.Finder

namespace SubexponentialFiltration

open QL QL.Alg QL.ModuleLattices
open scoped ENNReal

/-- A single tree program with an arbitrary expected event allowance.
The syntax, inter-event simulation, query lengths and stored output
bounds are taken from the same feasible program. -/
theorem feasibility_to_expected_host {Γ : Ctx} {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {O : ∀ i, Oracles (S i)} {t : ∀ i, Alg (S i) (α i)}
    {P : ∀ i, α i → Prop} {events : Γ.ι → ℝ≥0∞}
    (h : Feas Γ (fun i => (O i).ans) t) (sure : ∀ i, (t i).Sure (O i).ans (P i))
    (few : ∀ i, (t i).events (O i).laws ≤ events i) :
    Vegas Γ O t P (fun i => 1 + events i) := by
  obtain ⟨c,K,Z,hK,hZ,sim⟩ := h.simZ
  obtain ⟨Q,hQ,asks⟩ := h.asks
  obtain ⟨Out,hOut,small⟩ := h.small
  let Y (i : Γ.ι) := max (K i+16*Z i) (Q i)+1
  have bY : PBd Γ Y := ((hK.add ((PBd.const 16).mul hZ)).max hQ).add (PBd.const 1)
  refine ⟨(fun _ => le_self_add),c,Y,Q,Out,fun i => max (K i) (Z i),
    bY,hQ,hOut,hK.max hZ,?_⟩
  intro i
  refine ⟨?_,asks i,small i,(sim i).mono (le_max_left _ _) (le_max_right _ _)⟩
  have price : (t i).Asks (O i).ans (fun q => (O i).price q ≤ max (K i+16*Z i) (Q i)) :=
    (asks i).mono (fun q lt => ((O i).price_le q).trans (le_max_of_le_right lt))
  have sol := ((sim i).sim.mono (le_max_left _ _)).solves (sure i) price (few i)
  exact sol.mono (by rw [mul_comm]; simp only [Y,Nat.cast_add,Nat.cast_one]; exact le_rfl)

set_option maxHeartbeats 1300000 in
/-- Encode an ordinary event exponent in the sampler frontend's existing
quasipolynomial parameter. Every fixed power of that frontend cost remains
bounded by a fixed power of the original event allowance. -/
theorem samplerEventIndex {e : ℕ} :
    let N := 2^(e.sqrt+1)
    (2^e : ℝ≥0∞) ≤ quasiR 4 N ∧
      ∀ c : ℕ, quasiR c N ≤ (2^(c*(2*e+8)) : ℝ≥0∞) := by
  intro N
  have Npos : (0:ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have ln : Real.log (2*(N:ℝ)) = (e.sqrt+2 : ℝ)*Real.log 2 := by
    dsimp only [N]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    ring
  have lnLower : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lnUpper : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have lpos : 0 ≤ Real.log (2*(N:ℝ)) := by rw [ln]; positivity
  have lower : (e : ℝ) ≤ 4*Real.log (2*(N:ℝ))^2 := by
    have sq₁ : (e : ℝ) ≤ ((e.sqrt : ℝ)+1)^2 := by
      exact_mod_cast (show e ≤ (e.sqrt+1)^2 by simpa only [pow_two] using (Nat.lt_succ_sqrt e).le)
    have a : (e.sqrt : ℝ)+1 ≤ 2*Real.log (2*(N:ℝ)) := by
      rw [ln]
      nlinarith only [mul_nonneg (show 0 ≤ (e.sqrt : ℝ)+2 by positivity) (sub_nonneg.mpr lnLower)]
    exact sq₁.trans ((pow_le_pow_left₀ (by positivity) a 2).trans_eq (by ring))
  have upper : Real.log (2*(N:ℝ))^2 ≤ 2*e+8 := by
    have a : Real.log (2*(N:ℝ)) ≤ (e.sqrt : ℝ)+2 := by
      rw [ln]
      exact mul_le_of_le_one_right (by positivity) lnUpper
    have sq : ((e.sqrt : ℝ))^2 ≤ (e : ℝ) := by exact_mod_cast Nat.sqrt_le' e
    exact (pow_le_pow_left₀ lpos a 2).trans (by nlinarith only [sq,sq_nonneg ((e.sqrt : ℝ)-2)])
  have power (a : ℕ) : (2:ℝ≥0∞)^a = ENNReal.ofReal ((2:ℝ)^(a:ℝ)) := by
    rw [Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num)]
    norm_num
  constructor
  · unfold quasiR
    rw [power]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa using lower))
  · intro c
    unfold quasiR
    rw [power]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast
    exact mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg c)

end SubexponentialFiltration
