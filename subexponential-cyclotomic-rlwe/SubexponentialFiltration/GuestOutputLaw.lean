import QL.P01.Zero.Guest
import QL.P01.Zero.Total.Mean
import QL.P01.Zero.Trusted.Self

namespace SubexponentialFiltration

open QL QL.Alg QL.Common QL.Machine Crypto
open scoped ENNReal

/-- The bit-vector read from a compiled short guest has the law of its
typed result after decoding. The host pads the read to at least the
guest's time bound, which also bounds the printed length. -/
theorem guestOutputLaw {α : Type} [Enc α] [Enc.Injective α] {x : QL.BinaryTree}
    {s : Long.Source} {κ T m : ℕ} {levels} {input : List Crypto.Word}
    {t : Alg runSig (Option α)} {μ : PMF α}
    (runs : Long.Runs s κ x t T levels) (law : t.OutLaw (μ.map some))
    (len : input.length = κ) (given : Begins κ input x) (hm : T ≤ m)
    {ν : PMF (Option (BitVec m × ℕ))}
    (physical : (⟨[κ],input,T,m⟩ : RunQuery).IsLaw s.prog ν) :
    ν.map (fun o => o.bind fun r => Common.said r.1) = μ.map some := by
  classical
  apply PMF.eq_of_le
  rintro (_ | y)
  · simp
  · have pmf (ρ : PMF (Option α)) (z : Option α) :
        ρ.toOuterMeasure {o | o ≠ z} = 1 - ρ z := by
      change ρ.toOuterMeasure {z}ᶜ = _
      rw [← ρ.ofReal_pr,ρ.pr_compl,ρ.pr_singleton]
      change ENNReal.ofReal (1-(ρ z).toReal) = _
      rw [ENNReal.ofReal_sub (1 : ℝ) ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal (ρ.apply_ne_top z)]
    have miss : t.prob runLaws (fun o => ¬∃ z, o = some z ∧ z = y) = 1 - μ y := by
      rw [law.prob]
      simpa [PMF.map_apply_of_injective _ (Option.some_injective _)] using pmf (μ.map some) (some y)
    have lower := runs.le_says len given (good := (· = y))
      (fun _ _ h => h.trans_le hm) (ε := (1-μ y).toReal) ENNReal.toReal_nonneg
      (miss.trans_le (ENNReal.ofReal_toReal (by simp)).ge)
    have real : (μ y).toReal ≤ outputWeight s.prog [κ] T input
        fun r : BitVec m => ∃ z, z = y ∧ Says r z := by
      have sum : (1-μ y).toReal + (μ y).toReal = 1 := by
        rw [ENNReal.toReal_sub_of_le (μ.coe_le_one y) (by simp)]
        simp
      linarith
    rw [PMF.map_apply_of_injective _ (Option.some_injective _)]
    conv_rhs => rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    have set : (fun o : Option (BitVec m × ℕ) => o.bind fun r => (Common.said r.1 : Option α)) ⁻¹'
        {some y} = {o | ∃ z, o = some z ∧ (∃ a, a = y ∧ Says z.1 a)} := by
      ext o
      rcases o with (_ | ⟨r,k⟩) <;> simp [Common.said_eq_some]
    rw [set]
    have read := physical.eq_outputProb (fun r : BitVec m => ∃ a, a = y ∧ Says r a)
    exact ((μ.ofReal_real y).symm.le.trans (ENNReal.ofReal_le_ofReal real)).trans_eq read.symm

end SubexponentialFiltration
