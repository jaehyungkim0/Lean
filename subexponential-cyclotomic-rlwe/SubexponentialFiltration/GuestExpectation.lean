import SubexponentialFiltration.GuestOutputLaw
import QL.Machine.Runs.Halting
import QL.Data.Index.Pack

namespace SubexponentialFiltration

open QL QL.Machine QL.Tape Crypto Crypto.Comp ITree
open scoped ENNReal

open Classical in
theorem haltingOutputIndicator {A : Prog Empty Empty} {ps input} {T m : ℕ}
    (halts : HaltsOn A ps input T) (P : BitVec m → Prop) :
    worth emptyLaw (A.output noOracle ps 0 T input m)
        (fun r _ => if P r then 1 else 0) [] (Quantum.Ket.zero 0) =
      ENNReal.ofReal (outputWeight A ps T input P) := by
  classical
  rw [← emptyLaw_avg_ite]
  exact (avg_output (fun es _ path => by
    simpa [weight_empty] using (haltsOn_iff.1 halts).path (es := es) path)
    (fun r _ => if P r then 1 else 0)).symm

theorem haltingOutputEnds {A : Prog Empty Empty} {ps input} {T : ℕ}
    (halts : HaltsOn A ps input T) : QL.EndsWithin A ps input T := by
  unfold QL.EndsWithin
  apply ENNReal.ofReal_eq_one.1
  rw [← emptyLaw_avg_ite]
  simpa only [ite_true] using (avg_const (m := 0) (K := emptyLaw) (haltsOn_iff_ceases.1 halts) 1)

theorem haltingOutputExpectation {A : Prog Empty Empty} {ps input} {T m : ℕ}
    {ν : PMF (Option (BitVec m × ℕ))}
    (halts : HaltsOn A ps input T) (law : (⟨ps,input,T,m⟩ : RunQuery).IsLaw A ν)
    (f : BitVec m → ℝ≥0∞) :
    worth emptyLaw (A.output noOracle ps 0 T input m)
        (fun r _ => f r) [] (Quantum.Ket.zero 0) =
      ∑' y, ν y * (y.elim 0 fun r => f r.1) := by
  classical
  have decompose (r : BitVec m) : f r = ∑ y : BitVec m, f y * (if r = y then 1 else 0) := by
    simp [mul_ite]
  conv_lhs =>
    enter [3, r, _]
    rw [decompose r]
  rw [worth_sum]
  have coeff (r : BitVec m) :
      worth emptyLaw (A.output noOracle ps 0 T input m)
          (fun y _ => f r * (if y = r then 1 else 0)) [] (Quantum.Ket.zero 0) =
        f r * (ν.map (Option.map Prod.fst)) (some r) := by
    rw [worth_mul]
    have ess := haltingOutputIndicator halts (· = r)
    have same : (fun (y : BitVec m) (_ : Transcript Arity.empty) => if y = r then (1 : ℝ≥0∞) else 0) =
        (fun y _ => @ite ℝ≥0∞ (y = r) (Classical.propDecidable _) 1 0) := by
      funext y x
      by_cases e : y = r <;> simp [e]
    rw [same, ess, ← law.eq_outputProb (· = r),
      ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 2
    ext y
    rcases y with (_ | ⟨a,t⟩) <;> simp
  simp_rw [coeff]
  have eq (a : Option (BitVec m × ℕ)) : a.elim 0 (fun r => f r.1) =
      (a.map Prod.fst).elim 0 f := by cases a <;> rfl
  simp_rw [eq]
  rw [← PMF.tsum_map_mul ν (Option.map Prod.fst) (fun y => y.elim 0 f)]
  rw [tsum_fintype, Fintype.sum_option]
  simp [mul_comm]

theorem unpack_ofFn_bitsOfWords {m : ℕ} (a : Fin m → Word) :
    unpack (List.ofFn a) = bitList (bitsOfWords (64*m) a) := by
  apply List.ext_getElem
  · simp [length_unpack]
  · intro i h₁ h₂
    rw [← List.getD_eq_getElem _ false h₁, getD_unpack]
    change ((List.ofFn a).getD (i / 64) 0).getLsbD (i % 64) =
      (List.ofFn (fun j : Fin (64*m) => (bitsOfWords (64*m) a).getLsbD j))[i]
    rw [List.getElem_ofFn]
    change _ = (wordsBits (List.ofFn a) (64*m)).getLsbD i
    rw [getLsbD_wordsBits]
    simp [show i < 64*m from by simpa [length_unpack] using h₁]

end SubexponentialFiltration
