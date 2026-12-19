import PrimeFiltration.SmoothTotientCutoff
import PrimeFiltration.SmoothTotientPhysicalTime
import PrimeFiltration.SmoothTotientTarget
import QL.P01.PartOneEnd
import QL.Papers.P01.Runs

namespace PrimeFiltration

open QL QL.P01 QL.ModuleLattices QL.Sampler Crypto QL.Alg OneField Real
open scoped ENNReal Function

noncomputable abbrev smoothFiltrationCtx {ι : Type} (x : ι → SmoothTotientInput) (W : ι → ℕ) : Ctx :=
  .two ι (fun i => enc (x i)) W (fun i => leafCount (x i))

private theorem smoothFiltrationBound_power {ι : Type} {x : ι → SmoothTotientInput} {W f : ι → ℕ}
    (h : PBd (smoothFiltrationCtx x W) f) :
    ∃ e : ℕ, ∀ i, f i ≤ (2^(W i).size*(1+leafCount (x i)))^e := by
  obtain ⟨⟨c,j,k⟩,b⟩ := h.exists_two
  refine ⟨c+(j+k),fun i => (b i).le.trans ?_⟩
  let n := 2^(W i).size
  let L := 1+leafCount (x i)
  have H : W i+1 ≤ n := Nat.lt_size_self _
  have Lpos : 0 < L := by dsimp [L]; omega
  have np : 0 < n := by dsimp [n]; positivity
  have leaf : 1 ≤ leafCount (x i) := BinaryTree.size_pos (enc (x i))
  have M : 2 ≤ n*L := (Nat.add_le_add_left leaf 1).trans (Nat.le_mul_of_pos_left _ np)
  have small : (W i+1)^j*(leafCount (x i)+1)^k ≤ (n*L)^(j+k) := by
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left H _) (Nat.pow_le_pow_left (by dsimp [L]; omega) _)).trans
      (pow_mul_pow_le np Lpos le_rfl)
  change 2^c*((W i+1)^j*(leafCount (x i)+1)^k) ≤ (n*L)^(c+(j+k))
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left M _) small

set_option maxHeartbeats 4500000 in
theorem smoothFiltrationSamples {ι : Type} (x : ι → SmoothTotientInput) (W D : ι → ℕ)
    (cs a : ℕ) {t : ι → Alg SamplingAndCoins PeriodFiltrationRows} {P : ι → PeriodFiltrationRows → Prop}
    (run : Vegas (smoothFiltrationCtx x W) (fun _ => QL.gaussian (2*cs)) t P
      (fun i => quasiR a (2^(W i).size)))
    (calls : ∀ i, (t i).Asks (baseAns (2*cs)) (OnInstance (D i)))
    (notes : ∃ N, PBd (smoothFiltrationCtx x W) N ∧ ∀ i, (t i).Notes (baseAns (2*cs)) (fun v => v.size ≤ N i)) :
    ∃ᵈ F : Tape.Source, ∃ A : ℕ, ∀ i,
      let n := 2^(W i).size
      let B := n*(1+leafCount (x i))
      Part3.Samples F.oracle cs (x i) (t i) ⊤ (D i) (B^A) ((2:ℝ)^((A:ℝ)*log (2*(n:ℝ))^2)*(B:ℝ)^A) ∧
      (t i).Sure (baseAns (2*cs)) (fun rows => P i rows ∧ leafCount rows ≤ B^A) := by
  obtain ⟨R,Y,Q,O,Z,hY,hQ,hO,hZ,runs⟩ := run.runs
  obtain ⟨N,hN,notes⟩ := notes
  let n i := 2^(W i).size
  let B i := n i*(1+leafCount (x i))
  let M i := max (leafCount (x i)) (max (N i) (max (Y i) (max (Q i) (max (O i) (Z i)))))
  have hM : PBd (smoothFiltrationCtx x W) M := PBd.two_of_two.max (hN.max (hY.max (hQ.max (hO.max hZ))))
  obtain ⟨b,short⟩ := smoothFiltrationBound_power hM
  have large i : 2 ≤ B i := by
    have one : 0 < n i := by dsimp [n]; positivity
    have bits : 1 ≤ leafCount (x i) := BinaryTree.size_pos _
    exact (by omega : 2 ≤ 1+leafCount (x i)).trans (Nat.le_mul_of_pos_left _ one)
  have within i : RunsWithin cs a (n i) (D i) ((B i)^b) R (enc (x i)) (t i) := by
    have h := short i
    have lN : N i ≤ B i^b := (le_max_left _ _).trans ((le_max_right _ _).trans h)
    have lY : Y i ≤ B i^b := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h))
    have lQ : Q i ≤ B i^b := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h)))
    have lO : O i ≤ B i^b := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h))))
    have lZ : Z i ≤ B i^b := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans h))))
    have run := (runs i).mono (mul_le_mul' le_rfl (Nat.cast_le.2 lY)) (lQ.trans (Nat.le_add_right _ 3)) lO lZ
    exact ⟨(le_max_left _ _).trans h, { run with solves := { run.solves with sure := fun _ _ => trivial } },
      fun q r => onInstanceOf_of_size q (calls i q r) (((runs i).asks q r).trans lQ),
      (notes i).mono fun _ hv => hv.trans lN⟩
  obtain ⟨F,d,sample⟩ := exists_samples (x := x) (u := t) (t := t) (R := R) Case.feas
    (fun _ _ _ => id) fun _ _ => le_rfl
  let A := constFor d cs a b
  refine ⟨F,A,fun i => ⟨(sample cs a b A le_rfl i _ _ _ ⊤ (large i) (within i)
    (fun _ _ => trivial)).1,?_⟩⟩
  intro rows out
  have pow : (B i)^b ≤ (B i)^A := Nat.pow_le_pow_right (by have := large i; omega) (by
    unfold A constFor
    have pos : 0 < (2*cs+2)*(d+1) := by positivity
    rw [mul_assoc]
    exact (Nat.le_add_right _ 2).trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)))
  exact ⟨(runs i).solves.sure rows out, ((within i).runs.out rows out).trans pow⟩

set_option maxHeartbeats 5300000 in
/-- Turn a uniform, resource-bounded Gaussian-oracle solver into a single
bounded quantum program on the original input encoding. -/
theorem smoothFiltrationProgram_within {ι : Type} [Nonempty ι] (x : ι → SmoothTotientInput)
    (W D : ℕ → ι → ℕ) (P : ι → PeriodFiltrationRows → Prop)
    (size : ∀ a, Poly ⟨ι, fun i => enc (x i), fun i => leafCount (x i)⟩ (fun i => (2^(W a i).size : ℕ)))
    (dim : ∀ a i, D a i ≤ (2^(W a i).size)^2)
    (solver : ∀ cs : ℕ, ∃ a e : ℕ, ∃ t : ι → Alg SamplingAndCoins PeriodFiltrationRows,
      Vegas (smoothFiltrationCtx x (W a)) (fun _ => QL.gaussian cs) t P
        (fun i => quasiR e (2^(W a i).size)) ∧
      (∀ i, (t i).Asks (baseAns cs) (OnInstance (D a i))) ∧
      ∃ N, PBd (smoothFiltrationCtx x (W a)) N ∧ ∀ i, (t i).Notes (baseAns cs) (fun v => v.size ≤ N i)) :
    ∃ (program : Prog Empty Empty) (a : ℕ) (c : ℕ × ℕ), ∀ i κ,
      SolvesWithin program κ (x i) (budgetTime c (2^(W a i).size) 1 κ : ℕ) (P i) := by
  obtain ⟨A₀,A₁,ct,e₀,e,_,hyp⟩ := QL.IntLat.hyp_sampler
  obtain ⟨t₀,run₀⟩ := exists_runner A₀.prog
  obtain ⟨t₁,run₁⟩ := exists_runner A₁.prog
  obtain ⟨u,coins⟩ := exists_coins
  obtain ⟨aux,formats⟩ := exists_formats hyp
  obtain ⟨a,d,t,runs,calls,notes⟩ := solver (2*wordCs e)
  obtain ⟨F,A,samples⟩ := smoothFiltrationSamples x (W a) (D a) (wordCs e) d runs calls notes
  let n i := 2^(W a i).size
  obtain ⟨c,bounds⟩ := smoothFiltrationPhysicalTime x n (D a) (fun i => ⟨(W a i).size,rfl⟩)
    (dim a) (0,e₀) A ct
  let Γ := budgeted n (fun _ => 1) (fun i => enc (x i))
  let R i := budgetTime c (n i) 1 (wordsOf (x i)).length
  let stopped i := (smoothFiltrationStopped (0,e₀) e F (R i) (x i)).subst (either (either t₀ t₁) u)
  have given : Poly Γ x := ⟨.inp,PBd.two_of_two⟩
  have link : Γ.Le ⟨ι, fun i => enc (x i), fun i => leafCount (x i)⟩ id := .of_sz .inp PBd.two_of_two
  have exp : Poly (.given fun i => enc (x i)) fun i => budgetExp (n i) 1 := (size a).budgetExp (.const 1)
  have bound : PolyU Γ R := un_budgetTime c (exp.le link) PBd.one_of_two given.un_wordBits
  have machine : F.oracle.Classical := (samples (Classical.choice (inferInstance : Nonempty ι))).1.classical
  have prompt : Long.Prompt Γ stopped := smoothFiltrationStopped_prompt machine given bound run₀ run₁ coins
  have same : Indifferent (Eq on fun i => enc (x i)) (fun i => budgetExp (n i) 1) := exp.indifferent
  have eq (i : ι) : budget (n i) 1 = 2^budgetExp (n i) 1 := rfl
  obtain ⟨p,c',tier,run⟩ := prompt.performs_self 1 (fun _ => le_rfl) exp
    (fun i => (eq i).le) (fun i => by rw [eq,pow_one]) same
  refine ⟨p.prog,a,c',fun i κ => ?_⟩
  have sure : NoError (stopped i) (P i) := by
    have good := bounds i
    exact smoothFiltrationStopped_noError run₀ run₁ coins formats (samples i).1 (calls i) (samples i).2
      (smoothFiltrationExpected_le_steps A (n i*(1+leafCount (x i))) Nat.one_le_two_pow)
      good.1 good.2.1 good.2.2
  exact (run i κ).solvesWithin sure le_rfl

/-- The zero-error guarantee on arbitrary valid input padding. -/
theorem smoothFiltrationProgram {ι : Type} [Nonempty ι] (x : ι → SmoothTotientInput)
    (W D : ℕ → ι → ℕ) (P : ι → PeriodFiltrationRows → Prop)
    (size : ∀ a, Poly ⟨ι, fun i => enc (x i), fun i => leafCount (x i)⟩ (fun i => (2^(W a i).size : ℕ)))
    (dim : ∀ a i, D a i ≤ (2^(W a i).size)^2)
    (solver : ∀ cs : ℕ, ∃ a e : ℕ, ∃ t : ι → Alg SamplingAndCoins PeriodFiltrationRows,
      Vegas (smoothFiltrationCtx x (W a)) (fun _ => QL.gaussian cs) t P
        (fun i => quasiR e (2^(W a i).size)) ∧
      (∀ i, (t i).Asks (baseAns cs) (OnInstance (D a i))) ∧
      ∃ N, PBd (smoothFiltrationCtx x (W a)) N ∧ ∀ i, (t i).Notes (baseAns cs) (fun v => v.size ≤ N i)) :
    ∃ (program : Prog Empty Empty) (a : ℕ) (c : ℕ × ℕ), ∀ i κ,
      SolvesWithZeroError program κ (x i) (budgetTime c (2^(W a i).size) 1 κ : ℕ) (P i) := by
  obtain ⟨program,a,c,run⟩ := smoothFiltrationProgram_within x W D P size dim solver
  exact ⟨program,a,c,fun i κ => SolvesWithZeroError.of_pos (fun _ => run i κ)⟩

end PrimeFiltration
