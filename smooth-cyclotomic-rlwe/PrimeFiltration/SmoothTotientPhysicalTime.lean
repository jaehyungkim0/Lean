import PrimeFiltration.PeriodTopPhysicalTime

namespace PrimeFiltration

open QL QL.P01 QL.ModuleLattices QL.Sampler Crypto Real OneField

theorem smoothFiltrationExpected_le_steps {n : ℕ} (A B : ℕ) (pos : 1 ≤ n) :
    (2:ℝ) ^ ((A:ℝ)*log (2*(n:ℝ))^2) * B^A ≤ (budget n 1 ^ (16*A) * B^A : ℕ) := by
  have degree := (le_log_mStar (C := 2) pos (by decide : 1 ≤ (1:ℕ)) le_rfl).1
  have positive : 0 ≤ log (2*(n:ℝ)) := (log_nonneg one_le_two).trans (log_two_le_log_two_mul pos)
  have q : (2:ℝ) ^ ((A:ℝ)*log (2*(n:ℝ))^2) ≤ (budget n 1 ^ (16*A) : ℕ) := by
    refine le_trans ?_ (le_budget_pow (C := 2) (k := 1) pos A.cast_nonneg
      (by push_cast; nlinarith [A.cast_nonneg (α := ℝ)]))
    gcongr
    exact one_le_two
  simpa only [Nat.cast_mul,Nat.cast_pow] using
    mul_le_mul_of_nonneg_right q (show (0:ℝ) ≤ (B:ℝ)^A by positivity)

set_option maxHeartbeats 5000000 in
/-- A single cutoff works for all encoded inputs with a dyadic budget
parameter and sampling dimension bounded by its square. -/
theorem smoothFiltrationPhysicalTime {ι Input : Type} [Enc Input] (x : ι → Input)
    (n D : ι → ℕ) (pow : ∀ i, ∃ s : ℕ, n i = 2^s) (dim : ∀ i, D i ≤ (n i)^2)
    (e₀ : ℕ × ℕ) (A ct : ℕ) :
    ∃ᵈ c : ℕ × ℕ, ∀ i,
      let B := n i * (1+leafCount (x i))
      let need := needBound e₀ ct (D i) (B^A)
      let R := budgetTime c (n i) 1 (wordsOf (x i)).length
      need ≤ R ∧ (2*need+3)*(budget (n i) 1 ^ (16*A) * B^A) ≤ R ∧ 2*B^A+1 ≤ R := by
  let words i := (wordsOf (x i)).length
  let Γ : Ctx := .two ι (fun i => enc (x i)) (fun i => budget (n i) 1) words
  let B i := n i * (1+leafCount (x i))
  let b i := (B i)^A
  let star i := samplingRank 2 (n i) 1
  have wpos i : 1 ≤ words i := (gives_wordsOf (x i)).begins.pos
  have npos i : 1 ≤ n i := by obtain ⟨s,eq⟩ := pow i; rw [eq]; exact Nat.one_le_two_pow
  have written i : 1+leafCount (x i) ≤ 64*words i := by
    have size := length_bitsOf (x i)
    have encSize : bitSize (x i) ≤ 64*words i :=
      (gives_wordsOf (x i)).2.length_le.trans_eq List.length_ofFn
    change (bitsOf (x i)).length ≤ _ at encSize
    have positive := wpos i
    omega
  have hX : PBd Γ fun i => budget (n i) 1 := PBd.one_of_two
  have bits : PBd Γ fun i => 64*words i := (PBd.const 64).mul PBd.two_of_two
  have hstar : PBd Γ star := hX.of_le fun i => by
    obtain ⟨s,eq⟩ := pow i
    dsimp only [star]
    rw [eq,mStar_two_pow,budget,Nat.log2_two_pow]
    apply Nat.pow_le_pow_right two_pos
    simp
    nlinarith
  have dimStar i : (n i)^2 ≤ star i := by
    obtain ⟨s,eq⟩ := pow i
    dsimp only [star]
    rw [eq,mStar_two_pow,← pow_mul]
    apply Nat.pow_le_pow_right two_pos
    simp
    omega
  have unitsStar : PBd Γ fun i => units (star i) := (hX.pow 32850).of_le fun i => by
    have square := le_budget_pow (C := 2) (C' := 10) (c := 44) (k := 1) (npos i) (by norm_num) (by norm_num)
    have upper := units_le_rpow (star i)
    rw [rpow_add two_pos, rpow_ofNat] at upper
    rw [show (32850:ℕ) = 44+32806 by decide,pow_add, ← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_pow _ 32806]
    exact upper.trans (mul_le_mul square (pow_le_pow_left₀ zero_le_two
      (by have h := le_budget (n := n i) (k := 1) le_rfl; exact_mod_cast (by omega : 2 ≤ budget (n i) 1)) _)
      (by positivity) (by positivity))
  have dims i := (dim i).trans (dimStar i)
  have ns i : n i ≤ star i := (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (n i)).trans (dimStar i)
  have mass i : B i ≤ star i*(64*words i) := Nat.mul_le_mul (ns i) (written i)
  have hb : PBd Γ b := ((hstar.mul bits).pow A).of_le fun i => Nat.pow_le_pow_left (mass i) _
  have tt : PBd Γ fun i => ⌈IntLat.TT ct (D i) ((8 * b i)^3)⌉₊ := by
    refine ((hX.pow (76+6*((3*A+2)*ct))).mul (bits.pow ((3*A+2)*ct))).of_le fun i => ?_
    let m := star i*(64*words i)
    have m64 : 64 ≤ m :=
      (Nat.le_mul_of_pos_right 64 (wpos i)).trans (Nat.le_mul_of_pos_left _ ((npos i).trans (ns i)))
    have length : (8*b i)^3 ≤ m^(3*A+2) := by
      have small := Nat.pow_le_pow_left (mass i) A
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 small) 3).trans ?_
      rw [mul_pow,← pow_mul,mul_comm A 3,pow_add,mul_comm]
      exact Nat.mul_le_mul_left _ ((by norm_num : 8^3 ≤ (64:ℕ)^2).trans (Nat.pow_le_pow_left m64 2))
    exact (Nat.ceil_mono (IntLat.TT_mono ct (dims i) length)).trans (periodSamplerCeil_le ct _ _ (npos i))
  have stored : PBd Γ fun i => stepsOf e₀.2 (b i) * units (D i)^e₀.1 :=
    (((PBd.const 8).mul hb).pow (3*e₀.2)).mul ((unitsStar.of_le fun i => units_mono (dims i)).pow e₀.1)
  have need : PBd Γ fun i => needBound e₀ ct (D i) (b i) := (tt.max stored).add (.const 1)
  have total := (((PBd.const 2).mul need).add (.const 3)).mul ((hX.pow (16*A)).mul hb)
  obtain ⟨c,cap⟩ := (need.max (total.max (((PBd.const 2).mul hb).add (.const 1)))).exists_pow_mul
    (fun _ => le_budget (by decide : 1 ≤ (1:ℕ))) wpos
  exact ⟨c,fun i => ⟨(le_max_left _ _).trans (cap i),
    (le_max_left _ _).trans ((le_max_right _ _).trans (cap i)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (cap i))⟩⟩

end PrimeFiltration
