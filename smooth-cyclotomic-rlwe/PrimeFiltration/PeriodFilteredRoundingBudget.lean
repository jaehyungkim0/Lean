import PrimeFiltration.PeriodFilteredRoundingInvariant

namespace PrimeFiltration.OneField
open QL Matrix

variable {α : Type} [LinearOrder α] [Fintype α] [Enc α] [Enumeration α] {n r : ℕ} {s : α → ℕ}

/-- A uniform numeric envelope for fixed rounding data. The exponent is
linear in the written size and the supplied unary dimensions. -/
noncomputable def filteredRoundingEnvelope (B : Finset α)
    (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (L : (b : α) → Fin r → Fin r → Fin (s b) → ℚ)
    (P : (b : α) → Fin (s b) → Fin r → Fin r → ℚ)
    (err : α → ℚ) : ℚ :=
  2 ^ (r + B.card + (∑ b : α, s b) + leafCount X + leafCount L + leafCount P + leafCount err)

omit [LinearOrder α] in
theorem filteredRoundingEnvelope_spec (B : Finset α)
    (X : Matrix (Fin r) (Fin r) (Fin n → ℚ))
    (L : (b : α) → Fin r → Fin r → Fin (s b) → ℚ)
    (P : (b : α) → Fin (s b) → Fin r → Fin r → ℚ) (err : α → ℚ) :
    let H := filteredRoundingEnvelope B X L P err
    1 ≤ H ∧ (r : ℚ) ≤ H ∧ (B.card : ℚ) ≤ H ∧ (∀ b, (s b : ℚ) ≤ H) ∧
      (∀ i j t, |X i j t| ≤ H) ∧ (∀ b i j k, |L b i j k| ≤ H) ∧
      (∀ b k i j, |P b k i j| ≤ H) ∧ (∀ a, err a ≤ H) := by
  let m := r + B.card + (∑ b : α, s b) + leafCount X + leafCount L + leafCount P + leafCount err
  have nr (v : ℕ) (h : v ≤ m) : (v : ℚ) ≤ 2^m := by
    exact_mod_cast (Nat.lt_two_pow_self (n := v)).le.trans (Nat.pow_le_pow_right (by decide) h)
  have abs (q : ℚ) (h : leafCount q ≤ m) : |q| ≤ 2^m :=
    rat_abs_le_of_leafCount h
  change 1 ≤ (2 : ℚ)^m ∧ (r : ℚ) ≤ (2:ℚ)^m ∧ (B.card : ℚ) ≤ (2:ℚ)^m ∧ _
  refine ⟨one_le_pow₀ one_le_two, nr r (by dsimp [m]; omega), nr _ (by dsimp [m]; omega),
    fun b => nr _ ?_, fun i j t => abs _ ?_, fun b i j k => abs _ ?_, fun b k i j => abs _ ?_,
    fun b => (le_abs_self _).trans (abs _ ?_)⟩
  · have h := Finset.single_le_sum (f := s) (fun a _ => Nat.zero_le (s a)) (Finset.mem_univ b)
    dsimp [m]
    omega
  · have h : leafCount (X i j t) ≤ leafCount X :=
      (leafCount_apply_le (X i j) t).trans ((leafCount_apply_le (X i) j).trans (leafCount_apply_le X i))
    dsimp [m]
    omega
  · have h := (leafCount_apply_le (L b i j) k).trans ((leafCount_apply_le (L b i) j).trans
      ((leafCount_apply_le (L b) i).trans (leafCount_apply_le L b)))
    dsimp [m]
    omega
  · have h := (leafCount_apply_le (P b k i) j).trans ((leafCount_apply_le (P b k) i).trans
      ((leafCount_apply_le (P b) k).trans (leafCount_apply_le P b)))
    dsimp [m]
    omega
  · have h := leafCount_apply_le err b
    dsimp [m]
    omega

theorem filteredRoundingEnvelope_poly {Γ : Ctx} {α : Γ.ι → Type}
    [∀ i, LinearOrder (α i)] [∀ i, Fintype (α i)] [∀ i, Enc (α i)]
    [∀ i, Enc.Injective (α i)] [∀ i, Enumeration (α i)] {n r : Γ.ι → ℕ}
    {s : ∀ i, α i → ℕ} {B : ∀ i, Finset (α i)}
    {X : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (Fin (n i) → ℚ)}
    {L : ∀ i (b : α i), Fin (r i) → Fin (r i) → Fin (s i b) → ℚ}
    {P : ∀ i (b : α i), Fin (s i b) → Fin (r i) → Fin (r i) → ℚ}
    {err : ∀ i, α i → ℚ} (ha : PolyEnum Γ α)
    (hr : PolyU Γ r) (hs : PolyU (Γ.all α) fun q => s q.1 q.2.1)
    (hB : Poly Γ B) (hX : Poly Γ X) (hL : Poly Γ L) (hP : Poly Γ P) (hErr : Poly Γ err) :
    Poly Γ fun i => filteredRoundingEnvelope (B i) (X i) (L i) (P i) (err i) := by
  have ssum : PolyU Γ fun i => ∑ b : α i, s i b :=
    Poly.finset_sum_un (Poly.finset_univ ha) (hs.le (Ctx.Le.extMono (fun _ _ _ => trivial)))
  have k := (((((hr.un_add hB.finset_card).un_add ssum).un_add hX.un_leafCount).un_add
    hL.un_leafCount).un_add hP.un_leafCount).un_add hErr.un_leafCount
  exact (Poly.const (2 : ℚ)).rat_pow k

end PrimeFiltration.OneField
