import SubexponentialFiltration.BinaryAscentSpec

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square Matrix Module NumberField PrimeFiltration OneField

theorem independentAscentTrial_scale {n r k D m : ℕ}
    {R X A s b : ℚ} {T : Fin n → Fin n → Fin n → ℚ} {one : Fin n → ℚ}
    {Z : Fin D → Fin r → Fin n → ℚ} {L : Fin k → Fin k → Fin r → ℚ}
    {cap : WrittenCovariance (n := n) (r := k)}
    {q G : WrittenCovariance (n := n) (r := r)} {χ : Fin r → Fin n → ℚ}
    {ans : AllowedAnswers (WrittenImprovementSig n)} {f : WrittenAscentForm n r}
    (out : (independentAscentTrial m R X A s b T one Z L cap q G χ).Out ans (some f)) :
    f.2.2 = 3*s+3*(3/2*A*X)*b := by
  classical
  unfold independentAscentTrial at out
  obtain ⟨sample,_,last⟩ := Alg.out_andThen.mp out
  obtain ⟨request,_,call⟩ := Alg.out_bind.mp last
  obtain ⟨reply,_,done⟩ := Alg.out_bind.mp call
  have eq := Alg.out_step.mp done
  cases reply with
  | inl H =>
    dsimp only [Sum.elim_inl] at eq
    split at eq
    · cases eq
      rfl
    · contradiction
  | inr L => contradiction

theorem binaryAscent_scale [Part3.Apps] [Pow2Rule] {n N m j : ℕ} [NeZero m]
    {D₀ : Matrix (Fin N) (Fin n) ℚ} {T : Fin n → Fin n → Fin n → ℚ} {one : Fin n → ℚ}
    {x : WrittenLattice n 2} {row : BinaryRowMajorants n} {det : BinaryDetMajorants n}
    {I lam Θ R X A ρ b : ℚ}
    {ans : AllowedAnswers (WrittenImprovementSig n)}
    {f : WrittenNormalizedMajorant n (writtenShapeRank ((2*j) • ω 2 1))}
    (out : (binaryAscent m j D₀ T one x row det I lam Θ R X A ρ b).Out ans (some f)) :
    f.2.2 = 3*(Θ*lam)+3*(3/2*A*X)*b := by
  unfold binaryAscent at out
  obtain ⟨_,_,last⟩ := Alg.out_andThen.mp out
  exact independentAscentTrial_scale last

end SubexponentialFiltration
