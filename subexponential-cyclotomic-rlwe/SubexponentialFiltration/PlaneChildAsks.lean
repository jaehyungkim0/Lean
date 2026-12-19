import SubexponentialFiltration.ShearSize
import SubexponentialFiltration.StageCalibration
import SubexponentialFiltration.BinaryImprove
import SubexponentialFiltration.ValueAscent

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix

def SmallShearQuery {n : ℕ} (p R : ℕ) (X : ℚ) (w : WrittenShearQuery n) : Prop :=
  w.1 = R ∧ w.2.2 = X ∧ ∀ a, (w.2.1 a).den ≤ 16*p*R ∧ |w.2.1 a| ≤ 1

theorem independentAscentTrial_shearAsks {n r k D m R : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hR : 0 < R) (X A s b : ℚ) (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (Z : Fin D → Fin r → Fin n → ℚ) (L : Fin k → Fin k → Fin r → ℚ)
    (cap : WrittenCovariance (n := n) (r := k)) (q G : WrittenCovariance (n := n) (r := r))
    (χ : Fin r → Fin n → ℚ) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    (independentAscentTrial m (R : ℚ) X A s b T one Z L cap q G χ).Asks ans
      (Sum.elim (fun _ => True) (SmallShearQuery (n*m) R X)) := by
  unfold independentAscentTrial
  apply Alg.Asks.andThen
  · apply Alg.Asks.bind
    · exact Alg.Asks.inl (fun _ _ => trivial)
    · exact fun _ _ => .step
  · intro a out
    obtain ⟨val, hv, test⟩ := Alg.out_bind.mp out
    have chosen : val = a := by
      have eq := Alg.out_step.mp test
      split at eq
      · exact (Option.some.inj eq).symm
      · contradiction
    subst a
    obtain ⟨u,sampled,eq⟩ := Alg.out_bind.mp (Alg.out_inl.mp hv)
    rw [Alg.out_step.mp eq]
    apply Alg.Asks.step_bind
    apply Alg.Asks.bind
    · apply Alg.Asks.ask
      refine ⟨rfl,rfl,?_⟩
      intro t
      exact writtenImprovementReduction_shearSize (Nat.mul_pos hn hm) hR T χ _ _ t
    · exact fun _ _ => .step

theorem binaryAscent_shearAsks [Part3.Apps] [Pow2Rule] {n N m j R : ℕ} [NeZero m]
    (hn : 0 < n) (hR : 0 < R) (D₀ : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (I lam Θ X A ρ b : ℚ) (ans : AllowedAnswers (WrittenImprovementSig n)) :
    (binaryAscent m j D₀ T one x row det I lam Θ R X A ρ b).Asks ans
      (Sum.elim (fun _ => True) (SmallShearQuery (n*m) R X)) := by
  unfold binaryAscent
  apply Alg.Asks.andThen
  · exact Alg.Asks.inl (fun _ _ => trivial)
  · intro a _
    exact independentAscentTrial_shearAsks (NeZero.pos m) hn hR _ _ _ _ _ _ _ _ _ _ _ _ _

theorem binaryPass_asks {S : Interface} {n tries : ℕ} {indices : List ℕ} {degree : ℕ → ℕ}
    {initial : BinaryRows n} {step : (j : ℕ) → BinaryRows n → Alg S (Option (StoredRow n (degree j)))}
    {ans : AllowedAnswers S} {ok : S.Query → Prop}
    (ask : ∀ j ∈ indices, ∀ rows, (step j rows).Asks ans ok) :
    (binaryPass indices degree tries initial step).Asks ans ok := by
  unfold binaryPass
  apply Alg.Asks.bind
  · refine Alg.Asks.forEachUntil (l := indices) (f := binaryPassRound degree tries step) (ans := ans)
      (ok := ok) (fun _ _ => True) trivial ?_ ?_
    · exact fun _ _ _ _ _ _ _ _ => trivial
    · intro u j v rows eq _
      unfold binaryPassRound
      refine (ask j (by rw [eq]; simp) rows).tries.bind ?_
      exact fun _ _ => .step
  · exact fun _ _ => .step

theorem ascendingTable_shearAsks [Part3.Apps] [Pow2Rule] {n N m J A P attempts : ℕ} [NeZero m]
    (hn : 0 < n) (hA : 0 < A) (Θ : ℕ → ℕ) (D₀ : Matrix (Fin N) (Fin n) ℚ)
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (x : WrittenLattice n 2)
    (X Xinner : ℚ) (r : ℕ → ℚ) (rows : BinaryRows n) (det : BinaryDetMajorants n)
    (ans : AllowedAnswers (WrittenImprovementSig n)) :
    (ascendingTable m J A P attempts Θ D₀ T one x X Xinner r rows det).Asks ans
      (Sum.elim (fun _ => True) (fun w => ∃ j, 2 ≤ j ∧ j ≤ J ∧
        SmallShearQuery (n*m) (A*binaryAspectMultiplier (2*j)) Xinner w)) := by
  unfold ascendingTable
  apply binaryPass_asks
  intro j mem rows
  have idx := List.mem_range'_1.mp mem
  unfold binaryStage binaryNormalizeAttempt
  have asp : 0 < A*binaryAspectMultiplier (2*j) := Nat.mul_pos hA (by unfold binaryAspectMultiplier; positivity)
  apply Alg.Asks.bind
  · refine (binaryAscent_shearAsks hn asp D₀ T one x _ det _ _ _ _ _ _ _ ans).mono ?_
    intro q
    cases q with
    | inl => exact fun _ => trivial
    | inr w => exact fun hw => ⟨j,idx.1,by omega,hw⟩
  · intro a _
    cases a <;> exact .step

end SubexponentialFiltration

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix

def BinaryShearInputs {n : ℕ} (m J A : ℕ) (w : WrittenShearQuery n) : Prop :=
  ∃ j, 2 ≤ j ∧ j ≤ J ∧ SmallShearQuery (n*m) (A*binaryAspectMultiplier (2*j)) (stageChildCutoff m n) w

theorem binaryImprove_shearAsks [Part3.Apps] [Pow2Rule] {n N m J A R c attempts : ℕ} [NeZero m]
    (hA : 0 < A) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ) (x : WrittenLattice (n+1) 2)
    (X : ℚ) (seed : StoredRow (n+1) 1) (ans : AllowedAnswers (WrittenImprovementSig (n+1))) :
    (binaryImprove m J A R c attempts D₀ T one x X seed).Asks ans
      (Sum.elim (fun _ => True) (BinaryShearInputs m J A)) := by
  unfold binaryImprove
  apply Alg.Asks.andThen
  · exact Alg.Asks.inl (fun _ _ => trivial)
  · intro a _
    apply Alg.Asks.andThen
    · exact ascendingTable_shearAsks (Nat.succ_pos n) hA _ _ _ _ _ _ _ _ _ _ ans
    · exact fun _ _ => Alg.Asks.inl (fun _ _ => trivial)

theorem valueAscent_shearAsks [Part3.Apps] [Pow2Rule] {n N m J A j₀ : ℕ} [NeZero m]
    (hA : 0 < A) (D₀ : Matrix (Fin N) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ) (x : WrittenLattice (n+1) 2)
    (X : ℚ) (seed : StoredRow (n+1) 1) (ans : AllowedAnswers (WrittenImprovementSig (n+1))) :
    (valueAscent m J A j₀ D₀ T one x X seed).Asks ans
      (Sum.elim (fun _ => True) (BinaryShearInputs m J A)) := by
  unfold valueAscent
  apply Alg.Asks.andThen
  · exact Alg.Asks.inl (fun _ _ => trivial)
  · exact fun _ _ => ascendingTable_shearAsks (Nat.succ_pos n) hA _ _ _ _ _ _ _ _ _ _ ans

end SubexponentialFiltration
