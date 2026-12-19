import PrimeFiltration.TableModificationChain
import PrimeFiltration.TableModificationRecode
import QL.Text.Alg.Loops.Lists

namespace PrimeFiltration

open QL QL.P01 QL.Approx OneField Module NumberField Matrix

/-- Run the approximation routine on each modification and keep its
written frame with its output chain. -/
noncomputable def tableApproximationPackets {p n δ : ℕ} [NeZero p] {I : Interface}
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (Q : Submodule ℤ (Fin δ → Fin n → ℚ)) (x : WrittenLattice n δ)
    (approx : WrittenLattice n δ → Alg I (List (Submodule ℤ (Fin δ → Fin n → ℚ)))) :
    Alg I (List (WrittenModificationPacket n δ)) :=
  Alg.mapA (periodModificationMatrices p δ) fun M =>
    let R := tableModificationRecode T one x.2 (tableWrittenModification Q T x M)
    (approx R.2).bind fun chain => Alg.step [] (R.1, chain)

/-- Assemble the exact filtration routine around one approximation routine.
Each call receives the written modification in its computed frame. -/
noncomputable def tableWithApproximation {p n δ : ℕ} [NeZero p] {I : Interface}
    (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ) (Q : Submodule ℤ (Fin δ → Fin n → ℚ))
    (x : WrittenLattice n δ)
    (approx : WrittenLattice n δ → Alg I (List (Submodule ℤ (Fin δ → Fin n → ℚ)))) :
    Alg I (List (List (List ℤ))) :=
  (tableApproximationPackets (p := p) T one Q x approx).bind fun result =>
    Alg.step [] (writtenPeriodFiltrationRaw T x (periodModificationPacketGroups p T x result))

private theorem table_forall₂_cover {α β : Type} {R : α → β → Prop}
    {l : List α} {m : List β} (h : List.Forall₂ R l m) :
    ∀ x ∈ l, ∃ y ∈ m, R x y := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨y, hy, hxy⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

set_option maxHeartbeats 2400000 in
/-- The written approximation packets cover every intrinsic modification. -/
theorem tableApproximationPackets_abides {p n δ : ℕ} [hp : Fact p.Prime] [NeZero p]
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (q : Ideal (𝓞 F)) [q.IsMaximal] (hpq : (p : 𝓞 F) ∈ q)
    (residue : (𝓞 F ⧸ q) ≃+* ZMod p)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (one : Fin n → ℚ) (unit_eq : θ.equivFun.symm one = 1)
    (hT : IsMultiplicationTable θ T)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat)
    (Q : Submodule ℤ (Fin δ → Fin n → ℚ))
    (kernel : Q.map (periodReadTableau θ (Equiv.refl (Fin δ))) = (q • U.lat.carrierModule).restrictScalars ℤ)
    {I : Interface} (ans : AllowedAnswers I) (ok : I.Query → Prop)
    (approx : WrittenLattice n δ → Alg I (List (Submodule ℤ (Fin δ → Fin n → ℚ)))) :
    (∀ (V : LatData F (Fin δ)) (v : WrittenLattice n δ), IsEncodingOf θ v V.lat →
      (approx v).Abides ans ok (fun raw =>
        ∃ W : List (WrittenSaturated θ V.lat), W.map Subtype.val = raw ∧
          let C := chainOf WrittenSaturated.read W
          ⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, V.lat.polygon g ≤ V.lat.polygonOf C g + 3/16 * periodExactTolerance n)) →
    (tableApproximationPackets (p := p) T one Q x approx).Abides ans ok
      (fun packets =>
        (∀ packet ∈ packets, ∃ S, ModificationPacketFor θ U.lat q S packet (3/16 * periodExactTolerance n)) ∧
        (∀ S, ∃ packet ∈ packets, ModificationPacketFor θ U.lat q S packet (3/16 * periodExactTolerance n))) := by
  classical
  intro spec
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let basis := writtenResidueBasisFromLattice Q x
  let S (M : Matrix (Fin δ) (Fin δ) (ZMod p)) :=
    periodRowSubspace q U.lat.carrierModule (fun i => read (basis i)) M
  let ε : ℝ := 3/16 * periodExactTolerance n
  let run (M : Matrix (Fin δ) (Fin δ) (ZMod p)) :=
    let R := tableModificationRecode T one x.2 (tableWrittenModification Q T x M)
    (approx R.2).bind fun chain => Alg.step [] (R.1, chain)
  have each (M : Matrix (Fin δ) (Fin δ) (ZMod p)) :
      (run M).Abides ans ok (fun packet => ModificationPacketFor θ U.lat q (S M) packet ε) := by
    let R := tableModificationRecode T one x.2 (tableWrittenModification Q T x M)
    obtain ⟨hB, V, eq, enc⟩ :=
      tableModificationRecode_spec q hpq hT B hB one unit_eq U x hx (S M) _
        (tableWrittenModification_map q hT B hB x U hx Q kernel M) (Classical.arbitrary _)
    refine (spec V R.2 enc).bind fun chain checked => ?_
    apply Alg.Abides.step
    refine ⟨hB, ?_⟩
    let property (L : HermitianLattice F (Fin δ)) := ∃ W : List (WrittenSaturated θ L),
      W.map Subtype.val = chain ∧
        let C := chainOf WrittenSaturated.read W
        ⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, L.polygon g ≤ L.polygonOf C g + ε
    exact Eq.mp (congrArg property eq) checked
  have all : Function.Surjective S :=
    periodRowSubspace_surjective residue.symm (writtenResidueBasisFromLattice_spec q x U hx Q kernel)
  have batch : (Alg.mapA (periodModificationMatrices p δ) run).Abides ans ok
      (fun packets => List.Forall₂ (fun M packet => ModificationPacketFor θ U.lat q (S M) packet ε)
        (periodModificationMatrices p δ) packets) :=
    ⟨Alg.Sure.mapA fun M _ => (each M).sure, Alg.Asks.mapA fun M _ => (each M).asks⟩
  refine ⟨?_,batch.asks⟩
  intro packets out
  have paired := batch.sure packets out
  constructor
  · intro packet mem
    obtain ⟨M, _, hM⟩ := table_forall₂_cover paired.flip packet mem
    exact ⟨S M, hM⟩
  · intro L
    obtain ⟨M, rfl⟩ := all L
    exact table_forall₂_cover paired M (periodModificationMatrices_mem M)

set_option maxHeartbeats 2400000 in
/-- The assembled program preserves the approximation routine's query
contract and returns the exact filtration on each completed execution. -/
theorem tableWithApproximation_abides {p n δ : ℕ} [hp : Fact p.Prime] [NeZero p]
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (q : Ideal (𝓞 F)) [q.IsMaximal] (hpq : (p : 𝓞 F) ∈ q)
    (residue : (𝓞 F ⧸ q) ≃+* ZMod p)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (one : Fin n → ℚ) (unit_eq : θ.equivFun.symm one = 1)
    (hT : IsMultiplicationTable θ T)
    (U : LatData F (Fin δ)) (x : WrittenLattice n δ) (hx : IsEncodingOf θ x U.lat)
    (Q : Submodule ℤ (Fin δ → Fin n → ℚ))
    (kernel : Q.map (periodReadTableau θ (Equiv.refl (Fin δ))) = (q • U.lat.carrierModule).restrictScalars ℤ)
    {I : Interface} (ans : AllowedAnswers I) (ok : I.Query → Prop)
    (approx : WrittenLattice n δ → Alg I (List (Submodule ℤ (Fin δ → Fin n → ℚ)))) :
    (∀ (V : LatData F (Fin δ)) (v : WrittenLattice n δ), IsEncodingOf θ v V.lat →
      (approx v).Abides ans ok (fun raw =>
        ∃ W : List (WrittenSaturated θ V.lat), W.map Subtype.val = raw ∧
          let C := chainOf WrittenSaturated.read W
          ⊥ ∈ C ∧ ⊤ ∈ C ∧ ∀ g ≤ δ, V.lat.polygon g ≤ V.lat.polygonOf C g + 3/16 * periodExactTolerance n)) →
    (tableWithApproximation (p := p) T one Q x approx).Abides ans ok
      (IsFiltrationOver θ x U.lat) := by
  intro spec
  have batch := tableApproximationPackets_abides q hpq residue B hB one unit_eq hT U x hx Q kernel ans ok approx spec
  have card : Nat.card (𝓞 F ⧸ q) = p :=
    (Nat.card_congr residue.toEquiv).trans (Nat.card_eq_fintype_card.trans (ZMod.card p))
  exact batch.bind fun packets cert =>
    Alg.Abides.step (tableModificationPackets_spec q hpq card B hB hT U.lat x hx packets cert.1 cert.2).2

end PrimeFiltration
