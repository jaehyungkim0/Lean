import SubexponentialFiltration.SeedCost
import SubexponentialFiltration.WrittenParentBasis
import PrimeFiltration.PeriodFiltrationRowsCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

theorem writtenParentGram_pos {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ} (table : IsMultiplicationTable θ T)
    (U : LatData F (Fin 2)) {x : WrittenLattice n 2} (enc : IsEncodingOf θ x U.lat) :
    (periodLatticeTrGram T (periodParentRows x) x.2).PosDef := by
  obtain ⟨basis, coords⟩ := writtenParentRows_basis x enc
  let Q := periodLatticeTrGram T (periodParentRows x) x.2
  have eq : Q = trGram (x.2.map θ.equivFun.symm) (fun i => (basis i : Fin 2 → F)) := by
    change periodLatticeTrGram T (periodParentRows x) x.2 = _
    rw [periodLatticeTrGram_eq_of_table table]
    congr
    funext i a
    exact (coords i a).symm
  have real : Q.map (Rat.castHom ℝ) = Matrix.gram ℝ (fun i => U.lat.metric.emb (basis i : Fin 2 → F)) := by
    rw [eq, traceMatrix_inner U.lat.metric _ enc.2.2]
    ext i j
    exact (U.lat.metric.inner_emb _ _).symm
  exact posDef_map_ratCast_iff.mp (real.symm ▸
    posDef_gram_of_linearIndependent (U.lat.metric.realizes_emb.isBasis basis).indep)

set_option maxHeartbeats 2100000 in
theorem classicalPlaneSeed_feas {Γ : Ctx} {p n k tries : Γ.ι → ℕ} (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NeZero (p i)] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {req : ∀ i, GeneralPlaneRequest (n i+1)} {U : ∀ i, LatData (F i) (Fin 2)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ))
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) {one : ∀ i, Fin (n i+1) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (req i).1 (U i).lat)
    {A : Γ.ι → ℚ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hReq : Poly Γ req)
    (hT : Poly Γ T) (ho : Poly Γ one) (ht : PolyU Γ tries) (hA : Poly Γ A)
    (hk : PolyU Γ k) (hExp : PBd Γ fun i => 2^(k i+1)) (kpos : ∀ i, 1 ≤ k i) :
    Feas Γ (fun _ => baseAns cs) fun i => classicalPlaneSeed (p i) (k i) (tries i) (T i) (one i) (A i) (req i) := by
  let v i := classicalPlaneVector (k i) (T i) (periodParentRows (req i).1) (req i).1.2
  have hv : Poly Γ v :=
    classicalPlaneVector_poly hn.un_succ ((Poly.un_const 2).un_mul hn.un_succ) hk hT
      (periodParentRows_poly hn.un_succ (Poly.un_const 2) hReq.fst) hReq.fst.snd hExp
      (fun i => writtenParentGram_pos (table i) (U i) (enc i)) kpos
  have nz (i : Γ.ι) : (fun a => (θ i).equivFun.symm (v i a)) ≠ 0 := by
    obtain ⟨rows, coords⟩ := writtenParentRows_basis (req i).1 (enc i)
    have degF : finrank ℚ (F i) = n i+1 := by rw [finrank_eq_card_basis (θ i),Fintype.card_fin]
    have dim : 2*(n i+1) = 2*finrank ℚ (F i) := by rw [degF]
    exact (classicalPlaneVector_spec_of_dim (k := k i) (hz i) (table i) (U i).lat (U i).lat.rk_fin
      dim rows (periodParentRows (req i).1) (fun j a => (coords j a).symm) (req i).1.2 (enc i).2.2).2.1
  refine (seedFromVector_feas cs hz B hB short table hOne v₀ enc nz hp hn hReq hT ho ht hA hv).congr ?_
  intro i
  exact (classicalPlaneSeed_eq_fromVector (p i) (k i) (tries i) (T i) (one i) (A i) (req i)).symm

set_option maxHeartbeats 2300000 in
theorem classicalPlaneSeed_querySize {Γ : Ctx} {p n k tries : Γ.ι → ℕ} (cs : ℕ)
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, NeZero (p i)] [∀ i, IsCyclotomicExtension {p i} ℚ (K i)] {ζ : ∀ i, K i}
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i+1)) ℚ (F i)} {T : ∀ i, Fin (n i+1) → Fin (n i+1) → Fin (n i+1) → ℚ}
    {req : ∀ i, GeneralPlaneRequest (n i+1)} {U : ∀ i, LatData (F i) (Fin 2)}
    (hz : ∀ i, IsPrimitiveRoot (ζ i) (p i))
    (B : ∀ i, Basis (Fin (n i+1)) ℤ (𝓞 (F i))) (hB : ∀ i j, (B i j : F i) = θ i j)
    (short : ∀ i (v : Place (F i)) j, |v (θ i j)| ≤ (p i : ℝ))
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) {one : ∀ i, Fin (n i+1) → ℚ}
    (hOne : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (v₀ : ∀ i, Place (F i)) (enc : ∀ i, IsEncodingOf (θ i) (req i).1 (U i).lat)
    {A : Γ.ι → ℚ}
    (hp : PolyU Γ p) (hn : PolyU Γ n) (hReq : Poly Γ req)
    (hT : Poly Γ T) (ho : Poly Γ one) (ht : PolyU Γ tries) (hA : Poly Γ A) :
    Γ.Bdd fun i sz =>
      (classicalPlaneSeed (p i) (k i) (tries i) (T i) (one i) (A i) (req i)).Asks (baseAns cs)
        (fun q => (InterfaceCode.q q).size ≤ sz) := by
  let v i := classicalPlaneVector (k i) (T i) (periodParentRows (req i).1) (req i).1.2
  let V (i : Γ.ι) := Fin 2 → Fin (n i+1) → ℚ
  let Δ := Γ.ext V (fun i a => a = v i)
  have small : Small Γ V (fun i a => a = v i) :=
    (classicalPlaneVector_small hn.un_succ ((Poly.un_const 2).un_mul hn.un_succ) hT
      (periodParentRows_poly hn.un_succ (Poly.un_const 2) hReq.fst) hReq.fst.snd
      (fun _ => by positivity) (fun i => writtenParentGram_pos (table i) (U i) (enc i))).mono
        (fun i a h => ⟨k i,h⟩)
  have nz (i : Γ.ι) : (fun a => (θ i).equivFun.symm (v i a)) ≠ 0 := by
    obtain ⟨rows, coords⟩ := writtenParentRows_basis (req i).1 (enc i)
    have degF : finrank ℚ (F i) = n i+1 := by rw [finrank_eq_card_basis (θ i),Fintype.card_fin]
    have dim : 2*(n i+1) = 2*finrank ℚ (F i) := by rw [degF]
    exact (classicalPlaneVector_spec_of_dim (k := k i) (hz i) (table i) (U i).lat (U i).lat.rk_fin
      dim rows (periodParentRows (req i).1) (fun j a => (coords j a).symm) (req i).1.2 (enc i).2.2).2.1
  have feasible := seedFromVector_feas (Γ := Δ) cs
    (fun i => hz i.1) (fun i => B i.1) (fun i => hB i.1) (fun i => short i.1)
    (fun i => table i.1) (fun i => hOne i.1) (fun i => v₀ i.1) (fun i => enc i.1)
    (fun i => i.2.2.symm ▸ nz i.1) hp.weaken hn.weaken hReq.weaken hT.weaken ho.weaken ht.weaken
    hA.weaken Poly.var
  obtain ⟨Q,hQ,bound⟩ := feasible.asks.of_ext small
  refine ⟨Q,hQ,fun i => ?_⟩
  rw [classicalPlaneSeed_eq_fromVector]
  exact bound i (v i) rfl

end SubexponentialFiltration
