import PrimeFiltration.SmoothTotientExactAssembly
import PrimeFiltration.TableApproximationAssemblyCost

namespace PrimeFiltration

open QL QL.P01 QL.Approx OneField Matrix Module NumberField

set_option maxHeartbeats 3500000 in
/-- The split-prime search, elementary modifications, and exact output
are feasible whenever the approximation calls on the written modifications are feasible. -/
theorem smoothWithApproximation_feas {Γ : Ctx} [Pace] [Space] {m n r : Γ.ι → ℕ}
    [∀ i, NeZero (m i)] {K F : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    [∀ i, IsCyclotomicExtension {m i} ℚ (K i)] {ζ : ∀ i, K i}
    (root : ∀ i, IsPrimitiveRoot (ζ i) (m i)) (embed : ∀ i, F i →ₐ[ℚ] K i)
    (b : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i)))
    {C : ∀ i, Matrix (Fin ((root i).powerBasis ℚ).dim) (Fin (n i)) ℤ}
    (cols : ∀ i j, ∑ k, (C i k j : K i) * (ζ i)^k.val = embed i (b i j : F i))
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hT : ∀ i, IsMultiplicationTable ((b i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)) (T i))
    {U : ∀ i, LatData (F i) (Fin (r i))} {x : ∀ i, WrittenLattice (n i) (r i)}
    (enc : ∀ i, IsEncodingOf ((b i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)) (x i) (U i).lat)
    {I : Γ.ι → Interface} [∀ i, InterfaceCode (I i)]
    (ans : ∀ i, AllowedAnswers (I i)) (ok : ∀ i, (I i).Query → Prop)
    (approx : ∀ i, WrittenLattice (n i) (r i) → Alg (I i) (List (Submodule ℤ (Fin (r i) → Fin (n i) → ℚ))))
    (hm : PolyU Γ m) (large : ∀ i, 2 ≤ m i) (hn : PolyU Γ n) (hr : PolyU Γ r)
    (hN : PolyU Γ fun i => ((root i).powerBasis ℚ).dim)
    (hC : Poly Γ C) (htable : Poly Γ T) (hx : Poly Γ x)
    (room : PBd Γ fun i => (leastCyclotomicSplitPrime (m i))^(r i*r i))
    (cert : ∀ i, let θ := (b i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)
      ∀ (V : LatData (F i) (Fin (r i))) (v : WrittenLattice (n i) (r i)), IsEncodingOf θ v V.lat →
      (approx i v).Abides (ans i) (ok i) (fun raw =>
        ∃ W : List (WrittenSaturated θ V.lat), W.map Subtype.val = raw ∧
          let chain := chainOf WrittenSaturated.read W
          ⊥ ∈ chain ∧ ⊤ ∈ chain ∧ ∀ g ≤ r i,
            V.lat.polygon g ≤ V.lat.polygonOf chain g + 3/16 * periodExactTolerance (n i))) :
    let p i := leastCyclotomicSplitPrime (m i)
    letI : ∀ i, NeZero (p i) := fun i => ⟨(leastCyclotomicSplitPrime_spec (m i)).1.ne_zero⟩
    let one i := tableUnit (T i)
    let Q i := tableWrittenResidueLattice (smoothModificationRows (m i) (fun j => ⌊one i j⌋) (C i)) (T i) (x i)
    let D := Γ.ext (fun i => Matrix (Fin (r i)) (Fin (r i)) (ZMod (p i)))
      fun i A => A ∈ periodModificationMatrices (p i) (r i)
    Feas D (fun u => ans u.1) (fun u => approx u.1
      (tableModificationRecode (T u.1) (one u.1) (x u.1).2
        (tableWrittenModification (Q u.1) (T u.1) (x u.1) u.2.1)).2) →
    Feas Γ ans (fun i => smoothWithApproximation (m i) (C i) (T i) (x i) (approx i)) := by
  classical
  intro p one Q D each
  let θ i := (b i).localizationLocalization ℚ (nonZeroDivisors ℤ) (F i)
  let : ∀ i, Fact (p i).Prime := fun i => ⟨(leastCyclotomicSplitPrime_spec (m i)).1⟩
  let : ∀ i, NeZero (p i) := fun i => ⟨(leastCyclotomicSplitPrime_spec (m i)).1.ne_zero⟩
  have same (i) (j) : (b i j : F i) = θ i j := (Basis.localizationLocalization_apply ..).symm
  have unit (i) : (θ i).equivFun.symm (one i) = 1 := by
    unfold one
    rw [tableUnit_correct (hT i), LinearEquiv.symm_apply_apply]
  have coord (i) (z : 𝓞 (F i)) : (θ i).equivFun (z : F i) = fun j => (((b i).equivFun z j : ℤ) : ℚ) := by
    apply (θ i).equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_apply]
    conv_lhs => rw [← (b i).equivFun.symm_apply_apply z, Basis.equivFun_symm_apply]
    simp [← same, Algebra.smul_def]
  have rounded (i) : (fun j => ⌊one i j⌋) = (b i).equivFun 1 := by
    unfold one
    rw [tableUnit_correct (hT i), ← show ((1 : 𝓞 (F i)) : F i) = 1 from rfl, coord]
    funext j
    exact Int.floor_intCast _
  have data (i) := smoothModificationRows_span (root i) (embed i) (b i) (C i) (cols i)
  let f i := (data i).choose
  have surj (i) : Function.Surjective (f i) := (data i).choose_spec.1
  let q i := RingHom.ker (f i)
  let : ∀ i, (q i).IsMaximal := fun i => RingHom.ker_isMaximal_of_surjective (f i) (surj i)
  have hpq (i) : (p i : 𝓞 (F i)) ∈ q i := by
    change f i (p i : 𝓞 (F i)) = 0
    rw [map_natCast, ZMod.natCast_self]
  have kernel (i) : (Q i).map (periodReadTableau (θ i) (Equiv.refl (Fin (r i)))) =
      (q i • (U i).lat.carrierModule).restrictScalars ℤ := by
    unfold Q
    rw [rounded]
    exact tableWrittenResidueLattice_map (hT i) (q i) _ (data i).choose_spec.2 (enc i)
  have ho : Poly Γ one := tableUnit_poly hn htable
  have hf : Poly Γ fun i j => ⌊one i j⌋ := Poly.lam (PolyEnum.fin hn) (ho.weaken.app Poly.var).rat_floor
  have rows := smoothModificationRows_poly hm large hn hN hf hC
  have hQ : Poly Γ Q := tableWrittenResidueLattice_poly hn hr rows htable hx
  have finite (i) : (Q i).FG := Submodule.fg_span (Set.finite_range _)
  obtain ⟨D₀, splitBound⟩ := cyclotomic_splitPrime_polynomial
  have hp : PolyU Γ p := PolyU.of_bd (cyclotomic_splitPrime_poly hm large)
    ((hm.un_pow D₀).bd.of_le fun i => splitBound (m i) (large i))
  exact tableWithApproximation_feas ans ok approx same unit hpq
    (fun i => (f i).quotientKerEquivOfSurjective (surj i)) kernel hT enc
    hp hn hr room ho hQ finite htable hx cert each

end PrimeFiltration
