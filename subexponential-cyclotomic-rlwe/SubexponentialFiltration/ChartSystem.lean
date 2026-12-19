import SubexponentialFiltration.ChartCompatibility
import SubexponentialFiltration.PrimePowerDigits

namespace SubexponentialFiltration

open QL Module NumberField

/-- A consistent sequence of quotient maps at the powers of one prime,
together with the same integral frame at every depth. -/
structure LiftedChartSystem {F : Type} [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (P : Ideal (𝓞 F)) (U : Submodule (𝓞 F) (Fin 2 → F)) where
  χBase : 𝓞 F →+* ZMod p
  kernelBase : RingHom.ker χBase = P
  χ : (j : ℕ) → 𝓞 F →+* ZMod (p^(j+1))
  kernel : ∀ j, RingHom.ker (χ j) = P^(j+1)
  compatible : ∀ i j (le : i ≤ j),
    (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ le)) (ZMod (p^(i+1)))).comp (χ j) = χ i
  compatibleBase : ∀ j, (ZMod.castHom (dvd_pow_self p (show j+1 ≠ 0 by omega)) (ZMod p)).comp (χ j) = χBase
  frame : Fin 2 → Fin 2 → F
  basisBase : IsResidueBasis (RingHom.ker χBase) U frame
  basis : ∀ j, IsResidueBasis (RingHom.ker (χ j)) U frame

namespace LiftedChartSystem

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {P : Ideal (𝓞 F)} {U : Submodule (𝓞 F) (Fin 2 → F)} (S : LiftedChartSystem p P U)

theorem surjective (j : ℕ) : Function.Surjective (S.χ j) := by
  intro z
  obtain ⟨t,eq⟩ := ZMod.natCast_zmod_surjective z
  exact ⟨t,(map_natCast (S.χ j) t).trans eq⟩

noncomputable def coords (j : ℕ) : U →+ (Fin 2 → ZMod (p^(j+1))) :=
  residueCoordinates (S.χ j) (S.basis j) (S.surjective j)

theorem coords_reduce {i j : ℕ} (h : i ≤ j) (v : U) :
    (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) (ZMod (p^(i+1)))) ∘ S.coords j v =
      S.coords i v :=
  residueCoordinates_compatible (S.χ j) (S.χ i) (S.basis j) (S.basis i)
    (S.surjective j) (S.surjective i) _ (S.compatible i j h) v

end LiftedChartSystem

set_option maxHeartbeats 1900000 in
theorem exists_saturatedLine_charts {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {P : Ideal (𝓞 F)} [P.IsMaximal]
    {M : HermitianLattice F (Fin 2)} (S : LiftedChartSystem p P M.carrierModule)
    (W : M.Saturated) (rank : moduleRank W.1 = 1) :
    ∃ best : ℕ → ResidueLine, (∀ j, ValidResidueLine p (j+1) (best j)) ∧
      (∀ j, (best (j+1)).1 = (best j).1 ∧ (best (j+1)).2 % p^(j+1) = (best j).2) ∧
      ∀ j t, ValidResidueLine p (j+1) t →
        (W.1 ≤ Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(j+1) • M.carrierModule ↔ best j = t) := by
  classical
  obtain ⟨z,mem,survives,gen⟩ := saturatedLine_lifted_generator W rank P
  let v : M.carrierModule := ⟨z,W.2.le mem⟩
  have surv : v.1 ∉ RingHom.ker S.χBase • M.carrierModule := by
    rw [S.kernelBase]
    exact survives
  have baseSurj : Function.Surjective S.χBase := by
    intro z
    obtain ⟨t,eq⟩ := ZMod.natCast_zmod_surjective z
    exact ⟨t,(map_natCast S.χBase t).trans eq⟩
  have prime (j : ℕ) : IsUnit (S.coords j v 0) ∨ IsUnit (S.coords j v 1) :=
    residueCoordinates_primitive (e := j+1) (by omega) (S.χ j) S.χBase (S.basis j) S.basisBase
      (S.surjective j) baseSurj (S.compatibleBase j) v surv
  choose a ha rep using fun j => residueLineModule_exists (p := p) (e := j+1) (by omega) (S.coords j v) (prime j)
  refine ⟨a,ha,?_,?_⟩
  · intro j
    have eq := residueChart_reduce (e := j+1) (f := j+2) (by omega) (by omega)
      (ha j) (ha (j+1)) (rep (j+1)) (by rw [S.coords_reduce (i := j) (j := j+1) (by omega)]; exact rep j)
    change ((a (j+1)).1,(a (j+1)).2 % p^(j+1)) = a j at eq
    have first := congrArg Prod.fst eq
    have second := congrArg Prod.snd eq
    exact ⟨first,second⟩
  · intro j t ht
    rw [← S.kernel j]
    exact residueChart_correct_iff (by omega) (S.χ j) (S.basis j) (S.surjective j) v mem W.2.le
      (by rw [S.kernel j]; exact gen _) (ha j) ht (rep j)

/-- If a chart contains the saturated line then its full preimage is
the line plus the indicated ideal multiple of the parent. -/
theorem saturatedChart_eq {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {P : Ideal (𝓞 F)} [P.IsMaximal] {M : HermitianLattice F (Fin 2)}
    (S : LiftedChartSystem p P M.carrierModule) (W : M.Saturated)
    (rank : moduleRank W.1 = 1) (j : ℕ) (t : ResidueLine) (ht : ValidResidueLine p (j+1) t)
    (keep : W.1 ≤ Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(j+1) • M.carrierModule) :
    Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(j+1) • M.carrierModule =
      W.1 ⊔ P^(j+1) • M.carrierModule := by
  classical
  obtain ⟨z,hz,survives,_⟩ := saturatedLine_lifted_generator W rank P
  let u : M.carrierModule := ⟨z,W.2.le hz⟩
  have baseSurj : Function.Surjective S.χBase := fun b =>
    ⟨(b.val : 𝓞 F),by rw [map_natCast,ZMod.natCast_zmod_val]⟩
  have primitive := residueCoordinates_primitive (e := j+1) (Nat.succ_pos j) (S.χ j) S.χBase
    (S.basis j) S.basisBase (S.surjective j) baseSurj (S.compatibleBase j) u
    (by simpa only [S.kernelBase] using survives)
  let red := S.coords j
  obtain ⟨b,hb,span⟩ := residueLineModule_exists (p := p) (e := j+1) (Nat.succ_pos j) (red u) primitive
  have rz : red u ∈ residueLineModule (p^(j+1)) t := by
    apply (mem_chartCarrier (S.χ j) (S.basis j) (S.surjective j) t u).mp
    rw [S.kernel j]
    exact keep hz
  have le : residueLineModule (p^(j+1)) b ≤ residueLineModule (p^(j+1)) t := by
    rw [span]
    exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr rz)
  have bt := residueLineModule_le_eq (by omega) hb ht le
  have rd : residueLineVector (p^(j+1)) t ∈ Submodule.span (ZMod (p^(j+1))) {red u} := by
    rw [← span,bt]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp rd
  obtain ⟨a,ha⟩ := S.surjective j c
  let w : M.carrierModule := ⟨chartLift S.frame t,chartLift_mem (S.basis j).mem t⟩
  have diff : red (w-a • u) = 0 := by
    change residueCoordinates (S.χ j) (S.basis j) (S.surjective j) (w-a • u) = 0
    rw [map_sub,residueCoordinates_smul,residueCoordinates_chart,ha]
    change residueLineVector (p^(j+1)) t - c • red u = 0
    rw [hc,sub_self]
  have md := (residueCoordinates_zero (S.χ j) (S.basis j) (S.surjective j) (w-a • u)).mp diff
  rw [S.kernel j] at md
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le keep le_sup_right)
  apply Submodule.span_le.mpr
  intro x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact Submodule.mem_sup.mpr ⟨a • z,W.1.smul_mem a hz,(w-a • u).1,md,
    by change a • z + (chartLift S.frame t - a • z) = _; abel⟩

end SubexponentialFiltration
