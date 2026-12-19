import SubexponentialFiltration.ChartSystem
import SubexponentialFiltration.RootTowerCompatibility
import SubexponentialFiltration.ResidueKernelRows
import SubexponentialFiltration.DeepResidueBasis

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Module NumberField

/-- Written root at precision p^(j+1). The validity lemmas rule out the
default value when the input root is primitive and p does not divide M. -/
def writtenTowerRoot (p M a j : ℕ) : ℕ := (rootTower p M a j).getD 0

section Tower

variable {p M a : ℕ} [Fact p.Prime] [NeZero M]
variable (hp : ¬ p ∣ M) (ha : a < p) (base : IsPrimitiveRoot (a : ZMod p) M)

include hp ha base in
theorem writtenTowerRoot_spec (j : ℕ) :
    rootTower p M a j = some (writtenTowerRoot p M a j) ∧ writtenTowerRoot p M a j < p^(j+1) ∧
    (writtenTowerRoot p M a j : ZMod p) = a ∧ (p : ℤ)^(j+1) ∣ (writtenTowerRoot p M a j : ℤ)^M - 1 := by
  obtain ⟨x,eq,hx,reduce,lift⟩ := rootTower_spec hp ha base j
  have value : writtenTowerRoot p M a j = x := by simp [writtenTowerRoot,eq]
  rw [value]
  exact ⟨eq,hx,reduce,lift⟩

variable {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K]
variable {ζ : K} (root : IsPrimitiveRoot ζ M)

include hp ha base in
private theorem writtenTowerRoot_base (j : ℕ) :
    IsPrimitiveRoot ((ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p))
      (writtenTowerRoot p M a j : ZMod (p^(j+1)))) M := by
  rw [map_natCast,(writtenTowerRoot_spec hp ha base j).2.2.1]
  exact base

include hp ha base in
private theorem writtenTowerRoot_pow (j : ℕ) :
    (writtenTowerRoot p M a j : ZMod (p^(j+1)))^M = 1 := by
  have d := (writtenTowerRoot_spec hp ha base j).2.2.2
  rw [← Int.natCast_pow] at d
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  simpa only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,sub_eq_zero] using z

noncomputable def writtenTowerHom (j : ℕ) : 𝓞 K →+* ZMod (p^(j+1)) :=
  (liftedResidueHom root (Nat.succ_pos j) hp (writtenTowerRoot_base hp ha base j)
    (writtenTowerRoot_pow hp ha base j)).toRingHom

theorem writtenTowerHom_gen (j : ℕ) :
    writtenTowerHom hp ha base root j root.integralPowerBasis.gen = (writtenTowerRoot p M a j : ZMod (p^(j+1))) := by
  rw [root.integralPowerBasis_gen]
  exact liftedResidueHom_root root (Nat.succ_pos j) hp (writtenTowerRoot_base hp ha base j)
    (writtenTowerRoot_pow hp ha base j)

theorem writtenTowerHom_eval (j : ℕ) (coeffs : List ℤ) :
    writtenTowerHom hp ha base root j
      (∑ i ∈ Finset.range coeffs.length, (coeffs.getD i 0 : 𝓞 K) * root.toInteger^i) =
      writtenResidueEval (p^(j+1)) (writtenTowerRoot p M a j) coeffs :=
  liftedResidueEval_spec root (Nat.succ_pos j) hp (writtenTowerRoot_base hp ha base j)
    (writtenTowerRoot_pow hp ha base j) coeffs

theorem writtenTowerHom_base (split : M ∣ p-1) (j : ℕ) :
    (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p)).comp
      (writtenTowerHom hp ha base root j) = (splitResidueHom root split base).toRingHom := by
  rw [writtenTowerHom, liftedResidueHom_compatible root (Nat.succ_pos j) hp
    (writtenTowerRoot_base hp ha base j) (writtenTowerRoot_pow hp ha base j) split]
  congr 1
  apply root.integralPowerBasis.algHom_ext
  rw [root.integralPowerBasis_gen,splitResidueHom_root,splitResidueHom_root,
    map_natCast,(writtenTowerRoot_spec hp ha base j).2.2.1]

theorem writtenTowerHom_compatible {i j : ℕ} (h : i ≤ j) :
    (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) (ZMod (p^(i+1)))).comp
      (writtenTowerHom hp ha base root j) = writtenTowerHom hp ha base root i := by
  unfold writtenTowerHom
  apply liftedResidueHom_tower_compatible root (Nat.succ_pos i) (Nat.succ_pos j) (Nat.succ_le_succ h) hp
  rw [map_natCast]
  exact rootTower_later_congr h (writtenTowerRoot_spec hp ha base i).1 (writtenTowerRoot_spec hp ha base j).1

variable {F : Type} [Field F]

noncomputable def baseFieldResidue (f : F →+* K) (split : M ∣ p-1) :
    𝓞 F →+* ZMod p := (splitResidueHom root split base).toRingHom.comp (RingOfIntegers.mapRingHom f)

noncomputable def towerFieldResidue (f : F →+* K) (j : ℕ) :
    𝓞 F →+* ZMod (p^(j+1)) := (writtenTowerHom hp ha base root j).comp (RingOfIntegers.mapRingHom f)

theorem towerFieldResidue_base (f : F →+* K) (split : M ∣ p-1) (j : ℕ) :
    (ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero j)) (ZMod p)).comp
      (towerFieldResidue hp ha base root f j) = baseFieldResidue base root f split := by
  unfold towerFieldResidue baseFieldResidue
  rw [← RingHom.comp_assoc,writtenTowerHom_base hp ha base root split]

theorem towerFieldResidue_compatible (f : F →+* K) {i j : ℕ} (h : i ≤ j) :
    (ZMod.castHom (pow_dvd_pow p (Nat.succ_le_succ h)) (ZMod (p^(i+1)))).comp
      (towerFieldResidue hp ha base root f j) = towerFieldResidue hp ha base root f i := by
  unfold towerFieldResidue
  rw [← RingHom.comp_assoc,writtenTowerHom_compatible hp ha base root h]

theorem residueRingHom_maximal (χ : 𝓞 F →+* ZMod p) : (RingHom.ker χ).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective χ (fun z =>
    ⟨(z.val : 𝓞 F),by rw [map_natCast,ZMod.natCast_zmod_val]⟩)

set_option maxHeartbeats 1800000 in
noncomputable def writtenChartSystem [NumberField F] {n : ℕ} {θ : Basis (Fin n) ℚ F}
    {T : Fin n → Fin n → Fin n → ℚ} (hT : IsMultiplicationTable θ T)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (f : F →+* K) (split : M ∣ p-1)
    (x : WrittenLattice n 2) (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) :
    LiftedChartSystem p (RingHom.ker (baseFieldResidue base root f split)) U.lat.carrierModule := by
  classical
  let χ := baseFieldResidue base root f split
  let P := RingHom.ker χ
  letI : P.IsMaximal := residueRingHom_maximal χ
  let Q := tableWrittenResidueLattice (residueKernelRows p (B.equivFun 1) (fun i => (χ (B i)).val)) T x
  have hQ : Q.map (periodReadTableau θ (Equiv.refl (Fin 2))) =
      (P • U.lat.carrierModule).restrictScalars ℤ :=
    tableResidueKernelLattice_map hT B hB χ _ rfl hx
  let χe := towerFieldResidue hp ha base root f
  have kernel (j : ℕ) : RingHom.ker (χe j) = P^(j+1) :=
    residueKernel_pow (Nat.succ_pos j) χ (χe j) (towerFieldResidue_base hp ha base root f split j)
  refine {
    χBase := χ
    kernelBase := rfl
    χ := χe
    kernel := kernel
    compatible := fun _ _ le => towerFieldResidue_compatible hp ha base root f le
    compatibleBase := towerFieldResidue_base hp ha base root f split
    frame := fun i => periodReadTableau θ (Equiv.refl _) (writtenResidueBasisFromLattice Q x i)
    basisBase := writtenResidueBasisFromLattice_spec P x U hx Q hQ
    basis := ?_ }
  intro j
  rw [kernel]
  exact writtenResidueBasis_primePower P x U hx Q hQ _

end Tower

end SubexponentialFiltration
