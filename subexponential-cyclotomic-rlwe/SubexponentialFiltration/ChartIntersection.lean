import SubexponentialFiltration.ChartPacket
import SubexponentialFiltration.WrittenParentBasis

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

/-- Recreate the selected chart preimage without scoring or recoding it. -/
noncomputable def writtenChartPreimage {n : ℕ} (m p a j : ℕ)
    (c : Fin n → List ℤ) (unit : Fin n → ℤ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n 2) (t : ResidueLine) :
    Submodule ℤ (Fin 2 → Fin n → ℚ) :=
  let q := p^(j+1)
  let s₁ := residueKernelRows p unit (fun i => (writtenResidueEval p a (c i)).val)
  let se := residueKernelRows q unit (fun i => (writtenResidueEval q (writtenTowerRoot p m a j) (c i)).val)
  writtenLiftedModification (tableWrittenResidueLattice s₁ T x) (tableWrittenResidueLattice se T x) T x t.1 t.2

/-- The exact rational-modulus carrier in the written coordinates. -/
noncomputable def intersectWrittenCharts {n : ℕ} (m p j : ℕ)
    (c : Fin n → List ℤ) (unit : Fin n → ℤ) (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) (charts : List ResidueLine) : Submodule ℤ (Fin 2 → Fin n → ℚ) :=
  ((splitRootList m p).zip charts).foldl
    (fun Y (a,t) => Y ⊓ writtenChartPreimage m p a j c unit T x t) (writtenLatticeCarrier x)

private theorem mem_fold_inf {R V β : Type} [Ring R] [AddCommGroup V] [Module R V]
    (f : β → Submodule R V) (l : List β) (Y : Submodule R V) (x : V) :
    x ∈ l.foldl (fun A b => A ⊓ f b) Y ↔ x ∈ Y ∧ ∀ b ∈ l, x ∈ f b := by
  induction l generalizing Y with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih]
    simp only [Submodule.mem_inf,List.mem_cons,forall_eq_or_imp, and_assoc]

set_option maxHeartbeats 1700000 in
theorem writtenChartPreimage_map {m p a n : ℕ} [NeZero m] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hp : ¬ p ∣ m) (ha : a < p) (split : m ∣ p-1)
    (base : IsPrimitiveRoot (a : ZMod p) m) (root : IsPrimitiveRoot ζ m)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (c : Fin n → List ℤ) (hc : ∀ i,
      RingOfIntegers.mapRingHom F.val.toRingHom (B i) =
        ∑ j ∈ Finset.range (c i).length, ((c i).getD j 0 : 𝓞 K) * root.toInteger^j)
    (unit : Fin n → ℤ) (hUnit : unit = B.equivFun 1) (hT : IsMultiplicationTable θ T)
    (U : LatData F (Fin 2)) (x : WrittenLattice n 2) (hx : IsEncodingOf θ x U.lat)
    (j : ℕ) (t : ResidueLine) :
    let P := RingHom.ker (baseFieldResidue base root F.val.toRingHom split)
    let S := writtenChartSystem hp ha base root hT B hB F.val.toRingHom split x U hx
    (writtenChartPreimage m p a j c unit T x t).map (periodReadTableau θ (Equiv.refl _)) =
      (Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(j+1) • U.lat.carrierModule).restrictScalars ℤ := by
  intro P S
  let f := F.val.toRingHom
  let χ := baseFieldResidue base root f split
  let χj := towerFieldResidue hp ha base root f j
  have eq₀ (i : Fin n) : writtenResidueEval p a (c i) = χ (B i) := by
    change writtenResidueEval p a (c i) = splitResidueHom root split base (RingOfIntegers.mapRingHom f (B i))
    rw [hc i,writtenResidueEval_spec root split base]
  have eqj (i : Fin n) : writtenResidueEval (p^(j+1)) (writtenTowerRoot p m a j) (c i) = χj (B i) := by
    change _ = writtenTowerHom hp ha base root j (RingOfIntegers.mapRingHom f (B i))
    rw [hc i,writtenTowerHom_eval]
  let Q₁ := tableWrittenResidueLattice (residueKernelRows p unit (fun i => (χ (B i)).val)) T x
  let Qe := tableWrittenResidueLattice (residueKernelRows (p^(j+1)) unit (fun i => (χj (B i)).val)) T x
  have hQ := tableResidueKernelLattice_map hT B hB χj unit hUnit hx
  change Qe.map (periodReadTableau θ (Equiv.refl _)) = _ at hQ
  have data := writtenLiftedModification_map hT B hB x U.lat.carrierModule (RingHom.ker χj) Q₁ Qe hQ t.1 t.2
  have ker : RingHom.ker χj = P^(j+1) := S.kernel j
  have frame : (fun i => periodReadTableau θ (Equiv.refl _)
      (writtenResidueBasisFromLattice Q₁ x i)) = S.frame := by
    simp only [Q₁,hUnit]
    rfl
  simp only [writtenChartPreimage,eq₀,eqj]
  change (writtenLiftedModification Q₁ Qe T x t.1 t.2).map _ = _
  rw [← ker,← frame]
  exact data

set_option maxHeartbeats 1500000 in
private theorem intersect_map_spec {F β ι V : Type} [Field F] [NumberField F]
    [AddCommGroup V] [Module ℤ V] {r : ℕ} {M : HermitianLattice F (Fin r)}
    (W : M.Saturated) (Y : Submodule ℤ V) (f : β → Submodule ℤ V)
    (is : ι → β) (l : List β) (onto : ∀ b ∈ l, ∃ i, is i = b) (mem : ∀ i, is i ∈ l)
    (φ : V →ₗ[ℤ] (Fin r → F)) (inj : Function.Injective φ)
    (parent : Y.map φ = M.carrierModule.restrictScalars ℤ)
    (I : ι → Ideal (𝓞 F)) (q : ℕ)
    (charts : ∀ i, (f (is i)).map φ = (W.1 ⊔ I i • M.carrierModule).restrictScalars ℤ)
    (detect : ∀ b : 𝓞 F, (∀ i, b ∈ I i) → ∃ y : 𝓞 F, b = (q : 𝓞 F)*y)
    (qker : ∀ i, (q : 𝓞 F) ∈ I i) (z : Fin r → F) :
    z ∈ (l.foldl (fun A b => A ⊓ f b) Y).map φ ↔
      ∃ y ∈ W.1, ∃ v ∈ M.carrierModule, z = y + q • v := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨hy,ha⟩ := (mem_fold_inf f l Y w).mp hw
    have wp : φ w ∈ M.carrierModule := parent.le (Submodule.mem_map_of_mem (f := φ) hy)
    have every (i : ι) : φ w ∈ W.1 ⊔ I i • M.carrierModule :=
      (charts i).le (Submodule.mem_map_of_mem (f := φ) (ha (is i) (mem i)))
    obtain ⟨y,hy,v,hv,eq⟩ := saturated_residue_intersection W I (q : 𝓞 F) detect wp every
    rw [Nat.cast_smul_eq_nsmul] at eq
    exact ⟨y,hy,v,hv,eq⟩
  · rintro ⟨y,hy,v,hv,rfl⟩
    let z := y+q • v
    have zp : z ∈ M.carrierModule := M.carrierModule.add_mem (W.2.le hy) (nsmul_mem hv _)
    obtain ⟨w,hw,eq⟩ := parent.ge zp
    refine ⟨w,(mem_fold_inf f l Y w).mpr ⟨hw,?_⟩,eq⟩
    intro b hb
    obtain ⟨i,rfl⟩ := onto b hb
    have inI := Submodule.smul_mem_smul (qker i) hv
    rw [Nat.cast_smul_eq_nsmul] at inI
    have zmem : z ∈ W.1 ⊔ I i • M.carrierModule :=
      Submodule.mem_sup.mpr ⟨y,hy,_,inI,rfl⟩
    obtain ⟨w',hw',read⟩ := (charts i).ge zmem
    exact (inj (read.trans eq.symm)) ▸ hw'

set_option maxHeartbeats 11000000 in
theorem intersectWrittenCharts_spec {m p n : ℕ} [NeZero m] [Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hp : ¬ p ∣ m) (split : m ∣ p-1) (root : IsPrimitiveRoot ζ m)
    (B : Basis (Fin n) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (c : Fin n → List ℤ) (hc : ∀ i,
      RingOfIntegers.mapRingHom F.val.toRingHom (B i) =
        ∑ j ∈ Finset.range (c i).length, ((c i).getD j 0 : 𝓞 K) * root.toInteger^j)
    (unit : Fin n → ℤ) (hUnit : unit = B.equivFun 1) (hT : IsMultiplicationTable θ T)
    (U : LatData F (Fin 2)) (x : WrittenLattice n 2) (hx : IsEncodingOf θ x U.lat)
    (W : U.lat.Saturated) (j : ℕ) (charts : List ResidueLine)
    (good : List.Forall₂ (fun a t => ∃ (ha : a < p) (base : IsPrimitiveRoot (a : ZMod p) m),
      let P := RingHom.ker (baseFieldResidue base root F.val.toRingHom split)
      let S := writtenChartSystem hp ha base root hT B hB F.val.toRingHom split x U hx
      ValidResidueLine p (j+1) t ∧
      Submodule.span (𝓞 F) {chartLift S.frame t} ⊔ P^(j+1) • U.lat.carrierModule =
        W.1 ⊔ P^(j+1) • U.lat.carrierModule) (splitRootList m p) charts)
    (z : Fin 2 → F) :
    z ∈ (intersectWrittenCharts m p j c unit T x charts).map (periodReadTableau θ (Equiv.refl _)) ↔
      ∃ y ∈ W.1, ∃ v ∈ U.lat.carrierModule, z = y + (p^(j+1) : ℕ) • v := by
  classical
  let l := splitRootList m p
  have length : l.length = root.integralPowerBasis.dim :=
    (splitRootList_length split).trans root.integralPowerBasis_dim.symm
  let a (i : Fin root.integralPowerBasis.dim) := l.get (i.cast length.symm)
  have ok (i : Fin root.integralPowerBasis.dim) : a i < p ∧ IsPrimitiveRoot (a i : ZMod p) m :=
    mem_splitRootList.mp (List.get_mem l _)
  let t (i : Fin root.integralPowerBasis.dim) := charts.get (i.cast (good.length_eq.symm.trans length).symm)
  have distinct : Function.Injective (fun i => (a i : ZMod p)) := by
    intro i k eq
    have h := congrArg ZMod.val eq
    have same : a i = a k := by
      simpa only [ZMod.val_natCast_of_lt (ok i).1,ZMod.val_natCast_of_lt (ok k).1] using h
    have idx := (splitRootList_nodup m p).injective_get same
    exact Fin.ext (congrArg (fun i : Fin l.length => i.val) idx)
  let f := F.val.toRingHom
  let I (i : Fin root.integralPowerBasis.dim) := RingHom.ker (towerFieldResidue hp (ok i).1 (ok i).2 root f j)
  let r := periodReadTableau θ (Equiv.refl (Fin 2))
  have inj := periodReadTableau_injective θ (Equiv.refl (Fin 2))
  have all (i : Fin root.integralPowerBasis.dim) :
      (writtenChartPreimage m p (a i) j c unit T x (t i)).map r =
        (W.1 ⊔ I i • U.lat.carrierModule).restrictScalars ℤ := by
    obtain ⟨range,base,_,eq⟩ := good.get (i.cast length.symm).isLt
      (i.cast (good.length_eq.symm.trans length).symm).isLt
    have ker : I i = (RingHom.ker (baseFieldResidue (ok i).2 root f split))^(j+1) :=
      (writtenChartSystem hp (ok i).1 (ok i).2 root hT B hB f split x U hx).kernel j
    rw [ker]
    exact (writtenChartPreimage_map hp range split base root B hB c hc unit hUnit hT U x hx j (t i)).trans
      (congrArg (Submodule.restrictScalars ℤ) eq)
  have parent : (writtenLatticeCarrier x).map r = U.lat.carrierModule.restrictScalars ℤ :=
    writtenLatticeCarrier_map θ (Equiv.refl _) x U.lat (fun v => hx.2.1 v)
  have detect (b : 𝓞 F) (h : ∀ i, b ∈ I i) : ∃ y : 𝓞 F, b = (p^(j+1) : ℕ) * y :=
    (towerFieldResidue_intersection root f hp j a (fun i => (ok i).1) (fun i => (ok i).2) distinct b).mp h
  have enumerate (b : ℕ × ResidueLine) (hb : b ∈ l.zip charts) :
      ∃ i, (a i,t i) = b := by
    obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp hb
    have d : k < root.integralPowerBasis.dim := (lt_of_lt_of_le hk (by simp [List.length_zip])).trans_eq length
    exact ⟨⟨k,d⟩,by simpa only [a,t,List.get_eq_getElem,List.getElem_zip,Fin.val_cast] using eq⟩
  have member (i : Fin root.integralPowerBasis.dim) : (a i,t i) ∈ l.zip charts := by
    have lt : i.val < (l.zip charts).length := by
      rw [List.length_zip,← good.length_eq,min_self,length]
      exact i.isLt
    exact List.mem_iff_getElem.mpr ⟨i.val,lt,by simp only [a,t,List.get_eq_getElem,List.getElem_zip,Fin.val_cast]⟩
  have qker (i : Fin root.integralPowerBasis.dim) : ((p^(j+1) : ℕ) : 𝓞 F) ∈ I i := by
    change towerFieldResidue hp (ok i).1 (ok i).2 root f j (p^(j+1) : ℕ) = 0
    rw [map_natCast,ZMod.natCast_self]
  exact intersect_map_spec W (writtenLatticeCarrier x)
    (fun b : ℕ × ResidueLine => writtenChartPreimage m p b.1 j c unit T x b.2)
    (fun i => (a i,t i)) (l.zip charts) enumerate member r inj parent I (p^(j+1)) all detect qker z

end SubexponentialFiltration
