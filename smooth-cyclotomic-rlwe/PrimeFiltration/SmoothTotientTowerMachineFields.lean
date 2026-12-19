import PrimeFiltration.SmoothTotientTowerMachineInput

namespace PrimeFiltration

open QL QL.P01 QL.Approx QL.Boot Matrix Module NumberField OneField

/-- The field data shared by each recursive call. Only the conductor and
the exponents are written. -/
structure SmoothTowerOrigin where
  conductor : ℕ
  large : 2 < conductor
  exponents : List ℕ
  size : exponents.length ≤ conductor
  valid : letI : NeZero conductor := ⟨(Nat.zero_lt_of_lt large).ne'⟩
    ∃ gs : List (ZMod conductor)ˣ, gs.map (fun g => g.val.val) = exponents ∧
      IsTotallyReal (cyclotomicFixedField (CyclotomicField conductor ℚ) gs)

namespace SmoothTowerOrigin

instance (x : SmoothTowerOrigin) : NeZero x.conductor := ⟨(Nat.zero_lt_of_lt x.large).ne'⟩

abbrev Ambient (x : SmoothTowerOrigin) := CyclotomicField x.conductor ℚ
noncomputable def generator (x : SmoothTowerOrigin) : x.Ambient :=
  IsCyclotomicExtension.zeta x.conductor ℚ x.Ambient

theorem primitive (x : SmoothTowerOrigin) : IsPrimitiveRoot x.generator x.conductor :=
  IsCyclotomicExtension.zeta_spec x.conductor ℚ x.Ambient

noncomputable abbrev cap (x : SmoothTowerOrigin) := writtenFieldPrimeCap x.conductor x.exponents
noncomputable def finalGenerators (x : SmoothTowerOrigin) := x.valid.choose

instance (x : SmoothTowerOrigin) : IsTotallyReal (cyclotomicFixedField x.Ambient x.finalGenerators) :=
  x.valid.choose_spec.2

theorem cap_eq (x : SmoothTowerOrigin) :
    x.cap = degreePrimeCap (finrank ℚ (cyclotomicFixedField x.Ambient x.finalGenerators)) := by
  change degreePrimeCap (writtenFieldDegree x.conductor x.exponents) = _
  rw [← x.valid.choose_spec.1, writtenFieldDegree_eq x.primitive]
  rfl

theorem cap_two_le (x : SmoothTowerOrigin) : 2 ≤ x.cap := degreePrimeCap_two_le _

theorem cap_le_totient (x : SmoothTowerOrigin) : x.cap ≤ totientPrimeCap x.conductor := by
  rw [x.cap_eq]
  apply degreePrimeCap_mono_of_dvd (Nat.totient_pos.mpr (NeZero.pos _))
  have eq := finrank_mul_finrank ℚ (cyclotomicFixedField x.Ambient x.finalGenerators) x.Ambient
  rw [IsCyclotomicExtension.Rat.finrank x.conductor x.Ambient] at eq
  exact ⟨_,eq.symm⟩

theorem cap_le_conductor (x : SmoothTowerOrigin) : x.cap ≤ x.conductor :=
  x.cap_le_totient.trans (totientPrimeCap_le_conductor x.large.le)

theorem cap_poly {Γ : Ctx} {x : Γ.ι → SmoothTowerOrigin}
    (hp : PolyU Γ fun i => (x i).conductor) (hg : Poly Γ fun i => (x i).exponents) :
    PolyU Γ fun i => (x i).cap := writtenFieldPrimeCap_poly hp hg

noncomputable def data (x : SmoothTowerOrigin) (j : ℕ) :=
  writtenTowerTables x.conductor j x.exponents

noncomputable abbrev dimension (x : SmoothTowerOrigin) (j : ℕ) :=
  writtenTowerDimension x.conductor j x.exponents

noncomputable abbrev index (x : SmoothTowerOrigin) (j : ℕ) := x.dimension j - 1

private theorem existsStages (x : SmoothTowerOrigin) :
    ∃ g : ℕ → List (ZMod x.conductor)ˣ,
      (∀ j, (g j).map (fun u => u.val.val) = writtenTowerExponents x.conductor j x.exponents) ∧
      g (Nat.log 2 x.conductor) = x.finalGenerators ∧
      let F j := cyclotomicFixedField x.Ambient (g j)
      (∀ j, IsTotallyReal (F j)) ∧ finrank ℚ (F 0) = 1 ∧
      ∃ incl : ∀ j, F j ≤ F (j+1),
        ∀ j, letI : Algebra (F j) (F (j+1)) := (IntermediateField.inclusion (incl j)).toRingHom.toAlgebra
        finrank (F j) (F (j+1)) ≤ x.cap := by
  have sm : DegreeSmooth (finrank ℚ (cyclotomicFixedField x.Ambient x.finalGenerators)) x.cap := by
    rw [x.cap_eq]
    exact degreePrimeCap_smooth finrank_pos
  have h := writtenTowerExponents_degree_spec x.primitive x.finalGenerators sm
    ((by decide : 1 ≤ 2).trans x.cap_two_le)
  have code : x.finalGenerators.map (fun g => g.val.val) = x.exponents := x.valid.choose_spec.1
  rwa [code] at h

noncomputable def stages (x : SmoothTowerOrigin) := x.existsStages.choose

noncomputable def field (x : SmoothTowerOrigin) (j : ℕ) : IntermediateField ℚ x.Ambient :=
  cyclotomicFixedField x.Ambient (x.stages j)

instance (x : SmoothTowerOrigin) (j : ℕ) : IsTotallyReal (x.field j) :=
  x.existsStages.choose_spec.2.2.1 j

theorem bottom (x : SmoothTowerOrigin) : finrank ℚ (x.field 0) = 1 :=
  x.existsStages.choose_spec.2.2.2.1

theorem included (x : SmoothTowerOrigin) (j : ℕ) : x.field j ≤ x.field (j+1) :=
  x.existsStages.choose_spec.2.2.2.2.choose j

theorem relative (x : SmoothTowerOrigin) (j : ℕ) :
    letI : Algebra (x.field j) (x.field (j+1)) := (IntermediateField.inclusion (x.included j)).toRingHom.toAlgebra
    finrank (x.field j) (x.field (j+1)) ≤ x.cap :=
  x.existsStages.choose_spec.2.2.2.2.choose_spec j

theorem reaches (x : SmoothTowerOrigin) :
    x.field (Nat.log 2 x.conductor) = cyclotomicFixedField x.Ambient x.finalGenerators :=
  congrArg (cyclotomicFixedField x.Ambient) x.existsStages.choose_spec.2.1

theorem encodeStages (x : SmoothTowerOrigin) (j : ℕ) :
    (x.stages j).map (fun u => u.val.val) = writtenTowerExponents x.conductor j x.exponents :=
  x.existsStages.choose_spec.1 j

theorem dimensions (x : SmoothTowerOrigin) (j : ℕ) :
    x.dimension j = finrank ℚ (x.field j) ∧ x.dimension j ≤ x.conductor := by
  obtain ⟨_,rank,upper,_⟩ := writtenTowerTables_spec x.primitive x.exponents x.stages x.encodeStages x.included
  exact ⟨rank j,upper j⟩

theorem index_succ (x : SmoothTowerOrigin) (j : ℕ) : x.index j+1 = x.dimension j := by
  have p : 0 < x.dimension j := by rw [(x.dimensions j).1]; exact finrank_pos
  change x.dimension j - 1 + 1 = x.dimension j
  omega

noncomputable def multiplication (x : SmoothTowerOrigin) (j : ℕ) (a b c : Fin (x.index j+1)) : ℚ :=
  (x.data j).1.2.1 (Fin.cast (x.index_succ j) a) (Fin.cast (x.index_succ j) b) (Fin.cast (x.index_succ j) c)

noncomputable def inclusion (x : SmoothTowerOrigin) (j : ℕ) :
    Matrix (Fin (x.index (j+1)+1)) (Fin (x.index j+1)) ℚ :=
  fun i k => (x.data j).2 (Fin.cast (x.index_succ (j+1)) i) (Fin.cast (x.index_succ j) k)

noncomputable def unit (x : SmoothTowerOrigin) (j : ℕ) (a : Fin (x.index j+1)) : ℚ :=
  (x.data j).1.2.2 (Fin.cast (x.index_succ j) a)

theorem ambientDimension (x : SmoothTowerOrigin) :
    (x.primitive.powerBasis ℚ).dim = x.conductor.totient :=
  (x.primitive.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank ..)

noncomputable def coordinates (x : SmoothTowerOrigin) (j : ℕ) :
    Matrix (Fin (x.primitive.powerBasis ℚ).dim) (Fin (x.index j+1)) ℚ :=
  fun i k => (x.data j).1.1 (Fin.cast x.ambientDimension i) (Fin.cast (x.index_succ j) k)

theorem existsBasis [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (x : SmoothTowerOrigin) :
    ∃ B : ∀ j, Basis (Fin (x.index j+1)) ℤ (𝓞 (x.field j)),
      let θ j := (B j).localizationLocalization ℚ (nonZeroDivisors ℤ) (x.field j)
      (∀ j i, (x.coordinates j).col i = (x.primitive.powerBasis ℚ).basis.equivFun ((B j i : x.field j) : x.Ambient)) ∧
      (∀ j (v : Place (x.field j)) i, |v (θ j i)| ≤ x.conductor) ∧
      (∀ j, IsMultiplicationTable (θ j) (x.multiplication j)) ∧
      (∀ j, (θ j).equivFun.symm (x.unit j) = 1) ∧
      ∀ j i k, x.inclusion j i k = (θ (j+1)).repr (IntermediateField.inclusion (x.included j) (θ j k)) i := by
  let : ∀ j, IsTotallyReal (cyclotomicFixedField x.Ambient (x.stages j)) :=
    fun j => inferInstanceAs (IsTotallyReal (x.field j))
  obtain ⟨_,B,cols,small,product,units,inc,_⟩ :=
    writtenTowerTables_solver x.primitive x.large x.exponents x.stages x.encodeStages x.included x.relative x.bottom ⊤
  exact ⟨B,cols,small,product,units,inc⟩

end SmoothTowerOrigin

def SmoothTowerMachineData.origin (x : SmoothTowerMachineData) (h : x.Valid) : SmoothTowerOrigin :=
  ⟨x.conductor,h.large,x.exponents,h.length,h.generators⟩

end PrimeFiltration
