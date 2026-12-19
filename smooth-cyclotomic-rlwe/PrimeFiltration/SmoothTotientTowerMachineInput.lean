import PrimeFiltration.SmoothTotientTowerTableRun
import PrimeFiltration.SmoothDegreePresentation
import QL.Data.Basic.Prefix

namespace PrimeFiltration

open QL NumberField Module OneField

/-- The recursive program receives the unary conductor, the field generators,
the stage number, and the rank-two shear. -/
abbrev SmoothTowerMachineData := Σ n : ℕ, List Unit × List ℕ × ℕ × ℕ × (Fin n → ℚ)

def SmoothTowerMachineData.conductor (x : SmoothTowerMachineData) : ℕ := x.2.1.length

def SmoothTowerMachineData.exponents (x : SmoothTowerMachineData) : List ℕ := x.2.2.1

def SmoothTowerMachineData.level (x : SmoothTowerMachineData) : ℕ := x.2.2.2.1

def SmoothTowerMachineData.scale (x : SmoothTowerMachineData) : ℕ := x.2.2.2.2.1

def SmoothTowerMachineData.shear (x : SmoothTowerMachineData) : Fin x.1 → ℚ := x.2.2.2.2.2

structure SmoothTowerMachineData.Valid (x : SmoothTowerMachineData) : Prop where
  large : 2 < x.conductor
  length : x.exponents.length ≤ x.conductor
  generators : letI : NeZero x.conductor := ⟨(Nat.zero_lt_of_lt large).ne'⟩
    ∃ gs : List (ZMod x.conductor)ˣ,
      gs.map (fun g => g.val.val) = x.exponents ∧
        IsTotallyReal (cyclotomicFixedField (CyclotomicField x.conductor ℚ) gs)
  dimension : letI : NeZero x.conductor := ⟨(Nat.zero_lt_of_lt large).ne'⟩
    x.1 = writtenTowerDimension x.conductor x.level x.exponents
  level_le : x.level ≤ Nat.log 2 x.conductor
  dyadic : IsPow2 (x.scale : ℚ)
  quality : letI : NeZero x.conductor := ⟨(Nat.zero_lt_of_lt large).ne'⟩
    primePowerTowerQuality x.conductor (writtenFieldPrimeCap x.conductor x.exponents) ≤ x.scale
  reset : WrittenImprovementPlaneInput (x.1*x.conductor) x.scale (writtenImprovementPlaneQuery x.scale x.shear)

abbrev SmoothTowerMachineQuery (j : ℕ) :=
  {x : SmoothTowerMachineData // x.Valid ∧ x.level = j}

abbrev smoothTowerMachineSig (j : ℕ) : Interface :=
  ⟨SmoothTowerMachineQuery j, fun q => WrittenPlaneReply q.1.1⟩

instance (j : ℕ) : InterfaceCode (smoothTowerMachineSig j) :=
  ⟨fun q => enc q.1, fun _ => inferInstanceAs (Enc (WrittenPlaneReply _))⟩

theorem smoothTowerMachineData_conductor_poly {Γ : Ctx} {x : Γ.ι → SmoothTowerMachineData}
    (h : Poly Γ x) : PolyU Γ fun i => (x i).conductor :=
  h.sigma_snd.fst.un_length

theorem smoothTowerMachineData_dimension_poly {Γ : Ctx} {x : Γ.ι → SmoothTowerMachineData}
    (h : Poly Γ x) : PolyU Γ fun i => (x i).1 :=
  h.sigma_snd.snd.snd.snd.snd.un_dim

theorem smoothTowerMachineData_query_poly {Γ : Ctx} {x : Γ.ι → SmoothTowerMachineData}
    (h : Poly Γ x) : Poly Γ fun i => writtenImprovementPlaneQuery (x i).scale (x i).shear :=
  writtenImprovementPlaneQuery_poly h.sigma_snd.snd.snd.snd.fst h.sigma_snd.snd.snd.snd.snd

theorem smoothTowerMachineQuery_zero_poly :
    Poly ⟨Σ j, (smoothTowerMachineSig j).Query, fun p => InterfaceCode.q p.2,
      fun q => leafCount (q.2.1 : SmoothTowerMachineData)⟩ fun p => p.1 = 0 := by
  let Γ : Ctx := ⟨Σ j, (smoothTowerMachineSig j).Query, fun p => InterfaceCode.q p.2,
    fun q => leafCount (q.2.1 : SmoothTowerMachineData)⟩
  have h : Poly Γ fun p => (p.2.1 : SmoothTowerMachineData) := Poly.given
  exact (h.sigma_snd.snd.snd.fst.eq (QL.Poly.const 0)).congr_iff fun p => by
    change p.2.1.level = 0 ↔ p.1 = 0
    rw [p.2.2.2]

end PrimeFiltration
