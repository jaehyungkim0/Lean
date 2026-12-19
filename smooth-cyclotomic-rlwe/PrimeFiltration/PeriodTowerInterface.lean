import PrimeFiltration.PeriodTowerCorrectSize
import PrimeFiltration.PeriodTowerDepth
import PrimeFiltration.PeriodTowerQuality

namespace PrimeFiltration.OneField

open QL

/-- All data passed between tower levels are written numbers and a
period-coordinate shear. The proof fields describe the permitted calls. -/
abbrev PeriodTowerPlaneData := Σ d : ℕ, ℕ × ℕ × (Fin d → ℚ)

def PeriodTowerPlaneData.conductor (q : PeriodTowerPlaneData) : ℕ := q.2.1

def PeriodTowerPlaneData.scale (q : PeriodTowerPlaneData) : ℕ := q.2.2.1

def PeriodTowerPlaneData.shear (q : PeriodTowerPlaneData) : Fin q.1 → ℚ := q.2.2.2

def PeriodTowerPlaneData.query (q : PeriodTowerPlaneData) : WrittenShearQuery q.1 :=
  writtenImprovementPlaneQuery q.scale q.shear

structure PeriodTowerPlaneData.Valid (q : PeriodTowerPlaneData) : Prop where
  prime : q.conductor.Prime
  odd : 2 < q.conductor
  degree_pos : 0 < q.1
  degree_dvd : q.1 ∣ (q.conductor - 1)/2
  dyadic : IsPow2 (q.scale : ℚ)
  conductor_le : q.conductor ≤ q.scale
  quality_le : periodTowerQuality q.conductor (periodTowerPrimeBound q.conductor) ≤ q.scale
  reset : WrittenImprovementPlaneInput q.conductor q.scale q.query

/-- The stage number is the remaining number of prime divisions. -/
abbrev PeriodTowerQuery (depth : ℕ) :=
  {q : PeriodTowerPlaneData // q.Valid ∧ periodTowerDepth q.1 = depth}

def periodTowerSig (depth : ℕ) : Interface :=
  ⟨PeriodTowerQuery depth, fun q => WrittenPlaneReply q.1.1⟩

instance (depth : ℕ) : InterfaceCode (periodTowerSig depth) :=
  ⟨fun q => enc q.1,fun _ => inferInstanceAs (Enc (WrittenPlaneReply _))⟩

theorem periodTowerPlaneData_query_poly {Γ : Ctx} {q : Γ.ι → PeriodTowerPlaneData} (hq : Poly Γ q) :
    Poly Γ fun i => (q i).query :=
  writtenImprovementPlaneQuery_poly hq.sigma_snd.snd.fst hq.sigma_snd.snd.snd

theorem periodTowerPlaneData_degree_poly {Γ : Ctx} {q : Γ.ι → PeriodTowerPlaneData} (hq : Poly Γ q) :
    PolyU Γ fun i => (q i).1 := hq.sigma_snd.snd.snd.un_dim

theorem periodTowerQuery_zero_poly :
    Poly ⟨Σ k, (periodTowerSig k).Query, fun p => InterfaceCode.q p.2,
      fun q => leafCount (q.2.1 : PeriodTowerPlaneData)⟩ fun p => p.1 = 0 := by
  let Γ : Ctx := ⟨Σ k, (periodTowerSig k).Query, fun p => InterfaceCode.q p.2,
      fun q => leafCount (q.2.1 : PeriodTowerPlaneData)⟩
  have q : Poly Γ fun p => (p.2.1 : PeriodTowerPlaneData) := .given
  have h := periodTowerPlaneData_degree_poly q
  have test := (periodTowerDepth_poly h fun i => i.2.2.1.degree_pos).toPoly.eq (Poly.const 0)
  exact test.congr_iff fun i => by rw [i.2.2.2]

end PrimeFiltration.OneField
