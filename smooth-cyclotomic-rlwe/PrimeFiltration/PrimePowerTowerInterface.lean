import PrimeFiltration.PrimePowerTowerFields
import PrimeFiltration.PeriodTowerResetSize
import PrimeFiltration.PeriodTowerQuality

namespace PrimeFiltration

open QL OneField

/-- Quality for the lifted form, allowing for the larger trace-dual
clearing factor and the ambient-conductor calibration. -/
def primePowerTowerQuality (m p : ℕ) : ℕ :=
  2^224 * m^64 * 2^(352*p^2)

theorem primePowerTowerQuality_ge (m p : ℕ) : m ≤ primePowerTowerQuality m p := by
  exact (Nat.le_self_pow (n := 64) (by decide) m).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 224)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

/-- A recursive plane request uses the base prime for the field tower
and the ambient conductor for the rounding mesh. -/
abbrev PrimePowerTowerPlaneData := Σ d : ℕ, (ℕ × ℕ) × ℕ × (Fin d → ℚ)

def PrimePowerTowerPlaneData.basePrime (q : PrimePowerTowerPlaneData) : ℕ := q.2.1.1

def PrimePowerTowerPlaneData.conductor (q : PrimePowerTowerPlaneData) : ℕ := q.2.1.2

def PrimePowerTowerPlaneData.scale (q : PrimePowerTowerPlaneData) : ℕ := q.2.2.1

def PrimePowerTowerPlaneData.shear (q : PrimePowerTowerPlaneData) : Fin q.1 → ℚ := q.2.2.2

def PrimePowerTowerPlaneData.query (q : PrimePowerTowerPlaneData) : WrittenShearQuery q.1 :=
  writtenImprovementPlaneQuery q.scale q.shear

structure PrimePowerTowerPlaneData.Valid (q : PrimePowerTowerPlaneData) : Prop where
  prime : q.basePrime.Prime
  odd : 2 < q.basePrime
  primePower : ∃ a : ℕ, q.conductor = q.basePrime ^ (a + 1)
  degree_pos : 0 < q.1
  degree_dvd : q.1 ∣ q.conductor.totient / 2
  dyadic : IsPow2 (q.scale : ℚ)
  conductor_le : q.conductor ≤ q.scale
  quality_le : primePowerTowerQuality q.conductor q.basePrime ≤ q.scale
  reset : WrittenImprovementPlaneInput q.conductor q.scale q.query

abbrev PrimePowerTowerQuery (depth : ℕ) :=
  {q : PrimePowerTowerPlaneData // q.Valid ∧ periodTowerDepth q.1 = depth}

def primePowerTowerSig (depth : ℕ) : Interface :=
  ⟨PrimePowerTowerQuery depth, fun q => WrittenPlaneReply q.1.1⟩

instance (depth : ℕ) : InterfaceCode (primePowerTowerSig depth) :=
  ⟨fun q => enc q.1, fun _ => inferInstanceAs (Enc (WrittenPlaneReply _))⟩

theorem primePowerTowerPlaneData_query_poly
    {Γ : Ctx} {q : Γ.ι → PrimePowerTowerPlaneData} (hq : Poly Γ q) :
    Poly Γ fun i => (q i).query :=
  writtenImprovementPlaneQuery_poly hq.sigma_snd.snd.fst hq.sigma_snd.snd.snd

theorem primePowerTowerPlaneData_degree_poly
    {Γ : Ctx} {q : Γ.ι → PrimePowerTowerPlaneData} (hq : Poly Γ q) :
    PolyU Γ fun i => (q i).1 := hq.sigma_snd.snd.snd.un_dim

theorem primePowerTowerQuery_zero_poly :
    Poly ⟨Σ k, (primePowerTowerSig k).Query, fun p => InterfaceCode.q p.2,
      fun q => leafCount (q.2.1 : PrimePowerTowerPlaneData)⟩ fun p => p.1 = 0 := by
  let Γ : Ctx := ⟨Σ k, (primePowerTowerSig k).Query, fun p => InterfaceCode.q p.2,
      fun q => leafCount (q.2.1 : PrimePowerTowerPlaneData)⟩
  have q : Poly Γ fun p => (p.2.1 : PrimePowerTowerPlaneData) := .given
  have h := primePowerTowerPlaneData_degree_poly q
  have test := (periodTowerDepth_poly h fun i => i.2.2.1.degree_pos).toPoly.eq (Poly.const 0)
  exact test.congr_iff fun i => by rw [i.2.2.2]

/-- A reset shear at the quotient degree gives a valid child request.
The conductor and the quality scale are preserved. -/
theorem primePowerTowerChild_valid {depth : ℕ} (q : PrimePowerTowerQuery (depth + 1))
    (shear : Fin (periodTowerNextDegree q.1.1) → ℚ)
    (reset : WrittenImprovementPlaneInput q.1.conductor q.1.scale
      (writtenImprovementPlaneQuery q.1.scale shear)) :
    let req : PrimePowerTowerPlaneData :=
      ⟨periodTowerNextDegree q.1.1, (q.1.basePrime, q.1.conductor), q.1.scale, shear⟩
    req.Valid ∧ periodTowerDepth req.1 = depth := by
  intro req
  have proper : 1 < q.1.1 := by
    have ne : q.1.1 ≠ 1 := fun eq => by
      have zero := (periodTowerDepth_zero q.2.1.degree_pos).mpr eq
      rw [q.2.2] at zero
      omega
    have pos := q.2.1.degree_pos
    omega
  obtain ⟨_, pos, _, mul⟩ := periodTowerNextDegree_spec proper
  have div : req.1 ∣ q.1.1 := ⟨q.1.1.minFac, mul.symm⟩
  refine ⟨⟨q.2.1.prime, q.2.1.odd, q.2.1.primePower, pos,
    div.trans q.2.1.degree_dvd, q.2.1.dyadic, q.2.1.conductor_le, q.2.1.quality_le, reset⟩, ?_⟩
  have dep := periodTowerDepth_next proper
  rw [q.2.2] at dep
  exact Nat.add_right_cancel dep.symm

end PrimeFiltration
