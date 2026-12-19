import PrimeFiltration.PeriodTowerForward
import PrimeFiltration.PeriodTowerResetSize

namespace PrimeFiltration.OneField

open QL QL.Approx QL.Boot

/-- A recursive request's encoded length is bounded in a context that
does not include the written lattice or shear of the calling level. -/
theorem periodTowerReset_bounded {Γ : Ctx} {p n Θ : Γ.ι → ℕ}
    (hp : Poly Γ p) (hn : PolyU Γ n) (hΘ : Poly Γ Θ)
    (p0 : ∀ i, 0 < p i) (Θ0 : ∀ i, 0 < Θ i) :
    ∃ B, PBd Γ B ∧ ∀ i (w : PeriodTowerPlaneData), w.conductor = p i →
      w.1 = n i → w.scale = Θ i → w.Valid → 1 + leafCount w ≤ B i := by
  let P i := WrittenImprovementPlaneInput (n := n i) (p i) (Θ i)
  let Δ := Γ.ext (fun i => WrittenShearQuery (n i)) P
  have small := periodTowerShear_small hp hn hΘ p0 Θ0
  have hw : Poly Δ fun i => periodTowerForwardData (p i.1) (Θ i.1) i.2.1 :=
    periodTowerForwardData_poly hp.weaken hn.weaken hΘ.weaken Poly.var
  obtain ⟨B,hB,b⟩ := hw.leafCount.of_ext small
  refine ⟨fun i => 1+B i, (PBd.const 1).add hB,fun i w eqp eqn eqΘ val => ?_⟩
  rcases w with ⟨n',p',Θ',t⟩
  change p' = p i at eqp
  change n' = n i at eqn
  change Θ' = Θ i at eqΘ
  subst p' n' Θ'
  exact Nat.add_le_add_left (b i (writtenImprovementPlaneQuery (Θ i) t) val.reset) 1

end PrimeFiltration.OneField
