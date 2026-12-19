import PrimeFiltration.PeriodTowerCanonicalBase
import QL.P01.Oracle.VegasFamily

namespace PrimeFiltration.OneField

open QL QL.RankTwo QL.Tower
open scoped ENNReal

/-- The rational base meets the executable Las Vegas family contract
with the encoded query length as its sole size parameter. -/
theorem periodTowerCanonicalBase_vegas (cs : ℕ) :
    Vegas ⟨PeriodTowerQuery 0, InterfaceCode.q (S := periodTowerSig 0),
      fun q => leafCount (q.1 : PeriodTowerPlaneData)⟩
      (fun _ => gaussian cs) periodTowerCanonicalBase (periodTowerCorrect 0) 1 := by
  let Γ : Ctx := ⟨PeriodTowerQuery 0, InterfaceCode.q (S := periodTowerSig 0),
    fun q => leafCount (q.1 : PeriodTowerPlaneData)⟩
  have hq : Poly Γ fun q => (q.1 : PeriodTowerPlaneData) := Poly.given
  refine (periodTowerCanonicalBase_feas (ans := fun _ => baseAns cs) hq).vegas
    (fun q a o => periodTowerCanonicalBase_sure q a (o.mono fun _ _ _ => trivial)) ?_
  have hn := periodTowerPlaneData_degree_poly hq
  have hT : Poly Γ fun q => (fun _ _ _ : Fin (q.1.1) => (-1 : ℚ)) :=
    Poly.lam (PolyEnum.fin hn) (Poly.lam (PolyEnum.fin hn.weaken)
      (Poly.lam (PolyEnum.fin hn.weaken.weaken) (Poly.const _)))
  have gram := periodBaseTraceGram_poly hn hT (periodTowerPlaneData_query_poly hq)
  let G (q : Γ.ι) := periodBaseTraceGram (fun _ _ _ => -1) q.1.query
  have entry (i j : Fin 2) : PBd Γ fun q => HasBits.bits (G q i j) := by
    have v : Poly Γ fun q => G q i j := (gram.matrix_app (Poly.const i)).app (Poly.const j)
    refine (((PBd.const 1).add v.rat_num.int_natAbs.leafCount).add v.rat_den.leafCount).of_le fun q => ?_
    rw [bits_rat]
    have a := (size_lt_leafCount (G q i j).num.natAbs).le
    have b := (size_lt_leafCount (G q i j).den).le
    omega
  have bd : PBd Γ fun q => HasBits.bits (G q) :=
    (((entry 0 0).add (entry 0 1)).add ((entry 1 0).add (entry 1 1))).of_le
      fun q => by rw [bits_matrix, Fin.sum_univ_two]; simp only [Fin.sum_univ_two,le_refl]
  refine ⟨_, (PBd.const 2).mul bd |>.add (.const 3),fun q => ?_⟩
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
    periodTowerCanonicalBase_events q (gaussian cs).laws

end PrimeFiltration.OneField
