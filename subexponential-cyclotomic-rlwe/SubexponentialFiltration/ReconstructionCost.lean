import SubexponentialFiltration.WrittenIntegralCoordinates
import SubexponentialFiltration.WrittenMinorHeight
import SubexponentialFiltration.WrittenResidueInput
import SubexponentialFiltration.ReconstructionDepth
import PrimeFiltration.PeriodFiltrationRowsCost

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module

theorem writtenIntegralCoordinates_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {x : ∀ i, WrittenLattice (n i) 2} {Y : ∀ i, Submodule ℤ (Fin 2 → Fin (n i) → ℚ)}
    (hn : PolyU Γ n) (hx : Poly Γ x) (hY : Poly Γ Y) :
    Poly Γ fun i => writtenIntegralCoordinates (x i) (Y i) := by
  let ed := PolyEnum.fin ((Poly.un_const (Γ := Γ) 2).un_mul hn)
  have basis := periodParentRows_poly hn (Poly.un_const 2) hx
  have rows := hY.rankBasis ed
  let Δ := Γ.all fun i => Fin (2*n i)
  have co : Poly Δ (fun q => intSolve (periodParentRows (x q.1))
      (rankBasis (2*n q.1) (Y q.1) q.2.1)) := Poly.intSolve basis.weaken (rows.weaken.app Poly.var)
  have coords : Poly Γ (fun i j => intSolve (periodParentRows (x i)) (rankBasis (2*n i) (Y i) j)) :=
    Poly.lam ed co
  have zero := Poly.fun_const ed (QL.Poly.const (0 : ℤ))
  exact Poly.zspan_range zero coords

theorem writtenAmbientColumns_poly {Γ : Ctx} {N n : Γ.ι → ℕ}
    {C : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℤ}
    (hN : PolyU Γ N) (hn : PolyU Γ n) (hC : Poly Γ C) :
    Poly Γ fun i => writtenAmbientColumns (C i) := by
  apply Poly.lam (PolyEnum.fin hn)
  apply Poly.ofFn_fun
  apply Poly.lam (PolyEnum.fin hN.weaken)
  exact ((hC.weaken.weaken.app Poly.var).app Poly.var.weaken)

theorem writtenUnitCoordinates_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hT : Poly Γ T) :
    Poly Γ fun i => writtenUnitCoordinates (T i) :=
  Poly.lam (PolyEnum.fin hn) (((tableUnit_poly hn hT).weaken.app Poly.var).rat_num)

theorem reconstructionDepth_poly {Γ : Ctx} {H : Γ.ι → ℕ} (hH : Poly Γ H) :
    PolyU Γ fun i => reconstructionDepth (H i) := by
  unfold reconstructionDepth
  exact ((Poly.un_const 2).un_mul (hH.un_log2.un_add (Poly.un_const 1))).un_add (Poly.un_const 1)

end SubexponentialFiltration
