import SubexponentialFiltration.SeedMetric
import SubexponentialFiltration.SeedError

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField
open scoped MatrixOrder

theorem seedSplitForm_correct {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (x : WrittenLattice n 2)
    (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F)
    {sigma rho : ℚ} (a b c : Fin n → ℚ) :
    let gw := x.2 0 0
    let hw := seedQuotientMetric T x
    let tw := periodProduct T (x.2 0 1) (tableScalarInverse T gw)
    let H := sigma • x.2
    let g := θ.equivFun.symm gw
    let h := θ.equivFun.symm hw
    let aa := θ.equivFun.symm a
    let bb := θ.equivFun.symm b
    let cc := θ.equivFun.symm c
    aa ∈ (U.ideal 0*U.ideal 0)⁻¹ →
    bb ∈ (U.ideal 0*U.ideal 1)⁻¹ →
    cc ∈ (U.ideal 1*U.ideal 1)⁻¹ →
    AbsLe (scalarOffDiagonal fun _ : Fin 1 => θ.equivFun.symm (a-H 0 0))
      ((rho : F) • scalarBlockMetric g g) →
    AbsLe (scalarOffDiagonal fun _ : Fin 1 => θ.equivFun.symm
      (b-writtenSplitCross T tw (H 0 0) (H 0 1) a)) ((rho : F) • scalarBlockMetric g h) →
    AbsLe (scalarOffDiagonal fun _ : Fin 1 => θ.equivFun.symm
      (c-writtenSplitLast T tw (H 0 0) (H 0 1) (H 1 1) a b)) ((rho : F) • scalarBlockMetric h h) →
    let Y := (!![a,b;b,c] : WrittenPlaneForm n).map θ.equivFun.symm
    U.lat.HasIntegralValues Y ∧
      TotLe (((sigma-2*rho : ℚ) : F) • U.T) Y ∧
      TotLe Y (((sigma+2*rho : ℚ) : F) • U.T) := by
  intro gw hw tw H g h aa bb cc ia ib ic A B C Y
  refine ⟨(U.oValued_iff).mpr ?_,?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ia
    · exact ib
    · change bb ∈ (U.ideal 1*U.ideal 0)⁻¹
      simpa only [mul_comm (U.ideal 1) (U.ideal 0)] using ib
    · exact ic
  rw [smul_totLe_iff,totLe_smul_iff,← forall_and]
  intro v
  let q := θ.equivFun.symm (x.2 0 1)
  let w := θ.equivFun.symm (x.2 1 1)
  obtain ⟨mat,t,heq,gp,hp⟩ := seedMetric_spec hT x U hx v₀
  change U.T = !![g,q;q,w] at mat
  change θ.equivFun.symm tw = q/g at t
  change h = w-q^2/g at heq
  change (∀ v : Place F, 0 < v g) at gp
  change (∀ v : Place F, 0 < v h) at hp
  have center i j : v (θ.equivFun.symm (H i j)) = (sigma : ℝ) * v (θ.equivFun.symm (x.2 i j)) := by
    simp [H,map_smul,Rat.smul_def]
  have atT : v (θ.equivFun.symm tw) = v q/v g := by rw [t,map_div₀]
  have atH : v h = v w-(v q)^2/v g := by simp only [heq,map_sub,map_pow,map_div₀]
  have a' := scalarError_bound v (gp v) (gp v) A
  rw [map_sub,map_sub,center,← sq,Real.sqrt_sq (gp v).le] at a'
  have b' := scalarError_bound v (gp v) (hp v) B
  simp only [map_sub,writtenSplitCross_decode hT,splitCrossCenter,map_add,map_mul,center,atT] at b'
  have c' := scalarError_bound v (hp v) (hp v) C
  simp only [map_sub,writtenSplitLast_decode hT,splitLastCenter,map_add,map_mul,map_pow,center,atT,map_ofNat] at c'
  rw [← sq,Real.sqrt_sq (hp v).le] at c'
  rw [atH] at b' c'
  have Hmat : Y.map v = !![v aa,v bb;v bb,v cc] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have Gmat : U.T.map v = !![v g,v q;v q,v w] := by
    rw [mat]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [Hmat,Gmat]
  push_cast
  exact splitOrthogonal_le (gp v) (atH ▸ hp v) a' b' c'

end SubexponentialFiltration
