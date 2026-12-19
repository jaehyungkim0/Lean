import SubexponentialFiltration.PlaneSeed

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

noncomputable def seedQuotientMetric {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (x : WrittenLattice n 2) : Fin n → ℚ :=
  x.2 1 1 - periodProduct T (x.2 0 1)
    (periodProduct T (x.2 0 1) (tableScalarInverse T (x.2 0 0)))

theorem seedMetric_spec {n : ℕ} {F : Type} [Field F] [NumberField F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (x : WrittenLattice n 2)
    (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    let g := θ.equivFun.symm (x.2 0 0)
    let q := θ.equivFun.symm (x.2 0 1)
    let w := θ.equivFun.symm (x.2 1 1)
    let h := θ.equivFun.symm (seedQuotientMetric T x)
    U.T = !![g,q;q,w] ∧
      θ.equivFun.symm (periodProduct T (x.2 0 1) (tableScalarInverse T (x.2 0 0))) = q/g ∧
      h = w-q^2/g ∧ (∀ v : Place F, 0 < v g) ∧ (∀ v : Place F, 0 < v h) := by
  intro g q w h
  have xeq : U.T = x.2.map θ.equivFun.symm := by
    have eq := (U.over v₀).symm.trans (hx.2.2 v₀)
    exact Matrix.map_injective v₀.injective eq
  have sym : U.T.IsSymm := .ext fun i j => v₀.injective (by
    simpa only [star_trivial,Matrix.map_apply] using (U.pos v₀).isHermitian.apply i j)
  have mat : U.T = !![g,q;q,w] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact congrFun₂ xeq 0 0
    · exact congrFun₂ xeq 0 1
    · exact (sym.apply 0 1).trans (congrFun₂ xeq 0 1)
    · exact congrFun₂ xeq 1 1
  have gp (v : Place F) : 0 < v g := by
    have p := (U.pos v).diag_pos (i := (0 : Fin 2))
    rwa [mat] at p
  have nonzero : g ≠ 0 := by
    intro e
    simpa only [e,map_zero,lt_self_iff_false] using gp v₀
  have nw : x.2 0 0 ≠ 0 := by
    intro e
    exact nonzero (by simp only [g,e,map_zero])
  have teq : θ.equivFun.symm
      (periodProduct T (x.2 0 1) (tableScalarInverse T (x.2 0 0))) = q/g := by
    rw [decode_periodProduct_of_table hT,tableScalarInverse_eq hT _ nw,div_eq_mul_inv]
  have heq : h = w-q^2/g := by
    dsimp only [h,seedQuotientMetric]
    rw [map_sub,decode_periodProduct_of_table hT,teq,div_eq_mul_inv,pow_two]
    ring
  refine ⟨mat,teq,heq,gp,fun v => ?_⟩
  have p := (U.pos v).det_pos
  have m : U.T.map v = !![v g,v q;v q,v w] := by
    rw [mat]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [m,det_fin_two_of] at p
  rw [heq,map_sub,map_div₀,map_pow]
  convert div_pos p (gp v) using 1
  field_simp [(gp v).ne']

end SubexponentialFiltration
