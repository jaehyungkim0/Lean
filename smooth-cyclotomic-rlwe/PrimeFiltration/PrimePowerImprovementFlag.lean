import PrimeFiltration.PrimePowerTowerLine
import PrimeFiltration.PeriodImprovementFlagRecovery

namespace PrimeFiltration

open QL QL.P01 QL.Descent QL.Shape QL.Square QL.Maps QL.Weyl Matrix Module NumberField OneField

/-- Ratios of the written tableau coordinates giving the Plücker vector
used in the exterior-power kernel. -/
noncomputable def primePowerFlagRatios {n r δ g m : ℕ} (hg : g ≤ δ)
    (T : Fin n → Fin n → Fin n → ℚ)
    (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ) (S : IndexSubset δ g) : Fin n → ℚ :=
  let pivot := writtenFlagFirstColumn hg e y
  periodProduct T (primePowerInverse T (writtenFlagCoordinate e y (lastTab m pivot pivot)))
    (writtenFlagCoordinate e y (lastTab m pivot S))

section
variable {Γ : Ctx} {n δ g m : Γ.ι → ℕ}

private theorem primePowerFlagLastTab_poly (flags : Flags Γ fun i => m i • ω (δ i) (g i))
    (hm : Poly Γ m) {S₀ S : ∀ i, IndexSubset (δ i) (g i)} (h₀ : Poly Γ S₀) (hS : Poly Γ S) :
    Poly Γ fun i => lastTab (m i) (S₀ i) (S i) :=
  Poly.lam flags.top.val.enum_of_fun (by poly [lastTab])

set_option maxHeartbeats 1300000 in
theorem writtenFlagFirstColumn_poly (flags : Flags Γ fun i => m i • ω (δ i) (g i))
    (le : ∀ i, g i ≤ δ i) (hn : PolyU Γ n) (hm : Poly Γ m) (hg : Poly Γ g)
    {y : ∀ i, Fin (Enumeration.card (SST (m i • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hy : Poly Γ y) :
    Poly Γ fun i => writtenFlagFirstColumn (le i) (Enumeration.equiv (SST (m i • ω (δ i) (g i)))) (y i) := by
  classical
  let Δ := Γ.all fun i => IndexSubset (δ i) (g i)
  have S : Poly Δ fun i => i.2.1 := Poly.var
  have tab := primePowerFlagLastTab_poly flags.weaken hm.weaken S S
  have coord := writtenFlagCoordinate_poly flags.weaken hn.weaken hy.weaken tab
  have zero : Poly Δ fun i => (0 : Fin (n i.1) → ℚ) :=
    Poly.lam (PolyEnum.fin hn).weaken (Poly.const 0)
  let pred i (S : IndexSubset (δ i) (g i)) := decide
    (writtenFlagCoordinate (Enumeration.equiv (SST (m i • ω (δ i) (g i)))) (y i) (lastTab (m i) S S) ≠ 0)
  have test : Poly Δ fun i => pred i.1 i.2.1 := (coord.ne zero).decide
  exact ((flags.col hg).enum.list_find? (q := pred)
    (test.le (Ctx.Le.extMono (fun _ _ _ => trivial)))).option_getD (Poly.col_head (h := le) flags.rank hg)

theorem primePowerFlagRatios_poly (flags : Flags Γ fun i => m i • ω (δ i) (g i))
    (le : ∀ i, g i ≤ δ i) (hn : PolyU Γ n) (hm : Poly Γ m) (hg : Poly Γ g)
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {y : ∀ i, Fin (Enumeration.card (SST (m i • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hT : Poly Γ T) (hy : Poly Γ y) :
    Poly Γ fun i => primePowerFlagRatios (le i) (T i) (Enumeration.equiv (SST (m i • ω (δ i) (g i)))) (y i) := by
  let Δ := Γ.all fun i => IndexSubset (δ i) (g i)
  have S : Poly Δ fun i => i.2.1 := Poly.var
  have pivot := writtenFlagFirstColumn_poly flags le hn hm hg hy
  have top := writtenFlagCoordinate_poly flags hn hy (primePowerFlagLastTab_poly flags hm pivot pivot)
  have below := writtenFlagCoordinate_poly flags.weaken hn.weaken hy.weaken
    (primePowerFlagLastTab_poly flags.weaken hm.weaken pivot.weaken S)
  exact Poly.lam (flags.col hg).enum
    (periodProduct_poly hT.weaken (primePowerInverse_poly hn hT top).weaken below)

end

/-- Recover the original saturated sublattice from an accepted pure row. -/
noncomputable def primePowerImprovementFlag {n r δ g j : ℕ} (hg : g ∈ Set.Ioo 0 δ)
    (T : Fin n → Fin n → Fin n → ℚ) (x : WrittenLattice n δ)
    (e : Fin r ≃ SST ((2*j) • ω δ g)) (y : Fin r → Fin n → ℚ) :
    Submodule ℤ (Fin δ → Fin n → ℚ) :=
  writtenFlagCut T (writtenLatticeCarrier x) (primePowerFlagRatios hg.2.le T e y)

theorem primePowerImprovementFlag_poly {Γ : Ctx} {n δ g j : Γ.ι → ℕ}
    (hg : ∀ i, g i ∈ Set.Ioo 0 (δ i))
    (hn : PolyU Γ n) (hδ : PolyU Γ δ) (hg' : Poly Γ g) (hj : PolyU Γ j)
    (roomBound : PBd Γ fun i => room (δ i) (2*j i))
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) (δ i)}
    {y : ∀ i, Fin (Enumeration.card (SST ((2*j i) • ω (δ i) (g i)))) → Fin (n i) → ℚ}
    (hT : Poly Γ T) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => primePowerImprovementFlag (hg i) (T i) (x i)
      (Enumeration.equiv (SST ((2*j i) • ω (δ i) (g i)))) (y i) := by
  have hm : PolyU Γ fun i => 2*j i := (Poly.un_const 2).un_mul hj
  have flags := Flags.power hδ hg' hm.toPoly roomBound (fun _ => le_rfl)
  have ratios := primePowerFlagRatios_poly flags (fun i => (hg i).2.le) hn hm.toPoly hg' hT hy
  exact writtenFlagCut_poly flags hn hg' hT (writtenLatticeCarrier_poly hn hδ hx)
    (fun i => writtenLatticeCarrier_fg (x i)) ratios

variable {n r δ g m j : ℕ} {K : Type} [Field K] [NumberField K]
    {E : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ E} {T : Fin n → Fin n → Fin n → ℚ}

theorem primePowerFlagRatios_eq (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (hg : g ≤ δ) (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ)
    (nz : writtenFlagCoordinate e y
      (lastTab m (writtenFlagFirstColumn hg e y) (writtenFlagFirstColumn hg e y)) ≠ 0) :
    let u := yM _ E *ᵥ periodReadTableau θ e y
    (fun S => θ.equivFun.symm (primePowerFlagRatios hg T e y S)) = ratios m (firstCol hg u) u := by
  intro u
  funext S
  unfold primePowerFlagRatios
  rw [decode_periodProduct_of_table hT, primePowerInverse_eq hT hOne _ nz,
    writtenFlagCoordinate_eq θ e y, writtenFlagCoordinate_eq θ e y, writtenFlagFirstColumn_eq hg θ e y]
  change (u (lastTab m (firstCol hg u) (firstCol hg u)))⁻¹ *
    u (lastTab m (firstCol hg u) S) = _
  exact (div_eq_inv_mul ..).symm

theorem primePowerFlagCut_mem (hT : IsMultiplicationTable θ T)
    (X : Submodule ℤ (Fin δ → Fin n → ℚ)) (ξ : IndexSubset δ g → Fin n → ℚ)
    (x : Fin δ → Fin n → ℚ) :
    x ∈ writtenFlagCut T X ξ ↔ x ∈ X ∧
      (fun b => θ.equivFun.symm (x b)) ∈ wedgeKer (fun S => θ.equivFun.symm (ξ S)) := by
  classical
  let σ := fun S => θ.equivFun.symm (ξ S)
  let L := Matrix.of fun (a : IndexSubset δ (g+1)) b => ∑ S : IndexSubset δ g,
    (shuffle {b} S.1 a.1 : E) * σ S
  let u := fun b => θ.equivFun.symm (x b)
  have coeff (a : IndexSubset δ (g+1)) :
      (fun b => θ.equivFun.symm (writtenFlagWedge ξ a b)) = L a := by
    funext b
    have h := congrFun (decode_periodRatLinear (E := E) θ
      (Matrix.of fun (v : IndexSubset δ (g+1) × Fin δ) (S : IndexSubset δ g) =>
        (shuffle {v.2} S.1 v.1.1 : ℚ)) ξ) (a,b)
    have eq : writtenFlagWedge ξ a b = periodRatLinear
        (Matrix.of fun (v : IndexSubset δ (g+1) × Fin δ) (S : IndexSubset δ g) =>
          (shuffle {v.2} S.1 v.1.1 : ℚ)) ξ (a,b) := rfl
    rw [eq]
    simpa only [L, σ, mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast] using h
  have dots (a : IndexSubset δ (g+1)) :
      θ.equivFun.symm (writtenFlagEquation T ξ x a) = (L *ᵥ u) a := by
    change θ.equivFun.symm (periodWrittenDot T (writtenFlagWedge ξ a) x) = _
    rw [periodWrittenDot_apply, decode_periodDotProduct_of_table hT, coeff]
    rfl
  change x ∈ X ∧ writtenFlagEquation T ξ x = 0 ↔ x ∈ X ∧ L *ᵥ u = 0
  apply and_congr_right
  intro _
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    change writtenFlagEquation T ξ x i = (0 : Fin n → ℚ) at hi
    exact (dots i).symm.trans ((congrArg θ.equivFun.symm hi).trans θ.equivFun.symm.map_zero)
  · intro h
    funext i
    apply θ.equivFun.symm.injective
    change θ.equivFun.symm (writtenFlagEquation T ξ x i) = θ.equivFun.symm 0
    rw [dots, h, map_zero]
    rfl

theorem primePowerFlagCut_map (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (U : HermitianLattice E (Fin δ)) (X : Submodule ℤ (Fin δ → Fin n → ℚ))
    (decode : X.map (periodReadTableau θ (Equiv.refl _)) = U.carrierModule.restrictScalars ℤ)
    (hg : g ≤ δ) (e : Fin r ≃ SST (m • ω δ g)) (y : Fin r → Fin n → ℚ)
    (pivot : writtenFlagCoordinate e y
      (lastTab m (writtenFlagFirstColumn hg e y) (writtenFlagFirstColumn hg e y)) ≠ 0) :
    (writtenFlagCut T X (primePowerFlagRatios hg T e y)).map (periodReadTableau θ (Equiv.refl _)) =
      (U.intersection (Maps.under hg (periodReadTableau θ e y))).restrictScalars ℤ := by
  let read := periodReadTableau θ (Equiv.refl (Fin δ))
  let ξ := primePowerFlagRatios hg T e y
  have eq : wedgeKer (fun S => θ.equivFun.symm (ξ S)) = Maps.under hg (periodReadTableau θ e y) := by
    unfold Maps.under
    rw [primePowerFlagRatios_eq hT hOne hg e y pivot]
  have mem (u : Fin δ → Fin n → ℚ) : u ∈ writtenFlagCut T X ξ ↔
      u ∈ X ∧ read u ∈ Maps.under hg (periodReadTableau θ e y) := by
    have test : u ∈ writtenFlagCut T X ξ ↔ u ∈ X ∧ read u ∈ wedgeKer (fun S => θ.equivFun.symm (ξ S)) :=
      primePowerFlagCut_mem hT X ξ u
    rw [test, eq]
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨xu,cut⟩ := (mem u).1 hu
    have carrier : read u ∈ X.map read := ⟨u,xu,rfl⟩
    rw [decode] at carrier
    exact ⟨carrier,cut⟩
  · rintro ⟨carrier,cut⟩
    have mapped : v ∈ X.map read := by
      rw [decode]
      exact carrier
    obtain ⟨u,xu,rfl⟩ := mapped
    exact ⟨u,(mem u).2 ⟨xu,cut⟩,rfl⟩

variable [IsTotallyReal E] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

set_option maxHeartbeats 1400000 in
theorem primePowerImprovementFlag_spec (hT : IsMultiplicationTable θ T)
    (hOne : θ.equivFun.symm (fun i => (primePowerUnitRow T i : ℚ)) = 1)
    (x : WrittenLattice n δ) (U : LatData E (Fin δ)) (hx : IsEncodingOf θ x U.lat)
    (hg : g ∈ Set.Ioo 0 δ) (hj : 2 ≤ j) (e : Fin r ≃ SST ((2*j) • ω δ g))
    (y : Fin r → Fin n → ℚ) (nonzero : periodReadTableau θ e y ≠ 0)
    (pure : (calculus U hg j).Pure (periodReadTableau θ e y)) {d : ℝ}
    (degree : d ≤ 2*(calculus U hg j).L.metric.degree ((calculus U hg j).L.line (periodReadTableau θ e y)).1) :
    ∃ W : U.lat.Saturated, (primePowerImprovementFlag hg T x e y).map (periodReadTableau θ (Equiv.refl _)) =
        W.1.restrictScalars ℤ ∧ moduleRank W.1 = g ∧ d ≤ 2*((2*j : ℕ) : ℝ)*U.lat.metric.degree W.1 := by
  let C := calculus U hg j
  let u := periodReadTableau θ e y
  let W := C.sub (Submodule.span E {u})
  have valid := valid_calculus U hg j hj
  have flag := valid.flag_of_pure u nonzero pure
  have good := periodImprovementEndpoint_spec valid nonzero (Submodule.mem_span_singleton_self u)
    (finrank_span_singleton nonzero).le pure degree
  have carrier : (writtenLatticeCarrier x).map (periodReadTableau θ (Equiv.refl (Fin δ))) =
      U.lat.carrierModule.restrictScalars ℤ := by
    apply writtenLatticeCarrier_map
    intro z
    exact hx.2.1 z
  have pivot := writtenFlagFirstColumn_nonzero (m := 2*j) hg (by omega) θ e y nonzero flag
  have returned := primePowerFlagCut_map hT hOne U.lat (writtenLatticeCarrier x) carrier hg.2.le e y pivot
  change (primePowerImprovementFlag hg T x e y).map (periodReadTableau θ (Equiv.refl _)) =
    (U.lat.intersection (Maps.under hg.2.le u)).restrictScalars ℤ at returned
  have under : C.under (Submodule.span E {u}) = Maps.under hg.2.le u := underLine_span hg.2.le nonzero
  rw [← under] at returned
  exact ⟨W,returned,good.2.2.1,good.2.2.2⟩

end PrimeFiltration
