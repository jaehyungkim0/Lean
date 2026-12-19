import PrimeFiltration.PeriodExactOutput
import PrimeFiltration.PeriodRelativePlaneRecodeCost

namespace PrimeFiltration.OneField

open QL QL.P01 NumberField Module Matrix

/-- The rank-one case outputs the empty lattice and the written basis
of the whole lattice, using its coordinate identity matrix. -/
def periodTopRankOneRows (n : ℕ) : List (List (List ℤ)) :=
  [[],List.ofFn (fun i : Fin n => List.ofFn fun j : Fin n => if i = j then 1 else 0)]

theorem periodTopRankOneRows_poly {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) :
    Poly Γ fun i => periodTopRankOneRows (n i) := by
  let I i := (1 : Matrix (Fin (n i)) (Fin (n i)) ℤ)
  have mat : Poly Γ I := Poly.matrix_one (Poly.const 1) (PolyEnum.fin hn)
  let Δ := Γ.all fun i => Fin (n i)
  have row : Poly Δ fun j => I j.1 j.2.1 := mat.weaken.matrix_app Poly.var
  have inner : Poly Δ fun j => List.ofFn ((I j.1) j.2.1) :=
    Poly.list_ofFn hn.weaken (row.weaken.app Poly.var)
  have rows : Poly Γ fun i => List.ofFn (fun j : Fin (n i) => List.ofFn (I i j)) :=
    Poly.list_ofFn hn inner
  exact ((Poly.const []).cons (rows.cons (.const []))).congr fun i => by
    have rows : (fun j : Fin (n i) => List.ofFn (I i j)) =
        (fun j : Fin (n i) => List.ofFn fun t : Fin (n i) => if j = t then (1:ℤ) else 0) := by
      funext j
      apply congrArg List.ofFn
      funext t
      exact Matrix.one_apply
    rw [rows]
    rfl

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}
  {θ : Basis (Fin n) ℚ F} {x : WrittenLattice n 1} {U : HermitianLattice F (Fin 1)}

set_option maxHeartbeats 1700000 in
theorem periodTopRankOneRows_correct (full : U.rank = 1) (written : IsEncodingOf θ x U) :
    IsFiltrationOver θ x U (periodTopRankOneRows n) := by
  let basis := List.ofFn (fun i : Fin n => List.ofFn fun j : Fin n => if i = j then (1 : ℤ) else 0)
  have ids (i : Fin n) (j : Fin 1) :
      rowVector θ x (List.ofFn fun t : Fin n => if i = t then (1 : ℤ) else 0) j =
        idealVector θ x 0 i := by
    have zero : j = 0 := Subsingleton.elim _ _
    subst j
    simp [rowVector,ite_smul]
  have whole : Generate θ x basis (⊤ : U.Saturated) := by
    unfold Generate
    ext y : 1
    change y ∈ U.carrierModule ↔ _
    rw [written.2.1]
    simp only [Fin.forall_fin_one]
    have span : {z | z ∈ basis.map (rowVector θ x)} =
        Set.range (fun i : Fin n => fun j : Fin 1 => idealVector θ x 0 i) := by
      ext z
      simp only [basis,Set.mem_ofPred_eq,List.mem_map,List.mem_ofFn,Set.mem_range]
      constructor
      · rintro ⟨_,⟨i,rfl⟩,hi⟩
        exact ⟨i,(funext (ids i)).symm.trans hi⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,funext (ids i)⟩
    rw [span]
    let e : (Fin 1 → F) ≃ₗ[ℤ] F := LinearEquiv.funUnique (Fin 1) ℤ F
    have mapped : (Submodule.span ℤ (Set.range fun i : Fin n => fun _ : Fin 1 => idealVector θ x 0 i)).map
        e.toLinearMap = Submodule.span ℤ (Set.range (idealVector θ x 0)) := by
      rw [Submodule.map_span,← Set.range_comp]
      rfl
    rw [← mapped, Submodule.mem_map]
    exact ⟨fun ⟨v,hv,eq⟩ => (show v = y from e.injective eq) ▸ hv, fun hy => ⟨y,hy,rfl⟩⟩
  refine ⟨([⊥,⊤] : List U.Saturated), ?_, ?_, ?_⟩
  · refine .cons ?_ (.cons whole .nil)
    simp [Generate]
  · change ([⊥,⊤] : List U.Saturated).Pairwise (· < ·)
    have lt : (⊥ : U.Saturated) < ⊤ := lt_of_le_of_ne bot_le fun eq => by
      have Z := congrArg U.degree.rk eq
      rw [U.degree.rk_bot,U.degree_rk_top,full] at Z
      omega
    exact .cons (fun z hz => by simpa using (List.mem_singleton.1 hz) ▸ lt) (.cons (by simp) .nil)
  · intro W
    rw [isTerm_iff_library]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨fun h => h.elim (fun h => h.symm ▸ U.degree.isTerm_bot)
      (fun h => h.symm ▸ U.degree.isTerm_top),fun _ => ?_⟩
    have rk : U.degree.rk W ≤ 1 := (U.degree.rk_le_top W).trans_eq full
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 rk with zero|one
    · left
      by_contra h
      have lt := U.degree.rk_strictMono (lt_of_le_of_ne bot_le (Ne.symm h))
      rw [zero, U.degree.rk_bot] at lt
      omega
    · right
      by_contra h
      have lt := U.degree.rk_strictMono (lt_of_le_of_ne le_top h)
      rw [one, U.degree_rk_top, full] at lt
      omega

end PrimeFiltration.OneField
