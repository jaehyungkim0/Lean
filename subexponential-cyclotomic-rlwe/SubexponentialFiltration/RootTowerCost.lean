import SubexponentialFiltration.LiftedResidueCost
import SubexponentialFiltration.RootTower
import QL.Data.Basic.Loop
import QL.Data.Number.Nat

namespace SubexponentialFiltration

open QL

private def rootLiftStep (p m : ℕ) (o : Option ℕ) (j : ℕ) : Option ℕ :=
  o.bind fun a => (liftRootDigit p (j+1) m a).map fun d => a+d*p^(j+1)

private theorem rootLiftStep_poly {Γ : Ctx} {p m j : Γ.ι → ℕ} {o : Γ.ι → Option ℕ}
    (hp : PolyU Γ p) (hm : Poly Γ m) (hj : PolyU Γ j) (ho : Poly Γ o) (pos : ∀ i, p i ≠ 0) :
    Poly Γ fun i => rootLiftStep (p i) (m i) (o i) (j i) := by
  unfold rootLiftStep
  refine ho.option_bind (f := fun i a => (liftRootDigit (p i) (j i+1) (m i) a).map
    (fun d => a+d*p i^(j i+1))) ?_
  let Δ := Γ.ext (fun _ => ℕ) (fun i a => o i = some a)
  have value : Poly Δ fun i => i.2.1 := Poly.var
  have exp : PolyU Δ (fun i => j i.1+1) := hj.weaken.un_succ
  have hyp : ∀ i : Δ.ι, p i.1 ≠ 0 := fun i => pos i.1
  let digit := liftRootDigit_poly hp.weaken exp hm.weaken value hyp
  apply digit.option_map
  have power : Poly Δ (fun i => p i.1 ^ (j i.1+1)) := hp.toPoly.weaken.nat_pow exp
  exact value.weaken.nat_add (Poly.var.nat_mul power.weaken)

private theorem rootLiftStep_bound {p m j y : ℕ} {o : Option ℕ}
    (bound : ∀ z ∈ o, z < p^(j+1)) (out : rootLiftStep p m o j = some y) :
    y < p^(j+1+1) := by
  obtain ⟨a,ha,next⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨d,hd,eq⟩ := Option.map_eq_some_iff.mp next
  have hlt : d < p := List.mem_range.mp (List.mem_of_find?_eq_some hd)
  subst y
  calc
    _ < p^(j+1)+d*p^(j+1) := Nat.add_lt_add_right (bound a ha) _
    _ = (d+1)*p^(j+1) := by ring
    _ ≤ _ := by rw [pow_succ' p (j+1)]; exact Nat.mul_le_mul_right _ hlt

private theorem rootTower_fold (p m a j : ℕ) :
    ((List.range j).foldl (rootLiftStep p m) (some a)) = rootTower p m a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [List.range_succ,List.foldl_append,ih]; rfl

/-- The actual Hensel search carries a single residue with bit length bounded
by the current lifting exponent times the length of the base prime. -/
theorem rootTower_poly {Γ : Ctx} {p m a j : Γ.ι → ℕ}
    (hp : PolyU Γ p) (hm : Poly Γ m) (ha : Poly Γ a) (hj : PolyU Γ j) (base : ∀ i, a i < p i) :
    Poly Γ fun i => rootTower (p i) (m i) (a i) (j i) := by
  have pos (i : Γ.ι) : p i ≠ 0 := by have := base i; omega
  let I (i : Γ.ι) (u : List ℕ) (o : Option ℕ) :=
    ∀ z ∈ o, z < (p i)^(u.length+1)
  have maxpower := hp.toPoly.nat_pow hj.un_succ
  have small : Small Γ (fun _ => Option ℕ) (fun i o => ∃ u, u <+: List.range (j i) ∧ I i u o) := by
    have s : Small Γ (fun _ => ℕ) (fun i z => z ≤ (p i)^(j i+1)) := Small.nat_le maxpower
    refine ((s.image (f := fun _ => some) Poly.var.some).or
      (.of_le Poly.none.leafCount (P := fun _ o => o = (none : Option ℕ))
        fun _ _ e => (congrArg leafCount e).le)).mono ?_
    rintro i (_ | z) ⟨u,pre,bound⟩
    · exact .inr rfl
    · refine .inl ⟨z,?_,rfl⟩
      have len : u.length ≤ j i := by simpa using pre.length_le
      exact (bound z rfl).le.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (pos i)) (by omega))
  have fold := Poly.foldl_inv (f := fun i => rootLiftStep (p i) (m i)) I
    (Poly.list_range hj) ha.some ?_ ?_ small ?_
  · exact fold.congr fun i => rootTower_fold _ _ _ _
  · intro i z mem
    cases mem
    simpa using base i
  · intro i u y v x eq bound z out
    have y_eq : y = u.length := by
      have h : u.length < (List.range (j i)).length := by rw [eq]; simp
      have valueAt := List.getElem_range (n := j i) (j := u.length) h
      simpa only [eq,List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero] using valueAt
    rw [List.length_append,List.length_singleton,← y_eq]
    exact rootLiftStep_bound (by simpa only [y_eq] using bound) out
  · let Δ := Γ.ext (fun _ => Option ℕ × ℕ)
      (fun i pair => ∃ u v, List.range (j i) = u ++ pair.2 :: v ∧ I i u pair.1)
    have arg : Poly Δ (fun i => i.2.1) := Poly.var
    have idx : PolyU Δ (fun i => i.2.1.2) := PolyU.of_bd arg.snd (hj.bd.weaken.of_le (fun i => by
      obtain ⟨u,v,eq,_⟩ := i.2.2
      exact (List.mem_range.mp (show i.2.1.2 ∈ List.range (j i.1) from eq.symm ▸ by simp)).le))
    exact rootLiftStep_poly hp.weaken hm.weaken idx arg.fst (fun i => pos i.1)

end SubexponentialFiltration
