import SubexponentialFiltration.ContinuedFractionBounds
import QL.Data.Number.Rat
import QL.Data.Number.Gcd
import QL.Data.Basic.Loop

namespace SubexponentialFiltration

open QL

private def fractionBound (C : ℤ) (q : ℚ) : Prop := |q.num| ≤ C ∧ (q.den : ℤ) ≤ C

private theorem fractionSmall {Γ : Ctx} {C : Γ.ι → ℤ} (hC : Poly Γ C) :
    Small Γ (fun _ => ℚ) (fun i q => fractionBound (C i) q) := by
  have h := hC.int_natAbs.un_size.bd
  refine (Small.rat h h).mono fun i q ⟨hn,hd⟩ => ?_
  have cap : C i ≤ (2 ^ (C i).natAbs.size : ℕ) := (Int.le_natAbs).trans
    (Int.ofNat_le.mpr (C i).natAbs.lt_size_self.le)
  refine ⟨Int.ofNat_le.mp (hd.trans cap),?_⟩
  have den : (1 : ℚ) ≤ q.den := by exact_mod_cast q.pos
  rw [← Rat.num_div_den q,abs_div,abs_of_nonneg (by positivity : 0 ≤ (q.den : ℚ))]
  exact (div_le_self (abs_nonneg _) den).trans (by exact_mod_cast hn.trans cap)

private def collectQuotient (s : ℚ × List ℤ) (_ : Unit) : ℚ × List ℤ :=
  ((Int.fract s.1)⁻¹, ⌊s.1⌋ :: s.2)

private def rebuildFraction (x : ℚ) (a : ℤ) : ℚ := (a : ℚ) + x⁻¹

private theorem collect_rebuild_eq (q : ℚ) (j : ℕ) (l : List ℤ) :
    (((List.replicate (j+1) ()).foldl collectQuotient (q,l)).2.foldl rebuildFraction 0) =
      l.foldl rebuildFraction (ratConvergent q j) := by
  induction j generalizing q l with
  | zero => simp [List.replicate_succ,collectQuotient,rebuildFraction,ratConvergent]
  | succ j ih =>
    rw [List.replicate_succ,List.foldl_cons]
    simpa only [collectQuotient,List.foldl_cons,rebuildFraction,ratConvergent] using
      ih ((Int.fract q)⁻¹) (⌊q⌋ :: l)

private theorem collectQuotients_poly {Γ : Ctx} {q : Γ.ι → ℚ} {j : Γ.ι → ℕ}
    (hq : Poly Γ q) (hj : PolyU Γ j) :
    let C (i : Γ.ι) := max |(q i).num| ((q i).den : ℤ)
    Poly Γ (fun i => ((List.replicate (j i+1) ()).foldl collectQuotient (q i,([] : List ℤ))).2) ∧
    ∀ i a, a ∈ ((List.replicate (j i+1) ()).foldl collectQuotient (q i,([] : List ℤ))).2 → |a| ≤ C i := by
  intro C
  let l (i : Γ.ι) := List.replicate (j i+1) ()
  let I (i : Γ.ι) (u : List Unit) (s : ℚ × List ℤ) :=
    fractionBound (C i) s.1 ∧ s.2.length ≤ u.length ∧ ∀ a ∈ s.2, |a| ≤ C i
  have hC : Poly Γ C := hq.rat_num.int_abs.int_max hq.rat_den.int_natCast
  have hl : Poly Γ l := Poly.list_replicate hj.un_succ (QL.Poly.const ())
  have h0 (i : Γ.ι) : I i [] (q i,[]) :=
    ⟨⟨le_max_left _ _,le_max_right _ _⟩,by simp,by simp⟩
  have hI i u a v s (_ : l i = u ++ a :: v) (inv : I i u s) :
      I i (u ++ [a]) (collectQuotient s a) := by
    refine ⟨continuedFractionTail_bound inv.1.2, by simpa [collectQuotient] using Nat.succ_le_succ inv.2.1, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (continuedFractionFloor_bound s.1).trans inv.1.1
    · exact inv.2.2 _ hx
  have small : Small Γ (fun _ => ℚ × List ℤ) (fun i s => ∃ u, u <+: l i ∧ I i u s) := by
    refine ((fractionSmall hC).prod ((Small.int_abs_le hC).list hj.un_succ.bd)).mono ?_
    intro i s h
    obtain ⟨u,pre,inv⟩ := h
    exact ⟨inv.1,inv.2.1.trans (by simpa [l] using pre.length_le),inv.2.2⟩
  have fold := Poly.foldl_inv (f := fun _ => collectQuotient) I hl (hq.mk Poly.nil) h0 hI small ?_
  · refine ⟨fold.snd,?_⟩
    intro i
    exact (List.foldl_prefix_induction (I i) (h0 i) (hI i) (u := l i) (v := []) (by simp)).2.2
  · let Δ := Γ.ext (fun _ => (ℚ × List ℤ) × Unit) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ I i u p.1
    have x : Poly Δ (fun i => i.2.1.1) := (Poly.var : Poly Δ (fun i => i.2.1)).fst
    exact x.fst.rat_fract.rat_inv.mk (x.fst.rat_floor.cons x.snd)

theorem ratConvergent_poly {Γ : Ctx} {q : Γ.ι → ℚ} {j : Γ.ι → ℕ}
    (hq : Poly Γ q) (hj : PolyU Γ j) :
    Poly Γ fun i => ratConvergent (q i) (j i) := by
  let C (i : Γ.ι) := max |(q i).num| ((q i).den : ℤ)
  let l (i : Γ.ι) := ((List.replicate (j i+1) ()).foldl collectQuotient (q i,([] : List ℤ))).2
  obtain ⟨hl,member⟩ := collectQuotients_poly hq hj
  have hC : Poly Γ C := hq.rat_num.int_abs.int_max hq.rat_den.int_natCast
  have pos (i : Γ.ι) : 1 ≤ C i := (Int.ofNat_le.mpr (q i).pos).trans (le_max_right _ _)
  let I (i : Γ.ι) (u : List ℤ) (x : ℚ) := fractionBound ((C i+1)^u.length) x
  have maxBound : Poly Γ (fun i => (C i+1)^(l i).length) :=
    (hC.int_add (QL.Poly.const 1)).int_pow hl.un_length
  have small : Small Γ (fun _ => ℚ) (fun i x => ∃ u, u <+: l i ∧ I i u x) := by
    refine (fractionSmall maxBound).mono ?_
    rintro i x ⟨u,pre,inv⟩
    have h := pow_le_pow_right₀ (show 1 ≤ C i+1 from by linarith [pos i]) pre.length_le
    exact ⟨inv.1.trans h,inv.2.trans h⟩
  have fold := Poly.foldl_inv (f := fun _ => rebuildFraction) I hl (QL.Poly.const (0:ℚ)) ?_ ?_ small ?_
  · exact fold.congr fun i => by simpa only [l,List.foldl_nil] using collect_rebuild_eq (q i) (j i) []
  · intro i
    simp [I,fractionBound]
  · intro i u a v x eq inv
    have aBound : |a| ≤ C i := member i a (by simp [eq])
    have one : 1 ≤ (C i+1)^u.length := one_le_pow₀ (by linarith [pos i])
    simpa only [I,fractionBound,List.length_append,List.length_singleton,pow_succ',rebuildFraction] using
      continuedFractionRebuild_bound aBound one inv.1 inv.2
  · let Δ := Γ.ext (fun _ => ℚ × ℤ) fun i p => ∃ u v, l i = u ++ p.2 :: v ∧ I i u p.1
    have x : Poly Δ (fun i => i.2.1) := Poly.var
    exact x.snd.rat_intCast.rat_add x.fst.rat_inv

end SubexponentialFiltration
