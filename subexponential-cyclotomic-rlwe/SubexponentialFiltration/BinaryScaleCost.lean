import SubexponentialFiltration.BinarySchedule
import SubexponentialFiltration.BinaryNormalize
import QL.Data.Number.Root

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField RankOne

theorem binaryAspectMultiplier_poly {Γ : Ctx} {m : Γ.ι → ℕ} (hm : Poly Γ m) :
    Poly Γ fun i => binaryAspectMultiplier (m i) := by
  exact (QL.Poly.const 2).nat_pow ((QL.Poly.const 2).un_clog
    (hm.nat_sqrt.nat_add (QL.Poly.const 1)))

theorem binaryAscentParameters_poly {Γ : Ctx} {m A P : Γ.ι → ℕ} {U : Γ.ι → ℚ}
    (hm : Poly Γ m) (hA : Poly Γ A) (hP : Poly Γ P) (hU : Poly Γ U) :
    let a i := binaryAscentParameters (m i) (A i) (P i) (U i)
    Poly Γ (fun i => (a i).aspect) ∧ Poly Γ (fun i => (a i).level) ∧
    Poly Γ (fun i => (a i).center) ∧ Poly Γ (fun i => (a i).transverse) ∧ Poly Γ (fun i => (a i).pullback) := by
  let R := hA.nat_mul (binaryAspectMultiplier_poly hm)
  let P2 := hP.rat_natCast.rat_pow (Poly.un_const 2)
  let A2 := hA.rat_natCast.rat_pow (Poly.un_const 2)
  let lam := (((QL.Poly.const (2:ℚ)).rat_mul P2).rat_mul hU).rat_div hm.rat_natCast
  let I := P2.rat_mul ((((QL.Poly.const (4:ℚ)).rat_mul A2).rat_mul hU).rootAbove (Poly.un_const 2) (QL.Poly.const 1))
  let rho := hP.rat_natCast.rat_mul (lam.rootAbove (Poly.un_const 2) (QL.Poly.const 1))
  exact ⟨R,lam,I,rho,(R.rat_natCast.rat_mul (rho.rat_pow (Poly.un_const 2))).rat_add
    ((((QL.Poly.const (5/4:ℚ)).rat_mul I).rat_pow (Poly.un_const 2)).rat_div R.rat_natCast)⟩

private theorem binarySchedule_list (A : ℕ) (r : ℕ → ℚ) (j : ℕ) :
    binarySchedule A r (j+1) = 4*(A : ℚ)^2*((List.range' 2 j).map r).prod := by
  induction j with
  | zero => simp [binarySchedule]
  | succ j ih =>
    rw [binarySchedule,List.range'_concat,List.map_append,List.prod_append,ih]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    rw [show 2+1*j = j+2 by omega]
    ring

theorem binarySchedule_poly {Γ : Ctx} {A j : Γ.ι → ℕ} {r : Γ.ι → ℕ → ℚ}
    (hA : Poly Γ A) (hj : PolyU Γ j)
    (hr : Poly (Γ.ext (fun _ => ℕ) (fun i a => a ∈ List.range' 2 (j i-1)))
      (fun i => r i.1 i.2.1)) :
    Poly Γ fun i => binarySchedule (A i) (r i) (j i) := by
  let l := Poly.list_range' (QL.Poly.const (2:ℕ)) (hj.un_sub (Poly.un_const 1))
  let prod := Poly.list_prod (QL.Poly.const (1:ℚ)) (l.list_map hr)
  have base := ((QL.Poly.const (4:ℚ)).rat_mul (hA.rat_natCast.rat_pow (Poly.un_const 2))).rat_mul prod
  refine (Poly.ite' (hj.toPoly.eq (QL.Poly.const 0)) (QL.Poly.const 1) base).congr ?_
  intro i
  cases j i with
  | zero => simp [binarySchedule]
  | succ k => simp only [Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]; exact (binarySchedule_list _ _ k).symm

theorem binaryNormalize_poly {Γ : Ctx} {n m : Γ.ι → ℕ} {ν : Γ.ι → Shape 2}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {target : Γ.ι → ℚ} {raw : ∀ i, NormalizedRow (n i) (ν i)}
    (hn : PolyU Γ n) (hm : Poly Γ m) (frame : Flags Γ ν)
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (ht : Poly Γ target) (hraw : Poly Γ raw) :
    Poly Γ fun i => binaryNormalize (m i) (T i) (one i) (x i) (ν i) (target i) (raw i) :=
  tableImprovementNormalize_poly hn frame.enum.enumCard (hn.toPoly.nat_mul hm)
    (tableWrittenWeylMetric_poly hn (Poly.un_const 2) frame hT ho hx.snd)
    hT hraw.fst hraw.snd.fst hraw.snd.snd ht

theorem binaryNormalizeAttempt_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {n m : Γ.ι → ℕ} {ν : Γ.ι → Shape 2}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {x : ∀ i, WrittenLattice (n i) 2} {target : Γ.ι → ℚ}
    {trial : ∀ i, Alg (S i) (Option (NormalizedRow (n i) (ν i)))}
    (hn : PolyU Γ n) (hm : Poly Γ m) (frame : Flags Γ ν)
    (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x) (ht : Poly Γ target)
    (run : Feas Γ ans trial) :
    Feas Γ ans fun i => binaryNormalizeAttempt (m i) (T i) (one i) (x i) (ν i) (target i) (trial i) := by
  unfold binaryNormalizeAttempt
  refine run.bind (Feas.step [] ?_)
  let F (i : Γ.ι) := NormalizedRow (n i) (ν i)
  let Δ := Γ.ext (fun i => Option (F i)) fun i => (trial i).Out (ans i)
  let Ω := Δ.ext (fun i => F i.1) fun i u => i.2.1 = some u
  have a : Poly Ω (fun i => i.2.1) := Poly.var
  have norm := binaryNormalize_poly hn.weaken.weaken hm.weaken.weaken frame.weaken.weaken
    hT.weaken.weaken ho.weaken.weaken hx.weaken.weaken ht.weaken.weaken a
  exact Poly.option_bind Poly.var
    (Poly.ite' (((QL.Poly.const (4:ℚ)).rat_mul a.snd.snd).rat_le ht.weaken.weaken) norm.some Poly.none)

end SubexponentialFiltration
