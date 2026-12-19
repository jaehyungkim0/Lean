import SubexponentialFiltration.ChartSelection
import QL.Data.Number.Rat
import QL.Run.Short.Lists

namespace SubexponentialFiltration

open QL

private abbrev ScoredChart := ResidueLine × ℚ

private def chooseChart (a : ScoredChart) (s : Option ScoredChart) : Option ScoredChart :=
  s.elim (some a) fun b => if a.2 ≥ b.2 then some a else some b

private theorem chooseChart_poly {Γ : Ctx} {a : Γ.ι → ScoredChart} {s : Γ.ι → Option ScoredChart}
    (ha : Poly Γ a) (hs : Poly Γ s) : Poly Γ (fun i => chooseChart (a i) (s i)) := by
  unfold chooseChart
  refine Poly.option_elim (b := fun i => some (a i)) (f := fun i b => if (a i).2 ≥ b.2 then some (a i) else some b)
    hs ha.some.weakenSub ?_
  exact Poly.ite' (Poly.var.snd.rat_le ha.weaken.snd) ha.weaken.some Poly.var.some

private theorem chooseChart_size (a : ScoredChart) (s : Option ScoredChart) :
    leafCount (chooseChart a s) ≤ leafCount s + leafCount a := by
  cases s with
  | none => simp [chooseChart,leafCount]
  | some b =>
    unfold chooseChart
    dsimp only [Option.elim]
    split
    · have ha : leafCount (some a) = 2 + leafCount a := rfl
      have hb : leafCount (some b) = 2 + leafCount b := rfl
      omega
    · exact Nat.le_add_right .. 

theorem selectMaxChart_poly {Γ : Ctx} {l : Γ.ι → List ScoredChart} (hl : Poly Γ l) :
    Poly Γ (fun i => selectMaxChart (l i)) := by
  have fold := Poly.foldr_grow (f := fun _ => chooseChart) hl Poly.none
    (chooseChart_poly Poly.var.fst Poly.var.snd) (fun _ x y => chooseChart_size y x)
  apply fold.congr
  intro i
  generalize l i = u
  induction u with
  | nil => rfl
  | cons a v ih =>
    rw [List.foldr_cons,ih,selectMaxChart]
    cases selectMaxChart v <;> rfl

theorem selectResidueChart_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {l : Γ.ι → List ResidueLine}
    {score : ∀ i, ResidueLine → Alg (S i) (Option ℚ)}
    (hl : Poly Γ l)
    (h : Feas (Γ.ext (fun _ => ResidueLine) (fun i a => a ∈ l i)) (fun p => ans p.1)
      (fun p => score p.1 p.2.1)) :
    Feas Γ ans (fun i => selectResidueChart (l i) (score i)) := by
  unfold selectResidueChart
  refine (Feas.mapTry hl h).bind (Feas.step [] ?_)
  let Δ := Γ.ext (fun _ => Option (List ℚ)) (fun i v => (Alg.mapTry (l i) (score i)).Out (ans i) v)
  have v : Poly Δ (fun i => i.2.1) := Poly.var
  have l' : Poly Δ (fun i => l i.1) := hl.weaken
  let f (i : Δ.ι) (values : List ℚ) := (selectMaxChart ((l i.1).zip values)).map Prod.fst
  have parts := Poly.option_elim (b := fun _ => none) (f := f) v Poly.none
    ((selectMaxChart_poly (l'.weaken.list_zip Poly.var)).option_map Poly.var.fst)
  exact parts.congr (fun p => by cases p.2.1 <;> rfl)

theorem selectResidueChart_mem {S : Interface} (l : List ResidueLine)
    (score : ResidueLine → Alg S (Option ℚ)) (ans : AllowedAnswers S) :
    (selectResidueChart l score).Sure ans (fun o => ∀ a ∈ o, a ∈ l) := by
  intro o trace a mem
  obtain ⟨v,_,result⟩ := Alg.out_bind.mp trace
  rw [Alg.out_step.mp result] at mem
  cases v with
  | none => simp at mem
  | some vals =>
    obtain ⟨z,eq⟩ := Option.mem_map.mp mem
    have hz := (selectMaxChart_spec (l.zip vals)).2 z eq.1
    have fstMem {l : List ResidueLine} {vs : List ℚ} {q : ScoredChart} (h : q ∈ l.zip vs) : q.1 ∈ l := by
      induction l generalizing vs with
      | nil => simp at h
      | cons a tail ih =>
        cases vs with
        | nil => simp at h
        | cons d vals =>
          rcases List.mem_cons.mp h with same | rest
          · exact same.symm ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih rest)
    exact eq.2 ▸ fstMem hz.1

end SubexponentialFiltration
