import SubexponentialFiltration.ResidueTrackingCost

namespace SubexponentialFiltration

open QL

theorem trackResidueLineLoop_asks {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop}
    {p depth : ℕ} (hp : 1 < p) {score : ℕ → ResidueLine → Alg S (Option ℚ)}
    (calls : ∀ e, 1 ≤ e → e ≤ depth+1 → ∀ a, ValidResidueLine p e a → (score e a).Asks ans ok) :
    (trackResidueLineLoop p score depth).Asks ans ok := by
  let l := List.range' 1 depth
  let I (u : List ℕ) (r : Option ResidueLine) := ∀ a ∈ r, ValidResidueLine p (u.length+1) a
  let first := selectResidueChart (baseResidueLines p) (score 1)
  have baseValid a (mem : a ∈ baseResidueLines p) :=
    (mem_baseResidueLines (Nat.zero_lt_of_lt hp) a).mp mem
  have select l e (lo : 1 ≤ e) (hi : e ≤ depth+1) (v : ∀ a ∈ l, ValidResidueLine p e a) :
      (selectResidueChart l (score e)).Asks ans ok :=
    (Alg.Asks.mapTry (fun a mem => calls e lo hi a (v a mem))).bind (fun _ _ => .step)
  have index (u : List ℕ) (j : ℕ) (v : List ℕ) (eq : l = u ++ j :: v) :
      j = u.length+1 ∧ 1 ≤ j ∧ j ≤ depth := by
    have h := congrArg (fun xs : List ℕ => xs[u.length]?) eq
    have len := congrArg List.length eq
    simp [l] at len
    rw [List.getElem?_range' (by omega : u.length < depth), List.getElem?_append_right (by omega)] at h
    simp at h
    omega
  have lift u j v {a b : ResidueLine} (eq : l = u ++ j :: v) (inv : I u (some a))
      (mem : b ∈ liftResidueLines p j a) : ValidResidueLine p (j+1) b := by
    obtain ⟨ix,lo,_⟩ := index u j v eq
    exact ((mem_liftResidueLines hp lo (ix.symm ▸ inv a rfl) b).mp mem).1
  change (first.bind _).Asks ans ok
  apply Alg.Asks.bind (select _ 1 le_rfl (by omega) baseValid)
  intro a out
  refine Alg.Asks.forEach I (fun b mb => baseValid b (selectResidueChart_mem _ _ _ _ (out.mono
    (fun _ _ _ => trivial)) b mb)) ?_ ?_
  · intro u j v r eq inv next returned
    cases r with
    | none => exact Alg.Sure.pure (by simp [I]) next returned
    | some current =>
      have mem := selectResidueChart_mem (liftResidueLines p j current) (score (j+1)) _ _
        (returned.mono (fun _ _ _ => trivial))
      intro b hb
      have ib := lift u j v eq inv (mem b hb)
      rw [(index u j v eq).1] at ib
      simpa only [I,List.length_append,List.length_singleton] using ib
  · intro u j v r eq inv
    cases r with
    | none => exact .pure
    | some current =>
      exact select _ (j+1) (by omega) (Nat.add_le_add_right (index u j v eq).2.2 1)
        (fun b mb => lift u j v eq inv mb)

end SubexponentialFiltration
