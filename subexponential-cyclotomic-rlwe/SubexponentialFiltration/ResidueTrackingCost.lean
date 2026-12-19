import SubexponentialFiltration.ResidueTracking
import SubexponentialFiltration.ChartSelectionCost
import QL.Run.Short.Tactic

namespace SubexponentialFiltration

open QL
open scoped ENNReal

theorem baseResidueLines_poly {Γ : Ctx} {p : Γ.ι → ℕ} (hp : PolyU Γ p) :
    Poly Γ (fun i => baseResidueLines (p i)) :=
  ((Poly.list_range hp).list_map ((QL.Poly.const false).mk Poly.var)).list_append
    (QL.Poly.const [(true,0)])

theorem liftResidueLines_poly {Γ : Ctx} {p e : Γ.ι → ℕ} {a : Γ.ι → ResidueLine}
    (hp : PolyU Γ p) (he : PolyU Γ e) (ha : Poly Γ a) :
    Poly Γ (fun i => liftResidueLines (p i) (e i) (a i)) :=
  (Poly.list_range hp).list_map
    (ha.fst.weaken.mk (ha.snd.weaken.nat_add (Poly.var.nat_mul (hp.toPoly.nat_pow he).weaken)))

theorem residueLine_small {Γ : Ctx} {p e : Γ.ι → ℕ} (hp : Poly Γ p) (he : PolyU Γ e) :
    Small Γ (fun _ => ResidueLine) (fun i a => ValidResidueLine (p i) (e i) a) := by
  have cap := hp.nat_pow he
  have bool : Small Γ (fun _ => Bool) (fun _ _ => True) :=
    .of_le ((QL.Poly.const false).leafCount.max (QL.Poly.const true).leafCount)
      (by rintro _ (_ | _) _; exacts [le_max_left _ _,le_max_right _ _])
  exact (bool.prod (Small.nat_le cap)).mono (fun _ _ h => ⟨trivial,h.1.le⟩)

noncomputable def residueTrackStep {S : Interface} (p : ℕ)
    (score : ℕ → ResidueLine → Alg S (Option ℚ)) (j : ℕ) (prev : Option ResidueLine) :
    Alg S (Option ResidueLine) :=
  prev.elim (Alg.pure none) fun a => selectResidueChart (liftResidueLines p j a) (score (j+1))

noncomputable def trackResidueLineLoop {S : Interface} (p : ℕ)
    (score : ℕ → ResidueLine → Alg S (Option ℚ)) (depth : ℕ) : Alg S (Option ResidueLine) :=
  (selectResidueChart (baseResidueLines p) (score 1)).bind fun a =>
    Alg.forEach (List.range' 1 depth) a (residueTrackStep p score)

private theorem wp_forEach_append_zero {S : Interface} {α σ : Type} (L : Laws S)
    (k : α → σ → Alg S σ) (u v : List α) (s : σ) (f : σ → ℝ≥0∞) :
    (Alg.forEach (u ++ v) s k).wp (L.fn 0) 0 f =
      (Alg.forEach u s k).wp (L.fn 0) 0 (fun a => (Alg.forEach v a k).wp (L.fn 0) 0 f) := by
  induction u generalizing s with
  | nil => rw [List.nil_append,Alg.wp_forEach_nil (L.good 0),zero_add]
  | cons x u ih =>
    rw [List.cons_append,Alg.wp_forEach_cons (L.good 0),Alg.wp_forEach_cons (L.good 0)]
    simp only [ih]

theorem trackResidueLineLoop_wp {S : Interface} (p : ℕ) (score : ℕ → ResidueLine → Alg S (Option ℚ))
    (depth : ℕ) (L : Laws S) (f : Option ResidueLine → ℝ≥0∞) :
    (trackResidueLineLoop p score depth).wp (L.fn 0) 0 f =
      (trackResidueLine p score depth).wp (L.fn 0) 0 f := by
  induction depth generalizing f with
  | zero =>
    rw [trackResidueLineLoop,Alg.wp_bind,trackResidueLine]
    simp only [List.range'_zero,Alg.wp_forEach_nil (L.good 0),zero_add]
  | succ d ih =>
    rw [trackResidueLine,Alg.andThen,Alg.wp_bind,← ih,trackResidueLineLoop,Alg.wp_bind,trackResidueLineLoop,Alg.wp_bind]
    rw [show List.range' 1 (d+1) = List.range' 1 d ++ [d+1] by simp [List.range'_concat, Nat.add_comm]]
    congr 1
    funext a
    rw [wp_forEach_append_zero]
    congr 1
    funext prev
    rw [Alg.wp_forEach_cons (L.good 0)]
    simp only [Alg.wp_forEach_nil (L.good 0),zero_add]
    cases prev <;> rfl

theorem trackResidueLineLoop_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {p d : Γ.ι → ℕ}
    {score : ∀ i, ℕ → ResidueLine → Alg (S i) (Option ℚ)}
    (prime : ∀ i, 1 < p i) (hp : PolyU Γ p) (hd : PolyU Γ d)
    (svc : Feas (Γ.ext (fun _ => ℕ × ResidueLine) (fun i s => 1 ≤ s.1 ∧ s.1 ≤ d i+1 ∧ ValidResidueLine (p i) s.1 s.2))
      (fun q => ans q.1) (fun q => score q.1 q.2.1.1 q.2.1.2)) :
    Feas Γ ans (fun i => trackResidueLineLoop (p i) (score i) (d i)) := by
  let Q (i : Γ.ι) (s : ℕ × ResidueLine) := 1 ≤ s.1 ∧ s.1 ≤ d i+1 ∧ ValidResidueLine (p i) s.1 s.2
  let A := Γ.ext (fun _ => ℕ × ResidueLine) Q
  let base := fun i => selectResidueChart (baseResidueLines (p i)) (score i 1)
  have bpoly := baseResidueLines_poly hp
  have first : Feas Γ ans base := by
    let Δ := Γ.ext (fun _ => ResidueLine) (fun i a => a ∈ baseResidueLines (p i))
    have data : Poly Δ (fun q => (1,q.2.1)) := (QL.Poly.const (1 : ℕ)).mk Poly.var
    have valid (q : Δ.ι) : Q q.1 (1,q.2.1) := ⟨le_rfl, Nat.le_add_left _ _,
      (mem_baseResidueLines (Nat.zero_lt_of_lt (prime q.1)) q.2.1).mp q.2.2⟩
    exact selectResidueChart_feas bpoly (svc.le (Ctx.Le.refl.ext.cut data valid))
  let Δ := Γ.ext (fun _ => Option ResidueLine) (fun i a => (base i).Out (ans i) a)
  let l (i : Δ.ι) := List.range' 1 (d i.1)
  let I (i : Δ.ι) (u : List ℕ) (o : Option ResidueLine) :=
    ∀ a ∈ o, ValidResidueLine (p i.1) (u.length+1) a
  have init (i : Δ.ι) : I i [] i.2.1 := by
    intro a h
    exact (mem_baseResidueLines (Nat.zero_lt_of_lt (prime i.1)) a).mp
      (selectResidueChart_mem _ _ _ _ i.2.2 a h)
  have index {i : Δ.ι} {u v : List ℕ} {j : ℕ} (e : l i = u ++ j :: v) :
      j = u.length+1 ∧ 1 ≤ j ∧ j ≤ d i.1 := by
    have eq := congrArg (fun zs : List ℕ => zs[u.length]?) e
    have len := congrArg List.length e
    simp [l] at len
    rw [List.getElem?_range' (by omega : u.length < d i.1), List.getElem?_append_right (by omega)] at eq
    simp at eq
    omega
  have keep (i : Δ.ι) (u : List ℕ) (j : ℕ) (v : List ℕ) (prev : Option ResidueLine)
      (e : l i = u ++ j :: v) (good : I i u prev) :
      (residueTrackStep (p i.1) (score i.1) j prev).Sure (ans i.1) (I i (u ++ [j])) := by
    obtain ⟨idx,lo,_⟩ := index e
    cases prev with
    | none => exact .pure (by simp [I])
    | some a =>
      have old : ValidResidueLine (p i.1) j a := idx.symm ▸ good a rfl
      exact (selectResidueChart_mem _ _ _).mono fun out h t mem => by
        have h' := ((mem_liftResidueLines (prime i.1) lo old t).mp (h t mem)).1
        simpa [idx, Nat.add_assoc] using h'
  have stable : Small Δ (fun _ => Option ResidueLine)
      (fun i o => ∃ u v, l i = u ++ v ∧ I i u o) := by
    apply ((residueLine_small hp.toPoly.weaken hd.un_succ.weaken).option).mono
    rintro i (_ | a) ⟨u,v,eq,ok⟩
    · simp
    intro c mem
    have eqc : a = c := Option.some.inj mem
    subst c
    have len := congrArg List.length eq
    simp [l] at len
    obtain ⟨lt,dvd⟩ := ok a rfl
    have le : u.length+1 ≤ d i.1+1 := by omega
    exact ⟨lt.trans_le (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (prime i.1)) le),dvd⟩
  let Ξ := Δ.ext (fun _ => ℕ × Option ResidueLine)
    (fun i s => ∃ u v, l i = u ++ s.1 :: v ∧ I i u s.2)
  have run : Feas Ξ (fun j => ans j.1.1) (fun j => residueTrackStep (p j.1.1) (score j.1.1) j.2.1.1 j.2.1.2) := by
    let V := Ξ.ext (fun _ => ResidueLine) (fun j a => j.2.1.2 = some a)
    have y : Poly Ξ (fun j => j.2.1) := Poly.var
    have level : PolyU Ξ (fun j => j.2.1.1) := PolyU.of_le y.fst hd.weaken.weaken (fun j => (index j.2.2.choose_spec.choose_spec.1).2.2)
    have pre : Poly V (fun j => j.2.1) := Poly.var
    have lift : Poly V (fun j => liftResidueLines (p j.1.1.1) j.1.2.1.1 j.2.1) :=
      liftResidueLines_poly hp.weaken.weaken.weaken level.weaken pre
    let W := V.ext (fun _ => ResidueLine) (fun j a => a ∈ liftResidueLines (p j.1.1.1) j.1.2.1.1 j.2.1)
    have data : Poly W (fun j => (j.1.1.2.1.1+1,j.2.1)) := level.un_succ.toPoly.weaken.weaken.mk Poly.var
    have checked : ∀ j : W.ι, Q j.1.1.1.1 (j.1.1.2.1.1+1,j.2.1) := by
      intro j
      obtain ⟨u,v,eq,inv⟩ := j.1.1.2.2
      obtain ⟨idx,lo,hi⟩ := index eq
      have old : ValidResidueLine (p j.1.1.1.1) j.1.1.2.1.1 j.1.2.1 :=
        idx.symm ▸ inv j.1.2.1 j.1.2.2
      exact ⟨Nat.le_add_left _ _, Nat.add_le_add_right hi 1, ((mem_liftResidueLines (prime _) lo old _).mp j.2.2).1⟩
    have service : Feas W (fun j => ans j.1.1.1.1)
        (fun j => score j.1.1.1.1 (j.1.1.2.1.1+1) j.2.1) :=
      svc.le ((Ctx.Le.refl.ext.ext.ext.ext).cut data checked)
    have call := selectResidueChart_feas (ans := fun j : V.ι => ans j.1.1.1)
      (score := fun j : V.ι => score j.1.1.1 (j.1.2.1.1+1)) lift service
    exact Feas.option_elim y.snd (.pure Poly.none) call
  unfold trackResidueLineLoop
  exact first.bind (Feas.forEach I init keep stable (Poly.list_range' (QL.Poly.const 1) hd.weaken) Poly.var run)

end SubexponentialFiltration
