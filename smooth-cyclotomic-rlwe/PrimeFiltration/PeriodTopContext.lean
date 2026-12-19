import PrimeFiltration.PeriodTopHigherCost
import PrimeFiltration.PeriodTowerRoomUniform

namespace PrimeFiltration.OneField

open QL QL.P01 QL.Approx QL.Boot Real

abbrev PeriodTopHighInput := {x : PeriodTopInstance // 2 ≤ x.input.rank}

noncomputable def periodTopHighRoom (x : PeriodTopHighInput) : ℕ :=
  max x.1.input.conductor (max
    (x.1.input.conductor^(x.1.input.rank*x.1.input.rank))
    (room x.1.input.rank (2*(periodSchedulerSetting (x.1.ok x.2)).D)))

noncomputable abbrev periodTopHighCtx : Ctx :=
  .two PeriodTopHighInput (fun x => enc x.1.input) periodTopHighRoom (fun x => leafCount x.1.input)

theorem periodTopInput_poly :
    Poly periodTopHighCtx (fun x => x.1.input) := ⟨.inp,PBd.two_of_two⟩

theorem periodTopHigh_degree_le (x : PeriodTopInstance) : x.input.degreePred+1 ≤ x.input.conductor := by
  have h : 0 < (x.input.conductor-1)/2 := by have := x.odd; omega
  have e := Nat.le_of_dvd h x.degree_dvd
  omega

theorem periodTopHighCtx_conductor : PolyU periodTopHighCtx fun x => x.1.input.conductor :=
  PolyU.of_bd (PolyT.hd periodTopInput_poly) (PBd.one_of_two.of_le fun _ => le_max_left _ _)

theorem periodTopHighCtx_degree : PolyU periodTopHighCtx fun x => x.1.input.degreePred+1 :=
  PolyU.of_bd (PolyT.hd (PolyT.tl periodTopInput_poly))
    (periodTopHighCtx_conductor.bd.of_le fun x => periodTopHigh_degree_le x.1)

theorem periodTopHighCtx_rank : PolyU periodTopHighCtx fun x => x.1.input.rank := by
  have h : Poly periodTopHighCtx fun x => x.1.input.rank :=
    (PolyT.hd (PolyT.tl (PolyT.tl periodTopInput_poly)))
  refine PolyU.of_bd h (PBd.one_of_two.of_le fun x => ?_)
  let d := x.1.input.rank
  let p := x.1.input.conductor
  have lo : 2 ≤ p := x.1.prime.two_le
  have gg : d ≤ d*d := Nat.le_mul_of_pos_right _ x.1.rank_pos
  exact d.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right two_pos gg).trans
    ((Nat.pow_le_pow_left lo _).trans ((le_max_left _ _).trans (le_max_right _ _))))

theorem periodTopHighCtx_lattice : Poly periodTopHighCtx fun x => x.1.input.lattice :=
  PolyT.tl (PolyT.tl (PolyT.tl (PolyT.tl periodTopInput_poly)))

theorem periodTopHighCtx_room : Roomy periodTopHighCtx (fun x => x.1.input.rank)
    fun x => (periodSchedulerSetting (x.1.ok x.2)).D :=
  PBd.one_of_two.of_le fun _ => (le_max_right _ _).trans (le_max_right _ _)

theorem periodTopHighCtx_matrix :
    PBd periodTopHighCtx fun x => x.1.input.conductor^(x.1.input.rank*x.1.input.rank) :=
  PBd.one_of_two.of_le fun _ => (le_max_left _ _).trans (le_max_right _ _)

theorem periodTopHigh_vegas_notes (cs : ℕ) :
    Vegas periodTopHighCtx (fun x => (QL.gaussian cs).add (periodTowerCorrect x.1.stage))
      (fun x => x.1.openHigher x.2)
      (fun x => IsFiltrationOver x.1.toPeriodTopFieldInput.basis x.1.input.lattice x.1.lattice) 1 ∧
    ∃ N, PBd periodTopHighCtx N ∧ ∀ x : PeriodTopHighInput,
      (x.1.openHigher x.2).Notes ((QL.gaussian cs).add (periodTowerCorrect x.1.stage)).ans
        (fun v => v.size ≤ N x) := by
  have h := periodTopHighCtx_degree.un_sub (Poly.un_const 1)
  have n : PolyU periodTopHighCtx fun x => x.1.input.degreePred := h.congr fun x => by simp
  exact periodTopHigher_vegas_notes (Γ := periodTopHighCtx) (x := Subtype.val) cs (fun x => x.2) periodTopHighCtx_conductor n periodTopHighCtx_rank
    periodTopHighCtx_lattice periodTopHighCtx_room periodTopHighCtx_matrix

theorem periodTopHigh_vegas (cs : ℕ) :
    Vegas periodTopHighCtx (fun x => (QL.gaussian cs).add (periodTowerCorrect x.1.stage))
      (fun x => x.1.openHigher x.2)
      (fun x => IsFiltrationOver x.1.toPeriodTopFieldInput.basis x.1.input.lattice x.1.lattice) 1 :=
  (periodTopHigh_vegas_notes cs).1

set_option maxHeartbeats 2400000 in
theorem periodTopHighRoom_le (k : ℕ) :
    ∃ C : ℕ, ∀ (x : PeriodTopHighInput) {b : ℕ},
      x.1.input.rank ≤ k → 2 ≤ b → periodTowerPrimeBound x.1.input.conductor ≤ b →
      (periodTopHighRoom x : ℝ) ≤ exp (C * periodSmoothSize x.1.input.conductor b) := by
  obtain ⟨C,R⟩ := periodTowerRoom_le k
  refine ⟨C+k*k+1,?_⟩
  intro x b rk b2 b0
  let p := x.1.input.conductor
  let n := x.1.input.degreePred+1
  let d := x.1.input.rank
  let S := periodSmoothSize p b
  have hp : 0 < (p : ℝ) := Nat.cast_pos.2 x.1.prime.pos
  have p1 : 1 ≤ (p : ℝ) := by exact_mod_cast x.1.prime.pos
  have n1 : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_pos x.1.input.degreePred
  have np : (n : ℝ) ≤ p := by exact_mod_cast periodTopHigh_degree_le x.1
  have S1 : 1 ≤ S := periodSmoothSize_one_le x.1.prime.pos b2
  have L : log (p : ℝ) ≤ S :=
    (log_le_log hp (by linarith)).trans (periodSmoothSize_log_le x.1.prime.pos b2)
  have P : (p : ℝ) ≤ exp S := (log_le_log_iff hp (exp_pos _)).1 (by rwa [log_exp])
  have array : ((p : ℝ)^(d*d)) ≤ exp ((k*k:ℕ)*S) := by
    rw [← exp_log hp, ← exp_nat_mul]
    apply exp_le_exp.mpr
    have rd : (d : ℝ) ≤ k := by exact_mod_cast rk
    have d2 : ((d : ℝ)*d) ≤ (k : ℝ)*k := by gcongr
    calc
      _ ≤ ((k : ℝ)*k)*log (p : ℝ) := by push_cast; gcongr
      _ ≤ _ := by push_cast; gcongr
  have dcap : d ≤ max k 2 * b := rk.trans ((le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have tol : (1:ℝ) / (periodExactTolerance n : ℝ) ≤ 4*p := by
    unfold periodExactTolerance
    push_cast
    simpa only [one_div,inv_inv] using mul_le_mul_of_nonneg_left np (by norm_num : (0:ℝ) ≤ 4)
  have er := R (p := p) (n := n) (δ := d) (b := b) x.1.prime.pos (Nat.succ_pos _)
    (periodTopHigh_degree_le x.1) b0 b2 dcap (x.1.ok x.2) tol
  change (↑(max p (max (p^(d*d)) (room d (2*(periodSchedulerSetting (x.1.ok x.2)).D)))) : ℝ) ≤ _
  simp only [Nat.cast_max,Nat.cast_pow,max_le_iff]
  have a : exp S ≤ exp (↑(C+k*k+1)*S) := by
    apply exp_le_exp.mpr
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) k]
  have u : exp ((k*k:ℕ)*S) ≤ exp (↑(C+k*k+1)*S) := by
    apply exp_le_exp.mpr
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  have r : exp ((C : ℝ)*S) ≤ exp (↑(C+k*k+1)*S) := by
    apply exp_le_exp.mpr
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  exact ⟨P.trans a,array.trans u,er.trans r⟩

end PrimeFiltration.OneField
