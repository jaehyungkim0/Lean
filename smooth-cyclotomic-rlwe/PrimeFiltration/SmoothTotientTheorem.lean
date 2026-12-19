import PrimeFiltration.SmoothTotientInstanceRun
import PrimeFiltration.SmoothTotientTowerMachineNotes
import PrimeFiltration.SmoothTotientQuantum
import PrimeFiltration.SmoothTotientBound
import PrimeFiltration.SmoothDegreeHermitianPresentation

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx NumberField Module Real OneField Crypto ModuleLattices
open scoped ENNReal

set_option maxHeartbeats 5000000 in
theorem smoothTotientInstance_resources (cs : ℕ) : ∃ a e : ℕ,
    let Γ := smoothFiltrationCtx SmoothTotientInstance.input (SmoothTotientInstance.workRoom a)
    let t := SmoothTotientInstance.closedRun
    Vegas Γ (fun _ => QL.gaussian cs) t SmoothTotientInstance.valid
      (fun i => quasiR e (2^(i.workRoom a).size)) ∧
    (∀ i, (t i).Asks (baseAns cs) (OnInstance (i.samplingDimension a))) ∧
    ∃ N, PBd Γ N ∧ ∀ i, (t i).Notes (baseAns cs) (fun v => v.size ≤ N i) := by
  obtain ⟨R,a₀,e,resource⟩ := smoothTowerMachineRunResources_exists cs
  obtain ⟨a₁,f,notes⟩ := smoothTowerMachineRunNotes_bounded cs
  let a := max a₀ a₁
  let Γ := smoothFiltrationCtx SmoothTotientInstance.input (SmoothTotientInstance.workRoom a)
  let x := SmoothTotientInstance.origin
  let M (i : Γ.ι) := periodTowerRoomCap smoothTowerRoomConstant i.conductor i.origin.cap
  let H (i : Γ.ι) := smoothTowerMachineCap a i.conductor i.origin.cap
  have hH : PBd Γ H := PBd.one_of_two.of_le fun _ => le_max_right _ _
  have cap (i : Γ.ι) := smoothTowerMachineCap_bounds a (x i)
  have fit {b : ℕ} (le : b ≤ a) (i : Γ.ι) : (M i+2)^b ≤ H i :=
    (Nat.pow_le_pow_right (by omega) le).trans (cap i).1
  have level : PBd Γ SmoothTotientInstance.stage := PBd.one_of_two.of_le fun i =>
    (Nat.log_le_self _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨openFeas,cost⟩ := SmoothTotientInstance.openRun_resources cs a
  have correct (i : Γ.ι) := i.openRun_abides cs
  have openVegas := openFeas.vegas (fun i => (correct i).sure) cost
  obtain ⟨closed,calls⟩ := smoothTowerClose_vegas cs R a₀ e resource openVegas
    (fun i => (correct i).asks) level hH (fit (le_max_left _ _)) (fun i => (cap i).2)
  have marks := smoothTowerClose_notes cs a₁ f notes openFeas
    (fun i => (correct i).asks.mono fun q h => by cases q; exacts [trivial,h])
    hH (fit (le_max_right _ _)) (fun i => (cap i).2)
  have time (i : Γ.ι) : (↑(periodTowerTime (H i) e i.stage 1 + 1 : ℕ) : ℝ≥0∞) ≤
      quasiR (4*(e+3)) (2^(i.workRoom a).size) := by
    have d := (smoothFiltrationBudget_bounds a i.parameters i.degree_le).2.2
    exact smoothFiltration_time_le_quasi e (le_max_right _ _) d
  obtain ⟨code,Y,Q,O,Z,hY,hQ,hO,hZ,run⟩ := closed.runs
  refine ⟨a,4*(e+3),⟨fun i => (closed.one_le i).trans (time i),code,Y,Q,O,Z,hY,hQ,hO,hZ,?_⟩,calls,marks⟩
  exact fun i => (run i).mono (mul_le_mul' (time i) le_rfl) le_rfl le_rfl le_rfl

/-- The filtration program with its exact integer clock, before the
smoothness estimate replaces that clock by an exponential upper bound. -/
theorem smoothTotientInstanceProgram [Nonempty SmoothTotientInstance] :
    ∃ (program : Prog Empty Empty) (a : ℕ) (c : ℕ × ℕ), ∀ i : SmoothTotientInstance, ∀ κ : ℕ,
      SolvesWithin program κ i.input (budgetTime c (2^(i.workRoom a).size) 1 κ : ℕ) i.valid := by
  let W := SmoothTotientInstance.workRoom
  let x := SmoothTotientInstance.input
  have poly (a : ℕ) : Poly ⟨SmoothTotientInstance, fun i => enc i.input, fun i => leafCount i.input⟩
      (fun i => (2^(W a i).size : ℕ)) := SmoothTotientInstance.budget_poly a Poly.given
  exact smoothFiltrationProgram_within x W SmoothTotientInstance.samplingDimension
    SmoothTotientInstance.valid poly SmoothTotientInstance.samplingDimension_le (fun cs => by
      obtain ⟨a,e,run,calls,notes⟩ := smoothTotientInstance_resources cs
      exact ⟨a,e,SmoothTotientInstance.closedRun,run,calls,notes⟩)

/-- In a context with room for the filtration clock, compute the exact
cutoff from the written query and its machine-word length. -/
theorem smoothTotientInstance_clock_poly {Γ : Ctx} {i : Γ.ι → SmoothTotientInstance}
    (a : ℕ) (c : ℕ × ℕ) {κ : Γ.ι → ℕ} (query : Poly Γ fun j => (i j).input)
    (room : PBd Γ fun j => budget (2^((i j).workRoom a).size) 1)
    (bits : PolyU Γ fun j => 64 * κ j) :
    PolyU Γ fun j => budgetTime c (2^((i j).workRoom a).size) 1 (κ j) :=
  un_budgetTime c ((SmoothTotientInstance.budget_poly a query).budgetExp (QL.Poly.const 1)) room bits

/-- A single bound on the exact integer clock for every query with rank
at most `k`. The constant is independent of the written samples. -/
theorem smoothTotientInstance_clock_cap_bound (a k : ℕ) (c : ℕ × ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : SmoothTotientWitness) (b κ : ℕ),
      w.rank ≤ k → 2 ≤ b →
      let i : SmoothTotientInstance := ⟨w.input,⟨w,rfl⟩⟩
      i.origin.cap ≤ b →
      (budgetTime c (2^(i.workRoom a).size) 1 κ : ℝ) ≤
        exp (C * periodSmoothSize w.m b ^ 2) * (1 + κ + bitSize w.input)^c.2 := by
  obtain ⟨A,Apos,logBound⟩ := smoothFiltrationBudget_log_le a (2*k)
  let C : ℝ := c.1*(2*(2*A)+1)^2+64*c.2+1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro w b κ hr hb i hcap
  let : NeZero i.conductor := ⟨(Nat.lcm_pos (NeZero.pos w.m) (by decide)).ne'⟩
  let S := periodSmoothSize w.m b
  have larg : 2 ≤ i.conductor := i.origin.large.le.trans' (by decide)
  have rank : i.rank+i.rank ≤ 2*k := by change w.rank+w.rank ≤ 2*k; omega
  have logarithm : log (2*((2^(i.workRoom a).size : ℕ):ℝ)) ≤ (2*A)*S := by
    have up := logBound larg hb hcap i.degree_le rank i.parameters
    exact up.trans (by
      have eq : i.conductor = w.m.lcm 4 := rfl
      rw [eq]
      nlinarith only [mul_le_mul_of_nonneg_left (periodSmoothSize_lcm_four (b := b) w.large) Apos.le])
  have bound := smoothFiltration_budgetTime_le c (i.workRoom a).size κ w.input
    (periodSmoothSize_one_le (NeZero.pos w.m) hb) logarithm
  exact bound.trans (by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg S))

theorem smoothTotientInstance_clock_bound (a k : ℕ) (c : ℕ × ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : SmoothTotientWitness) (b κ : ℕ),
      w.rank ≤ k → 2 ≤ b → TotientSmooth w.m b →
      let i : SmoothTotientInstance := ⟨w.input,⟨w,rfl⟩⟩
      (budgetTime c (2^(i.workRoom a).size) 1 κ : ℝ) ≤
        exp (C * periodSmoothSize w.m b ^ 2) * (1 + κ + bitSize w.input)^c.2 := by
  obtain ⟨C,pos,bound⟩ := smoothTotientInstance_clock_cap_bound a k c
  refine ⟨C,pos,fun w b κ hr hb sm => ?_⟩
  apply bound w b κ hr hb
  exact SmoothTowerOrigin.cap_le_totient _ |>.trans
    (totientPrimeCap_le hb (sm.lcm_four (by exact_mod_cast hb)))

/-- The exact cutoff with the intrinsic field-degree smoothness bound. -/
theorem smoothDegreeInstance_clock_bound (a k : ℕ) (c : ℕ × ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : SmoothTotientWitness) (b κ : ℕ),
      w.rank ≤ k → 2 ≤ b → DegreeSmooth (finrank ℚ (cyclotomicFixedField w.K w.generators)) b →
      let i : SmoothTotientInstance := ⟨w.input,⟨w,rfl⟩⟩
      (budgetTime c (2^(i.workRoom a).size) 1 κ : ℝ) ≤
        exp (C * periodSmoothSize w.m b ^ 2) * (1 + κ + bitSize w.input)^c.2 := by
  obtain ⟨C,pos,bound⟩ := smoothTotientInstance_clock_cap_bound a k c
  refine ⟨C,pos,fun w b κ hr hb sm => ?_⟩
  apply bound w b κ hr hb
  let : NeZero (w.m.lcm 4) := ⟨(Nat.lcm_pos (NeZero.pos w.m) (by decide)).ne'⟩
  change degreePrimeCap (writtenFieldDegree (w.m.lcm 4)
    (hermitianFieldData w.m (w.m.lcm 4) w.input.2.1).2) ≤ b
  rw [w.input_exponents]
  exact degreePrimeCap_le hb (sm.of_dvd (hermitianFieldData_degree_dvd
    (Nat.dvd_lcm_left w.m 4) (Nat.dvd_lcm_right w.m 4) w.root w.generators))

set_option maxHeartbeats 5800000 in
theorem smoothTotientFiltration_explicit_within : SmoothTotientFiltrationExplicitWithin := by
  classical
  by_cases existsInput : Nonempty SmoothTotientInstance
  · let : Nonempty SmoothTotientInstance := existsInput
    obtain ⟨program,a,c,solves⟩ := smoothTotientInstanceProgram
    refine ⟨program,c.2,fun k _ => ?_⟩
    obtain ⟨C,hC,bound⟩ := smoothTotientInstance_clock_bound a k c
    refine ⟨C,hC,?_⟩
    intro b hb m inst hm smooth K field nf cyc ζ root gs r k₀ hpos hr U basis G full gramOver κ data
    let w : SmoothTotientWitness := ⟨m,hm,K,ζ,root,gs,r,hpos,k₀,U,basis,G,full,gramOver⟩
    let i : SmoothTotientInstance := ⟨data,⟨w,rfl⟩⟩
    have timeLe := bound w b κ hr hb smooth
    intro raw msg
    obtain ⟨qubits,T,out,time,width,halts,correct⟩ := solves i κ raw msg
    refine ⟨fun fuel branch hb => (qubits fuel branch hb).trans timeLe,
      T,out,time.trans timeLe,width.trans timeLe,halts,correct.mono ?_⟩
    rintro _ ⟨rows, cert, spells⟩
    exact ⟨rows,cert w rfl,spells⟩
  · refine ⟨.nil,0,fun _ _ => ⟨1,by norm_num,?_⟩⟩
    intro b hb m inst hm smooth K field nf cyc ζ root gs r k hpos hr U basis G full gramOver κ data
    let w : SmoothTotientWitness := ⟨m,hm,K,ζ,root,gs,r,hpos,k,U,basis,G,full,gramOver⟩
    exact (existsInput ⟨⟨data,⟨w,rfl⟩⟩⟩).elim

theorem smoothTotientFiltration_explicit : SmoothTotientFiltrationExplicit := by
  obtain ⟨P,e,run⟩ := smoothTotientFiltration_explicit_within
  refine ⟨P,e,fun k hk => ?_⟩
  obtain ⟨C,hC,within⟩ := run k hk
  refine ⟨C,hC,?_⟩
  intro b hb m inst hm smooth K field nf cyc ζ root gs r N hr hkr U basis G full gram κ data
  exact SolvesWithZeroError.of_pos fun _ =>
    within b hb m hm smooth K ζ root gs r N hr hkr U basis G full gram κ

set_option maxHeartbeats 5800000 in
theorem smoothDegreeFiltration_explicit_within : SmoothDegreeFiltrationExplicitWithin := by
  classical
  by_cases existsInput : Nonempty SmoothTotientInstance
  · let : Nonempty SmoothTotientInstance := existsInput
    obtain ⟨program,a,c,solves⟩ := smoothTotientInstanceProgram
    refine ⟨program,c.2,fun k _ => ?_⟩
    obtain ⟨C,hC,bound⟩ := smoothDegreeInstance_clock_bound a k c
    refine ⟨C,hC,?_⟩
    intro b hb m inst hm K field nf cyc ζ root gs smooth r k₀ hpos hr U basis G full gramOver κ data
    let w : SmoothTotientWitness := ⟨m,hm,K,ζ,root,gs,r,hpos,k₀,U,basis,G,full,gramOver⟩
    let i : SmoothTotientInstance := ⟨data,⟨w,rfl⟩⟩
    have timeLe := bound w b κ hr hb smooth
    intro raw msg
    obtain ⟨qubits,T,out,time,width,halts,correct⟩ := solves i κ raw msg
    refine ⟨fun fuel branch hb => (qubits fuel branch hb).trans timeLe,
      T,out,time.trans timeLe,width.trans timeLe,halts,correct.mono ?_⟩
    rintro _ ⟨rows, cert, spells⟩
    exact ⟨rows,cert w rfl,spells⟩
  · refine ⟨.nil,0,fun _ _ => ⟨1,by norm_num,?_⟩⟩
    intro b hb m inst hm K field nf cyc ζ root gs smooth r k hpos hr U basis G full gramOver κ data
    let w : SmoothTotientWitness := ⟨m,hm,K,ζ,root,gs,r,hpos,k,U,basis,G,full,gramOver⟩
    exact (existsInput ⟨⟨data,⟨w,rfl⟩⟩⟩).elim

theorem smoothDegreeFiltration_explicit : SmoothDegreeFiltrationExplicit := by
  obtain ⟨P,e,run⟩ := smoothDegreeFiltration_explicit_within
  refine ⟨P,e,fun k hk => ?_⟩
  obtain ⟨C,hC,within⟩ := run k hk
  refine ⟨C,hC,?_⟩
  intro b hb m inst hm K field nf cyc ζ root gs smooth r N hr hkr U basis G full gram κ data
  exact SolvesWithZeroError.of_pos fun _ =>
    within b hb m hm K ζ root gs smooth r N hr hkr U basis G full gram κ


/-- One bounded zero-error quantum program for the exact filtration of every
cyclotomic subfield with smooth totient, in every rank. -/
theorem smoothTotientFiltration : SmoothTotientFiltration :=
  smoothTotientFiltration_of_explicit smoothTotientFiltration_explicit

end PrimeFiltration
