import PrimeFiltration.SmoothTotientInstance
import PrimeFiltration.SmoothTotientHermitianOrigin
import PrimeFiltration.SmoothTotientTopBudget

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx NumberField Module OneField

namespace SmoothTotientInstance

theorem large (i : SmoothTotientInstance) : 2 ≤ i.input.1 :=
  congrArg Prod.fst i.witness_input ▸ i.witness.large

instance (i : SmoothTotientInstance) : NeZero i.input.1 := ⟨((by decide : 0 < 2).trans_le i.large).ne'⟩

abbrev conductor (i : SmoothTotientInstance) := i.input.1.lcm 4

instance (i : SmoothTotientInstance) : NeZero i.conductor := ⟨(Nat.lcm_pos (NeZero.pos i.input.1) (by decide)).ne'⟩

noncomputable def fields (i : SmoothTotientInstance) :=
  hermitianFieldData i.input.1 i.conductor i.input.2.1

noncomputable def origin (i : SmoothTotientInstance) : SmoothTowerOrigin where
  conductor := i.conductor
  large := (by decide : 2 < 4).trans_le (Nat.le_of_dvd (NeZero.pos _) (Nat.dvd_lcm_right ..))
  exponents := i.fields.2
  size := by
    unfold fields hermitianFieldData cmRealFieldSetup fieldStabilizer
    exact (List.length_filter_le _ _).trans List.length_range.le
  valid := by
    rcases i with ⟨raw, valid⟩
    obtain ⟨w, rfl⟩ := valid
    let : NeZero (w.m.lcm 4) := ⟨(Nat.lcm_pos (NeZero.pos w.m) (by decide)).ne'⟩
    obtain ⟨_,_,_,_,_,_,_,_, h, _⟩ := hermitianTowerOrigin_spec
      (Nat.dvd_lcm_left w.m 4) (Nat.dvd_lcm_right w.m 4) w.root w.generators
    change ∃ rs : List (ZMod (w.m.lcm 4))ˣ, rs.map (fun g => g.val.val) =
      (hermitianFieldData w.m (w.m.lcm 4) w.input.2.1).2 ∧
        IsTotallyReal (cyclotomicFixedField (CyclotomicField (w.m.lcm 4) ℚ) rs)
    rw [w.input_exponents]
    exact h

abbrev stage (i : SmoothTotientInstance) := Nat.log 2 i.conductor
noncomputable abbrev degree (i : SmoothTotientInstance) := i.origin.index i.stage+1
abbrev rank (i : SmoothTotientInstance) := i.input.2.2.1

theorem rank_pos (i : SmoothTotientInstance) : 1 ≤ i.rank := by
  change 1 ≤ i.input.2.2.1
  rw [← i.witness_input]
  exact i.witness.rank_pos

theorem parameters (i : SmoothTotientInstance) :
    ParOk (primePowerCalibration i.origin.cap i.conductor i.degree, i.rank+i.rank, periodExactTolerance i.degree) := by
  have pos : 0 < i.degree := Nat.succ_pos _
  have rank : 2 ≤ i.rank+i.rank := by have := i.rank_pos; omega
  refine ⟨primePowerCalibration_pos (NeZero.pos _) pos, rank, ?_, ?_⟩
  · unfold periodExactTolerance
    positivity
  · unfold periodExactTolerance
    apply div_le_one_of_le₀ _ (by positivity)
    have h : (1 : ℚ) ≤ i.degree := by exact_mod_cast pos
    linarith

noncomputable def workRoom (a : ℕ) (i : SmoothTotientInstance) : ℕ :=
  max (smoothFiltrationRoom i.parameters) (smoothTowerMachineCap a i.conductor i.origin.cap)

noncomputable def samplingDimension (a : ℕ) (i : SmoothTotientInstance) : ℕ :=
  max (periodSchedulerSamplingRank i.degree (i.rank+i.rank) (setting i.parameters).D)
    (smoothTowerMachineCap a i.conductor i.origin.cap)

theorem degree_le (i : SmoothTotientInstance) : i.degree ≤ i.conductor :=
  (i.origin.index_succ i.stage).trans_le (i.origin.dimensions i.stage).2

theorem samplingDimension_le (a : ℕ) (i : SmoothTotientInstance) :
    i.samplingDimension a ≤ (2^(i.workRoom a).size)^2 := by
  obtain ⟨room,dim,_⟩ := smoothFiltrationBudget_bounds a i.parameters i.degree_le
  exact dim.trans (Nat.pow_le_pow_left (Nat.le_of_succ_le room) _)

theorem gram_width (i : SmoothTotientInstance) :
    (((i.input.2.2.2.2).getD 0 []).getD 0 []).length = i.input.1.totient := by
  rw [← i.witness_input]
  let w := i.witness
  have h : 0 < w.rank := w.rank_pos
  change (((List.ofFn fun j : Fin w.rank => List.ofFn fun k : Fin w.rank =>
    ambientPowerCoords w.root (w.gram j k : w.K)).getD 0 []).getD 0 []).length = w.m.totient
  have first {α : Type} (f : Fin w.rank → α) (z : α) :
      (List.ofFn f).getD 0 z = f ⟨0,h⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using h), List.getElem_ofFn]
  rw [first,first]
  change (List.ofFn _).length = _
  rw [List.length_ofFn]
  exact (w.root.powerBasis ℚ).finrank.symm.trans (IsCyclotomicExtension.Rat.finrank w.m w.K)

theorem setup_poly {Γ : Ctx} {q : Γ.ι → SmoothTotientInstance} (input : Poly Γ fun i => (q i).input) :
    (PolyU Γ fun i => (q i).conductor) ∧ (Poly Γ fun i => (q i).origin.exponents) ∧
    (Poly Γ fun i => (q i).stage) ∧ (PolyU Γ fun i => (q i).degree) ∧
    (PolyU Γ fun i => (q i).rank) := by
  let m i := (q i).input.1
  let M i := (q i).conductor
  have hm := smoothTotientInput_conductor_poly input (fun i => (q i).gram_width)
  let : ∀ i, NeZero (m i) := fun _ => inferInstance
  let : ∀ i, NeZero (M i) := fun _ => inferInstance
  have hM : PolyU Γ M := PolyU.of_bd (hm.toPoly.nat_lcm (QL.Poly.const 4))
    (((Poly.un_const 4).un_mul hm).bd.of_le fun i =>
      Nat.le_of_dvd (Nat.mul_pos (by decide) (NeZero.pos (m i)))
        (Nat.lcm_dvd (dvd_mul_left _ _) (dvd_mul_right _ _)))
  have g : Poly Γ fun i => (q i).origin.exponents := (hermitianFieldData_poly hm hM input.snd.fst).snd
  have j : Poly Γ fun i => (q i).stage := (QL.Poly.const 2).nat_log hM.toPoly
  have table := writtenTowerTables_poly hM j g
  have d : PolyU Γ fun i => writtenTowerDimension (M i) ((q i).stage) ((q i).origin.exponents) := by
    simpa only [Enumeration.card_eq,Fintype.card_fin] using table.fst.snd.snd.enum_of_fun.enumCard
  have hn := d.congr fun i => congrArg UnaryNumber.mk ((q i).origin.index_succ (q i).stage).symm
  have rankEq i : (q i).rank = (q i).input.2.2.2.2.length := by
    unfold rank
    rw [← (q i).witness_input]
    exact List.length_ofFn.symm
  have r : PolyU Γ fun i => (q i).rank :=
    PolyU.of_le input.snd.snd.fst input.snd.snd.snd.snd.un_length (fun i => (rankEq i).le)
  exact ⟨hM,g,j,hn,r⟩

theorem budget_poly {Γ : Ctx} {q : Γ.ι → SmoothTotientInstance} (a : ℕ)
    (input : Poly Γ fun i => (q i).input) : Poly Γ fun i => (2^((q i).workRoom a).size : ℕ) := by
  obtain ⟨hp,hg,_,hn,hr⟩ := setup_poly input
  let : ∀ i, NeZero (q i).conductor := fun _ => inferInstance
  have large i : 2 ≤ (q i).conductor := (q i).origin.large.le.trans' (by decide)
  have hc := SmoothTowerOrigin.cap_poly hp hg
  have top := smoothFiltrationRoom_poly hp hc hn (hr.un_add hr) large (fun i => (q i).parameters)
  have bits := ((hc.un_pow 2).un_mul hp.toPoly.un_size.un_succ).un_add (hc.un_pow 4)
  have tower := (QL.Poly.const (2:ℕ)).nat_pow ((Poly.un_const (a*(2*smoothTowerRoomConstant+2)+2)).un_mul bits)
  exact (QL.Poly.const (2:ℕ)).nat_pow (top.nat_max tower).un_size

end SmoothTotientInstance

end PrimeFiltration
