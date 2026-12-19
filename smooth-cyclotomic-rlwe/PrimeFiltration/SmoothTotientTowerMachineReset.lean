import PrimeFiltration.SmoothTotientTowerMachineCalls
import PrimeFiltration.SmoothTotientTowerTime
import PrimeFiltration.PeriodTowerResetSize

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx NumberField Module Real OneField

private theorem exponents_leafCount_le (l : List ℕ) (p : ℕ) (bounds : ∀ a ∈ l, a ≤ p) :
    leafCount l ≤ (2*p+1)*l.length+1 := by
  induction l with
  | nil => simp [leafCount_list]
  | cons a l ih =>
    have ha := leafCount_nat_le_of_lt ((bounds a (by simp)).trans_lt (Nat.lt_two_pow_self (n := p)))
    have hl := ih fun b hb => bounds b (List.mem_cons_of_mem _ hb)
    simp only [leafCount_list, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] at *
    omega

theorem SmoothTowerOrigin.exponents_bound (x : SmoothTowerOrigin) :
    leafCount x.exponents ≤ (2*x.conductor+1)*x.conductor+1 := by
  refine (exponents_leafCount_le _ _ ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ x.size) 1)
  intro a ha
  rw [← x.valid.choose_spec.1] at ha
  obtain ⟨g,_,rfl⟩ := List.mem_map.1 ha
  exact g.val.val_lt.le

theorem SmoothTowerMachineQuery.localRoom_le {j : ℕ} (q : SmoothTowerMachineQuery (j+1)) {b : ℕ}
    (hcap : q.origin.cap ≤ b) (hb : 2 ≤ b) :
    (q.room : ℝ) ≤ exp ((4 + 132*(Const.CM+4) + 16*Const.CD) *
      periodSmoothSize q.origin.conductor b) := by
  let x := q.origin
  let S := periodSmoothSize x.conductor b
  let C : ℝ := 4+132*(Const.CM+4)+16*Const.CD
  have hstep : q.lattice.1 ≤ x.cap := by
    rw [q.lattice_degree]
    exact x.relative j
  have bound := smoothTowerRoom_le (b := x.cap) (m := x.conductor) (n := x.index j+1)
    (by have := x.large; omega) ((by decide : 1 ≤ 2).trans x.cap_two_le)
    ((x.index_succ j).trans_le (x.dimensions j).2) (Nat.mul_le_mul_left 2 hstep) q.parOk
    (by norm_num; have h : (1 : ℝ) ≤ x.conductor := by exact_mod_cast x.large.le.trans' (by decide : 1 ≤ 2)
        linarith)
  have size : periodSmoothSize x.conductor x.cap ≤ S := by
    unfold S periodSmoothSize
    have pos : 0 ≤ log (2*(x.conductor : ℝ)) := log_nonneg (by exact_mod_cast (by have := x.large; omega : 1 ≤ 2*x.conductor))
    have up : (x.cap : ℝ) ≤ b := by exact_mod_cast hcap
    gcongr
  have cm : (x.conductor : ℝ) ≤ exp (C*S) := by
    apply (Real.log_le_iff_le_exp (show (0 : ℝ) < x.conductor from Nat.cast_pos.2 (NeZero.pos _))).mp
    have h := periodSmoothSize_log_le (NeZero.pos x.conductor) hb
    have t := log_le_log (Nat.cast_pos.2 (NeZero.pos x.conductor))
      (by linarith [Nat.cast_nonneg (α := ℝ) x.conductor] : (x.conductor : ℝ) ≤ 2*(x.conductor : ℝ))
    exact t.trans (h.trans (le_mul_of_one_le_left (zero_le_one.trans (periodSmoothSize_one_le (NeZero.pos x.conductor) hb))
      (by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) Const.CM, Nat.cast_nonneg (α := ℝ) Const.CD])))
  change ((max x.conductor (QL.room (2*q.lattice.1) (2*(setting q.parOk).D)) : ℕ) : ℝ) ≤ exp (C*S)
  rw [Nat.cast_max]
  exact max_le cm (bound.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left size (by positivity))))

/-- For every proper call, parameters in the wrapper are polynomially bounded
in the reset room independently of the written shear. -/
theorem smoothTowerMachineResetBound :
    ∃ A : ℕ, ∀ j (q : SmoothTowerMachineQuery (j+1)) (r : SmoothTowerMachineQuery j),
      r.origin = q.origin → r.1.1 = q.origin.index j+1 → r.1.scale = q.callScale →
      1+leafCount (r.1 : SmoothTowerMachineData) ≤ (q.room+2)^A := by
  let I := Σ j, SmoothTowerMachineQuery (j+1)
  let x (a : I) := a.2.origin
  let p (a : I) := (x a).conductor
  let n (a : I) := (x a).index a.1+1
  let δ (a : I) := 2*a.2.lattice.1
  let setup (a : I) := (unary (p a),unary (n a),unary (δ a),unary a.1,(x a).exponents)
  let Γ : Ctx := ⟨I,fun a => enc (setup a),fun a => a.2.room⟩
  have pr (a : I) : p a ≤ a.2.room := le_max_left _ _
  have nr (a : I) : n a ≤ p a := ((x a).index_succ a.1).trans_le ((x a).dimensions a.1).2
  have dr (a : I) : δ a ≤ 2*p a := by
    apply Nat.mul_le_mul_left
    have h : a.2.lattice.1 ≤ (x a).cap := by
      rw [a.2.lattice_degree]
      exact (x a).relative a.1
    exact h.trans (x a).cap_le_conductor
  have jr (a : I) : a.1 ≤ p a := a.2.childLevel.trans (Nat.log_le_self _ _)
  have hSetup : Poly Γ setup := by
    refine ⟨.inp, (((PBd.sz.mul (PBd.const 2)).add (.const 1)).mul PBd.sz |>.add
      ((PBd.const 5).mul PBd.sz) |>.add (.const 5)).of_le fun a => ?_⟩
    change leafCount (setup a) ≤ (a.2.room*2+1)*a.2.room+5*a.2.room+5
    have leg : leafCount (x a).exponents ≤ (2*p a+1)*p a+1 := (x a).exponents_bound
    have proof := Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (pr a)) 1) (pr a)
    have units (N : ℕ) : leafCount (unary N) = N+1 := BinaryTree.size_ofUnary _
    simp only [setup,leafCount_prod,units]
    have p := pr a
    have n := nr a
    have d := dr a
    have j := jr a
    rw [mul_comm (a.2.room) 2]
    omega
  have hp : PolyU Γ p := PolyU.of_unary hSetup.fst
  have hn : PolyU Γ n := PolyU.of_unary hSetup.snd.fst
  have hd : PolyU Γ δ := PolyU.of_unary hSetup.snd.snd.fst
  have hj : Poly Γ (fun a : I => a.1) := (PolyU.of_unary hSetup.snd.snd.snd.fst).toPoly
  have hg : Poly Γ fun a => (x a).exponents := hSetup.snd.snd.snd.snd
  let : ∀ a : I, NeZero (p a) := fun _ => inferInstance
  have hb : PolyU Γ fun a => (x a).cap := SmoothTowerOrigin.cap_poly hp hg
  have roomy : Roomy Γ δ (fun a => (setting a.2.parOk).D) := PBd.sz.of_le fun a => le_max_right _ _
  have theta := (smoothSchedulerSetting_poly (primePowerCalibration_poly hb hp.toPoly hn)
    hd (.const 1) (fun a => a.2.parOk) roomy).2.2.2
  have call : Poly Γ fun a => a.2.callScale := theta.toPoly.nat_div (.const 2)
  let ok (a : I) := WrittenImprovementPlaneInput (n := n a) (n a*p a) a.2.callScale
  let Δ := Γ.ext (fun a => WrittenShearQuery (n a)) ok
  have small := smoothTowerShear_small hp.toPoly hn call (fun _ => NeZero.pos _)
    (fun _ => Nat.succ_pos _) (fun a => by exact_mod_cast (primePowerCallTheta_pow a.2.parOk).pos)
  have shear : Poly Δ (fun a => a.2.1) := Poly.var
  have w : Poly Δ (fun a => writeMachinePlane (x a.1) a.1.1 (n a.1) (a.1.2.callScale,a.2.1.2.1)) :=
    writeMachinePlane_poly hp.weaken hg.weaken hj.weaken hn.toPoly.weaken (call.weaken.mk shear.snd.fst)
  obtain ⟨B,hB,all⟩ := w.leafCount.of_ext small
  obtain ⟨A,hA⟩ := (hB.add (.const 1)).exists_le
  refine ⟨A,fun j q r field rank scale => ?_⟩
  let a : I := ⟨j,q⟩
  let t : Fin (n a) → ℚ := fun k => r.1.shear (Fin.cast rank.symm k)
  let word := writtenImprovementPlaneQuery q.callScale t
  have valid : ok a word := by
    have o := r.2.1.reset
    refine ⟨rfl,rfl,fun k => ?_⟩
    have hc : r.1.conductor = p a := congrArg SmoothTowerOrigin.conductor field
    obtain ⟨abs,z,eq⟩ := o.coord (Fin.cast rank.symm k)
    change |t k| ≤ 1 ∧ ∃ z : ℤ, t k = z*periodShearMesh (n a*p a) word.1
    refine ⟨abs,z,?_⟩
    change t k = z*periodShearMesh (r.1.1*r.1.conductor) (((r.1.scale)^11 : ℕ) : ℚ) at eq
    rwa [hc,rank,scale] at eq
  have equal : writeMachinePlane (x a) j (n a) (q.callScale,t) = r.1 := by
    rcases r with ⟨⟨d,units,gens,index,th,shear⟩,ok,stage⟩
    change d = n a at rank
    subst d
    change index = j at stage
    subst index
    change th = q.callScale at scale
    subst th
    have pEq : units.length = p a := congrArg SmoothTowerOrigin.conductor field
    have gsEq : gens = (x a).exponents := congrArg SmoothTowerOrigin.exponents field
    subst gens
    have unitEq : units = List.replicate (p a) () := by
      rw [← pEq]
      exact List.eq_replicate_of_mem fun u _ => Subsingleton.elim u ()
    have shearEq : t = shear := rfl
    change writeMachinePlane (x a) j (n a) (q.callScale,t) =
      (⟨n a,(units,(x a).exponents,j,q.callScale,shear)⟩ : SmoothTowerMachineData)
    rw [unitEq,shearEq]
    rfl
  have size := all a word valid
  change leafCount (writeMachinePlane (x a) j (n a) (q.callScale,t)) ≤ B a at size
  rw [equal] at size
  exact (Nat.add_le_add_left size 1).trans (by simpa only [add_comm] using hA a)

end PrimeFiltration
