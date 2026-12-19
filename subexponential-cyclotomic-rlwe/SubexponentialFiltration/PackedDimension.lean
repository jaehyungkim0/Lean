import SubexponentialFiltration.PackedTrusted
import PrimeFiltration.PeriodSchedulerSettingCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Approx QL.Boot PrimeFiltration OneField SmoothTotientInstance

theorem packedInstanceDimension_pbd {Γ : Ctx} {x : Γ.ι → SmoothTotientInstance}
    (data : Poly Γ (fun i => (x i).input))
    (budget : PBd Γ (fun i => smoothFiltrationRoom (fullInstanceParameters (x i)))) :
    PBd Γ (fun i => packedInstanceDimension (x i)) := by
  obtain ⟨hp,_,_,hn,_⟩ := setup_poly data
  have hN := Poly.un_totient hp
  have gain := gainLastIndex_polyU weakGainExponent hN
  have value := (gainDyadicBase_polyU hN).un_pow (4*valueDegreeExponent)
  let d i := (x i).degree
  have leaf {J : Γ.ι → ℕ} (hJ : PBd Γ J) : PBd Γ (fun i => (4*J i+1)*d i) :=
    (((PBd.const 4).mul hJ).add (.const 1)).mul hn.bd
  let D i := (setting (fullInstanceParameters (x i))).D
  let r i := (x i).rank+(x i).rank
  have hRoom : PBd Γ fun i => room (r i) (2*D i) :=
    budget.of_le fun _ => (le_max_right _ _).trans (le_max_right _ _)
  have rank : PBd Γ fun i => periodSchedulerSamplingRank (d i) (r i) (D i) := by
    refine hn.bd.mul (hRoom.of_le fun i => ?_)
    unfold room
    have exponent : r i * (r i-1)/2 ≤ (r i)^2 := by
      rw [pow_two]
      exact (Nat.div_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    exact (Nat.pow_le_pow_right (show 0 < 1 + 2*D i by omega) exponent).trans
      (Nat.pow_le_pow_left (by omega) _)
  exact ((leaf gain.bd).max (leaf value.bd)).max rank

/-- The dimension factor depends only on the ambient degree and the
fixed Hermitian rank cap. The written magnitudes enter only the request
bit-length factor. -/
theorem packedInstanceDimension_polynomial (k : ℕ) :
    ∃ C d : ℕ, ∀ i : CappedInstance k,
      packedInstanceDimension i.1 ≤ C*(i.1.origin.conductor.totient+1)^d := by
  obtain ⟨A,a,schedule⟩ := schedulerRoom_polynomial fullPlaneExponent (k+k)
  let E := max (4*weakGainExponent) (4*valueDegreeExponent)
  refine ⟨(4*4^E+1)+A*2^a,max (E+1) (1+2*a),fun i => ?_⟩
  let N := i.1.origin.conductor.totient
  let r := i.1.rank+i.1.rank
  let D := (setting (fullInstanceParameters i.1)).D
  obtain ⟨two,deg,conductor⟩ := weakTowerOrigin_arithmetic i.1.origin
  have hp : gainDyadicBase N ≤ 4*N := by
    let l := Nat.clog 2 (2*N)
    have pos : 0 < l := by
      have h := Nat.le_pow_clog (show 1 < 2 by decide) (2*N)
      change 2*N ≤ 2^l at h
      by_contra! z
      rw [show l = 0 by omega, pow_zero] at h
      omega
    have bound := Nat.pow_pred_clog_lt_self (show 1 < 2 by decide) (show 1 < 2*N by omega)
    change 2^(l-1) < 2*N at bound
    unfold gainDyadicBase
    change 2^l ≤ _
    rw [show l = (l-1)+1 by omega,pow_succ]
    omega
  have smallCore {J : ℕ} (hJ : J ≤ (4*N)^E) :
      (4*J+1)*weakTowerDegree i.1.origin ≤ (4*4^E+1)*(N+1)^(E+1) := by
    have power : (4*N)^E ≤ 4^E*(N+1)^E := by rw [mul_pow]; gcongr; omega
    have one : 1 ≤ (N+1)^E := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have q : 4*J+1 ≤ (4*4^E+1)*(N+1)^E := by
      rw [add_mul,one_mul,mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (hJ.trans power)) one
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_le_mul q (deg.trans (Nat.le_succ _))
  have gain : gainLastIndex N weakGainExponent ≤ (4*N)^E := by
    refine (Nat.div_le_self ..).trans ((Nat.pow_le_pow_left hp _).trans
      (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
  have value : valueLastIndex N valueDegreeExponent ≤ (4*N)^E :=
    (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  have rad : (1+2*D)^(r*(r-1)/2) ≤ room r (2*D) := by
    have ex : r*(r-1)/2 ≤ r^2 := (Nat.div_le_self ..).trans (by rw [pow_two]; gcongr; omega)
    exact (Nat.pow_le_pow_right (by omega) ex).trans (Nat.pow_le_pow_left (by omega) _)
  have sched : periodSchedulerSamplingRank i.1.degree r D ≤ (A*2^a)*(N+1)^(1+2*a) := by
    have room_le := (le_max_right _ _).trans (le_max_right _ _) |>.trans
      (schedule i.1.origin.large.le i.1.degree_le (Nat.add_le_add i.2 i.2) (fullInstanceParameters i.1))
    have coeff : (i.1.origin.conductor)^a ≤ 2^a*((N+1)^(2*a)) := by
      calc
        _ ≤ (2*N^2)^a := Nat.pow_le_pow_left conductor _
        _ = 2^a*N^(2*a) := by rw [mul_pow,pow_mul]
        _ ≤ _ := by gcongr; omega
    have get : periodSchedulerSamplingRank i.1.degree r D ≤ (N+1)*(A*(2^a*(N+1)^(2*a))) :=
      Nat.mul_le_mul (deg.trans (Nat.le_succ _)) (rad.trans (room_le.trans (Nat.mul_le_mul_left A coeff)))
    rw [pow_add,pow_one]
    exact get.trans_eq (by ring)
  have widen {C j : ℕ} (hc : C ≤ (4*4^E+1)+A*2^a) (hj : j ≤ max (E+1) (1+2*a)) :
      C*(N+1)^j ≤ ((4*4^E+1)+A*2^a)*(N+1)^(max (E+1) (1+2*a)) :=
    Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hj)
  exact max_le (max_le ((smallCore gain).trans (widen (Nat.le_add_right ..) (le_max_left ..)))
    ((smallCore value).trans (widen (Nat.le_add_right ..) (le_max_left ..))))
    (sched.trans (widen (Nat.le_add_left ..) (le_max_right ..)))

end SubexponentialFiltration
