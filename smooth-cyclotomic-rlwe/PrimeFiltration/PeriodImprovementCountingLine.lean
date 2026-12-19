import PrimeFiltration.PeriodImprovementPlaneCoverage
import QL.P01.Descent.Count
import QL.Lattice.Hermitian.Degree.Covolume

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module Real
open scoped ENNReal

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    {q : RankTwo.Query E} {L : q.lat.Saturated} (rk : moduleRank L.1 = 1)

noncomputable def periodPlaneCountTerm (r width : ℝ) (t : E) (c z : 𝓞 E) : ℝ≥0∞ :=
  open Classical in if (c : E) = 0 then 0 else
    .ofReal (exp (-π * ((mean fun v : Place E =>
      r*(v z-v t*v c)^2 + (v c)^2/r)/width^2)))

omit [IsTotallyReal E] in
theorem periodPlaneSqNorm (q : RankTwo.Query E) (v : Place E) (z : Fin 2 → E) :
    q.lat.metric.squaredNormAt v z =
      (q.r : ℝ)*(v (z 0)-v q.t*v (z 1))^2+(v (z 1))^2/q.r := by
  change (plane q.r_pos q.t).metric.squaredNormAt v z = _
  rw [(RankTwo.plane_over q.r_pos q.t).squaredNormAt_eq, map_form, RankTwo.dot_gram_map]
  simp [sq]

include rk in
theorem periodPlaneCountSnd_ne (r_gt : 1 < q.r) {k : ℝ} (k0 : 0 ≤ k)
    (deg : k ≤ q.lat.metric.degree L.1) {z : Fin 2 → E} (hz : z ∈ L.1) (nz : z ≠ 0) :
    z 1 ≠ 0 := by
  intro zero
  have first : z 0 ≠ 0 := fun e => nz (funext (Fin.forall_fin_two.2 ⟨e,zero⟩))
  have eq : z = z 0 • (![1,0] : Fin 2 → E) := by
    funext i
    fin_cases i <;> simp [zero]
  have span : L.span = Submodule.span E {(![1,0] : Fin 2 → E)} := by
    have h := eq_span_singleton_of_mem_of_finrank_eq_one rk (Submodule.subset_span hz) nz
    change L.span = _ at h
    rw [h, eq, Submodule.span_singleton_smul_eq first.isUnit]
  have cut : q.lat.intersection L.span = L.1 := by
    ext x
    rw [HermitianLattice.mem_intersection]
    exact ⟨fun h => L.2.mem x h.1 h.2, fun h => ⟨L.2.le h, Submodule.subset_span h⟩⟩
  rw [← cut, span, periodPlaneVertical_degree] at deg
  have logPos : 0 < Real.log (q.r : ℝ) := Real.log_pos (by exact_mod_cast r_gt)
  linarith

include rk in
theorem periodPlaneCountExp_le (r_gt : 1 < q.r) {k : ℝ} (k0 : 0 ≤ k)
    (deg : k ≤ q.lat.metric.degree L.1) : Real.exp (2*k) ≤ q.r := by
  have rpos : (0 : ℝ) < q.r := Rat.cast_pos.2 q.r_pos
  let Y : HermitianLattice E (Fin 1) :=
    .free (.ofReal (fun _ => (q.r : ℝ)⁻¹ • 1) fun _ => PosDef.one.smul (inv_pos.2 rpos))
  have degY : Y.deg = Real.log q.r / 2 := by simp [Y, HermitianLattice.deg_free, Metric.ofReal]
  let f : Matrix (Fin 1) (Fin 2) E := !![0, 1]
  have f_snd (z : Fin 2 → E) : f *ᵥ z = ![z 1] := by
    ext i
    fin_cases i
    simp [f, mulVec, dotProduct]
  have inj : ∀ z ∈ L.1, f *ᵥ z = 0 → z = 0 := fun z hz ez => by
    by_contra h0
    exact periodPlaneCountSnd_ne rk r_gt k0 deg hz h0 (congrFun (f_snd z ▸ ez) 0)
  have le : imageUnder f L.1 ≤ Y.carrierModule := by
    rintro _ ⟨z,hz,rfl⟩
    change f *ᵥ z ∈ _
    rw [f_snd]
    exact HermitianLattice.mem_free.2 (Fin.forall_fin_one.2 ((RankTwo.mem_plane q.r_pos q.t).1 (L.2.le hz) 1))
  have contraction := q.lat.metric.deg_le_deg_imageUnder (q.lat.fg_of_le L.2.le) inj Y.metric
    (u := fun _ => 1) (fun _ => one_pos) fun v z _ => by
      rw [periodPlaneSqNorm, f_snd, one_mul]
      refine le_add_of_nonneg_of_le (by positivity) (le_of_eq ?_)
      simp [Y, HermitianLattice.free, HermitianLattice.ofIdeals, Metric.ofReal, Metric.squaredNormAt_real,
        smul_mulVec, dotProduct, sq, div_eq_inv_mul, mul_left_comm]
  have : Y.Full := inferInstanceAs (HermitianLattice.free _).Full
  have index := Y.metric.deg_le_of_rk_eq Y.finitelyGenerated le (by rw [rk_imageUnder inj, rk]; exact Y.rk_eq_card.symm)
  have upper : q.lat.metric.degree L.1 ≤ Real.log q.r / 2 := by
    simpa using contraction.trans (add_le_add_left (index.trans_eq degY) _)
  exact (Real.le_log_iff_exp_le rpos).1 (by linarith)

include rk in
/-- A line meeting the degree threshold contributes at least one unit of
nonzero Gaussian mass to the first moment. -/
theorem periodPlaneCountLine_le (r_gt : 1 < q.r) {k : ℝ} (k0 : 0 ≤ k)
    (dk : k ≤ q.lat.metric.degree L.1) {a : ℝ} (a_pos : 0 < a) (covol : intCovol E ≤ a^(finrank ℚ E)) :
    1 ≤ ∑' c, ∑' z, periodPlaneCountTerm q.r (2*(a*exp (-k))) q.t c z := by
  let N := finrank ℚ E
  let s := a*exp (-k)
  have sp : 0 < s := by dsimp [s]; positivity
  have fg := q.lat.fg_of_le L.2.le
  have cov : q.lat.metric.covol L.1 ≤ s^N := by
    rw [Metric.covol_eq _ fg, rk, pow_one]
    have exp_eq : exp (-((N : ℝ)*q.lat.metric.degree L.1)) =
        exp (-q.lat.metric.degree L.1)^N := by rw [← Real.exp_nat_mul]; congr 1; ring
    change intCovol E * exp (-((N : ℝ)*q.lat.metric.degree L.1)) ≤ (a*exp (-k))^N
    rw [exp_eq, mul_pow]
    exact mul_le_mul covol (pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.2 (neg_le_neg dk)) _) (by positivity) (by positivity)
  have mass : 2 ≤ gaussianSum fun x : L.1 => q.lat.metric.inner x x / (2*s)^2 := by
    refine le_trans ?_ (q.lat.metric.pow_div_covol_le fg (by positivity))
    rw [rk, one_mul]
    change (2 : ℝ) ≤ (2*s)^N / q.lat.metric.covol L.1
    calc
      _ ≤ 2^N := le_self_pow₀ one_le_two finrank_pos.ne'
      _ = (2*s)^N/s^N := by rw [mul_pow]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (q.lat.metric.covol_pos fg) cov
  have hO (x : L.1) := (RankTwo.mem_plane q.r_pos q.t).1 (L.2.le x.2)
  have h2 := ENNReal.ofReal_le_ofReal mass
  rw [gaussianSum, ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le)
    (q.lat.metric.gaussSummable fg (by positivity)), ENNReal.tsum_eq_add_tsum_ite 0,
    ENNReal.ofReal_ofNat, ← one_add_one_eq_two] at h2
  have e : q.lat.metric.inner (0 : L.1) (0 : L.1) = 0 := by simp [Metric.inner, Metric.bilinearAt_real]
  beta_reduce at h2
  rw [e, zero_div, mul_zero, exp_zero, ENNReal.ofReal_one, ENNReal.add_le_add_iff_left ENNReal.one_ne_top] at h2
  rw [← ENNReal.tsum_prod]
  refine h2.trans ((ENNReal.tsum_le_tsum fun x => ?_).trans (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun x : L.1 => ((⟨x.1 1,hO x 1⟩,⟨x.1 0,hO x 0⟩) : 𝓞 E × 𝓞 E)) (fun x y e => ?_) _))
  · split_ifs with hx
    · exact zero_le
    · have e : q.lat.metric.inner x x = mean fun v => q.lat.metric.squaredNormAt v x := rfl
      simp only [e, periodPlaneSqNorm, periodPlaneCountTerm]
      exact (ite_eq_right (periodPlaneCountSnd_ne rk r_gt k0 dk x.2 fun h => hx (Subtype.ext h))).ge
  · exact Subtype.ext (funext (Fin.forall_fin_two.2 ⟨congrArg (·.2.1) e, congrArg (·.1.1) e⟩))

end PrimeFiltration.OneField
