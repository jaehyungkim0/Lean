import SubexponentialFiltration.SeedProductData
import SubexponentialFiltration.SeedMetric

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration Matrix Module NumberField

theorem seedFirstAxis_degree {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (U : LatData F (Fin 2)) :
    U.h.degree (idealLine (U.ideal 0) (Pi.single 0 1)) =
      seedScalarDegree (U.ideal 0) (U.T 0 0) := by
  have nz : ((Pi.single (0 : Fin 2) (1 : F) : Fin 2 → F)) ≠ 0 := by
    intro eq
    have h := congrFun eq 0
    simp at h
  rw [U.h.deg_idealLine (U.ne 0) nz,seedScalarDegree]
  congr 1
  have m (v : Place F) : U.h.normAt v (Pi.single 0 1) ^ 2 = v (U.T 0 0) := by
    change (U.lat.metric.normAt v (Pi.single 0 1))^2 = _
    rw [Metric.normAt_sq,U.over.squaredNormAt_eq]
    simp
  simp only [← m,Real.log_pow,Nat.cast_ofNat,mean_mul_left]
  ring

set_option maxHeartbeats 1300000 in
theorem seedFirstAxis_transport {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (U : LatData F (Fin 2)) (M : HermitianLattice F (Fin 2))
    (P : Matrix (Fin 2) (Fin 2) F) (inj : Function.Injective P.mulVec)
    (pull : U.lat = M.pull P inj) :
    M.metric.degree (M.line (P.col 0)).1 = seedScalarDegree (U.ideal 0) (U.T 0 0) := by
  let e : Fin 2 → F := Pi.single 0 1
  have eP : P *ᵥ e = P.col 0 := by
    ext i
    simp [e,mulVec_single]
  have carrier : imageUnder P (idealLine (U.ideal 0) e) = (M.line (P.col 0)).1 := by
    rw [imageUnder_idealLine,eP]
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_idealLine.mp hy
      have inU : a • e ∈ U.lat.carrierModule := by
        change a • e ∈ directSumOfIdeals U.ideal
        apply mem_directSumOfIdeals.mpr
        intro i
        fin_cases i
        · simpa [e] using ha
        · simpa [e] using (U.ideal 1).zero_mem
      rw [pull] at inU
      have inM := mem_preimageUnder.mp inU
      rw [mulVec_smul,eP] at inM
      exact M.mem_intersection.mpr ⟨inM,Submodule.mem_span_singleton.mpr ⟨a,rfl⟩⟩
    · intro hy
      obtain ⟨hm,hv⟩ := M.mem_intersection.mp hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
      have inU : a • e ∈ U.lat.carrierModule := by
        rw [pull]
        exact mem_preimageUnder.mpr (by rwa [mulVec_smul,eP])
      have ha := mem_directSumOfIdeals.mp inU 0
      exact mem_idealLine.mpr ⟨a,by simpa [e] using ha,rfl⟩
  calc
    _ = M.metric.degree (imageUnder P (idealLine (U.ideal 0) e)) := by rw [carrier]
    _ = (M.metric.pullBack P inj).degree (idealLine (U.ideal 0) e) :=
      (M.metric.deg_pullBack inj (fg_idealLine _ _)).symm
    _ = U.h.degree (idealLine (U.ideal 0) e) := by
      change (M.pull P inj).metric.degree (idealLine (U.ideal 0) e) =
        U.lat.metric.degree (idealLine (U.ideal 0) e)
      rw [← pull]
    _ = _ := seedFirstAxis_degree U

theorem seedTotalDegree {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (hT : IsMultiplicationTable θ T) (x : WrittenLattice n 2)
    (U : LatData F (Fin 2)) (hx : IsEncodingOf θ x U.lat) (v₀ : Place F) :
    U.lat.deg = seedScalarDegree (U.ideal 0) (U.T 0 0) +
      seedScalarDegree (U.ideal 1) (θ.equivFun.symm (seedQuotientMetric T x)) := by
  obtain ⟨mat,_,heq,gp,hp⟩ := seedMetric_spec hT x U hx v₀
  let g := θ.equivFun.symm (x.2 0 0)
  let h := θ.equivFun.symm (seedQuotientMetric T x)
  let V := seedProductData U 0 1 g h gp hp
  have T00 : U.T 0 0 = g := congrFun₂ mat 0 0
  have detE : U.T.det = g*h := by
    rw [show h = _ from heq,mat,det_fin_two_of]
    have nz : g ≠ 0 := by
      intro e
      have p := gp v₀
      change 0 < v₀ g at p
      simp only [e,map_zero,lt_self_iff_false] at p
    change g*θ.equivFun.symm (x.2 1 1) -
      θ.equivFun.symm (x.2 0 1)*θ.equivFun.symm (x.2 0 1) =
        g*(θ.equivFun.symm (x.2 1 1)-θ.equivFun.symm (x.2 0 1)^2/g)
    field_simp [nz]
  have Vdet : V.T.det = g*h := by
    change (scalarBlockMetric g h).det = _
    rw [scalarBlockMetric,det_fin_two_of,mul_zero,sub_zero]
  have eq : U.lat.deg = V.lat.deg := by
    simp only [LatData.lat,HermitianLattice.deg_ofIdeals _ U.ne,HermitianLattice.deg_ofIdeals _ V.ne]
    have hm (v : Place F) : (U.h.gram v).det = (V.h.gram v).det := by
      change (U.lat.metric.gram v).det = (V.lat.metric.gram v).det
      rw [U.over v,V.over v]
      exact (RingHom.map_det v U.T).symm.trans
        ((congrArg v (detE.trans Vdet.symm)).trans (RingHom.map_det v V.T))
    simp only [Fin.sum_univ_two,hm]
    rfl
  rw [eq,seedProductData_degree,T00]

end SubexponentialFiltration
