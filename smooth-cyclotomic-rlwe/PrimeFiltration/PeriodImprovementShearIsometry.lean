import PrimeFiltration.PeriodImprovementCountingLine
import QL.Lattice.Hermitian.Isometry

namespace PrimeFiltration.OneField

open QL QL.RankTwo Matrix NumberField Module

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E]

omit [NumberField E] [IsTotallyReal E] in
private theorem periodShear_apply (a : E) (x : Fin 2 → E) :
    !![1,a;0,1] *ᵥ x = ![x 0+a*x 1, x 1] := by
  funext j
  fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

omit [NumberField E] [IsTotallyReal E] in
private theorem periodShear_inverse (a : E) (x : Fin 2 → E) :
    !![1,-a;0,1] *ᵥ (!![1,a;0,1] *ᵥ x) = x := by
  rw [periodShear_apply, periodShear_apply]
  funext j
  fin_cases j <;> simp

omit [IsTotallyReal E] in
/-- The integral shear is an isometry between the two corresponding
plane lattices. -/
theorem periodShearPlane_isometry (q : Query E) {a : E} (int : IsIntegral ℤ a) :
    q.lat.IsIsometryOnto !![1,a;0,1] ({q with t := q.t+a} : Query E).lat := by
  let q' : Query E := {q with t := q.t+a}
  have mem (x : Fin 2 → E) (hx : x ∈ q.lat.carrierModule) : !![1,a;0,1] *ᵥ x ∈ q'.lat.carrierModule := by
    have h := (mem_plane q.r_pos q.t).1 hx
    rw [periodShear_apply]
    exact (mem_plane q'.r_pos q'.t).2 (Fin.forall_fin_two.2 ⟨(h 0).add (int.mul (h 1)), h 1⟩)
  have invMem (x : Fin 2 → E) (hx : x ∈ q'.lat.carrierModule) : !![1,-a;0,1] *ᵥ x ∈ q.lat.carrierModule := by
    have h := (mem_plane q'.r_pos q'.t).1 hx
    rw [periodShear_apply]
    exact (mem_plane q.r_pos q.t).2 (Fin.forall_fin_two.2 ⟨(h 0).add (int.neg.mul (h 1)), h 1⟩)
  refine { imageUnder_eq := ?_, squaredNormAt_eq := ?_ }
  · apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact mem x hx
    · intro x hx
      refine ⟨_,invMem x hx,?_⟩
      change !![1,a;0,1] *ᵥ (!![1,-a;0,1] *ᵥ x) = x
      simpa only [neg_neg] using periodShear_inverse (-a) x
  · intro v x _
    rw [periodPlaneSqNorm, periodPlaneSqNorm, periodShear_apply]
    change (q.r : ℝ)*(v (x 0+a*x 1)-v (q.t+a)*v (x 1))^2+(v (x 1))^2/q.r =
      (q.r : ℝ)*(v (x 0)-v q.t*v (x 1))^2+(v (x 1))^2/q.r
    simp only [map_add, map_mul]
    ring

/-- Transfer a saturated line and its degree along the integral shear. -/
theorem periodShearPlane_hasLine (q : Query E) {a : E} (int : IsIntegral ℤ a)
    {k : ℝ} (L : q.lat.Saturated) (rank : moduleRank L.1 = 1) (deg : k ≤ q.lat.metric.degree L.1) :
    let q' : Query E := {q with t := q.t+a}
    ∃ L' : q'.lat.Saturated, moduleRank L'.1 = 1 ∧ k ≤ q'.lat.metric.degree L'.1 := by
  intro q'
  let f : Matrix (Fin 2) (Fin 2) E := !![1,a;0,1]
  have iso := periodShearPlane_isometry q int
  have incl : imageUnder f L.1 ≤ q'.lat.carrierModule :=
    (imageUnder_mono _ L.2.le).trans_eq iso.imageUnder_eq
  have saturated : ∀ x ∈ q'.lat.carrierModule,
      x ∈ Submodule.span E (imageUnder f L.1 : Set (Fin 2 → E)) → x ∈ imageUnder f L.1 := by
    intro x hx hs
    obtain ⟨y,hy,rfl⟩ := (span_imageUnder ..).le hs
    have h := (mem_plane q'.r_pos q'.t).1 hx
    have tmp : !![1,-a;0,1] *ᵥ (f *ᵥ y) ∈ q.lat.carrierModule := by
      rw [periodShear_apply]
      exact (mem_plane q.r_pos q.t).2 (Fin.forall_fin_two.2 ⟨(h 0).add (int.neg.mul (h 1)), h 1⟩)
    change _ *ᵥ (!![1,a;0,1] *ᵥ y) ∈ _ at tmp
    rw [periodShear_inverse] at tmp
    exact ⟨y, L.2.mem y tmp hy, rfl⟩
  let L' : q'.lat.Saturated := ⟨imageUnder f L.1, incl, saturated⟩
  have inj : ∀ x ∈ L.1, f *ᵥ x = 0 → x = 0 := by
    intro x _ hx
    have inv := periodShear_inverse a x
    change _ *ᵥ (f *ᵥ x) = x at inv
    rw [hx, mulVec_zero] at inv
    exact inv.symm
  have isom : q'.lat.metric.degree L'.1 = q.lat.metric.degree L.1 := by
    exact (q.lat.metric.deg_imageUnder_of_isometry (q.lat.fg_of_le L.2.le) _
      fun v x hx => iso.squaredNormAt_eq v x (L.2.le hx))
  exact ⟨L', (rk_imageUnder inj).trans rank, isom.symm ▸ deg⟩

end PrimeFiltration.OneField
