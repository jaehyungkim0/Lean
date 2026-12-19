import SubexponentialFiltration.ChartCarrier
import SubexponentialFiltration.ResidueProjection

namespace SubexponentialFiltration

open QL Module NumberField Matrix

def reduceChart (q : ℕ) (t : ResidueLine) : ResidueLine := (t.1,t.2 % q)

theorem reduceChart_valid {p e f : ℕ} {t : ResidueLine} (hp : 0 < p) (he : 0 < e)
    (ht : ValidResidueLine p f t) :
    ValidResidueLine p e (reduceChart (p^e) t) := by
  refine ⟨Nat.mod_lt _ (pow_pos hp _), fun h => ?_⟩
  unfold reduceChart
  have d : p ∣ p^e := dvd_pow_self p he.ne'
  exact (Nat.dvd_mod_iff d).mpr (ht.2 h)

theorem residueChart_reduce {p e f : ℕ} [Fact p.Prime] [NeZero (p^e)] [NeZero (p^f)]
    (he : 0 < e) (ef : e ≤ f) {a b : ResidueLine}
    (ha : ValidResidueLine p e a) (hb : ValidResidueLine p f b)
    {x : Fin 2 → ZMod (p^f)}
    (matchDeep : residueLineModule (p^f) b = Submodule.span _ {x})
    (matchShallow : residueLineModule (p^e) a =
      Submodule.span _ {(ZMod.castHom (pow_dvd_pow p ef) (ZMod (p^e))) ∘ x}) :
    reduceChart (p^e) b = a := by
  let cast := ZMod.castHom (pow_dvd_pow p ef) (ZMod (p^e))
  have h : residueLineVector (p^f) b ∈ Submodule.span (ZMod (p^f)) {x} :=
    matchDeep ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp h
  have eq : cast ∘ residueLineVector (p^f) b = residueLineVector (p^e) (reduceChart (p^e) b) := by
    rcases b with ⟨s,d⟩
    cases s <;> funext i <;> fin_cases i <;>
      simp [cast,residueLineVector,reduceChart,ZMod.natCast_mod]
    all_goals exact map_one cast
  apply residueLineModule_le_eq he (reduceChart_valid (Fact.out : p.Prime).pos he hb) ha
  rw [matchShallow]
  apply Submodule.span_le.mpr
  rintro y rfl
  apply Submodule.mem_span_singleton.mpr
  refine ⟨cast c,?_⟩
  rw [← eq,← hc]
  ext i
  simp only [Pi.smul_apply,Function.comp_apply,smul_eq_mul,map_mul]
  rfl

theorem residueChart_correct_iff {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {p e : ℕ} [Fact p.Prime] [NeZero (p^e)] (he : 0 < e)
    (χ : R →+* ZMod (p^e)) {U W : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b) (surj : Function.Surjective χ)
    (v : U) (_wv : v.1 ∈ W) (inc : W ≤ U)
    (gen : W = Submodule.span R {v.1} ⊔ RingHom.ker χ • W)
    {s t : ResidueLine} (hs : ValidResidueLine p e s) (ht : ValidResidueLine p e t)
    (rep : residueLineModule (p^e) s = Submodule.span _ {residueCoordinates χ basis surj v}) :
    W ≤ Submodule.span R {chartLift b t} ⊔ RingHom.ker χ • U ↔ s = t := by
  rw [gen]
  refine ⟨fun h => ?_,?_⟩
  · apply residueLineModule_le_eq he hs ht
    rw [rep,Submodule.span_le]
    rintro y rfl
    apply (mem_chartCarrier χ basis surj t v).mp
    have mem : v.1 ∈ Submodule.span R {v.1} := Submodule.subset_span (Set.mem_singleton _)
    exact h ((le_sup_left : Submodule.span R {v.1} ≤ _ ⊔ _) mem)
  · rintro rfl
    apply sup_le _ (le_trans (Submodule.smul_mono le_rfl inc) le_sup_right)
    apply Submodule.span_le.mpr
    rintro y rfl
    apply (mem_chartCarrier χ basis surj s v).mpr
    rw [rep]
    exact Submodule.subset_span (Set.mem_singleton _)

theorem isUnit_of_reduction_ne_zero {p e : ℕ} [Fact p.Prime] [NeZero (p^e)]
    (he : 0 < e) (z : ZMod (p^e))
    (nonzero : ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) z ≠ 0) : IsUnit z := by
  have eq : ZMod.castHom (dvd_pow_self p he.ne') (ZMod p) z = (z.val : ZMod p) := by
    have h := map_natCast (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)) z.val
    rwa [ZMod.natCast_zmod_val] at h
  rw [eq] at nonzero
  simpa only [ZMod.natCast_zmod_val] using
    (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out he).mpr
      (fun d => nonzero ((ZMod.natCast_eq_zero_iff z.val p).mpr d))

/-- A generator surviving modulo the original prime has a unit
coordinate at every lifting depth. -/
theorem residueCoordinates_primitive {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {p e : ℕ} [Fact p.Prime] [NeZero (p^e)] (he : 0 < e)
    (χ : R →+* ZMod (p^e)) (χ₁ : R →+* ZMod p) {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b) (basis₁ : IsResidueBasis (RingHom.ker χ₁) U b)
    (surj : Function.Surjective χ) (surj₁ : Function.Surjective χ₁)
    (compat : (ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)).comp χ = χ₁)
    (v : U) (survives : v.1 ∉ RingHom.ker χ₁ • U) :
    IsUnit (residueCoordinates χ basis surj v 0) ∨ IsUnit (residueCoordinates χ basis surj v 1) := by
  have h := residueCoordinates_compatible χ χ₁ basis basis₁ surj surj₁ _ compat v
  have ne := (mt ((residueCoordinates_zero χ₁ basis₁ surj₁ v).mp)) survives
  have xy : residueCoordinates χ₁ basis₁ surj₁ v 0 ≠ 0 ∨ residueCoordinates χ₁ basis₁ surj₁ v 1 ≠ 0 := by
    by_contra! e
    apply ne
    funext i
    fin_cases i
    · exact e.1
    · exact e.2
  rw [← h] at xy
  exact xy.imp (isUnit_of_reduction_ne_zero he _) (isUnit_of_reduction_ne_zero he _)

end SubexponentialFiltration
