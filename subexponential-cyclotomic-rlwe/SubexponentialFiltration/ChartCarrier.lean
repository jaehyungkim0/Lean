import SubexponentialFiltration.ResidueCoordinates

namespace SubexponentialFiltration

open QL Module Matrix

def chartLift {V : Type} [AddCommGroup V] (b : Fin 2 → V) (t : ResidueLine) : V :=
  if t.1 then t.2 • b 0 + b 1 else b 0 + t.2 • b 1

theorem chartLift_mem {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {U : Submodule R V} {b : Fin 2 → V} (mem : ∀ i, b i ∈ U) (t : ResidueLine) :
    chartLift b t ∈ U := by
  unfold chartLift
  split
  · exact U.add_mem (nsmul_mem (mem 0) _) (mem 1)
  · exact U.add_mem (mem 0) (nsmul_mem (mem 1) _)

theorem residueCoordinates_chart {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {q : ℕ} (χ : R →+* ZMod q) {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b) (surj : Function.Surjective χ) (t : ResidueLine) :
    residueCoordinates χ basis surj ⟨chartLift b t,chartLift_mem basis.mem t⟩ = residueLineVector q t := by
  rcases t with ⟨side,d⟩
  cases side
  · change residueCoordinates χ basis surj
      ((⟨b 0,basis.mem 0⟩ : U) + d • (⟨b 1,basis.mem 1⟩ : U)) = _
    rw [map_add,map_nsmul,residueCoordinates_basis,residueCoordinates_basis]
    funext i
    fin_cases i <;> simp [residueLineVector,nsmul_eq_mul]
  · change residueCoordinates χ basis surj
      (d • (⟨b 0,basis.mem 0⟩ : U) + (⟨b 1,basis.mem 1⟩ : U)) = _
    rw [map_add,map_nsmul,residueCoordinates_basis,residueCoordinates_basis]
    funext i
    fin_cases i <;> simp [residueLineVector,nsmul_eq_mul]

/-- The arithmetic chart carrier is the full inverse image of the
normalized cyclic submodule. -/
theorem mem_chartCarrier {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {q : ℕ} (χ : R →+* ZMod q) {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b) (surj : Function.Surjective χ) (t : ResidueLine)
    (u : U) :
    u.1 ∈ Submodule.span R {chartLift b t} ⊔ RingHom.ker χ • U ↔
      residueCoordinates χ basis surj u ∈ residueLineModule q t := by
  let red := residueCoordinates χ basis surj
  let w : U := ⟨chartLift b t,chartLift_mem basis.mem t⟩
  have coord : red w = residueLineVector q t := residueCoordinates_chart χ basis surj t
  constructor
  · intro h
    obtain ⟨a,ha,z,hz,eq⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    have incl : z ∈ U := Submodule.smul_le_right hz
    have vanish : red ⟨z,incl⟩ = 0 := (residueCoordinates_zero χ basis surj _).mpr hz
    have e : c • w + (⟨z,incl⟩ : U) = u := Subtype.ext eq
    change red u ∈ _
    rw [← e,map_add,residueCoordinates_smul,vanish,add_zero,coord]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · intro h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    obtain ⟨c,hc⟩ := surj a
    have z : red (u-c • w) = 0 := by
      rw [map_sub,residueCoordinates_smul,coord,hc]
      change red u-a • residueLineVector q t = 0
      rw [ha,sub_self]
    have delta := (residueCoordinates_zero χ basis surj (u-c • w)).mp z
    exact Submodule.mem_sup.mpr ⟨c • w.1, Submodule.mem_span_singleton.mpr ⟨c,rfl⟩,
      (u-c • w).1, delta, by change c • w.1+(u.1-c • w.1) = u.1; abel⟩

end SubexponentialFiltration
