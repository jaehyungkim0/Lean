import SubexponentialFiltration.ResidueCharts
import SubexponentialFiltration.DeepResidueBasis

namespace SubexponentialFiltration

open QL Module NumberField Matrix

/-- Coordinates of the quotient in a selected integral residue frame.
The coefficient homomorphism acts pointwise after reduction. -/
noncomputable def residueCoordinates {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {q : ℕ} (χ : R →+* ZMod q) {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b)
    (surj : Function.Surjective χ) : U →+ (Fin 2 → ZMod q) :=
  let coord := (Basis.mk basis.linearIndependent basis.span_eq.ge).equivFun
  let e := χ.quotientKerEquivOfSurjective surj
  (AddMonoidHom.pi fun i => e.toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i)).comp
    (coord.toAddMonoidHom.comp (Submodule.mkQ _).toAddMonoidHom)

theorem residueCoordinates_smul {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {q : ℕ} (χ : R →+* ZMod q) {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b)
    (surj : Function.Surjective χ) (a : R) (u : U) :
    residueCoordinates χ basis surj (a • u) = χ a • residueCoordinates χ basis surj u := by
  unfold residueCoordinates
  ext i
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.pi_apply,Pi.evalAddMonoidHom_apply,
    Pi.smul_apply,smul_eq_mul]
  let coord := (Basis.mk basis.linearIndependent basis.span_eq.ge).equivFun
  let e := χ.quotientKerEquivOfSurjective surj
  change e (coord ((Submodule.mkQ (RingHom.ker χ • (⊤ : Submodule R U))) (a • u)) i) =
    χ a * e (coord ((Submodule.mkQ _) u) i)
  have eq : (Submodule.mkQ (RingHom.ker χ • (⊤ : Submodule R U))) (a • u) =
      (Ideal.Quotient.mk (RingHom.ker χ) a) • (Submodule.mkQ _ u) := by
    rfl
  rw [eq,coord.map_smul,Pi.smul_apply,smul_eq_mul,e.map_mul]
  rfl

theorem residueCoordinates_zero {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {q : ℕ} (χ : R →+* ZMod q) {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b)
    (surj : Function.Surjective χ) (u : U) :
    residueCoordinates χ basis surj u = 0 ↔ u.1 ∈ RingHom.ker χ • U := by
  let e := χ.quotientKerEquivOfSurjective surj
  let coord := (Basis.mk basis.linearIndependent basis.span_eq.ge).equivFun
  have zero : residueCoordinates χ basis surj u = 0 ↔ coord (Submodule.mkQ _ u) = 0 := by
    constructor
    · intro h
      funext i
      have h' := congrFun h i
      change e (coord (Submodule.mkQ _ u) i) = 0 at h'
      exact e.injective (h'.trans e.map_zero.symm)
    · intro h
      funext i
      change e (coord (Submodule.mkQ _ u) i) = 0
      rw [h,Pi.zero_apply,map_zero]
  rw [zero]
  exact coord.map_eq_zero_iff.trans Residue.mk_eq_zero

theorem residueCoordinates_basis {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {q : ℕ} (χ : R →+* ZMod q) {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b)
    (surj : Function.Surjective χ) (i : Fin 2) :
    residueCoordinates χ basis surj ⟨b i,basis.mem i⟩ = Pi.single i 1 := by
  classical
  let frame := Basis.mk basis.linearIndependent basis.span_eq.ge
  let e := χ.quotientKerEquivOfSurjective surj
  have hi : (Submodule.mkQ _ ⟨b i,basis.mem i⟩ : Residue (RingHom.ker χ) U) = frame i := by
    rw [Basis.mk_apply]
    rfl
  funext j
  change e (frame.equivFun (Submodule.mkQ _ ⟨b i,basis.mem i⟩) j) = _
  rw [hi]
  simp only [Basis.equivFun_apply,Basis.repr_self,Finsupp.single_apply]
  by_cases eq : j = i
  · simp [eq]
  · simp [eq,Ne.symm eq]

theorem residueCoordinates_sum {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {q : ℕ} (χ : R →+* ZMod q) {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b)
    (surj : Function.Surjective χ) (c : Fin 2 → R) :
    residueCoordinates χ basis surj (∑ i, c i • (⟨b i,basis.mem i⟩ : U)) = fun i => χ (c i) := by
  rw [map_sum]
  ext i
  simp only [residueCoordinates_smul,residueCoordinates_basis,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.single_apply]
  simp

theorem residueCoordinates_compatible {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {q q' : ℕ} (χ : R →+* ZMod q) (χ' : R →+* ZMod q') {U : Submodule R V} {b : Fin 2 → V}
    (basis : IsResidueBasis (RingHom.ker χ) U b) (basis' : IsResidueBasis (RingHom.ker χ') U b)
    (surj : Function.Surjective χ) (surj' : Function.Surjective χ')
    (red : ZMod q →+* ZMod q') (eq : red.comp χ = χ') (v : U) :
    red ∘ residueCoordinates χ basis surj v = residueCoordinates χ' basis' surj' v := by
  obtain ⟨c,hc⟩ : ∃ c : Fin 2 → R, (fun i => χ (c i)) = residueCoordinates χ basis surj v := by
    choose c hc using fun i => surj (residueCoordinates χ basis surj v i)
    exact ⟨c,funext hc⟩
  let w : U := ∑ i, c i • (⟨b i,basis.mem i⟩ : U)
  have wk : residueCoordinates χ basis surj w = residueCoordinates χ basis surj v :=
    (residueCoordinates_sum χ basis surj c).trans hc
  have delta : (v-w : U).1 ∈ RingHom.ker χ • U := by
    apply (residueCoordinates_zero χ basis surj (v-w)).mp
    rw [map_sub,wk,sub_self]
  have inc : RingHom.ker χ ≤ RingHom.ker χ' := fun a ha => by
    change χ a = 0 at ha
    change χ' a = 0
    rw [← eq,RingHom.comp_apply,ha,map_zero]
  have ker' : (v-w : U).1 ∈ RingHom.ker χ' • U := Submodule.smul_mono inc le_rfl delta
  have vanish := (residueCoordinates_zero χ' basis' surj' (v-w)).mpr ker'
  rw [map_sub,sub_eq_zero] at vanish
  rw [vanish,← wk,residueCoordinates_sum]
  have w' : w = ∑ i, c i • (⟨b i,basis'.mem i⟩ : U) := rfl
  rw [w',residueCoordinates_sum]
  exact funext fun i => DFunLike.congr_fun eq (c i)

end SubexponentialFiltration
