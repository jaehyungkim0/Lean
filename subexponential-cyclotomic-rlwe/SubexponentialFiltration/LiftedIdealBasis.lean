import SubexponentialFiltration.LiftedModification

namespace SubexponentialFiltration

open QL Module NumberField
open scoped nonZeroDivisors Pointwise

/-- One surviving generator gives the cyclic description of every
deeper quotient of a nonzero fractional ideal. The statement contains
both generation and the exact annihilator at depth (e). -/
theorem fractionalIdeal_lifted_generator {F : Type} [Field F] [NumberField F]
    (P : Ideal (𝓞 F)) [P.IsMaximal] (I : FractionalIdealOf F) (nz : I ≠ 0)
    {v : F} (hv : v ∈ I) (top : v ∉ P • (I : Submodule (𝓞 F) F)) (e : ℕ) :
    ((I : Submodule (𝓞 F) F) = Submodule.span (𝓞 F) {v} ⊔ P^e • (I : Submodule (𝓞 F) F)) ∧
      ∀ a : 𝓞 F, a • v ∈ P^e • (I : Submodule (𝓞 F) F) ↔ a ∈ P^e := by
  let S : FractionalIdealOf F := FractionalIdeal.spanSingleton (𝓞 F)⁰ v
  let K := S*I⁻¹
  have S_le : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.2 hv
  have Kone : K ≤ 1 := calc
    _ ≤ I*I⁻¹ := mul_le_mul_left S_le _
    _ = _ := mul_inv_cancel₀ nz
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 Kone
  have KI : K*I = S := by dsimp [K]; rw [mul_assoc,inv_mul_cancel₀ nz,mul_one]
  have smul_eq (Q : Ideal (𝓞 F)) :
      Q • (I : Submodule (𝓞 F) F) = ((((Q : FractionalIdealOf F) * I) : FractionalIdealOf F) :
        Submodule (𝓞 F) F) := by
    apply le_antisymm
    · intro y hy
      refine Submodule.smul_induction_on (p := fun z => z ∈ ((Q : FractionalIdealOf F)*I)) hy
        (fun a ha b hb => ?_) (fun _ _ hx hy => Submodule.add_mem _ hx hy)
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 F)⁰ ha) hb
    · intro y hy
      refine FractionalIdeal.mul_induction_on (C := fun z => z ∈ Q • (I : Submodule (𝓞 F) F)) hy
        (fun a ha b hb => ?_) (fun _ _ hx hy => Submodule.add_mem _ hx hy)
      obtain ⟨r,hr,rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).1 ha
      exact Submodule.smul_mem_smul hr hb
  have notLe : ¬ J ≤ P := by
    intro le
    have a : (J : FractionalIdealOf F) ≤ (P : FractionalIdealOf F) :=
      (FractionalIdeal.coeIdeal_le_coeIdeal F).2 le
    rw [hJ] at a
    have H : S ≤ (P : FractionalIdealOf F)*I := calc
      _ = K*I := KI.symm
      _ ≤ _ := mul_le_mul_left a _
    exact top (smul_eq P ▸ FractionalIdeal.spanSingleton_le_iff_mem.1 H)
  have comax : J ⊔ P = ⊤ := by
    have maxm : IsCoatom P := Ideal.isMaximal_def.mp ‹P.IsMaximal›
    exact maxm.2 _ (lt_of_le_of_ne le_sup_right (fun h => notLe (sup_eq_right.mp h.symm)))
  have deep : J ⊔ P^e = ⊤ := Ideal.sup_pow_eq_top comax
  have eq : K+((P^e : Ideal (𝓞 F)) : FractionalIdealOf F) = 1 := by
    rw [← hJ,← FractionalIdeal.coeIdeal_sup,deep,FractionalIdeal.coeIdeal_top]
  have generation : I = S + ((P^e : Ideal (𝓞 F)) : FractionalIdealOf F)*I := by
    rw [← KI,← add_mul,eq,one_mul]
  constructor
  · calc
      _ = ((S + ((P^e : Ideal (𝓞 F)) : FractionalIdealOf F)*I : FractionalIdealOf F) :
        Submodule (𝓞 F) F) := congrArg (fun H : FractionalIdealOf F => (H : Submodule (𝓞 F) F)) generation
      _ = _ := by
        rw [FractionalIdeal.coe_add,Submodule.add_eq_sup]
        change ((S : Submodule (𝓞 F) F) ⊔ _) = _
        rw [← smul_eq]
        exact congrArg (· ⊔ P^e • (I : Submodule (𝓞 F) F)) (FractionalIdeal.coe_spanSingleton (𝓞 F)⁰ v)
  · intro a
    constructor
    · intro h
      let A : FractionalIdealOf F := FractionalIdeal.spanSingleton (𝓞 F)⁰ (a : F)
      have Aone : A ≤ 1 := FractionalIdeal.spanSingleton_le_iff_mem.2
        (FractionalIdeal.mem_one_iff _ |>.2 ⟨a,rfl⟩)
      have mul : A*S ≤ ((P^e : Ideal (𝓞 F)) : FractionalIdealOf F)*I := by
        dsimp only [A,S]
        rw [FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.spanSingleton_le_iff_mem]
        rw [smul_eq] at h
        exact h
      have aK : A*K ≤ ((P^e : Ideal (𝓞 F)) : FractionalIdealOf F) := by
        have le := mul_le_mul_left mul I⁻¹
        rw [mul_assoc ((P^e : Ideal (𝓞 F)) : FractionalIdealOf F),mul_inv_cancel₀ nz,mul_one,
          mul_assoc] at le
        exact le
      have aQ : A*((P^e : Ideal (𝓞 F)) : FractionalIdealOf F) ≤
          ((P^e : Ideal (𝓞 F)) : FractionalIdealOf F) := by
        simpa only [one_mul] using mul_le_mul_left Aone _
      have final : A ≤ ((P^e : Ideal (𝓞 F)) : FractionalIdealOf F) := by
        rw [← mul_one A,← eq,mul_add]
        exact sup_le aK aQ
      have result := FractionalIdeal.spanSingleton_le_iff_mem.1 final
      obtain ⟨r,hr,e'⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).1 result
      have eq : r = a := RingOfIntegers.coe_injective e'
      exact eq ▸ hr
    · intro h
      exact Submodule.smul_mem_smul h hv

end SubexponentialFiltration
