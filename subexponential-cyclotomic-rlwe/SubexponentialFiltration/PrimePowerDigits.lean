import SubexponentialFiltration.Reconstruction
import Mathlib.Data.ZMod.Basic

namespace SubexponentialFiltration

/-- A projective residue line has one pivot coordinate normalized to one.
The second chart uses a first coordinate divisible by the prime. -/
abbrev ResidueLine := Bool × ℕ

def ValidResidueLine (prime e : ℕ) (line : ResidueLine) : Prop :=
  line.2 < prime^e ∧ (line.1 = true → prime ∣ line.2)

def baseResidueLines (prime : ℕ) : List ResidueLine :=
  (List.range prime).map (false, ·) ++ [(true,0)]

def liftResidueLines (prime e : ℕ) (line : ResidueLine) : List ResidueLine :=
  (List.range prime).map fun digit => (line.1, line.2+digit*prime^e)

theorem mem_baseResidueLines {p : ℕ} (hp : 0 < p) (t : ResidueLine) :
    t ∈ baseResidueLines p ↔ ValidResidueLine p 1 t := by
  rcases t with ⟨c,b⟩
  cases c
  · simp [baseResidueLines,ValidResidueLine]
  · simp only [baseResidueLines,ValidResidueLine,pow_one,List.mem_append,List.mem_map,List.mem_range,
      Prod.mk.injEq,Bool.false_eq_true,false_and,List.mem_singleton,Prod.mk.injEq,true_and,
      true_implies]
    constructor
    · rintro (⟨_,_,contra⟩ | rfl)
      · contradiction
      · exact ⟨hp,dvd_zero _⟩
    · intro h
      exact Or.inr (Nat.eq_zero_of_dvd_of_lt h.2 h.1)

theorem mem_liftResidueLines {p e : ℕ} (hp : 1 < p) (he : 1 ≤ e)
    {t : ResidueLine} (ht : ValidResidueLine p e t) (s : ResidueLine) :
    s ∈ liftResidueLines p e t ↔
      ValidResidueLine p (e+1) s ∧ s.1 = t.1 ∧ s.2 % p^e = t.2 := by
  have hpow : 0 < p^e := pow_pos (zero_lt_one.trans hp) _
  have pDvd : p ∣ p^e := by
    obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    exact ⟨p^f,by rw [pow_succ,mul_comm]⟩
  constructor
  · intro h
    simp only [liftResidueLines,List.mem_map,List.mem_range] at h
    obtain ⟨d,hd,rfl⟩ := h
    refine ⟨⟨?_,?_⟩,rfl,?_⟩
    · rw [pow_succ]
      have lower := Nat.add_lt_add_right ht.1 (d*p^e)
      have hp' : (d+1)*p^e ≤ p^e*p := by
        rw [mul_comm (p^e) p]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hd)
      exact lower.trans_le (by simpa [Nat.add_mul,Nat.add_comm] using hp')
    · intro h
      exact Nat.dvd_add (ht.2 h) (dvd_mul_of_dvd_right pDvd _)
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht.1]
  · rintro ⟨hs,color,digit⟩
    let d := s.2/(p^e)
    have hlt : d < p := by
      apply (Nat.div_lt_iff_lt_mul hpow).2
      simpa only [pow_succ,mul_comm] using hs.1
    have heq : t.2+d*p^e = s.2 := by
      rw [← digit, mul_comm d]
      exact Nat.mod_add_div .. 
    exact List.mem_map.mpr ⟨d,List.mem_range.mpr hlt,Prod.ext color.symm heq⟩

theorem baseResidueLines_length (p : ℕ) : (baseResidueLines p).length = p+1 := by
  simp [baseResidueLines]

theorem liftResidueLines_length (p e : ℕ) (t : ResidueLine) :
    (liftResidueLines p e t).length = p := by simp [liftResidueLines]

theorem baseResidueLines_nodup (p : ℕ) : (baseResidueLines p).Nodup := by
  have f : Function.Injective (fun i : ℕ => (false,i)) := fun _ _ e => congrArg Prod.snd e
  rw [baseResidueLines,List.nodup_append]
  refine ⟨List.nodup_range.map f,by simp,?_⟩
  simp

theorem liftResidueLines_nodup (p e : ℕ) (hp : 0 < p) (t : ResidueLine) :
    (liftResidueLines p e t).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro a b e'
  have eq := Nat.add_left_cancel (congrArg Prod.snd e')
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp _) eq

end SubexponentialFiltration
