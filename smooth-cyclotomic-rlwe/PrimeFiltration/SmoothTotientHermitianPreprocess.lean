import PrimeFiltration.SmoothTotientBlockInput

namespace PrimeFiltration

open QL Module NumberField

/-- Read the three nested lists used for both the caller's basis and its Gram matrix. -/
def readAmbientArray (k r n : ℕ) (a : List (List (List ℚ))) (i : Fin k) (j : Fin r) (t : Fin n) : ℚ :=
  ((a.getD i.val []).getD j.val []).getD t.val 0

theorem readAmbientArray_poly {Γ : Ctx} {k r n : Γ.ι → ℕ} {a : Γ.ι → List (List (List ℚ))}
    (hk : PolyU Γ k) (hr : PolyU Γ r) (hn : PolyU Γ n) (ha : Poly Γ a) :
    Poly Γ fun i => readAmbientArray (k i) (r i) (n i) (a i) := by
  apply Poly.lam (PolyEnum.fin hk)
  apply Poly.lam (PolyEnum.fin hr).weaken
  apply Poly.lam (PolyEnum.fin hn).weaken.weaken
  exact (((ha.weaken.weaken.weaken.list_getD Poly.var.weaken.weaken.fin_val (QL.Poly.const [])).list_getD
    Poly.var.weaken.fin_val (QL.Poly.const [])).list_getD Poly.var.fin_val (QL.Poly.const 0))

@[simp] theorem readAmbientArray_ofFn {k r n : ℕ} (x : Fin k → Fin r → Fin n → ℚ) :
    readAmbientArray k r n (List.ofFn fun i => List.ofFn fun j => List.ofFn (x i j)) = x := by
  funext i j t
  simp [readAmbientArray]

noncomputable def hermitianPreprocessDims (m n N : ℕ) [NeZero m] (gs : List ℕ) (r : ℕ)
    (X G : List (List (List ℚ))) :=
  let M := m.lcm 4
  letI : NeZero M := ⟨(Nat.lcm_pos (NeZero.pos m) (by decide : 0 < 4)).ne'⟩
  hermitianBlockInputDims m M N gs (readAmbientArray X.length r n X) (readAmbientArray r r n G)

/-- On the promised conductor, prepare a real solver query and the data used to descend its answer. -/
noncomputable def hermitianPreprocess (m : ℕ) [NeZero m] (gs : List ℕ) (r : ℕ)
    (X G : List (List (List ℚ))) :=
  hermitianPreprocessDims m m.totient (m.lcm 4).totient gs r X G

theorem hermitianPreprocess_poly {Γ : Ctx} {m r : Γ.ι → ℕ} [∀ i, NeZero (m i)] {gs : Γ.ι → List ℕ}
    {X G : Γ.ι → List (List (List ℚ))} (hm : PolyU Γ m) (hr : PolyU Γ r) (hgs : Poly Γ gs)
    (hX : Poly Γ X) (hG : Poly Γ G) : Poly Γ fun i => hermitianPreprocess (m i) (gs i) (r i) (X i) (G i) := by
  let M i := (m i).lcm 4
  let : ∀ i, NeZero (M i) := fun i => ⟨(Nat.lcm_pos (NeZero.pos (m i)) (by decide : 0 < 4)).ne'⟩
  have hM : PolyU Γ M := PolyU.of_bd (hm.toPoly.nat_lcm (QL.Poly.const 4))
    (((Poly.un_const 4).un_mul hm).bd.of_le fun i =>
      Nat.le_of_dvd (Nat.mul_pos (by decide) (NeZero.pos (m i))) (Nat.lcm_dvd (dvd_mul_left _ _) (dvd_mul_right _ _)))
  let hn := Poly.un_totient hm
  exact hermitianBlockInput_poly hm hM hr hgs (readAmbientArray_poly hX.un_length hr hn hX)
    (readAmbientArray_poly hr hr hn hG)

end PrimeFiltration
