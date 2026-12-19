import PrimeFiltration.TableWeylTidy


namespace PrimeFiltration

open QL QL.P01 Matrix OneField

private theorem tableNormalizeGrid_antitone {n r : ℕ} (p : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (H : WrittenCovariance (n := n) (r := r)) {a b : ℚ}
    (τ : 0 < periodMetricLowerWithIdentity T (tableLatticeIdentity T) H) (ap : 0 < a) (le : a ≤ b) :
    tableNormalizeGrid p T H b ≤ tableNormalizeGrid p T H a := by
  unfold tableNormalizeGrid
  apply Nat.pow_le_pow_right (by decide)
  apply ceilLog_le_iff.2
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos ap τ)
    (mul_le_mul_of_nonneg_right le τ.le)).trans (le_two_pow_ceilLog _)

theorem tableWeylTidy_small {Γ : Ctx} {n r p d e m : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {H : ∀ i, WrittenCovariance (n := n i) (r := r i)}
    {lo : Γ.ι → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hp : Poly Γ p) (hT : Poly Γ T) (hH : Poly Γ H)
    (hd : Poly Γ d) (hlo : Poly Γ lo) (he : PBd Γ e) (hm : PBd Γ m)
    (lpos : ∀ i, 0 < lo i) (τ : ∀ i, 0 < periodMetricLowerWithIdentity (T i) (tableLatticeIdentity (T i)) (H i)) :
    Small Γ (fun i => WrittenNormalizedMajorant (n i) (r i)) fun i c =>
      TableWeylTidy (p i) (T i) (H i) c ∧ lo i ≤ c.2.2 ∧ c.2.2 ≤ 2^e i ∧
      (∀ j k t, (c.1 j k t).den ≤ d i ∧ |c.1 j k t| ≤ 2^m i) ∧
      (∀ j k t, |c.2.1 j k t| ≤ 2^m i) := by
  let y i := 8*r i
  let z i := ceilLog (lo i)⁻¹ + y i
  let sd i := 2^z i
  let Gd i := max (sd i * 2^(leafCount (H i))) (3*tableNormalizeGrid (p i) (T i) (H i) (lo i/8))
  have hy : PolyU Γ y := (Poly.un_const 8).un_mul hr
  have hz : PolyU Γ z := (polyU_ceilLog hlo.rat_inv).un_add hy
  have hsd : Poly Γ sd := (QL.Poly.const 2).nat_pow hz
  have hGd : Poly Γ Gd :=
    (hsd.nat_mul ((QL.Poly.const 2).nat_pow (hH.un_leafCount))).nat_max
      ((QL.Poly.const 3).nat_mul (tableNormalizeGrid_poly hn hr hp hH hT (hlo.rat_div (QL.Poly.const 8))))
  have entry {D : Γ.ι → ℕ} (hD : Poly Γ D) :=
    Small.finPi hr.bd (Small.finPi hr.bd (Small.finPi hn.bd (Small.rat hD.un_size.bd hm)))
  refine ((entry hd).prod ((entry hGd).prod (Small.rat hsd.un_size.bd he))).mono ?_
  intro i c state
  obtain ⟨tidy, lower, upper, φ, G⟩ := state
  have spos := (lpos i).trans_le lower
  have lower' : 1 ≤ 2^ceilLog ((lo i)⁻¹) * c.2.2 := by
    apply (inv_le_iff_one_le_mul₀' (pow_pos two_pos _)).1
    calc
      _ ≤ lo i := (inv_le_comm₀ (pow_pos two_pos _) (lpos i)).2 (le_two_pow_ceilLog _)
      _ ≤ _ := lower
  have den := tidy.dyadic.den_le (Nat.lt_two_pow_self (n := y i)).le lower'
  refine ⟨fun j k t => ⟨(φ j k t).1.trans (Nat.lt_size_self _).le, (φ j k t).2⟩,
    ?_, den.trans (Nat.lt_size_self _).le, ?_⟩
  · intro j k t
    refine ⟨le_trans ?_ (Nat.lt_size_self (Gd i)).le, G j k t⟩
    rcases tidy.comparison with eq | ⟨s, hs, hscale, grid⟩
    · rw [eq]
      change (c.2.2 * H i j k t).den ≤ Gd i
      exact ((Nat.le_of_dvd (Nat.mul_pos c.2.2.den_pos (H i j k t).den_pos)
        (Rat.mul_den_dvd _ _)).trans
        (Nat.mul_le_mul den (den_le_of_leafCount
          ((leafCount_apply_le (H i j k) t).trans ((leafCount_apply_le (H i j) k).trans
            (leafCount_apply_le (H i) j)))))).trans (le_max_left ..)
    · have lowS : lo i/8 ≤ s := (div_le_iff₀ (by norm_num)).2 (by linarith)
      exact ((grid j k t).trans (Nat.mul_le_mul_left 3
        (tableNormalizeGrid_antitone (p i) (T i) (H i) (τ i) (div_pos (lpos i) (by norm_num)) lowS))).trans (le_max_right ..)
  · exact (abs_of_pos spos).trans_le upper

end PrimeFiltration
