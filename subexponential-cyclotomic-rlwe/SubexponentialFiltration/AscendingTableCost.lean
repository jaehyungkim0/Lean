import SubexponentialFiltration.AscendingTable
import SubexponentialFiltration.NormalizedPassCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField Matrix Module NumberField

theorem range'_cut_index_checked {J j : ℕ} {u v : List ℕ}
    (e : List.range' 2 (J-1) = u ++ j :: v) : j = 2+u.length ∧ j ≤ J := by
  have hk : u.length < J-1 := by
    have h := congrArg List.length e
    simp at h
    omega
  have h := congrArg (fun xs : List ℕ => xs[u.length]?) e
  have index : (List.range' 2 (J-1))[u.length]? = some (2+u.length) := by
    rw [List.getElem?_eq_getElem (by simpa using hk), List.getElem_range']
    simp
  rw [index, List.getElem?_append_right le_rfl, Nat.sub_self] at h
  exact ⟨(Option.some.inj h).symm, by have := Option.some.inj h; omega⟩

set_option maxHeartbeats 5200000 in
theorem ascendingTable_feas {Γ : Ctx} {m n N J A P attempts : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    (cs power : ℕ) {room : Γ.ι → ℕ}
    {F : Γ.ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {D₀ : ∀ i, Matrix (Fin (N i)) (Fin (n i)) ℚ} {Θ : Γ.ι → ℕ → ℕ}
    {x : ∀ i, WrittenLattice (n i) 2} {U : ∀ i, LatData (F i) (Fin 2)}
    {X Xinner : Γ.ι → ℚ} {ratio : Γ.ι → ℕ → ℚ}
    {initial : ∀ i, BinaryRows (n i)} {det : ∀ i, BinaryDetMajorants (n i)}
    (table : ∀ i, IsMultiplicationTable (θ i) (T i)) (unit : ∀ i, (θ i).equivFun.symm (one i) = 1)
    (short : ∀ i (v : Place (F i)), ∑ j, |v (θ i j)| ≤ ((n i*m i : ℕ) : ℝ))
    (B : ∀ i, Basis (Fin (n i)) ℤ (𝓞 (F i))) (hB : ∀ i a, (B i a : F i) = θ i a)
    (enc : ∀ i, IsEncodingOf (θ i) (x i) (U i).lat) (v₀ : ∀ i, Place (F i))
    (hn : PolyU Γ n) (hm : Poly Γ m) (hT : Poly Γ T) (ho : Poly Γ one) (hx : Poly Γ x)
    (hJ : PolyU Γ J) (hi : Poly Γ initial) (ht : PolyU Γ attempts)
    (initialGood : ∀ i, AscendingRows (θ i) (U i) (X i) (binarySchedule (A i) (ratio i)) 2 (initial i)) :
    let l (i : Γ.ι) := List.range' 2 (J i-1)
    let target (i : Γ.ι) (j : ℕ) := (X i)^(2*j)*binarySchedule (A i) (ratio i) j
    let body (i : Γ.ι) (j : ℕ) (rows : BinaryRows (n i)) :=
      let p := binaryAscentParameters (2*j) (A i) (P i) ((X i)^(2*j)*binarySchedule (A i) (ratio i) (j-1))
      binaryAscent (m i) j (D₀ i) (T i) (one i) (x i) (binaryRowRead rows) (det i)
        p.center p.level (Θ i j) p.aspect (Xinner i) (A i) p.transverse p.pullback
    let answers (i : Γ.ι) := (baseAns cs).add (sizedPlaneAnswers (n i) power (room i))
    (∀ i j rows, 2 ≤ j → j ≤ J i → AscendingRows (θ i) (U i) (X i) (binarySchedule (A i) (ratio i)) j rows →
      (body i j rows).Sure (answers i) (fun out => ∀ a ∈ out,
        ((U i).weylN ((2*j) • ω 2 1)).IsMajorized (decodeWeylMajorant (θ i) ⟨_,a⟩).2)) →
    Poly (Γ.ext (fun _ => ℕ) fun i j => j ∈ l i) (fun i => target i.1 i.2.1) →
    Feas (Γ.ext (fun i => ℕ × BinaryRows (n i))
      (fun i p => 2 ≤ p.1 ∧ p.1 ≤ J i ∧ AscendingRows (θ i) (U i) (X i) (binarySchedule (A i) (ratio i)) p.1 p.2))
      (fun i => answers i.1) (fun i => body i.1 i.2.1.1 i.2.1.2) →
    Feas Γ answers fun i =>
      ascendingTable (m i) (J i) (A i) (P i) (attempts i) (Θ i) (D₀ i) (T i) (one i) (x i)
        (X i) (Xinner i) (ratio i) (initial i) (det i) := by
  intro l target body answers sound htarget feas
  let I (i : Γ.ι) (u : List ℕ) :=
    AscendingRows (θ i) (U i) (X i) (binarySchedule (A i) (ratio i)) (2+u.length)
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ∈ l i
  have j : PolyU Δ (fun i => i.2.1) := PolyU.of_bd Poly.var (hJ.bd.weaken.of_le fun i => by
    have a := List.mem_range'_1.mp i.2.2
    omega)
  let Ω := Γ.ext (fun i => ℕ × BinaryRows (n i))
    (fun i a => ∃ u v, l i = u ++ a.1 :: v ∧ I i u a.2)
  have round : Feas Ω (fun i => answers i.1) (fun i => body i.1 i.2.1.1 i.2.1.2) :=
    feas.extMono (fun _ _ ⟨u,v,eq,inv⟩ => by
      obtain ⟨z,cap⟩ := range'_cut_index_checked eq
      exact ⟨by omega,cap,z.symm ▸ inv⟩)
  have hl : Poly Γ l := Poly.list_range' (QL.Poly.const 2) (hJ.un_sub (Poly.un_const 1))
  unfold ascendingTable
  refine binaryNormalizedPass_feas (trial := body) I initialGood ?_ ?_ table unit short B hB enc v₀
    hn hm hT ho hx hl hi ht ((Poly.un_const 2).un_mul j) htarget round
  · intro i u j v rows eq inv a good scale
    obtain ⟨idx,_⟩ := range'_cut_index_checked eq
    have old : AscendingRows (θ i) (U i) (X i) (binarySchedule (A i) (ratio i)) j rows := idx.symm ▸ inv
    have next : 2+(u ++ [j]).length = j+1 := by simp [idx,Nat.add_assoc]
    change AscendingRows (θ i) (U i) (X i) (binarySchedule (A i) (ratio i)) (2+(u ++ [j]).length) _
    rw [next]
    exact ascendingRows_insert old good scale.le
  · intro i u j v rows eq inv a out
    obtain ⟨idx,cap⟩ := range'_cut_index_checked eq
    exact sound i j rows (by omega) cap (idx.symm ▸ inv) _ out a rfl

end SubexponentialFiltration
