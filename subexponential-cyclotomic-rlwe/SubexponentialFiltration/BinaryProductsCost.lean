import SubexponentialFiltration.BinaryDescent
import SubexponentialFiltration.BinaryAscent
import PrimeFiltration.SmoothTotientSquareCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape QL.Square PrimeFiltration OneField Matrix Module NumberField

theorem binaryFlags {Γ : Ctx} {l : Γ.ι → ℕ} (hl : Poly Γ l) (num : PBd Γ l) (g : ℕ) :
    Flags Γ (fun i => l i • ω 2 g) :=
  Flags.power (Poly.un_const 2) (QL.Poly.const g) hl ((num.add (.const 2)).pow 4) (fun _ => le_rfl)

theorem binaryRoomDouble {Γ : Ctx} {l : Γ.ι → ℕ} (num : PBd Γ l) :
    PBd Γ (fun i => room 2 (2*(l i • ω 2 1 : Shape 2).cols)) :=
  (((PBd.const 2).mul num).add (.const 2)).pow 4 |>.of_le (fun i => by
    simp only [room,cols_smul,cols_ω one_pos one_le_two,mul_one]
    norm_num)

private theorem tableWeylMajorantProduct_binary_poly {Γ : Ctx} {n l p : Γ.ι → ℕ} {ν : Γ.ι → Shape 2}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {R : ∀ i, WrittenNormalizedMajorant (n i) (writtenShapeRank (l i • ω 2 1))}
    {D : ∀ i, WrittenNormalizedMajorant (n i) (writtenShapeRank (p i • ω 2 2))}
    (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hν : Poly Γ ν)
    (hwidth : PBd Γ fun i => room 2 (ν i).cols) (hl : Poly Γ l) (hp : Poly Γ p)
    (hR : Poly Γ R) (hD : Poly Γ D) (twice : Bool)
    (shape : ∀ i, ν i = (l i • ω 2 1) + ((if twice then l i • ω 2 1 else 0) + p i • ω 2 2)) :
    Poly Γ fun i => tableWeylMajorantProduct (T i) (one i) (ν i)
      (if twice then [⟨_,R i⟩,⟨_,R i⟩,⟨_,D i⟩] else [⟨_,R i⟩,⟨_,D i⟩]) := by
  have R0 := hl.shape_smul (Poly.shape_ω (Poly.un_const 2) (QL.Poly.const 1))
  have D0 := hp.shape_smul (Poly.shape_ω (Poly.un_const 2) (QL.Poly.const 2))
  let α (i : Γ.ι) (s : Shape 2) := WrittenNormalizedMajorant (n i) (writtenShapeRank s)
  have aR : Poly Γ (fun i => (⟨l i • ω 2 1, R i⟩ : WrittenWeylMajorant (n i) 2)) :=
    Poly.sigma_mk (τ := α) R0 hR
  have aD : Poly Γ (fun i => (⟨p i • ω 2 2, D i⟩ : WrittenWeylMajorant (n i) 2)) :=
    Poly.sigma_mk (τ := α) D0 hD
  refine tableWeylMajorantProduct_poly hn hT ho hν ?_ hwidth ?_
  · cases twice with
    | false => exact aR.cons (aD.cons Poly.nil)
    | true => exact aR.cons (aR.cons (aD.cons Poly.nil))
  · intro i a ha
    cases twice <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false]
      at ha <;> rcases ha with rfl | rfl | rfl <;> rw [shape] <;> simp [cols_add]
    all_goals omega

theorem binaryDescendComponent_poly {Γ : Ctx} {n l : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {row : ∀ i, BinaryRowMajorants (n i)} {det : ∀ i, BinaryDetMajorants (n i)}
    {a : ∀ i, Path (l i • ω 2 1) (l i • ω 2 1)}
    (hn : PolyU Γ n) (hl : Poly Γ l) (num : PBd Γ l) (hT : Poly Γ T) (ho : Poly Γ one)
    (ha : Poly Γ a)
    (hr : Poly Γ (fun i => row i (2*(l i-(a i).shape 1))))
    (hd : Poly Γ (fun i => det i ((a i).shape 1))) :
    Poly Γ fun i => binaryDescendComponent (T i) (one i) (row i) (det i) (a i) := by
  have hν := hl.shape_smul (Poly.shape_ω (Poly.un_const 2) (QL.Poly.const 1))
  have shape := Poly.path_shape hν ha
  have index : Poly Γ (fun i => (a i).shape (1 : Fin 2)) :=
    Poly.shape_row shape (QL.Poly.const (1 : Fin 2))
  have wid : PBd Γ (fun i => room 2 (a i).shape.cols) :=
    (binaryRoomDouble num).of_le (fun i => room_mono _ (cols_shape_le (a i)))
  exact tableWeylMajorantProduct_binary_poly hn hT ho shape wid
    ((QL.Poly.const 2).nat_mul (hl.nat_sub index)) index hr hd false
    (fun i => by simpa only [Bool.false_eq_true,ite_false,zero_add] using (binaryDescendShape (a i)).2)

theorem binaryAscendComponent_poly {Γ : Ctx} {n m : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {row : ∀ i, BinaryRowMajorants (n i)} {det : ∀ i, BinaryDetMajorants (n i)}
    {a : ∀ i, Alpha binaryInterior (m i)}
    (hn : PolyU Γ n) (hm : Poly Γ m) (num : PBd Γ m) (hT : Poly Γ T) (ho : Poly Γ one)
    (ha : Poly Γ a) (hr : Poly Γ (fun i => row i (m i-(a i).size)))
    (hd : Poly Γ (fun i => det i ((a i).size))) :
    Poly Γ fun i => binaryAscendComponent (T i) (one i) (row i) (det i) (a i) := by
  have asz := ha.alpha_size
  have r := hm.nat_sub asz
  let w1 := Poly.shape_ω (Γ := Γ) (Poly.un_const 2) (QL.Poly.const 1)
  let w2 := Poly.shape_ω (Γ := Γ) (Poly.un_const 2) (QL.Poly.const 2)
  have hν : Poly Γ (fun i => (a i).nu) := by
    refine ((((QL.Poly.const 2).nat_mul r).shape_smul w1).shape_add (asz.shape_smul w2)).congr ?_
    exact fun i => (binaryAscendShape (a i)).symm
  have wid : PBd Γ (fun i => room 2 (a i).nu.cols) := (binaryRoomDouble num).of_le fun i => by
    apply room_mono
    rw [binaryAscendShape,cols_add,cols_smul,cols_smul,cols_smul,
      cols_ω one_pos one_le_two,cols_ω (by decide : 0 < 2) (by decide : 2 ≤ 2)]
    have le := binaryShape_size_le (a i)
    omega
  refine tableWeylMajorantProduct_binary_poly hn hT ho hν wid r asz hr hd true ?_
  intro i
  simp only [ite_true]
  rw [← add_assoc,← add_smul,← two_mul,binaryAscendShape]

theorem binaryAscentTop_poly {Γ : Ctx} {n j : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ} {one : ∀ i, Fin (n i) → ℚ}
    {row : ∀ i, BinaryRowMajorants (n i)}
    (hn : PolyU Γ n) (hj : PolyU Γ j) (pos : ∀ i, 1 ≤ j i)
    (hT : Poly Γ T) (ho : Poly Γ one)
    (h1 : Poly Γ (fun i => row i 2)) (h2 : Poly Γ (fun i => row i (2*j i-2))) :
    Poly Γ fun i => binaryAscentTop (j i) (T i) (one i) (row i) := by
  let h2j := (Poly.un_const 2).un_mul hj
  let w := Poly.shape_ω (Γ := Γ) (Poly.un_const 2) (QL.Poly.const 1)
  let τ (i : Γ.ι) (s : Shape 2) := WrittenNormalizedMajorant (n i) (writtenShapeRank s)
  have a : Poly Γ (fun i => (⟨2 • ω 2 1,row i 2⟩ : WrittenWeylMajorant (n i) 2)) :=
    Poly.sigma_mk (τ := τ) ((QL.Poly.const 2).shape_smul w) h1
  have b : Poly Γ (fun i => (⟨(2*j i-2) • ω 2 1,row i (2*j i-2)⟩ : WrittenWeylMajorant (n i) 2)) :=
    Poly.sigma_mk (τ := τ) ((h2j.toPoly.nat_sub (QL.Poly.const 2)).shape_smul w) h2
  unfold binaryAscentTop
  refine tableWeylMajorantProduct_poly hn hT ho (h2j.toPoly.shape_smul w) (a.cons (b.cons Poly.nil))
    ((binaryRoomDouble hj.bd).of_le (fun i => by simp [cols_smul, cols_ω one_pos one_le_two])) ?_
  intro i a mem
  have h := pos i
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · simp only [cols_smul,cols_ω one_pos one_le_two,mul_one]
    omega
  · simp [cols_smul,cols_ω one_pos one_le_two]

end SubexponentialFiltration
