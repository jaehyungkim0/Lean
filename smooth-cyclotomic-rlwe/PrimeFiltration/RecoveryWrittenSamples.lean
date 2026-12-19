import PrimeFiltration.SmoothTotientFixedTable
import PrimeFiltration.PeriodFieldArithmetic
import PrimeFiltration.SmoothTotientTarget
import PrimeFiltration.PrimeDecoderCarrier
import QL.Data.Index.Tuple
import QL.Data.ZModule.Subgroup
import QL.Data.ZModule.Coord
import QL.Data.Basic.Compare
import QL.Algo.Num.AKS.Check

namespace PrimeFiltration

open QL Matrix NumberField Module

/-- Solve an integral linear system whose second block consists of the
modulus columns. Return the coefficients of the first block. -/
noncomputable def recoveryCongruenceSolve {n d : ℕ} (A C : Matrix (Fin n) (Fin d) ℚ)
    (q : ℕ) (target : Fin n → ℚ) : Option (Fin d → ℤ) :=
  let columns := Fin.append A.col (fun j => (q : ℚ) • C.col j)
  let solution := intSolve columns target
  if latticePoint columns solution = target then
    some (fun j => solution (j.castAdd d))
  else none

private theorem recoveryCongruence_columns {n d : ℕ} (A C : Matrix (Fin n) (Fin d) ℚ)
    (q : ℕ) (z : Fin (d+d) → ℤ) :
    latticePoint (Fin.append A.col (fun j => (q : ℚ) • C.col j)) z =
      latticePoint A.col (fun j => z (j.castAdd d)) +
        (q : ℚ) • latticePoint C.col (fun j => z (j.natAdd d)) := by
  rw [latticePoint_append]
  congr 1
  simp only [latticePoint_apply, Finset.smul_sum, smul_comm (_ : ℤ) (q : ℚ)]

theorem recoveryCongruenceSolve_some {n d : ℕ} (A C : Matrix (Fin n) (Fin d) ℚ)
    (q : ℕ) (target : Fin n → ℚ) {x : Fin d → ℤ}
    (h : recoveryCongruenceSolve A C q target = some x) :
    ∃ y, latticePoint A.col x + (q : ℚ) • latticePoint C.col y = target := by
  classical
  unfold recoveryCongruenceSolve at h
  dsimp only at h
  split_ifs at h with checked
  obtain rfl := Option.some.inj h
  exact ⟨_, (recoveryCongruence_columns A C q _).symm.trans checked⟩

theorem recoveryCongruenceSolve_spec {n d : ℕ} (A C : Matrix (Fin n) (Fin d) ℚ)
    (q : ℕ) (target : Fin n → ℚ) :
    (∃ x, recoveryCongruenceSolve A C q target = some x) ↔
      ∃ x y, latticePoint A.col x + (q : ℚ) • latticePoint C.col y = target := by
  classical
  constructor
  · rintro ⟨x, h⟩
    exact ⟨x, recoveryCongruenceSolve_some A C q target h⟩
  · rintro ⟨x, y, eq⟩
    have represents : latticePoint (Fin.append A.col (fun j => (q : ℚ) • C.col j))
        (Fin.append x y) = target := by
      rwa [recoveryCongruence_columns, show (fun j : Fin d => Fin.append x y (j.castAdd d)) = x
        from funext (Fin.append_left x y), show (fun j : Fin d => Fin.append x y (j.natAdd d)) = y
        from funext (Fin.append_right x y)]
    have solved := latticePoint_intSolve (mem_span_iff_latticePoint.mpr ⟨_, represents⟩)
    unfold recoveryCongruenceSolve
    dsimp only
    rw [ite_eq_left solved]
    exact ⟨_, rfl⟩

theorem recoveryCongruenceSolve_poly {Γ : Ctx} {n d : Γ.ι → ℕ}
    {A C : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ} {q : Γ.ι → ℕ} {u : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hA : Poly Γ A) (hC : Poly Γ C)
    (hq : Poly Γ q) (hu : Poly Γ u) :
    Poly Γ fun i => recoveryCongruenceSolve (A i) (C i) (q i) (u i) := by
  classical
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hd
  let c i := Fin.append (A i).col (fun j => (q i : ℚ) • (C i).col j)
  have hAcol : Poly Γ (fun i => (A i).col) := Poly.transpose ed hA en
  have hCcol : Poly Γ (fun i => (C i).col) := Poly.transpose ed hC en
  have scaled : Poly Γ fun i j => (q i : ℚ) • (C i).col j := by
    apply Poly.lam ed
    apply Poly.lam en.weaken
    exact hq.weaken.weaken.rat_natCast.rat_mul
      ((hCcol.weaken.weaken.app Poly.var.weaken).app Poly.var)
  have cols : Poly Γ c := hAcol.fin_append scaled
  have indices := PolyEnum.fin (hd.un_add hd)
  have zero : Poly Γ (fun i => (0 : Fin (n i) → ℚ)) := Poly.pi_zero en (QL.Poly.const (0 : ℚ))
  let sol := Poly.intSolve cols hu zero indices
  let value := Poly.latPoint_fin zero cols sol
  have j : Poly (Γ.all fun i => Fin (d i)) (fun p => p.2.1) := Poly.var
  have first : Poly Γ fun i (j : Fin (d i)) => intSolve (c i) (u i) (j.castAdd (d i)) :=
    Poly.lam ed (sol.weaken.app j.fin_castAdd)
  exact Poly.ite' ((value.enc_eq hu).congr fun _ => propext Enc.Injective.inj.eq_iff)
    first.some Poly.none

/-- The integer system for inversion in the residue ring, in the ambient
cyclotomic power coordinates. The second block avoids enumerating residues. -/
noncomputable def recoveryWrittenInverse {n d : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin d) ℚ) (q : ℕ) (one a : Fin n → ℚ) :
    Option (Fin n → ℚ) :=
  (recoveryCongruenceSolve (periodRegular T a * C) C q one).map (latticePoint C.col)

theorem recoveryWrittenInverse_poly {Γ : Ctx} {n d : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {C : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ} {q : Γ.ι → ℕ}
    {one a : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hC : Poly Γ C)
    (hq : Poly Γ q) (hone : Poly Γ one) (ha : Poly Γ a) :
    Poly Γ fun i => recoveryWrittenInverse (T i) (C i) (q i) (one i) (a i) := by
  have regular := periodRegular_poly hT ha
  have matrix : Poly Γ (fun i => periodRegular (T i) (a i) * C i) :=
    Poly.matrix_mul (QL.Poly.const (1 : ℚ)) (PolyEnum.fin hd) regular hC
  apply (recoveryCongruenceSolve_poly hn hd matrix hC hq hone).option_map
  exact Poly.latPoint_fin (Poly.pi_zero (PolyEnum.fin hn.weaken) (QL.Poly.const (0 : ℚ)))
    (Poly.transpose (PolyEnum.fin hd) hC (PolyEnum.fin hn)).weaken Poly.var

/-- Written scalar normal form, with the inverse lift retained for secret readout. -/
noncomputable def recoveryWrittenNormalForm {n d : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin d) ℚ) (q : ℕ)
    (one a₁ a₂ u₁ u₂ : Fin n → ℚ) :
    Option ((Fin n → ℚ) × (Fin n → ℚ) × (Fin n → ℚ)) :=
  (recoveryWrittenInverse T C q one a₁).map fun t =>
    let A := periodProduct T a₂ t
    (t, A, u₂ - periodProduct T A u₁)

theorem recoveryWrittenNormalForm_poly {Γ : Ctx} {n d : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {C : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ} {q : Γ.ι → ℕ}
    {one a₁ a₂ u₁ u₂ : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hC : Poly Γ C)
    (hq : Poly Γ q) (hone : Poly Γ one) (ha₁ : Poly Γ a₁) (ha₂ : Poly Γ a₂)
    (hu₁ : Poly Γ u₁) (hu₂ : Poly Γ u₂) :
    Poly Γ fun i => recoveryWrittenNormalForm (T i) (C i) (q i)
      (one i) (a₁ i) (a₂ i) (u₁ i) (u₂ i) := by
  apply (recoveryWrittenInverse_poly hn hd hT hC hq hone ha₁).option_map
  let Δ := Γ.ext (fun i => Fin (n i) → ℚ) (fun i t =>
    recoveryWrittenInverse (T i) (C i) (q i) (one i) (a₁ i) = some t)
  have t : Poly Δ (fun p => p.2.1) := Poly.var
  have pub : Poly Δ (fun p => periodProduct (T p.1) (a₂ p.1) p.2.1) :=
    periodProduct_poly hT.weaken ha₂.weaken t
  exact t.mk (pub.mk (hu₂.weaken.z_sub (periodProduct_poly hT.weaken pub hu₁.weaken)
    (Poly.pi_zero (PolyEnum.fin hn.weaken) (QL.Poly.const (0 : ℚ)))))

/-- The graph generators use the integral basis in each free coordinate.
The last block spans the modulus times the integral ring. -/
def recoveryHomogeneousRows {n d : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin d) ℚ) (q : ℕ) (A : Fin n → ℚ) :
    List (List (List ℚ)) :=
  (List.ofFn fun j => [List.ofFn (C.col j), List.ofFn (periodProduct T A (C.col j))]) ++
    (List.ofFn fun j => [List.ofFn (fun _ : Fin n => (0 : ℚ)), List.ofFn ((q : ℚ) • C.col j)])

def recoveryAugmentedRows {n d : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (C : Matrix (Fin n) (Fin d) ℚ) (q : ℕ) (A u : Fin n → ℚ) :
    List (List (List ℚ)) :=
  let z := List.ofFn (fun _ : Fin n => (0 : ℚ))
  (List.ofFn fun j => [List.ofFn (C.col j), z, List.ofFn (periodProduct T A (C.col j))]) ++
    (List.ofFn fun j => [z, List.ofFn (C.col j), List.ofFn (periodProduct T u (C.col j))]) ++
    (List.ofFn fun j => [z, z, List.ofFn ((q : ℚ) • C.col j)])

section WriteCost

variable {Γ : Ctx} {n d : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {C : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ} {q : Γ.ι → ℕ}
    {A u : ∀ i, Fin (n i) → ℚ}

theorem recoveryHomogeneousRows_poly
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hC : Poly Γ C)
    (hq : Poly Γ q) (hA : Poly Γ A) :
    Poly Γ fun i => recoveryHomogeneousRows (T i) (C i) (q i) (A i) := by
  let ed := PolyEnum.fin hd
  let en := PolyEnum.fin hn
  have col : Poly (Γ.all fun i => Fin (d i)) fun p => (C p.1).col p.2.1 :=
    (Poly.transpose ed hC en).weaken.app Poly.var
  let a := periodProduct_poly hT.weaken hA.weaken col
  let z := Poly.pi_zero en (QL.Poly.const (0 : ℚ))
  let qc := hq.weaken.rat_natCast.vec_qsmul col
  unfold recoveryHomogeneousRows
  apply Poly.list_append
  · exact (Poly.lam ed (col.ofFn_fun.cons (a.ofFn_fun.cons Poly.nil))).ofFn_fun
  · exact (Poly.lam ed (z.ofFn_fun.weaken.cons (qc.ofFn_fun.cons Poly.nil))).ofFn_fun

theorem recoveryAugmentedRows_poly
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hC : Poly Γ C)
    (hq : Poly Γ q) (hA : Poly Γ A) (hu : Poly Γ u) :
    Poly Γ fun i => recoveryAugmentedRows (T i) (C i) (q i) (A i) (u i) := by
  let ed := PolyEnum.fin hd
  let en := PolyEnum.fin hn
  have col : Poly (Γ.all fun i => Fin (d i)) fun p => (C p.1).col p.2.1 :=
    (Poly.transpose ed hC en).weaken.app Poly.var
  let a := periodProduct_poly hT.weaken hA.weaken col
  let b := periodProduct_poly hT.weaken hu.weaken col
  have zero : Poly Γ (fun i => (0 : Fin (n i) → ℚ)) := Poly.pi_zero en (QL.Poly.const (0 : ℚ))
  have z : Poly (Γ.all fun i => Fin (d i)) (fun p => List.ofFn fun _ : Fin (n p.1) => (0 : ℚ)) :=
    zero.ofFn_fun.weaken
  let qc := hq.weaken.rat_natCast.vec_qsmul col
  unfold recoveryAugmentedRows
  apply Poly.list_append
  · apply Poly.list_append
    · apply Poly.ofFn_fun
      exact Poly.lam ed (col.ofFn_fun.cons (z.cons (a.ofFn_fun.cons Poly.nil)))
    · apply Poly.ofFn_fun
      exact Poly.lam ed (z.cons (col.ofFn_fun.cons (b.ofFn_fun.cons Poly.nil)))
  · apply Poly.ofFn_fun
    exact Poly.lam ed (z.cons (z.cons (qc.ofFn_fun.cons Poly.nil)))

end WriteCost

/-- Encode the field-valued diagonal form using the ambient coordinates of one. -/
def recoveryDiagonalRows {n r : ℕ} (one : Fin n → ℚ) (weights : Fin r → ℚ) :
    List (List (List ℚ)) :=
  List.ofFn fun i => List.ofFn fun j =>
    List.ofFn (if i = j then weights i • one else 0)

theorem recoveryDiagonalRows_poly {Γ : Ctx} {n r : Γ.ι → ℕ}
    {one : ∀ i, Fin (n i) → ℚ} {w : ∀ i, Fin (r i) → ℚ}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (ho : Poly Γ one) (hw : Poly Γ w) :
    Poly Γ fun i => recoveryDiagonalRows (one i) (w i) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  apply Poly.ofFn_fun
  apply Poly.lam er
  apply Poly.ofFn_fun
  apply Poly.lam er.weaken
  apply Poly.ofFn_fun
  exact Poly.ite' (Poly.var.weaken.eq Poly.var)
    (((hw.weaken.weaken.app Poly.var.weaken).vec_qsmul ho.weaken.weaken))
    (Poly.pi_zero en.weaken.weaken (QL.Poly.const (0 : ℚ)))

/-- The two normal-form queries in the original filtration input encoding. -/
def recoveryScalarQueries {n d : ℕ} (m q : ℕ) (gs : List ℕ)
    (T : Fin n → Fin n → Fin n → ℚ) (C : Matrix (Fin n) (Fin d) ℚ)
    (one A u : Fin n → ℚ) (wx wh wy : ℚ) : SmoothTotientInput × SmoothTotientInput :=
  ((m, gs, 2, recoveryHomogeneousRows T C q A, recoveryDiagonalRows one ![wx,wy]),
    (m, gs, 3, recoveryAugmentedRows T C q A u, recoveryDiagonalRows one ![wx,wh,wy]))

theorem recoveryScalarQueries_poly {Γ : Ctx} {m q n d : Γ.ι → ℕ}
    {gs : Γ.ι → List ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {C : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ}
    {one A u : ∀ i, Fin (n i) → ℚ} {wx wh wy : Γ.ι → ℚ}
    (hm : Poly Γ m) (hq : Poly Γ q) (hg : Poly Γ gs)
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hT : Poly Γ T) (hC : Poly Γ C)
    (hone : Poly Γ one) (hA : Poly Γ A) (hu : Poly Γ u)
    (hx : Poly Γ wx) (hh : Poly Γ wh) (hy : Poly Γ wy) :
    Poly Γ fun i => recoveryScalarQueries (m i) (q i) (gs i) (T i) (C i)
      (one i) (A i) (u i) (wx i) (wh i) (wy i) := by
  let h2 := hx.vecCons (hy.vecCons Poly.vecEmpty)
  let h3 := hx.vecCons (hh.vecCons (hy.vecCons Poly.vecEmpty))
  exact (hm.mk (hg.mk ((QL.Poly.const 2).mk
    ((recoveryHomogeneousRows_poly hn hd hT hC hq hA).mk
      (recoveryDiagonalRows_poly hn (Poly.un_const 2) hone h2))))).mk
    (hm.mk (hg.mk ((QL.Poly.const 3).mk
      ((recoveryAugmentedRows_poly hn hd hT hC hq hA hu).mk
        (recoveryDiagonalRows_poly hn (Poly.un_const 3) hone h3)))))

/-- Multiply back in the original sample equation and reduce the resulting
integral coordinates modulo the public modulus. -/
noncomputable def recoveryWrittenSecret {n d : ℕ}
    (T : Fin n → Fin n → Fin n → ℚ) (C : Matrix (Fin n) (Fin d) ℚ)
    (q : ℕ) (inverse u₁ v : Fin n → ℚ) : Fin d → ℤ :=
  let x := intSolve C.col (periodProduct T inverse (u₁-v))
  fun j => x j % q

theorem recoveryWrittenSecret_poly {Γ : Ctx} {n d q : Γ.ι → ℕ}
    {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {C : ∀ i, Matrix (Fin (n i)) (Fin (d i)) ℚ}
    {inverse u₁ v : ∀ i, Fin (n i) → ℚ}
    (hn : PolyU Γ n) (hd : PolyU Γ d) (hq : Poly Γ q)
    (hT : Poly Γ T) (hC : Poly Γ C)
    (hi : Poly Γ inverse) (hu : Poly Γ u₁) (hv : Poly Γ v) :
    Poly Γ fun i => recoveryWrittenSecret (T i) (C i) (q i) (inverse i) (u₁ i) (v i) := by
  let en := PolyEnum.fin hn
  let ed := PolyEnum.fin hd
  let zero := Poly.pi_zero en (QL.Poly.const (0 : ℚ))
  let point := periodProduct_poly hT hi (hu.z_sub hv zero)
  let coefficients := Poly.intSolve (Poly.transpose ed hC en) point zero ed
  exact Poly.lam ed ((coefficients.weaken.app Poly.var).int_mod hq.weaken.int_natCast)

/-- Construct both written queries from the two original scalar samples.
The four sample entries are integral lifts written in the ambient power basis. -/
noncomputable def recoveryPrepareScalarAt (m n q : ℕ) [NeZero m] (gs : List ℕ)
    (a₁ a₂ u₁ u₂ : Fin n → ℚ) (wx wh wy : ℚ) :
    Option ((Fin n → ℚ) × SmoothTotientInput × SmoothTotientInput) :=
  let T := ambientProductTable m n
  let C := integerBasisColumns (fixedIntegerRows m n gs)
  let one := reducedPower m n 0
  (recoveryWrittenNormalForm T C q one a₁ a₂ u₁ u₂).map fun (t,A,u) =>
    (t, recoveryScalarQueries m q gs T C one A u wx wh wy)

noncomputable def recoveryPrepareScalar (m q : ℕ) [NeZero m] (gs : List ℕ)
    (a₁ a₂ u₁ u₂ : Fin m.totient → ℚ) (wx wh wy : ℚ) :
    Option ((Fin m.totient → ℚ) × SmoothTotientInput × SmoothTotientInput) :=
  recoveryPrepareScalarAt m m.totient q gs a₁ a₂ u₁ u₂ wx wh wy

/-- The only unary budget here is the conductor. In particular the inversion
routine is polynomial in the written modulus, including at composite moduli. -/
theorem recoveryPrepareScalar_poly {Γ : Ctx} {m q : Γ.ι → ℕ} [∀ i, NeZero (m i)]
    {gs : Γ.ι → List ℕ} {a₁ a₂ u₁ u₂ : ∀ i, Fin (m i).totient → ℚ}
    {wx wh wy : Γ.ι → ℚ}
    (hm : PolyU Γ m) (hq : Poly Γ q) (hg : Poly Γ gs)
    (ha₁ : Poly Γ a₁) (ha₂ : Poly Γ a₂) (hu₁ : Poly Γ u₁) (hu₂ : Poly Γ u₂)
    (hx : Poly Γ wx) (hh : Poly Γ wh) (hy : Poly Γ wy) :
    Poly Γ fun i => recoveryPrepareScalar (m i) (q i) (gs i)
      (a₁ i) (a₂ i) (u₁ i) (u₂ i) (wx i) (wh i) (wy i) := by
  let hn := Poly.un_totient hm
  let hT := ambientProductTable_poly hm hn
  let rows := fixedIntegerRows_poly hm hn hg
  let hC := integerBasisColumns_poly hn rows
  let one := reducedPower_poly hm hn (QL.Poly.const 0)
  unfold recoveryPrepareScalar recoveryPrepareScalarAt
  dsimp only
  apply (recoveryWrittenNormalForm_poly hn rows.un_length hT hC hq one ha₁ ha₂ hu₁ hu₂).option_map
  exact Poly.var.fst.mk
    (recoveryScalarQueries_poly hm.toPoly.weaken hq.weaken hg.weaken hn.weaken rows.un_length.weaken
      hT.weaken hC.weaken one.weaken Poly.var.snd.fst Poly.var.snd.snd hx.weaken hh.weaken hy.weaken)

section InverseSemantics

variable {F : Type} [Field F] {n d : ℕ}
  (write : (𝓞 F) →ₗ[ℤ] (Fin n → ℚ)) (inj : Function.Injective write)
  (B : Basis (Fin d) ℤ (𝓞 F))
  (T : Fin n → Fin n → Fin n → ℚ) (C : Matrix (Fin n) (Fin d) ℚ)
  (cols : ∀ j, C.col j = write (B j))
  (mult : ∀ x y, periodProduct T (write x) (write y) = write (x*y))

include cols in
private theorem recoveryWrittenCombination (z : Fin d → ℤ) :
    latticePoint C.col z = write (B.equivFun.symm z) := by
  rw [Basis.equivFun_symm_apply, map_sum, latticePoint_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [map_zsmul, cols]

include cols mult in
private theorem recoveryWrittenInverseEquation (q : ℕ) (a : 𝓞 F) (x y : Fin d → ℤ) :
    latticePoint (periodRegular T (write a) * C).col x + (q : ℚ) • latticePoint C.col y =
      write (a * B.equivFun.symm x + q * B.equivFun.symm y) := by
  let f : (𝓞 F) →ₗ[ℤ] (𝓞 F) :=
    (LinearMap.mulLeft (𝓞 F) a).restrictScalars ℤ
  have fh (j : Fin d) : (periodRegular T (write a) * C).col j = write (f (B j)) := by
    rw [col_mul_eq_mulVec_col, cols]
    exact mult a (B j)
  rw [show (periodRegular T (write a) * C).col = fun j => (write.comp f) (B j)
    from funext fh, ← map_latticePoint, latticePoint_apply, ← Basis.equivFun_symm_apply,
    recoveryWrittenCombination write B C cols, map_add]
  rw [show (q : 𝓞 F) * B.equivFun.symm y = q • B.equivFun.symm y from (nsmul_eq_mul _ _).symm,
    map_nsmul, Nat.cast_smul_eq_nsmul]
  rfl

include inj cols mult in
/-- The checked system returns a lift of an inverse precisely on the unit
event. This holds at composite and ramified moduli as well. -/
theorem recoveryWrittenInverse_spec (q : ℕ) (a : 𝓞 F) :
    let out := recoveryWrittenInverse T C q (write 1) (write a)
    (out.isSome ↔ IsUnit (primeReduce F q a)) ∧
      ∀ t, out = some t → ∃ v : 𝓞 F, t = write v ∧
        primeReduce F q a * primeReduce F q v = 1 := by
  intro out
  have zeroQ : primeReduce F q (q : 𝓞 F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have consequence (t) (ht : out = some t) :
      ∃ v : 𝓞 F, t = write v ∧ primeReduce F q a * primeReduce F q v = 1 := by
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨y, hy⟩ := recoveryCongruenceSolve_some _ _ _ _ hx
    rw [recoveryWrittenInverseEquation write B T C cols mult] at hy
    have equation := inj hy
    refine ⟨B.equivFun.symm x, recoveryWrittenCombination write B C cols x, ?_⟩
    simpa [map_add, map_mul, zeroQ] using congrArg (primeReduce F q) equation
  refine ⟨⟨fun good => ?_, fun unit => ?_⟩, consequence⟩
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp good
    obtain ⟨v, _, hv⟩ := consequence t ht
    exact isUnit_iff_exists_inv.mpr ⟨primeReduce F q v, hv⟩
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp unit
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
    have mem : (1 : 𝓞 F) - a*x ∈ Ideal.span {(q : 𝓞 F)} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, map_one, map_mul, hv, sub_self])
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp mem
    have eq : a*x + q*y = 1 := by linear_combination -hy
    obtain ⟨ks, hks⟩ := (recoveryCongruenceSolve_spec _ _ q (write 1)).mpr
      ⟨B.equivFun x, B.equivFun y, by
        rw [recoveryWrittenInverseEquation write B T C cols mult]
        rw [B.equivFun.symm_apply_apply, B.equivFun.symm_apply_apply, eq]⟩
    exact Option.isSome_iff_exists.mpr ⟨_, by
      change (recoveryCongruenceSolve (periodRegular T (write a) * C) C q (write 1)).map _ = some _
      rw [hks]
      rfl⟩

include inj cols mult in
/-- Reduction of the written result agrees with the original sample equation. -/
theorem recoveryWrittenSecret_spec (q : ℕ) (inverse u₁ v : 𝓞 F) :
    recoveryWrittenSecret T C q (write inverse) (write u₁) (write v) =
      fun j => B.repr (inverse * (u₁-v)) j % q := by
  unfold recoveryWrittenSecret
  rw [← map_sub, mult]
  let x := inverse * (u₁ - v)
  let z := B.equivFun x
  have rep : latticePoint C.col z = write x := by
    rw [recoveryWrittenCombination write B C cols, LinearEquiv.symm_apply_apply]
  have solved := latticePoint_intSolve (mem_span_iff_latticePoint.mpr ⟨z, rep⟩)
  have unq : intSolve C.col (write x) = z := by
    apply B.equivFun.symm.injective
    apply inj
    rw [← recoveryWrittenCombination write B C cols, ← recoveryWrittenCombination write B C cols, rep]
    exact solved
  change (fun j => intSolve C.col (write x) j % q) = _
  rw [unq]
  rfl

include inj cols mult in
/-- The written normal form detects the unit event and represents the
original two sample equations in the residue ring. -/
theorem recoveryWrittenNormalForm_spec (q : ℕ) (a₁ a₂ u₁ u₂ : 𝓞 F) :
    let out := recoveryWrittenNormalForm T C q (write 1) (write a₁) (write a₂) (write u₁) (write u₂)
    (out.isSome ↔ IsUnit (primeReduce F q a₁)) ∧
    ∀ (t A u : Fin n → ℚ), out = some (t,A,u) →
      ∃ v : 𝓞 F, t = write v ∧
        primeReduce F q a₁ * primeReduce F q v = 1 ∧
        A = write (a₂*v) ∧ u = write (u₂-(a₂*v)*u₁) := by
  intro out
  have spec := recoveryWrittenInverse_spec write inj B T C cols mult q a₁
  refine ⟨?_, ?_⟩
  · change (Option.map _ (recoveryWrittenInverse T C q (write 1) (write a₁))).isSome ↔ _
    rw [Option.isSome_map]
    exact spec.1
  · intro t A u got
    obtain ⟨t', ht, eq⟩ := Option.map_eq_some_iff.mp got
    obtain ⟨v, rfl, inv⟩ := spec.2 t' ht
    simp only [mult, ← map_sub] at eq
    rcases Prod.mk.inj eq with ⟨et, rest⟩
    rcases Prod.mk.inj rest with ⟨eA, eu⟩
    exact ⟨v, et.symm, inv, eA.symm, eu.symm⟩

include inj cols mult in
/-- Given the recovered first error, the original first sample determines
the secret modulo the modulus. The result is given as basis coordinates. -/
theorem recoveryWrittenSecret_recovers (q : ℕ) (a₁ u₁ error inverse : 𝓞 F)
    (secret : PrimeResidue F q)
    (inv : primeReduce F q a₁ * primeReduce F q inverse = 1)
    (sample : primeReduce F q u₁ = primeReduce F q a₁ * secret + primeReduce F q error) :
    primeReduce F q (B.equivFun.symm
      (recoveryWrittenSecret T C q (write inverse) (write u₁) (write error))) = secret := by
  rw [recoveryWrittenSecret_spec write inj B T C cols mult]
  have zeroQ : primeReduce F q (q : 𝓞 F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hcast (z : ℤ) : ((z % (q : ℤ) : ℤ) : PrimeResidue F q) = (z : PrimeResidue F q) := by
    have hq : (q : PrimeResidue F q) = 0 := by simpa using zeroQ
    simpa [hq] using congrArg (Int.castRingHom (PrimeResidue F q)) (Int.emod_add_mul_ediv z (q : ℤ))
  have same : primeReduce F q (B.equivFun.symm (fun j => B.repr (inverse * (u₁-error)) j % (q : ℤ))) =
      primeReduce F q (inverse * (u₁-error)) := by
    conv_rhs => rw [← B.equivFun.symm_apply_apply (inverse * (u₁-error))]
    simp only [Basis.equivFun_symm_apply, map_sum, zsmul_eq_mul, map_mul, map_intCast, hcast]
    rfl
  rw [same, map_mul, map_sub, sample, add_sub_cancel_right, ← mul_assoc, mul_comm
    (primeReduce F q inverse), inv, one_mul]

end InverseSemantics

end PrimeFiltration
