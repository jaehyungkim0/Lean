import PrimeFiltration.RecoveryCertificate
import QL.Data.ZModule.Coord
import QL.Data.Index.List
import QL.Data.Basic.Compare

namespace PrimeFiltration

open QL

section Polynomial

variable {Γ : Ctx} {V U : Γ.ι → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, AddCommGroup (U i)]
  [∀ i, Enc (V i)] [∀ i, Enc (U i)] [∀ i, Enc.Injective (U i)]
  [∀ i, ZGen (V i)] [∀ i, LawfulZGen (V i)] [∀ i, ZGen (U i)] [∀ i, LawfulZGen (U i)] [PZ V] [PZ U]
  {f : ∀ i, V i →ₗ[ℤ] U i} {u : ∀ i, U i}

private theorem readTerm_poly {rows : ∀ i, List (V i)}
    (zeroV : Poly Γ fun i => (0 : V i)) (zeroU : Poly Γ fun i => (0 : U i))
    (hf : Poly (Γ.all V) fun p => f p.1 p.2.1)
    (hu : Poly Γ u) (hr : Poly Γ rows) :
    Poly Γ fun i => primeDecoderReadTerm (f i) (u i) (rows i) := by
  classical
  let indices := PolyEnum.fin hr.un_length
  have read : Poly Γ fun i => (rows i).get := Poly.lam indices (hr.weaken.list_get_apply Poly.var)
  have projected : Poly Γ fun i j => f i ((rows i).get j) := by
    apply Poly.lam indices
    exact hf.feed (f := fun i => f i) Ctx.Le.refl.ext (read.weaken.app Poly.var) fun _ => trivial
  have z := Poly.latPoint_fin zeroV read (Poly.intSolve projected hu zeroU indices)
  have project := hf.feed (f := fun i => f i) Ctx.Le.refl z fun _ => trivial
  exact Poly.ite' ((project.enc_eq hu).congr fun _ => propext Enc.Injective.inj.eq_iff) z.some
    Poly.none

/-- The exact coordinate-one readout has polynomial bit cost once vectors and
their projection are supplied in a polynomial written representation. -/
theorem primeDecoderReadChain_poly {rows : ∀ i, List (List (V i))}
    (zeroV : Poly Γ fun i => (0 : V i)) (zeroU : Poly Γ fun i => (0 : U i))
    (hf : Poly (Γ.all V) fun p => f p.1 p.2.1)
    (hu : Poly Γ u) (hr : Poly Γ rows) :
    Poly Γ fun i => primeDecoderReadChain (f i) (u i) (rows i) := by
  apply hr.list_findSome?
  exact readTerm_poly zeroV.weaken zeroU.weaken (hf.le Ctx.Le.refl.ext.under) hu.weaken Poly.var

end Polynomial

section Transport

variable {V U W T : Type} [AddCommGroup V] [AddCommGroup U]
  [AddCommGroup W] [AddCommGroup T]

private theorem cast_solution {n k : ℕ} (eq : k = n) (f : V →ₗ[ℤ] U)
    (a : V →ₗ[ℤ] W) (u : U) (rows : Fin n → V) :
    latticePoint (fun j => a (rows (Fin.cast eq j)))
      (intSolve (fun j => f (rows (Fin.cast eq j))) u) =
    a (latticePoint rows (intSolve (f ∘ rows) u)) := by
  subst k
  exact (map_latticePoint a rows _).symm

private theorem readTerm_map (f : V →ₗ[ℤ] U) (g : W →ₗ[ℤ] T) (a : V →ₗ[ℤ] W)
    (b : U →ₗ[ℤ] T) (commute : g.comp a = b.comp f) (inj : Function.Injective b)
    (u : U) (rows : List V) :
    primeDecoderReadTerm g (b u) (rows.map a) =
      (primeDecoderReadTerm f u rows).map a := by
  classical
  unfold primeDecoderReadTerm
  dsimp only
  let eq : (rows.map a).length = rows.length := List.length_map a
  have mapped : (rows.map a).get = fun j => a (rows.get (Fin.cast eq j)) := by
    funext j
    exact List.getElem_map _
  have g_eq : g ∘ (rows.map a).get =
      fun j => b ((f ∘ rows.get) (Fin.cast eq j)) := by
    funext j
    rw [mapped]
    exact LinearMap.congr_fun commute _
  rw [g_eq, intSolve_map inj, mapped]
  simp only [Function.comp_apply]
  rw [cast_solution eq f a u rows.get]

  have test (z : V) : g (a z) = b u ↔ f z = u :=
    by
      change (g.comp a) z = b u ↔ _
      rw [commute]
      exact inj.eq_iff
  simp only [test]
  split <;> rfl

/-- Exact integer readout commutes with a change to written coordinates. -/
theorem primeDecoderReadChain_map (f : V →ₗ[ℤ] U) (g : W →ₗ[ℤ] T) (a : V →ₗ[ℤ] W)
    (b : U →ₗ[ℤ] T) (commute : g.comp a = b.comp f) (inj : Function.Injective b)
    (u : U) (rows : List (List V)) :
    primeDecoderReadChain g (b u) (rows.map (List.map a)) =
      (primeDecoderReadChain f u rows).map a := by
  induction rows with
  | nil => rfl
  | cons term rest ih =>
    simp only [primeDecoderReadChain, List.map_cons, List.findSome?_cons] at ih ⊢
    rw [readTerm_map f g a b commute inj]
    cases primeDecoderReadTerm f u term <;> simp [ih]

end Transport

open NumberField Module

local notation "Rows" => List (List (List ℤ))

/-- Read the coordinate-one fiber directly from the written basis and rows.
All linear systems act on rational vectors, including in the CM case. -/
noncomputable def recoveryWrittenPoint {n r N : ℕ} (B : Fin N → Fin r → Fin n → ℚ)
    (h : Fin r) (one : Fin n → ℚ) (rows : Rows) : Option (Fin r → Fin n → ℚ) :=
  primeDecoderReadChain (LinearMap.proj h) one (rows.map fun term =>
    term.map fun row => latticePoint B (fun j => row.getD j.val 0))

theorem recoveryWrittenPoint_poly {Γ : Ctx} {n r N : Γ.ι → ℕ}
    {B : ∀ i, Fin (N i) → Fin (r i) → Fin (n i) → ℚ}
    {h : ∀ i, Fin (r i)} {one : ∀ i, Fin (n i) → ℚ} {rows : Γ.ι → Rows}
    (hn : PolyU Γ n) (hr : PolyU Γ r) (hN : PolyU Γ N) (hB : Poly Γ B)
    (hh : Poly Γ h) (ho : Poly Γ one) (hrows : Poly Γ rows) :
    Poly Γ fun i => recoveryWrittenPoint (B i) (h i) (one i) (rows i) := by
  let er := PolyEnum.fin hr
  let en := PolyEnum.fin hn
  have zero : Poly Γ fun i => (0 : Fin (n i) → ℚ) := Poly.pi_zero en (QL.Poly.const (0 : ℚ))
  let zz := Poly.pi_zero er zero
  have vec : Poly (Γ.all fun i => Fin (r i) → Fin (n i) → ℚ) (fun p => p.2.1) := Poly.var
  have project := vec.app hh.weaken
  apply primeDecoderReadChain_poly zz zero project ho
  apply hrows.list_map
  apply Poly.var.list_map
  apply Poly.latPoint_fin zz.weaken.weaken hB.weaken.weaken
  apply Poly.lam (PolyEnum.fin hN.weaken.weaken)
  exact Poly.var.weaken.list_getD Poly.var.fin_val (QL.Poly.const (0 : ℤ))

/-- The written readout is the same point as the field readout, encoded
entrywise. Only the projection's target representation must be injective. -/
theorem recoveryWrittenPoint_eq {F : Type} [Field F] [NumberField F] {n r N : ℕ}
    (X : HermitianLattice F (Fin r) ℂ)
    (basis : Basis (Fin N) ℤ (X.carrierModule.restrictScalars ℤ))
    (write : F →ₗ[ℤ] (Fin n → ℚ)) (inj : Function.Injective write)
    (h : Fin r) (rows : Rows) :
    recoveryWrittenPoint (fun j i => write ((basis j : Fin r → F) i)) h (write 1) rows =
      (recoveryReadPoint basis h rows).map (fun x i => write (x i)) := by
  let e : (Fin r → F) →ₗ[ℤ] (Fin r → Fin n → ℚ) :=
    LinearMap.pi fun i => write.comp (LinearMap.proj i)
  let decoded := rows.map fun term => term.map fun row =>
    ∑ j : Fin N, row.getD j.val 0 • (basis j : Fin r → F)
  unfold recoveryWrittenPoint recoveryReadPoint
  have encoded : rows.map (fun term => term.map fun row =>
      latticePoint (fun j i => write ((basis j : Fin r → F) i))
        (fun j => row.getD j.val 0)) = decoded.map (List.map e) := by
    simp only [decoded, List.map_map]
    apply congrArg (fun f => rows.map f)
    funext term
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    apply congrArg (fun f => term.map f)
    funext row
    exact (map_latticePoint e (fun j => (basis j : Fin r → F)) _).symm
  rw [encoded]
  exact primeDecoderReadChain_map (LinearMap.proj h) (LinearMap.proj h) e write rfl inj 1 decoded

end PrimeFiltration
