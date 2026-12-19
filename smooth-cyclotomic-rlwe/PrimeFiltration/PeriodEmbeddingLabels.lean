import PrimeFiltration.EmbeddingEvaluation
import PrimeFiltration.PeriodMultiplication
import QL.NumberField.Place.Mean

namespace PrimeFiltration.OneField
open QL Module NumberField Finset

variable {p n : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {p} ℚ K] {ζ : K} {F : IntermediateField ℚ K}
    {θ : Basis (Fin n) ℚ F} {A : Fin n → Finset (ZMod p)}

private theorem period_inj (hz : IsPrimitiveRoot ζ p) {s t : Finset (ZMod p)}
    (hs : 0 ∉ s) (ht : 0 ∉ t) (eq : period ζ s = period ζ t) : s = t := by
  have card : s.card = t.card := by
    have ev := congrArg (Algebra.trace ℚ K) eq
    rw [tracePeriodNonzeroExponents hz s hs, tracePeriodNonzeroExponents hz t ht] at ev
    exact_mod_cast neg_injective ev
  have ps := periodTrace hz s s
  have pt := periodTrace hz t s
  rw [Finset.inter_self, eq, card] at ps
  rw [card] at pt
  have pp : 0 < (p : ℚ) := by exact_mod_cast hp.out.pos
  have meet : (t ∩ s).card = s.card := by
    have eqn : (p : ℚ) * ((t ∩ s).card : ℚ) = (p : ℚ) * s.card := by
      rw [card]
      linarith
    exact_mod_cast (mul_left_cancel₀ pp.ne' eqn)
  have inter : t ∩ s = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_right meet.ge
  exact Finset.eq_of_subset_of_card_le (inter ▸ Finset.inter_subset_left) card.ge

private noncomputable def rootAt (p a : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / p))

private theorem rootAt_pow (p a : ℕ) : (rootAt p 1)^a = rootAt p a := by
  unfold rootAt
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private noncomputable def labelledEmbedding (hz : IsPrimitiveRoot ζ p) (a : (ZMod p)ˣ) : K →ₐ[ℚ] ℂ :=
  (hz.powerBasis ℚ).lift (rootAt p (a : ZMod p).val) (by
    have prim := Complex.isPrimitiveRoot_exp_of_coprime (a : ZMod p).val p hp.out.ne_zero
      (ZMod.val_coe_unit_coprime a)
    have irr := Polynomial.cyclotomic.irreducible_rat hp.out.pos
    rw [IsPrimitiveRoot.powerBasis_gen, ← hz.minpoly_eq_cyclotomic_of_irreducible irr,
      (show Polynomial.cyclotomic p ℚ = minpoly ℚ (rootAt p (a : ZMod p).val)
        from prim.minpoly_eq_cyclotomic_of_irreducible irr)]
    exact minpoly.aeval ℚ _)

private theorem labelledEmbedding_zeta (hz : IsPrimitiveRoot ζ p) (a : (ZMod p)ˣ) :
    labelledEmbedding hz a ζ = rootAt p (a : ZMod p).val := by
  simpa only [labelledEmbedding, IsPrimitiveRoot.powerBasis_gen] using
    (hz.powerBasis ℚ).lift_gen (rootAt p (a : ZMod p).val) _

private theorem labelledEmbedding_period (hz : IsPrimitiveRoot ζ p) (a : (ZMod p)ˣ)
    (S : Finset (ZMod p)) :
    labelledEmbedding hz a (period ζ S) =
      labelledEmbedding hz 1 (period ζ (S.image fun z => (a : ZMod p) * z)) := by
  have base : labelledEmbedding hz 1 ζ = rootAt p 1 := by
    rw [labelledEmbedding_zeta, Units.val_one, ZMod.val_one'' hp.out.ne_one]
  unfold period
  simp only [map_sum, map_pow]
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ a.ne_zero h)]
  apply Finset.sum_congr rfl
  intro z _
  rw [labelledEmbedding_zeta, base, ← rootAt_pow, ← pow_mul, ZMod.val_mul]
  have periodic : (rootAt p 1)^p = 1 := by
    have h := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
    simpa [rootAt, div_eq_mul_inv] using h.pow_eq_one
  exact pow_eq_pow_mod _ periodic

/-- Any choice of one exponent per presented cell labels the real places
bijectively. The label gives the cosine phase used by the numerical program. -/
theorem exists_labelledPlaces (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v)
    (rep : Fin n → (ZMod p)ˣ) (mem : ∀ i, (rep i : ZMod p) ∈ A i) :
    ∃ places : Fin n ≃ Place F, ∀ i, ∃ σ : K →+* ℂ,
      (∀ x : F, σ (x : K) = (places i x : ℂ)) ∧
      σ ζ = Complex.exp ((↑(2 * Real.pi * (((rep i : ZMod p).val : ℝ) / p)) : ℂ) * Complex.I) := by
  classical
  obtain ⟨⟨H, cosets⟩, part, _, lifts⟩ := pres
  let emb (i : Fin n) := labelledEmbedding hz (rep i)
  choose v hv using fun i => realField ((emb i).toRingHom.comp F.subtype)
  have nozero (i : Fin n) : 0 ∉ A i := by
    obtain ⟨r, hr⟩ := cosets i
    intro zero
    obtain ⟨u, eq⟩ := (hr 0).mp zero
    exact (mul_ne_zero r.ne_zero ((u : (ZMod p)ˣ).ne_zero)) eq.symm
  let shifted (a : (ZMod p)ˣ) (i : Fin n) := (A i).image fun z => (a : ZMod p) * z
  have avoids (a : (ZMod p)ˣ) (i : Fin n) : 0 ∉ shifted a i := by
    unfold shifted
    rw [Finset.mem_image]
    rintro ⟨t, ht, eq⟩
    exact nozero i ((mul_eq_zero.mp eq).resolve_left a.ne_zero ▸ ht)
  have injective : Function.Injective v := by
    intro i j eq
    have equal (x : F) : emb i (x : K) = emb j (x : K) := by
      exact (RingHom.congr_fun (hv i) x).trans (eq ▸ (RingHom.congr_fun (hv j) x).symm)
    have per : period ζ (shifted (rep i) i) = period ζ (shifted (rep j) i) := by
      apply (labelledEmbedding hz 1).injective
      have ev := equal (θ i)
      rw [lifts i] at ev
      exact (labelledEmbedding_period hz (rep i) (A i)).symm.trans
        (ev.trans (labelledEmbedding_period hz (rep j) (A i)))
    have same := period_inj hz (avoids _ _) (avoids _ _) per
    obtain ⟨r, hr⟩ := cosets i
    have ri : (r : ZMod p) ∈ A i := (hr _).2 ⟨1, by simp⟩
    have hit : (rep i : ZMod p) * (r : ZMod p) ∈ shifted (rep j) i :=
      same ▸ Finset.mem_image_of_mem _ ri
    obtain ⟨z, zi, hz'⟩ := Finset.mem_image.mp hit
    obtain ⟨u, hu⟩ := (hr z).1 zi
    have factor : (rep i : ZMod p) = (rep j : ZMod p) * ((u : (ZMod p)ˣ) : ZMod p) := by
      apply mul_right_cancel₀ r.ne_zero
      rw [← hz', hu]
      ac_rfl
    obtain ⟨rj, hrj⟩ := cosets j
    obtain ⟨uj, huj⟩ := (hrj _).1 (mem j)
    have ij : (rep i : ZMod p) ∈ A j := by
      refine (hrj _).2 ⟨uj * u, ?_⟩
      simpa only [Subgroup.coe_mul, Units.val_mul, mul_assoc] using factor.trans (congrArg (· * _) huj)
    exact (part _ (rep i).ne_zero).unique (mem i) ij
  have realBij : Function.Bijective (Complex.ofRealHom.comp : Place F → Place F ℂ) :=
    ⟨fun _ _ eq => RingHom.ext fun x => Complex.ofReal_injective (RingHom.congr_fun eq x),
      fun w => (realField w).imp (fun _ h => h.symm)⟩
  have card : Fintype.card (Fin n) = Fintype.card (Place F) := by
    rw [Fintype.card_of_bijective realBij, NumberField.Embeddings.card, finrank_eq_card_basis θ]
  let places := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).2 ⟨injective, card⟩)
  refine ⟨places, fun i => ⟨(emb i).toRingHom, RingHom.congr_fun (hv i), ?_⟩⟩
  change labelledEmbedding hz (rep i) ζ = _
  rw [labelledEmbedding_zeta, rootAt]
  congr 1
  push_cast
  ring

/-- The first exponent in each cell of the target's written field description. -/
def readPeriodLabel {n : ℕ} (cells : List (List ℕ)) (i : Fin n) : ℕ :=
  (cells.getD i.val []).headD 0

theorem readPeriodLabel_poly {Γ : Ctx} {n : Γ.ι → ℕ}
    {cells : Γ.ι → List (List ℕ)} (hn : PolyU Γ n) (hc : Poly Γ cells) :
    Poly Γ fun i (j : Fin (n i)) => readPeriodLabel (cells i) j := by
  apply Poly.lam (PolyEnum.fin hn)
  simp only [readPeriodLabel]
  poly

private theorem label_mem (pres : IsPeriodPresentation ζ F θ A) (i : Fin n) :
    readPeriodLabel (writeCells A) i ∈ (A i).image ZMod.val := by
  obtain ⟨H, cosets⟩ := pres.1
  obtain ⟨r, hr⟩ := cosets i
  have ri : (r : ZMod p) ∈ A i := (hr _).2 ⟨1, by simp⟩
  let cell := ((A i).image ZMod.val).sort (· ≤ ·)
  have val : (r : ZMod p).val ∈ cell := by simpa [cell] using Finset.mem_image_of_mem ZMod.val ri
  have head : cell.headD 0 ∈ cell := by
    cases e : cell with
    | nil => simp [e] at val
    | cons a rest => simp
  simpa [readPeriodLabel, List.getD_eq_getElem?_getD, writeCells, cell] using head

/-- Compute the table of cosine approximations for the labelled places from
the target input cells. -/
noncomputable def writePeriodValues (p k n : ℕ) (writtenCells : List (List ℕ)) :
    Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun w j => cosineCell p k (readPeriodLabel writtenCells w) (readPeriodCells n writtenCells j)

theorem writePeriodValues_poly {Γ : Ctx} {p k n : Γ.ι → ℕ} {cells : Γ.ι → List (List ℕ)}
    (hp : Poly Γ p) (hk : PolyU Γ k) (hn : PolyU Γ n) (hc : Poly Γ cells) :
    Poly Γ fun i => writePeriodValues (p i) (k i) (n i) (cells i) := by
  have lbl := readPeriodLabel_poly hn hc
  have cs := readPeriodCells_poly hn hc
  have en := PolyEnum.fin hn
  apply Poly.lam en
  apply Poly.lam en.weaken
  simp only [writePeriodValues, Matrix.of_apply]
  apply cosineCell_poly hp.weaken.weaken hk.weaken.weaken <;> poly

/-- The table computed from all first-exponent labels has one row per actual
real place. This works for every requested precision with the same ordering. -/
theorem writePeriodValues_error (hz : IsPrimitiveRoot ζ p) (pres : IsPeriodPresentation ζ F θ A)
    (realField : ∀ w : F →+* ℂ, ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v) :
    ∃ places : Fin n ≃ Place F, ∀ k w j,
      |(writePeriodValues p k n (writeCells A) w j : ℝ) - places w (θ j)| ≤
        ((A j).card : ℝ) * (2⁻¹ : ℝ)^k := by
  classical
  choose a ha haVal using fun i => Finset.mem_image.mp (label_mem pres i)
  have nz (i : Fin n) : a i ≠ 0 := by
    obtain ⟨H, cosets⟩ := pres.1
    obtain ⟨r, hr⟩ := cosets i
    obtain ⟨u, eq⟩ := (hr _).1 (ha i)
    exact eq ▸ mul_ne_zero r.ne_zero ((u : (ZMod p)ˣ).ne_zero)
  obtain ⟨places, good⟩ := exists_labelledPlaces hz pres realField (fun i => Units.mk0 _ (nz i)) ha
  refine ⟨places, fun k w j => ?_⟩
  obtain ⟨σ, ext, root⟩ := good w
  have exact := cosineCell_error pres (places w) σ ext ((a w).val) k root j
  simpa only [writePeriodValues, Matrix.of_apply, readPeriodCells_write, ← haVal w] using exact

end PrimeFiltration.OneField
