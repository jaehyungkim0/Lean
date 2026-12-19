import PrimeFiltration.PrimePowerPresentation
import PrimeFiltration.PrimePowerTrace

namespace PrimeFiltration

open Module NumberField
open scoped Classical

private theorem primePower_tame_orbit_injective {p a d : ℕ} (hp : p.Prime)
    (hd : 0 < d) (le : d ≤ a + 1)
    (H : Subgroup (ZMod (p ^ (a + 1)))ˣ) (tame : ¬p ∣ Nat.card H)
    (x : ZMod (p ^ d)) (hx : x ≠ 0) :
    Function.Injective (fun g : H =>
      (ZMod.unitsMap (Nat.pow_dvd_pow p le) (g : (ZMod (p ^ (a + 1)))ˣ) : ZMod (p ^ d)) * x) := by
  let f := (ZMod.unitsMap (Nat.pow_dvd_pow p le)).comp H.subtype
  intro g k eq
  change (f g : ZMod (p ^ d)) * x = (f k : ZMod (p ^ d)) * x at eq
  have fix : (f (k⁻¹ * g) : ZMod (p ^ d)) * x = x := by
    rw [map_mul, map_inv, Units.val_mul, mul_assoc, eq, ← mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  exact inv_mul_eq_one.mp (primePower_tame_mul_eq_self hp hd le H tame (k⁻¹ * g) x hx fix) |>.symm

/-- Counting coincident reductions of pairs in two finite group orbits.
The maps into the larger set are injective. In the quotient, a nonzero
orbit stays free and the zero orbit collapses to a point. -/
private theorem orbit_reduction_coincidences {G α β : Type*} [Group G] [Fintype G]
    [DecidableEq α] [DecidableEq β] [MulAction G β] [Zero β]
    (fixZero : ∀ g : G, g • (0 : β) = 0)
    (f : α → β) (u v : G → α) (hu : Function.Injective u) (hv : Function.Injective v)
    (x y : β) (ux : ∀ g, f (u g) = g • x) (vy : ∀ g, f (v g) = g • y)
    (free : ∀ z : β, z ≠ 0 → Function.Injective fun g : G => g • z) :
    (∑ i ∈ Finset.univ.image u, ∑ j ∈ Finset.univ.image v, if f i = f j then (1 : ℚ) else 0) =
      if x = 0 ∧ y = 0 then (Fintype.card G : ℚ)^2
      else if x ∈ MulAction.orbit G y then (Fintype.card G : ℚ) else 0 := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h => hu h)]
  simp_rw [Finset.sum_image (fun _ _ _ _ h => hv h), ux, vy]
  by_cases h0 : x = 0 ∧ y = 0
  · simp [h0, fixZero, pow_two]
  rw [ite_eq_right h0]
  by_cases same : x ∈ MulAction.orbit G y
  · obtain ⟨k, hk⟩ := MulAction.mem_orbit_iff.mp same
    have yn : y ≠ 0 := fun h => h0 ⟨by simpa [h, fixZero] using hk.symm, h⟩
    rw [ite_eq_left same]
    have inner (g : G) : (∑ j : G, if g • x = j • y then (1 : ℚ) else 0) = 1 := by
      rw [← hk, ← mul_smul]
      simp only [show ∀ j : G, (g * k) • y = j • y ↔ g * k = j from
        fun j => (free y yn).eq_iff]
      simp
    simp [inner]
  · rw [ite_eq_right same]
    apply Finset.sum_eq_zero
    intro g _
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right]
    intro eq
    apply same
    exact ⟨g⁻¹ * j, by
      change (g⁻¹ * j) • y = x
      rw [mul_smul, ← eq, inv_smul_smul]⟩

/-- The ordinary trace Gram matrix of the tame period basis separates into
blocks by the orbits of the reductions of the retained exponents. -/
theorem primePower_tameTrace_of_orbits {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    [IsTotallyReal F] (tame : ¬p ∣ Nat.card F.fixingSubgroup)
    {n : ℕ} (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
    (pres : IsPrimePowerPeriodPresentation ζ F θ cells)
    (orbits : ∀ i, ∃ x : ZMod (p ^ (a + 1)), x ≠ 0 ∧
      (cells i : Set (ZMod (p ^ (a + 1)))) =
        Set.range (fun g : F.fixingSubgroup => ((root.autToPow ℚ g.1 : (ZMod _)ˣ) : ZMod _) * x)) :
    ∃ label : Fin n → Set (ZMod (p ^ a)),
        (∀ i, Algebra.trace ℚ F (θ i) = if label i = {0} then -(p ^ a : ℚ) else 0) ∧
        (∀ i j, Algebra.trace ℚ F (θ i * θ j) =
          (p ^ a : ℚ) * ((if i = j then (p : ℚ) else 0) -
            (if label i = label j then
              if label i = {0} then (finrank F K : ℚ) else 1 else 0))) := by
  classical
  let m := p ^ (a + 1)
  let r := p ^ a
  let : NeZero m := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  let G := F.fixingSubgroup
  let : Fintype G := Fintype.ofFinite _
  let ρ := (root.autToPow ℚ).comp G.subtype
  let H := ρ.range
  let equiv : G ≃* H := MonoidHom.ofInjective ((root.autToPow_injective ℚ).comp Subtype.val_injective)
  have hH : ¬p ∣ Nat.card H := by
    rw [← Nat.card_congr equiv.toEquiv]
    exact tame
  let d : r ∣ m := Nat.pow_dvd_pow p (Nat.le_succ a)
  let f := ZMod.castHom d (ZMod r)
  let : MulAction G (ZMod r) := MulAction.compHom _ ((ZMod.unitsMap d).comp ρ)
  have act (g : G) (x : ZMod r) : g • x = f (ρ g : ZMod m) * x := rfl
  have free (x : ZMod r) (hx : x ≠ 0) : Function.Injective fun g : G => g • x := by
    have apos : 0 < a := by
      by_contra h
      have ae : a = 0 := Nat.eq_zero_of_not_pos h
      let : Subsingleton (ZMod r) := by dsimp [r]; rw [ae, pow_zero]; infer_instance
      exact hx (Subsingleton.elim x 0)
    exact (primePower_tame_orbit_injective hp.out apos (Nat.le_succ a) H hH x hx).comp equiv.injective
  choose x hx horbit using orbits
  let orbitMap (i : Fin n) (g : G) : ZMod m := (ρ g : ZMod m) * x i
  have inj (i : Fin n) : Function.Injective (orbitMap i) := by
    have h := (primePower_tame_orbit_injective hp.out (Nat.succ_pos a) le_rfl H hH
      (x i) (hx i)).comp equiv.injective
    change Function.Injective (fun g : G => ((equiv g : H) : (ZMod m)ˣ).val * x i)
    simpa only [Function.comp_def, ZMod.unitsMap_self, MonoidHom.id_apply] using h
  have cell (i : Fin n) : cells i = Finset.univ.image (orbitMap i) := by
    ext y
    change y ∈ (cells i : Set (ZMod m)) ↔ _
    rw [horbit i, Finset.mem_image]
    simp only [Set.mem_range, Finset.mem_univ, true_and]
    rfl
  let label (i : Fin n) := MulAction.orbit G (f (x i))
  have zero (i : Fin n) : label i = {0} ↔ f (x i) = 0 := by
    constructor
    · intro h
      have mem : f (x i) ∈ label i := MulAction.mem_orbit_self _
      simpa [h] using mem
    · intro h
      ext y
      change y ∈ MulAction.orbit G (f (x i)) ↔ y ∈ ({0} : Set (ZMod r))
      rw [h, MulAction.mem_orbit_iff]
      simp [act, eq_comm]
  have size : Fintype.card G = finrank F K := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_fixingSubgroup_eq_finrank]
  let h : ℚ := finrank F K
  have hne : h ≠ 0 := by
    dsimp [h]
    exact_mod_cast (Module.finrank_pos (R := F) (M := K)).ne'
  have singleTrace (i : Fin n) :
      Algebra.trace ℚ F (θ i) = if label i = {0} then -(p ^ a : ℚ) else 0 := by
    apply mul_left_cancel₀ hne
    have eq : h * Algebra.trace ℚ F (θ i) = Algebra.trace ℚ K (θ i : K) := by
      rw [← Algebra.trace_trace (S := F) (T := K)]
      rw [← IntermediateField.algebraMap_apply, Algebra.trace_algebraMap, map_nsmul, nsmul_eq_mul]
    rw [eq, pres.1 i, period, map_sum, cell i]
    rw [Finset.sum_image (fun _ _ _ _ eq => inj i eq)]
    have ne (g : G) : orbitMap i g ≠ 0 := by
      change (ρ g : ZMod m) * x i ≠ 0
      exact fun eq => hx i ((ρ g).isUnit.mul_left_cancel (eq.trans (mul_zero _).symm))
    have red (g : G) : f (orbitMap i g) = 0 ↔ f (x i) = 0 := by
      change f ((ρ g : ZMod m) * x i) = 0 ↔ f (x i) = 0
      rw [map_mul]
      exact ⟨fun eq => ((ρ g).isUnit.map f).mul_left_cancel (eq.trans (mul_zero _).symm),
        fun eq => by rw [eq, mul_zero]⟩
    have single (g : G) :
        Algebra.trace ℚ K (ζ ^ (orbitMap i g).val) =
          if label i = {0} then -(p ^ a : ℚ) else 0 := by
      rw [primePower_trace_pow root]
      have divM : ¬m ∣ (orbitMap i g).val := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa only [ZMod.natCast_zmod_val] using ne g
      have divR : r ∣ (orbitMap i g).val ↔ f (orbitMap i g) = 0 := by
        rw [← ZMod.natCast_eq_zero_iff, ← map_natCast f, ZMod.natCast_zmod_val]
      change ((if m ∣ (orbitMap i g).val then (p ^ (a + 1) : ℚ) else 0) -
        if r ∣ (orbitMap i g).val then (p ^ a : ℚ) else 0) = _
      simp only [ite_eq_right divM, divR, red, ← zero i, zero_sub]
      split <;> rfl
    simp_rw [single, Finset.sum_const, Finset.card_univ, size, nsmul_eq_mul]
    rfl
  refine ⟨label, singleTrace, fun i j => ?_⟩
  have diag : (∑ u ∈ cells i, ∑ v ∈ cells j, if u = v then (1 : ℚ) else 0) =
      if i = j then (finrank F K : ℚ) else 0 := by
    by_cases eq : i = j
    · subst j
      have count : (∑ u ∈ cells i, ∑ v ∈ cells i, if u = v then (1 : ℚ) else 0) =
          ((cells i).card : ℚ) := by
        simp only [Finset.sum_ite_eq]
        rw [Finset.sum_congr rfl (fun u hu => ite_eq_left hu)]
        simp
      rw [count, cell i, Finset.card_image_of_injective _ (inj i), Finset.card_univ, size, ite_eq_left rfl]
    · rw [ite_eq_right eq]
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro v hv
      have ne : u ≠ v := fun h => Finset.disjoint_left.mp (pres.2.2 eq) hu (h.symm ▸ hv)
      exact ite_eq_right ne
  have reduced : (∑ u ∈ cells i, ∑ v ∈ cells j, if f u = f v then (1 : ℚ) else 0) =
      h * (if label i = label j then if label i = {0} then h else 1 else 0) := by
    rw [cell i, cell j]
    have red (k : Fin n) (g : G) : f (orbitMap k g) = g • f (x k) := by
      simp only [orbitMap, act, map_mul]
    rw [orbit_reduction_coincidences (fun g => by rw [act, mul_zero]) f
      (orbitMap i) (orbitMap j) (inj i) (inj j) (f (x i)) (f (x j)) (red i) (red j) free, size]
    change (if f (x i) = 0 ∧ f (x j) = 0 then h ^ 2 else
      if f (x i) ∈ MulAction.orbit G (f (x j)) then h else 0) = _
    rw [← MulAction.orbit_eq_iff]
    change (if f (x i) = 0 ∧ f (x j) = 0 then h ^ 2 else
      if label i = label j then h else 0) = _
    simp only [← zero i, ← zero j]
    by_cases eq : label i = label j
    · by_cases zz : label j = {0} <;> simp [eq, zz, pow_two]
    · simp [eq, show ¬(label i = {0} ∧ label j = {0}) from
        fun ⟨hi, hj⟩ => eq (hi.trans hj.symm)]
  have pair := primePowerTrace_periodPair root F θ cells pres.1 i j
  change h * Algebra.trace ℚ F (θ i * θ j) = ∑ u ∈ cells i, ∑ v ∈ cells j,
    ((if u = v then (p ^ (a + 1) : ℚ) else 0) -
      (if f u = f v then (p ^ a : ℚ) else 0)) at pair
  have factor (b : Prop) [Decidable b] (c : ℚ) :
      (if b then c else 0) = c * (if b then 1 else 0) := by split <;> simp
  simp only [Finset.sum_sub_distrib] at pair
  simp_rw [factor (_ = _) (p ^ (a + 1) : ℚ), factor (_ = _) (p ^ a : ℚ),
    ← Finset.mul_sum] at pair
  rw [diag, reduced] at pair
  apply mul_left_cancel₀ hne
  rw [pair]
  by_cases eq : i = j
  · by_cases zz : label j = {0} <;> simp [eq, zz, h, pow_succ] <;> ring
  · by_cases same : label i = label j
    · by_cases zz : label j = {0} <;> simp [eq, same, zz, h] <;> ring
    · simp [eq, same]

theorem primePower_exists_tamePresentation_with_gram {p a : ℕ} [hp : Fact p.Prime]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {p ^ (a + 1)} ℚ K]
    {ζ : K} (root : IsPrimitiveRoot ζ (p ^ (a + 1))) (F : IntermediateField ℚ K)
    [IsTotallyReal F] (tame : ¬p ∣ Nat.card F.fixingSubgroup) :
    ∃ (n : ℕ) (θ : Basis (Fin n) ℚ F) (cells : Fin n → Finset (ZMod (p ^ (a + 1))))
      (label : Fin n → Set (ZMod (p ^ a))),
      IsPrimePowerPeriodPresentation ζ F θ cells ∧ PrimePowerMissingFibers cells ∧
        (∀ i, Algebra.trace ℚ F (θ i) = if label i = {0} then -(p ^ a : ℚ) else 0) ∧
        (∀ i j, Algebra.trace ℚ F (θ i * θ j) =
          (p ^ a : ℚ) * ((if i = j then (p : ℚ) else 0) -
            (if label i = label j then
              if label i = {0} then (finrank F K : ℚ) else 1 else 0))) := by
  obtain ⟨n, θ, cells, pres, missing, orbits⟩ := primePower_exists_tamePresentation_with_orbits root F tame
  obtain ⟨label, single, gram⟩ := primePower_tameTrace_of_orbits root F tame θ cells pres orbits
  exact ⟨n, θ, cells, label, pres, missing, single, gram⟩

/-- The ordinary trace of a nonzero square is positive in a totally real
number field. -/
private theorem trace_mul_self_pos {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    {x : F} (hx : x ≠ 0) : 0 < Algebra.trace ℚ F (x * x) := by
  classical
  have eq := trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x * x)
  have emb (σ : F →ₐ[ℚ] ℂ) :
      0 < (σ (x * x)).re := by
    have real : ComplexEmbedding.IsReal σ.toRingHom :=
      InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
    rw [map_mul]
    change 0 < (σ.toRingHom x * σ.toRingHom x).re
    rw [← real.coe_embedding_apply x, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_self_pos.mpr (map_ne_zero real.embedding |>.mpr hx)
  have pos := Finset.sum_pos (s := Finset.univ) (fun σ _ => emb σ)
    (Finset.univ_nonempty_iff.mpr ⟨IsAlgClosed.lift⟩)
  have re := congrArg Complex.re eq
  simp only [eq_ratCast, Complex.ratCast_re, Complex.re_sum] at re
  exact_mod_cast (re.symm ▸ pos)

open scoped BigOperators

/-- Pairing the sum of the periods over a given block with a single
period sums the corresponding row of the trace Gram matrix. -/
private theorem trace_period_block_sum {F : Type*} [Field F] [NumberField F]
    {ι α : Type*} [Fintype ι] [DecidableEq ι] (θ : Basis ι ℚ F) (label : ι → α)
    (r p : ℚ) (weight : α → ℚ)
    (gram : ∀ i j, Algebra.trace ℚ F (θ i * θ j) =
      r * ((if i = j then p else 0) - if label i = label j then weight (label i) else 0))
    (l : α) (j : ι) :
    let indices := Finset.univ.filter (fun i => label i = l)
    Algebra.trace ℚ F ((∑ i ∈ indices, θ i) * θ j) =
      if label j = l then r * (p - weight l * indices.card) else 0 := by
  classical
  intro indices
  rw [Finset.sum_mul, map_sum]
  by_cases eq : label j = l
  · rw [ite_eq_left eq]
    calc
      _ = ∑ i ∈ indices, r * ((if i = j then p else 0) - weight l) := by
        apply Finset.sum_congr rfl
        intro i hi
        have ei : label i = l := (Finset.mem_filter.mp hi).2
        rw [gram, ei, eq, ite_eq_left rfl]
      _ = _ := by
        have hj : j ∈ indices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq⟩
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hj,
          Finset.sum_const, nsmul_eq_mul, mul_comm (indices.card : ℚ)]
  · rw [ite_eq_right eq]
    apply Finset.sum_eq_zero
    intro i hi
    have ei : label i = l := (Finset.mem_filter.mp hi).2
    have ne : i ≠ j := fun h => eq (h ▸ ei)
    have nl : label i ≠ label j := fun h => eq (h ▸ ei)
    rw [gram, ite_eq_right ne, ite_eq_right nl, sub_zero, mul_zero]

/-- A nonempty block of ordinary trace matrix `r(pI-cJ)` satisfies
`c * size < p`. Applying positive definiteness to its all-ones vector
gives the strict inequality needed for its last elimination pivot. -/
theorem primePowerGramBlock_card_bound {F : Type*} [Field F] [NumberField F] [IsTotallyReal F]
    {ι α : Type*} [Fintype ι] [DecidableEq ι] (θ : Basis ι ℚ F) (label : ι → α)
    (r p : ℚ) (rp : 0 < r) (weight : α → ℚ)
    (gram : ∀ i j, Algebra.trace ℚ F (θ i * θ j) =
      r * ((if i = j then p else 0) - if label i = label j then weight (label i) else 0))
    (l : α) (inhabited : ∃ j, label j = l) :
    weight l * (Finset.univ.filter (fun i => label i = l)).card < p := by
  classical
  let indices := Finset.univ.filter (fun i => label i = l)
  let s := ∑ i ∈ indices, θ i
  obtain ⟨j, hj⟩ := inhabited
  have mem : j ∈ indices := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  have ne : s ≠ 0 := by
    intro z
    have coord := congrArg (fun x : F => θ.repr x j) z
    simp [s, Basis.repr_self, Finsupp.single_apply, Finset.sum_ite_eq', mem] at coord
  have val : Algebra.trace ℚ F (s * s) =
      (indices.card : ℚ) * (r * (p - weight l * indices.card)) := by
    conv_lhs => arg 2; arg 2; unfold s
    rw [Finset.mul_sum, map_sum]
    calc
      _ = ∑ i ∈ indices, r * (p - weight l * indices.card) := by
        apply Finset.sum_congr rfl
        intro i hi
        have eq : label i = l := (Finset.mem_filter.mp hi).2
        simpa only [ite_eq_left eq] using trace_period_block_sum θ label r p weight gram l i
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have pos := trace_mul_self_pos ne
  rw [val] at pos
  have size : (0 : ℚ) < indices.card := by exact_mod_cast Finset.card_pos.mpr ⟨j, mem⟩
  exact sub_pos.mp (pos_of_mul_pos_right (pos_of_mul_pos_right pos size.le) rp.le)

/-- The zero-residue periods sum to `-1` and fill the entire zero block
of size `(p-1)/h`. This identifies the integral change of basis used
when normalizing the trace form for Gaussian mass estimates. -/
theorem primePowerGramBlock_zero_sum {F : Type*} [Field F] [NumberField F]
    {ι α : Type*} [Fintype ι] [DecidableEq ι] (θ : Basis ι ℚ F) (label : ι → α) (l : α)
    (r p h : ℚ) (rp : 0 < r) (pp : 0 < p)
    (dim : (finrank ℚ F : ℚ) * h = r * (p - 1))
    (single : ∀ i, Algebra.trace ℚ F (θ i) = if label i = l then -r else 0)
    (gram : ∀ i j, Algebra.trace ℚ F (θ i * θ j) =
      r * ((if i = j then p else 0) -
        if label i = label j then (if label i = l then h else 1) else 0)) :
    let indices := Finset.univ.filter (fun i => label i = l)
    h * indices.card = p - 1 ∧ (∑ i ∈ indices, θ i) = -1 := by
  classical
  intro indices
  let b : ℚ := indices.card
  let s := ∑ i ∈ indices, θ i
  let c := p - h * b
  have repr : s = (-c) • (1 : F) := by
    apply θ.traceDual.repr.injective
    ext j
    rw [θ.traceDual_repr_apply, θ.traceDual_repr_apply,
      Algebra.traceForm_apply, Algebra.traceForm_apply, smul_mul_assoc, one_mul, map_smul,
      single, smul_eq_mul]
    have row := trace_period_block_sum θ label r p (fun j => if j = l then h else 1) gram l j
    change Algebra.trace ℚ F (s * θ j) =
      if label j = l then r * (p - (if l = l then h else 1) * b) else 0 at row
    rw [row, ite_eq_left rfl]
    change (if label j = l then r * c else 0) = -c * (if label j = l then -r else 0)
    split <;> ring
  have sumTrace : Algebra.trace ℚ F s = -r * b := by
    unfold s
    rw [map_sum]
    calc
      _ = ∑ i ∈ indices, -r := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [single, ite_eq_left (Finset.mem_filter.mp hi).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have traceOne : Algebra.trace ℚ F (1 : F) = (finrank ℚ F : ℚ) := by
    rw [← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  have scalar : r * b = c * (finrank ℚ F : ℚ) := by
    rw [repr, map_smul, smul_eq_mul, traceOne] at sumTrace
    linarith
  have divided : b * h = c * (p - 1) := by
    apply mul_left_cancel₀ rp.ne'
    calc
      r * (b * h) = (r * b) * h := by ring
      _ = c * ((finrank ℚ F : ℚ) * h) := by rw [scalar]; ring
      _ = r * (c * (p - 1)) := by rw [dim]; ring
  have cb : c = 1 := by
    apply mul_left_cancel₀ pp.ne'
    dsimp [c] at divided ⊢
    nlinarith
  refine ⟨?_, ?_⟩
  · dsimp [c] at cb
    change h * b = p - 1
    linarith
  · change s = -1
    rw [repr, cb, neg_smul, one_smul]

end PrimeFiltration
