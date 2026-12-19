import SubexponentialFiltration.BinaryShapes
import PrimeFiltration.TableWeylProduct

namespace SubexponentialFiltration

open QL QL.P01 Shape Square Matrix NumberField PrimeFiltration OneField

abbrev BinaryRowMajorants (n : ℕ) :=
  ∀ m : ℕ, WrittenNormalizedMajorant n (writtenShapeRank (m • ω 2 1))

abbrev BinaryDetMajorants (n : ℕ) :=
  ∀ a : ℕ, WrittenNormalizedMajorant n (writtenShapeRank (a • ω 2 2))

def binaryAscendFactors {n : ℕ} (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (m a : ℕ) : List (WrittenWeylMajorant n 2) :=
  [⟨(m-a) • ω 2 1, row (m-a)⟩, ⟨(m-a) • ω 2 1, row (m-a)⟩, ⟨a • ω 2 2, det a⟩]

def binaryDescendFactors {n : ℕ} (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (l a : ℕ) : List (WrittenWeylMajorant n 2) :=
  [⟨(2*(l-a)) • ω 2 1, row (2*(l-a))⟩, ⟨a • ω 2 2, det a⟩]

/-- Multiply the ascent's lower symmetric-power form by itself and by one
form on the entire determinant power. -/
noncomputable def binaryAscendComponent {n m : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (α : Alpha binaryInterior m) : WrittenNormalizedMajorant n (writtenShapeRank α.nu) :=
  tableWeylMajorantProduct T one α.nu (binaryAscendFactors row det m α.size)

/-- Multiply the even symmetric-power form and the determinant-power
form needed by a single descent path. -/
noncomputable def binaryDescendComponent {n l : ℕ} (T : Fin n → Fin n → Fin n → ℚ)
    (one : Fin n → ℚ) (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    (a : Path (l • ω 2 1) (l • ω 2 1)) :
    WrittenNormalizedMajorant n (writtenShapeRank a.shape) :=
  tableWeylMajorantProduct T one a.shape (binaryDescendFactors row det l (a.shape 1))

variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {θ : Module.Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}

theorem binaryAscendComponent_spec (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ)
    (hOne : θ.equivFun.symm one = 1) (U : LatData F (Fin 2))
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    {m : ℕ} (α : Alpha binaryInterior m) :
    let ν := (m-α.size) • ω 2 1
    let τ := α.size • ω 2 2
    let R := (decodeWeylMajorant θ ⟨ν,row (m-α.size)⟩).2
    let D := (decodeWeylMajorant θ ⟨τ,det α.size⟩).2
    (U.weylN ν).IsMajorized R → (U.weylN τ).IsMajorized D →
    let out := (decodeWeylMajorant θ ⟨α.nu,binaryAscendComponent T one row det α⟩).2
    (U.weylN α.nu).IsMajorized out ∧ out.logBound = 2*R.logBound + D.logBound := by
  intro ν τ R D hR hD out
  have shape : ((binaryAscendFactors row det m α.size).map Sigma.fst).sum = α.nu := by
    rw [binaryAscendShape]
    change ν + (ν + (τ + 0)) = (2*(m-α.size)) • ω 2 1 + τ
    rw [add_zero, ← add_assoc, two_mul, add_smul]
  have good : ∀ a ∈ binaryAscendFactors row det m α.size,
      (U.weylN a.1).IsMajorized (decodeWeylMajorant θ a).2 := by
    intro a ha
    simp only [binaryAscendFactors, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hR
    · exact hR
    · exact hD
  obtain ⟨cert, scale⟩ := tableWeylMajorantProduct_spec hT one hOne U α.nu _ shape good
  refine ⟨cert, scale.trans ?_⟩
  change R.logBound + (R.logBound + (D.logBound + 0)) = _
  ring

theorem binaryDescendComponent_spec (hT : IsMultiplicationTable θ T) (one : Fin n → ℚ)
    (hOne : θ.equivFun.symm one = 1) (U : LatData F (Fin 2))
    (row : BinaryRowMajorants n) (det : BinaryDetMajorants n)
    {l : ℕ} (a : Path (l • ω 2 1) (l • ω 2 1)) :
    let j := a.shape 1
    let k := 2*(l-j)
    let ν := k • ω 2 1
    let τ := j • ω 2 2
    let R := (decodeWeylMajorant θ ⟨ν,row k⟩).2
    let D := (decodeWeylMajorant θ ⟨τ,det j⟩).2
    (U.weylN ν).IsMajorized R → (U.weylN τ).IsMajorized D →
    let out := (decodeWeylMajorant θ ⟨a.shape,binaryDescendComponent T one row det a⟩).2
    (U.weylN a.shape).IsMajorized out ∧ out.logBound = R.logBound + D.logBound := by
  intro j k ν τ R D hR hD out
  have shape : ((binaryDescendFactors row det l j).map Sigma.fst).sum = a.shape := by
    change ν+(τ+0) = a.shape
    rw [add_zero]
    exact (binaryDescendShape a).2.symm
  have good : ∀ b ∈ binaryDescendFactors row det l j,
      (U.weylN b.1).IsMajorized (decodeWeylMajorant θ b).2 := by
    intro b hb
    simp only [binaryDescendFactors, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hR
    · exact hD
  obtain ⟨cert, scale⟩ := tableWeylMajorantProduct_spec hT one hOne U a.shape _ shape good
  refine ⟨cert, scale.trans ?_⟩
  change R.logBound + (D.logBound + 0) = _
  ring

end SubexponentialFiltration
