import PrimeFiltration.SmoothTotientTowerMachineFields

namespace PrimeFiltration

open QL QL.P01 QL.Boot QL.Approx Module NumberField OneField

/-- Encode the original field alongside a shear for the requested stage. -/
def writeMachinePlane (x : SmoothTowerOrigin) (j n : ℕ) (q : ℕ × (Fin n → ℚ)) : SmoothTowerMachineData :=
  ⟨n, List.replicate x.conductor (), x.exponents, j, q.1, q.2⟩

theorem writeMachinePlane_poly {Γ : Ctx} {x : Γ.ι → SmoothTowerOrigin}
    {j n : Γ.ι → ℕ} {q : ∀ i, ℕ × (Fin (n i) → ℚ)}
    (hp : PolyU Γ fun i => (x i).conductor) (hg : Poly Γ fun i => (x i).exponents)
    (hj : Poly Γ j) (hn : Poly Γ n) (hq : Poly Γ q) :
    Poly Γ fun i => writeMachinePlane (x i) (j i) (n i) (q i) :=
  Poly.sigma_mk (τ := fun _ d => List Unit × List ℕ × ℕ × ℕ × (Fin d → ℚ)) hn
    ((hp.list_replicate (QL.Poly.const ())).mk (hg.mk (hj.mk hq)))

theorem writeMachinePlane_conductor (x : SmoothTowerOrigin) (j n : ℕ) (q : ℕ × (Fin n → ℚ)) :
    (writeMachinePlane x j n q).conductor = x.conductor := List.length_replicate ..

theorem writeMachinePlane_valid (x : SmoothTowerOrigin) (j n : ℕ)
    (dim : n = x.dimension j) (level : j ≤ Nat.log 2 x.conductor)
    (q : SmoothPlaneQuery x.conductor x.cap n) : (writeMachinePlane x j n q.1).Valid := by
  let w := writeMachinePlane x j n q.1
  have p : w.conductor = x.conductor := writeMachinePlane_conductor ..
  have large : 2 < w.conductor := p.symm ▸ x.large
  refine ⟨large,?_,?_,?_,?_,q.2.1,?_,?_⟩
  · change x.exponents.length ≤ w.conductor
    rw [p]
    exact x.size
  · let : NeZero w.conductor := ⟨(Nat.zero_lt_of_lt large).ne'⟩
    have h : ∀ (p' : ℕ) [NeZero p'], p' = x.conductor →
        ∃ gs : List (ZMod p')ˣ, gs.map (fun g => g.val.val) = x.exponents ∧
          IsTotallyReal (cyclotomicFixedField (CyclotomicField p' ℚ) gs) := by
      intro p' _ eq
      subst p'
      exact x.valid
    exact h w.conductor p
  · let : NeZero w.conductor := ⟨(Nat.zero_lt_of_lt large).ne'⟩
    exact (show ∀ (m : ℕ) [NeZero m], m = x.conductor → n = writtenTowerDimension m j x.exponents from
      fun m _ e => by subst m; exact dim) w.conductor p
  · change j ≤ Nat.log 2 w.conductor
    rwa [p]
  · let : NeZero w.conductor := ⟨(Nat.zero_lt_of_lt large).ne'⟩
    change primePowerTowerQuality w.conductor (writtenFieldPrimeCap w.conductor w.exponents) ≤ q.1.1
    exact (show ∀ (m : ℕ) [NeZero m], m = x.conductor →
      primePowerTowerQuality m (writtenFieldPrimeCap m x.exponents) ≤ q.1.1 from
        fun m _ eq => by subst m; exact q.2.2.1) w.conductor p
  · change WrittenImprovementPlaneInput (n*w.conductor) q.1.1 (writtenImprovementPlaneQuery q.1.1 q.1.2)
    rw [p]
    exact q.2.2.2

/-- Construct a call to a stage of the compiled recursion. -/
def packMachinePlane (x : SmoothTowerOrigin) (j n : ℕ)
    (dim : n = x.dimension j) (level : j ≤ Nat.log 2 x.conductor)
    (q : SmoothPlaneQuery x.conductor x.cap n) : SmoothTowerMachineQuery j :=
  ⟨writeMachinePlane x j n q.1, writeMachinePlane_valid x j n dim level q, rfl⟩

theorem packMachinePlane_origin (x : SmoothTowerOrigin) (j n : ℕ)
    (dim : n = x.dimension j) (level : j ≤ Nat.log 2 x.conductor)
    (q : SmoothPlaneQuery x.conductor x.cap n) :
    (packMachinePlane x j n dim level q).1.origin (packMachinePlane x j n dim level q).2.1 = x := by
  cases x
  simp [packMachinePlane, SmoothTowerMachineData.origin, SmoothTowerMachineData.conductor, SmoothTowerMachineData.exponents, writeMachinePlane]

end PrimeFiltration
