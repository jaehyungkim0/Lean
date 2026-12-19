import SubexponentialFiltration.ValueGrid
import SubexponentialFiltration.ValueTensor
import SubexponentialFiltration.BinaryStoredCost

namespace SubexponentialFiltration

open QL QL.P01 QL.Shape PrimeFiltration OneField

theorem valueGrid_poly {Γ : Ctx} {n j : Γ.ι → ℕ} (hn : Poly Γ n) (hj : PolyU Γ j) :
    Poly Γ fun i => valueGrid (n i) (j i) :=
  ((QL.Poly.const (1 : ℚ)).rat_add ((QL.Poly.const (1 : ℚ)).rat_div
    ((QL.Poly.const (64 : ℚ)).rat_mul hn.rat_natCast))).rat_pow hj

theorem valuePad_poly {Γ : Ctx} {n : Γ.ι → ℕ} {x : Γ.ι → ℚ} (hn : Poly Γ n) (hx : Poly Γ x) :
    Poly Γ fun i => valuePad (n i) (x i) :=
  hx.rat_mul ((QL.Poly.const (1 : ℚ)).rat_add ((QL.Poly.const (1 : ℚ)).rat_div
    ((QL.Poly.const (32 : ℚ)).rat_mul hn.rat_natCast)))

theorem valueGrid_one (n j : ℕ) : 1 ≤ valueGrid n j := by
  unfold valueGrid
  exact one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem firstSome_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    {indices : ∀ i, List (α i)} {trial : ∀ i, α i → Alg (S i) (Option (β i))}
    (hi : Poly Γ indices)
    (h : Feas (Γ.ext α (fun i a => a ∈ indices i)) (fun i => ans i.1) (fun i => trial i.1 i.2.1)) :
    Feas Γ ans fun i => Alg.firstSome (indices i) (trial i) := by
  refine Feas.bind (Feas.forEachUntil (fun _ _ (_ : Unit) => True) (fun _ => trivial)
    (fun _ _ _ _ _ _ _ _ _ => trivial) Small.unit hi Poly.unit (Feas.bind ?_ (Feas.pure ?_))) (Feas.pure ?_)
  · refine Feas.feed (f := trial) h Ctx.Le.refl.ext
      (.resize_small (.fst .var) (Small.mem hi).weaken ?_) ?_ <;>
      rintro ⟨_, _, _, _, e, -⟩ <;> simp [e]
  · exact Poly.option_elim Poly.var (.inl .unit) (.inr .var)
  · exact (Poly.sumCases (f := fun _ _ => none) (g := fun _ => some) .var .none (.some .var)).congr
      fun ⟨_, r, _⟩ => by cases r <;> rfl

theorem planeValueGrid_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {n J : Γ.ι → ℕ} {trial : ∀ i, ℚ → Alg (S i) (Option (α i))}
    (hn : Poly Γ n) (hJ : PolyU Γ J)
    (feasible : Feas (Γ.ext (fun _ => ℕ) (fun i j => j ≤ J i)) (fun i => ans i.1)
      (fun i => trial i.1 (valueGrid (n i.1) i.2.1))) :
    Feas Γ ans fun i => planeValueGrid (n i) (J i) (trial i) := by
  let indices := fun i => List.range (J i+1)
  let Δ := Γ.ext (fun _ => ℕ) fun i j => j ∈ indices i
  have index : PolyU Δ (fun i => i.2.1) :=
    PolyU.of_bd Poly.var (hJ.bd.weaken.of_le fun i => Nat.le_of_lt_succ (List.mem_range.mp i.2.2))
  let grid := valueGrid_poly hn.weaken index
  have localTrial : Feas Δ (fun i => ans i.1) fun i => trial i.1 (valueGrid (n i.1) i.2.1) :=
    feasible.extMono (fun _ _ mem => Nat.le_of_lt_succ (List.mem_range.mp mem))
  unfold planeValueGrid
  apply firstSome_feas (Poly.list_range hJ.un_succ)
  apply localTrial.bind
  apply Feas.step []
  exact Poly.option_map Poly.var (valuePad_poly hn.weaken grid).weaken.weaken

theorem readValueTensor_feas {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {n J : Γ.ι → ℕ}
    {trial : ∀ i, Alg (S i) (Option (BinaryRows (n i)))}
    (hn : PolyU Γ n) (hJ : PolyU Γ J) (run : Feas Γ ans trial) :
    Feas Γ ans fun i => readValueTensor (J i) (trial i) := by
  unfold readValueTensor
  apply run.bind
  apply Feas.step []
  let k := (Poly.un_const 2).un_mul hJ
  exact Poly.option_map Poly.var (binaryRowRead_poly hn.weaken.weaken k.toPoly.weaken.weaken
    k.bd.weaken.weaken Poly.var)

end SubexponentialFiltration
