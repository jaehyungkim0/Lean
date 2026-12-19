import SubexponentialFiltration.PackedLine
import SubexponentialFiltration.PackedValueWidth
import SubexponentialFiltration.ResidueTrackingAsks

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField Matrix Module NumberField

set_option maxHeartbeats 3400000 in
theorem packedWrittenCharts_width {Γ : Ctx} {o : Γ.ι → SmoothTowerOrigin}
    {p tries depth : Γ.ι → ℕ} [∀ i, Fact (p i).Prime]
    {x : ∀ i, WrittenLattice (weakTowerDegree (o i)) 2} (cs : ℕ)
    (origin : Poly Γ o) (written : Poly Γ x)
    (valid : ∀ i, ∃ U : LatData ((o i).field (weakTowerStage (o i))) (Fin 2),
      IsEncodingOf ((o i).rationalBasis (weakTowerStage (o i))) (x i) U.lat ∧ U.lat.deg ≤ 0)
    (pPoly : PolyU Γ p) (dPoly : PolyU Γ depth)
    (coprime : ∀ i, ¬ p i ∣ (o i).conductor) (split : ∀ i, (o i).conductor ∣ p i-1) :
    ∃ Z, PBd Γ Z ∧ ∀ i, (packedWrittenCharts (o i) (p i) (tries i) (depth i) (x i)).Asks (baseAns cs)
      (fun q => (InterfaceCode.q q).size ≤ Z i) := by
  obtain ⟨hm,_,_,_,_,_⟩ := weakTowerOrigin_fields_poly origin
  have roots := splitRootList_poly hm pPoly (fun i => (Fact.out : (p i).Prime).ne_zero)
  let Δ := Γ.ext (fun _ => ℕ) (fun i a => a ∈ splitRootList (o i).conductor (p i))
  let Ξ := Δ.ext (fun _ => ℕ) (fun i e => e ≤ depth i.1+1)
  let Ω := Ξ.ext (fun _ => ResidueLine) (fun i t => ValidResidueLine (p i.1.1) i.2.1 t)
  let a (j : Ω.ι) := j.1.1.2.1
  let e (j : Ω.ι) := j.1.2.1
  let t (j : Ω.ι) := j.2.1
  let i (j : Ω.ι) := j.1.1.1
  let : ∀ j : Ω.ι, Fact (p (i j)).Prime := fun j => inferInstanceAs (Fact (p (i j)).Prime)
  have ep : PolyU Ξ (fun q => q.2.1) :=
    PolyU.of_le Poly.var dPoly.un_succ.weaken.weaken (fun q => q.2.2)
  have root (j : Ω.ι) := mem_splitRootList.mp j.1.1.2.2
  have chart := packedChartLattice_poly (Γ := Ω) (o := fun j => o (i j)) (p := fun j => p (i j))
    (e := e) (a := a) (t := t) origin.weaken.weaken.weaken written.weaken.weaken.weaken
    (fun j => valid (i j)) pPoly.weaken.weaken.weaken Poly.var.weaken.weaken ep.weaken Poly.var
    (fun j => coprime (i j)) root
  obtain ⟨W,hW,calls⟩ := packedValue_width cs origin.weaken.weaken.weaken chart (fun j =>
    packedChartLattice_spec (o (i j)) (p (i j)) (a j) (e j) (coprime (i j)) (split (i j)) (root j)
      (x (i j)) (valid (i j)).choose (valid (i j)).choose_spec.1 (valid (i j)).choose_spec.2 (t j))
  obtain ⟨H,hH,short⟩ := hW.of_ext (residueLine_small pPoly.toPoly.weaken.weaken ep)
  obtain ⟨Y,hY,len⟩ := hH.of_ext (Small.nat_le dPoly.un_succ.toPoly.weaken)
  obtain ⟨Z,hZ,bound⟩ := hY.of_ext (Small.mem roots)
  refine ⟨Z,hZ,fun b => ?_⟩
  unfold packedWrittenCharts
  apply Alg.Asks.mapTry
  intro r mem
  let q : Δ.ι := ⟨b,r,mem⟩
  refine trackResidueLineLoop_asks (Fact.out : (p b).Prime).one_lt ?_
  intro lvl _ hi a validLine
  let u : Ξ.ι := ⟨q,lvl,hi⟩
  have call := calls ⟨u,a,validLine⟩
  unfold packedChart amplifyValueLoop
  refine Alg.Asks.forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) ?_
  intro _ _ _ _ _ _
  refine (call.mono fun query h => ?_).bind (fun _ _ => .step)
  exact h.trans ((short u a validLine).trans ((len q lvl hi).trans (bound b r mem)))

end SubexponentialFiltration
