import PrimeFiltration.PeriodTowerCanonicalStep
import PrimeFiltration.PeriodRelativePlaneRecodeCost

namespace PrimeFiltration.OneField

open QL QL.P01 QL.RankTwo NumberField

theorem periodTowerRealEmbeddings {F : Type} [Field F] [IsTotallyReal F]
    (w : F →+* ℂ) : ∃ v : F →+* ℝ, w = Complex.ofRealHom.comp v := by
  have real : ComplexEmbedding.IsReal w := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  exact ⟨real.embedding, RingHom.ext fun x => (real.coe_embedding_apply x).symm⟩

/-- Compute the restriction from the two written canonical period
partitions of the conductor. -/
noncomputable def periodTowerCanonicalInput {k : ℕ} (q : PeriodTowerQuery (k+1)) :=
  letI : NeZero q.1.1 := ⟨q.2.1.degree_pos.ne'⟩
  let c := periodTowerChildFieldData q.1
  let h := periodTowerChildFieldData_valid q.2.1 (periodTowerProper_degree q)
  periodTowerProperInput q.1.conductor (periodTowerChildIndex q.1.1) q.1.1
    (writeCells (c.cells h)) (writeCells (q.1.cells q.2.1)) q.1.query

set_option maxRecDepth 1600 in
set_option maxHeartbeats 3500000 in
theorem periodTowerCanonicalInput_poly {Γ : Ctx} {k : Γ.ι → ℕ}
    {q : ∀ i, PeriodTowerQuery (k i+1)} (hq : Poly Γ fun i => (q i).1)
    (hp : PolyU Γ fun i => (q i).1.conductor) :
    Poly Γ fun i => periodTowerCanonicalInput (q i) := by
  let w i := (q i).1
  let h i := (q i).2.1
  let c i := periodTowerChildFieldData (w i)
  let v i := periodTowerChildFieldData_valid (h i) (periodTowerProper_degree (q i))
  let p i := (w i).conductor
  let n i := (c i).1
  let m i := (w i).1
  let K i := CyclotomicField (p i) ℚ
  let : ∀ i, Fact (p i).Prime := fun i => periodTowerDataPrime (h i)
  let : ∀ i, NeZero (n i) := fun i => ⟨(v i).degree_pos.ne'⟩
  let : ∀ i, NeZero (m i) := fun i => ⟨(h i).degree_pos.ne'⟩
  let : ∀ i, IsTotallyReal ((w i).field (h i)) := fun i => periodTowerDataReal (h i)
  let T i := periodMultiplicationTable (p i) (readPeriodCells (m i) (writeCells ((w i).cells (h i))))
  let x i := writtenPeriodFreePlane (T i) (w i).query
  let U i := writtenImprovementPlaneRead ((w i).basis (h i)) (w i).scale (h i).dyadic (w i).shear
  have hm : PolyU Γ m := periodTowerPlaneData_degree_poly hq
  have hn : PolyU Γ n := (periodTowerNextDegree_poly hm).congr fun i => by
    congr 1
    exact (periodTowerChildIndex_degree (periodTowerProper_degree (q i))).symm
  have hlo := (periodTowerCells_poly hp hn).congr fun i => (periodTowerData_cells (v i)).symm
  have hup := (periodTowerCells_poly hp hm).congr fun i => (periodTowerData_cells (h i)).symm
  have hT : Poly Γ T := periodMultiplicationTable_poly hp.toPoly (readPeriodCells_poly hm hup)
  have hx := writtenPeriodFreePlane_poly hm hT (periodTowerPlaneData_query_poly hq)
  have enc i : IsEncodingOf ((w i).basis (h i)) (x i) (U i).lat := by
    have spec := writtenPeriodFreePlane_spec
      (IsCyclotomicExtension.zeta_spec (p i) ℚ (K i)) (periodTowerData_presentation (h i))
      (periodTowerData_size (h i)) (w i).scale (h i).dyadic (w i).shear
    change IsEncodingOf ((w i).basis (h i))
      (writtenPeriodFreePlane (periodMultiplicationTable (p i) (readPeriodCells (w i).1
        (writeCells ((w i).cells (h i))))) (w i).query) (U i).lat
    rw [readPeriodCells_write]
    exact spec
  have r := periodRelativePlaneRecode_poly (p := p) (n := n) (m := m) (K := K)
    hp.toPoly hn hm hlo hup hx
    (fun i => IsCyclotomicExtension.zeta_spec (p i) ℚ (K i))
    (fun i => periodTowerChildFieldData_incl (h i) (periodTowerProper_degree (q i)))
    (fun i => periodTowerData_presentation (v i)) (fun i => periodTowerData_presentation (h i))
    (fun i => periodTowerData_size (v i)) (fun i => periodTowerData_size (h i))
    (fun i => rk_plane (U i).r_pos (U i).t) enc
  exact r

end PrimeFiltration.OneField
