import SubexponentialFiltration.ScalarRoundData

namespace SubexponentialFiltration

open QL QL.P01 PrimeFiltration OneField RankOne Matrix Module NumberField
open scoped ENNReal

/-- Round one coefficient of the split plane using the written short-dual
Gaussian routine on the corresponding product of coefficient ideals. -/
noncomputable def writtenScalarRound {n : ℕ} (m : ℕ) (T : Fin n → Fin n → Fin n → ℚ)
    (basis : Fin n → Fin 1 → Fin n → ℚ) (phi major center g h : Fin n → ℚ) (rho : ℚ) :
    Alg SamplingAndCoins (Option (Fin n → ℚ)) :=
  let cap := rho • (!![g,0;0,h] : Matrix (Fin 2) (Fin 2) (Fin n → ℚ))
  let lift : Fin 2 → Fin 2 → Fin 1 → ℚ := fun i j _ => if i = j then 0 else 1
  (smoothLatticeRoundingAlg m T basis (fun _ _ : Fin 1 => phi) (fun _ _ : Fin 1 => major) (fun _ => center) lift cap).bind
    fun out => Alg.step [] (out.map (· 0))

set_option maxHeartbeats 1600000 in
theorem writtenScalarRound_spec {m n : ℕ} [NeZero m]
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F] [SphereFacts]
    {θ : Basis (Fin n) ℚ F} {T : Fin n → Fin n → Fin n → ℚ}
    (root : IsPrimitiveRoot ζ m) (hT : IsMultiplicationTable θ T) (hn : 0 < n)
    (U : LatData F (Fin 1)) (basis : Fin n → Fin 1 → Fin n → ℚ)
    (he : IsZBasis (sharpMod U.lat.carrierModule) (fun j i => θ.equivFun.symm (basis j i)))
    (phi major center g h : Fin n → ℚ) (s rho : ℚ)
    (ha : (NLat.sphere U).IsMajorized ⟨formMatrix (θ.equivFun.symm phi),formMatrix (θ.equivFun.symm major),s⟩)
    (metric : U.T = formMatrix (θ.equivFun.symm g*θ.equivFun.symm h))
    (gp : ∀ v : Place F, 0 < v (θ.equivFun.symm g))
    (hp : ∀ v : Place F, 0 < v (θ.equivFun.symm h))
    (tol : latticeRoundingTheta (n*m) n 1 * √(s : ℝ) ≤ rho)
    (answers : AllowedAnswers SamplingAndCoins) :
    let run := writtenScalarRound m T basis phi major center g h rho
    run.Abides answers (OnInstance n) (fun out => ∀ u ∈ out,
      (NLat.sphere U).Rounded scalarOffDiagonal
        (scalarBlockMetric (θ.equivFun.symm g) (θ.equivFun.symm h)) rho
        (fun _ => θ.equivFun.symm center) (fun _ => θ.equivFun.symm u)) ∧
      run.prob gauss (· = none) ≤ 1/2 := by
  intro run
  let cap := rho • (!![g,0;0,h] : Matrix (Fin 2) (Fin 2) (Fin n → ℚ))
  let lift : Fin 2 → Fin 2 → Fin 1 → ℚ := fun i j _ => if i = j then 0 else 1
  have cap_eq : cap.map θ.equivFun.symm =
      (rho : F) • scalarBlockMetric (θ.equivFun.symm g) (θ.equivFun.symm h) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cap,scalarBlockMetric,Rat.smul_def]
  have lift_eq (u : Fin 1 → F) (i j : Fin 2) :
      (scalarOffDiagonal u) i j = ∑ k, (lift i j k : F)*u k := by
    fin_cases i <;> fin_cases j <;> simp [scalarOffDiagonal,lift]
  have dim : finrank ℚ F = n := by simpa using finrank_eq_card_basis θ
  have tol' : latticeRoundingTheta (finrank ℚ F*m) (finrank ℚ F) 1 * √(s : ℝ) * 1 ≤ rho := by
    simpa only [dim,mul_one] using tol
  have cert := smoothLatticeRoundingAlg_spec root hT hn ha basis he
    (fun _ _ : Fin 1 => phi) (fun _ _ : Fin 1 => major) rfl rfl (fun _ => center) lift cap lift_eq
    (scalarRoundingData U metric gp hp) cap_eq tol' answers
  constructor
  · unfold run writtenScalarRound
    refine Alg.Abides.bind ⟨cert.2.2,cert.1⟩ ?_
    intro o good
    apply Alg.Abides.step
    cases o with
    | none => simp
    | some v =>
      intro h mem
      have w : v 0 = h := by simpa using mem
      subst h
      have out := good v rfl
      have eq (i : Fin 1) : v i = v 0 := by fin_cases i; rfl
      simpa only [eq] using out
  · unfold run writtenScalarRound
    rw [Alg.prob_bind_step]
    simpa only [Option.map_eq_none_iff] using cert.2.1

end SubexponentialFiltration
