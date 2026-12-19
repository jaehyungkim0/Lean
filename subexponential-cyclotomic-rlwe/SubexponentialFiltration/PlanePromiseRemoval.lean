import SubexponentialFiltration.ScheduledPlane
import SubexponentialFiltration.PlaneMaximum
import SubexponentialFiltration.PlaneEncoding
import QL.P01.RankTwoOracle.Basic

namespace SubexponentialFiltration

open QL QL.P01 QL.RankTwo PrimeFiltration OneField Module NumberField Matrix
open scoped ENNReal

/-- Try the form algorithm at the padded cutoff. Use line
reconstruction only after an explicit failure. -/
noncomputable def scheduledPlaneOrLine [Part3.Apps] [Pow2Rule] {n N₀ : ℕ}
    (N m k : ℕ) [NeZero m] (D₀ : Matrix (Fin N₀) (Fin (n+1)) ℚ)
    (T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ) (one : Fin (n+1) → ℚ)
    (w : WrittenShearQuery (n+1)) (line : Alg SamplingAndCoins (Option (Fin (n+1) → ℚ))) :
    Alg SamplingAndCoins (Option (WrittenPlaneReply (n+1))) :=
  (scheduledPlane N m k D₀ T one (tableWrittenFreePlane T one w,4*w.2.2)).bind fun out =>
    match out with
    | some H => pure (some (.inl H))
    | none => line.bind fun b => pure (b.map Sum.inr)

theorem plane_cutoff_padding {X : ℚ} (hX : 1 ≤ X) :
    Real.log (↑(4*X : ℚ)) / 2 = Real.log X/2 + Real.log 2 := by
  have x : (0 : ℝ) < X := Rat.cast_pos.mpr (zero_lt_one.trans_le hX)
  rw [Rat.cast_mul,Real.log_mul (by norm_num) x.ne',Rat.cast_ofNat]
  have eq : Real.log (4 : ℝ) = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  rw [eq]
  ring

set_option maxHeartbeats 3300000 in
theorem scheduledPlaneOrLine_spec [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [SphereFacts]
    {N n m k : ℕ} [NeZero m] (hN : 2 ≤ N) (hn : n+1 ≤ N) (hm : m ≤ 2*N^2)
    {K : Type} [Field K] [NumberField K] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} {F : IntermediateField ℚ K} [IsTotallyReal F]
    {θ : Basis (Fin (n+1)) ℚ F} {T : Fin (n+1) → Fin (n+1) → Fin (n+1) → ℚ}
    (root : IsPrimitiveRoot ζ m) (B : Basis (Fin (n+1)) ℤ (𝓞 F)) (hB : ∀ i, (B i : F) = θ i)
    (D₀ : Matrix (Fin (root.powerBasis ℚ).dim) (Fin (n+1)) ℚ)
    (cols : ∀ i, D₀.col i = (root.powerBasis ℚ).basis.equivFun ((B i : F) : K))
    (short : ∀ (v : Place F) i, |v (B i : F)| ≤ m)
    (hT : IsMultiplicationTable θ T) (one : Fin (n+1) → ℚ) (hOne : θ.equivFun.symm one = 1)
    (v₀ : Place F) (w : WrittenShearQuery (n+1)) (valid : ValidShear w)
    (line : Alg SamplingAndCoins (Option (Fin (n+1) → ℚ)))
    (sound : line.Sure ⊤ (fun out => ∀ a ∈ out, tablePlaneLineAccept T one w a))
    (complete : (decodeShear θ w valid).kappa + Real.log 2 < planeMaximum (decodeShear θ w valid).lat →
      line.prob gauss (· = none) ≤ 1/8) :
    let run := scheduledPlaneOrLine N m k D₀ T one w line
    let quality := 4*(scheduledPlaneFactor N (n+1) m k : ℚ)
    run.Sure ⊤ (fun out => ∀ a ∈ out, Sum.elim
      (tablePlaneFormAccept T one quality w) (tablePlaneLineAccept T one w) a) ∧
      run.prob gauss (· = none) ≤ 1/8 := by
  intro run quality
  let q := decodeShear θ w valid
  let x := tableWrittenFreePlane T one w
  let X := 4*w.2.2
  let A := scheduledPlaneFactor N (n+1) m k
  have enc : IsEncodingOf θ x q.data.lat := decodeShear_freePlane hT B hB one hOne w valid
  have hX : 1 ≤ X := by dsimp only [X]; linarith [valid.2.2]
  have deg : q.data.lat.deg ≤ 0 := (deg_plane q.r_pos q.t).le
  have fullForm : ∀ H, generalFormAccept T x (A : ℚ) X H → tablePlaneFormAccept T one quality w H := by
    intro H h
    apply (planeFormAccept_iff hT one hOne B hB quality w valid H).mpr
    have proof := (generalFormAccept_iff hT B hB x q.data enc v₀ _ _ _ (writtenParentRows_span x enc)).mp h
    refine ⟨proof.1,proof.2.1,?_⟩
    change TotLe (H.map θ.equivFun.symm) (((quality*w.2.2 : ℚ) : F) • q.gram)
    have hscale : quality*w.2.2 = (A : ℚ)*X := by dsimp only [quality,A,X]; ring
    rw [hscale]
    exact proof.2.2
  let trial := scheduledPlane N m k D₀ T one (x,X)
  have fs := scheduledPlane_sound N m k D₀ T one (x,X)
  constructor
  · change (trial.bind _).Sure ⊤ _
    refine Alg.Sure.bind fs ?_
    intro out ok
    cases out with
    | none =>
      refine Alg.Sure.bind sound fun b hb => Alg.Sure.pure ?_
      cases b <;> simp_all
    | some H => exact Alg.Sure.pure (by simpa using fullForm H (ok H rfl))
  · change (trial.bind _).prob gauss (· = none) ≤ 1/8
    by_cases prom : planeMaximum q.lat ≤ q.kappa+Real.log 2
    · have law := scheduledPlane_probability (k := k) hN hn hm root B hB D₀ cols short hT one hOne v₀
        q.data x enc hX deg (fun W rank => by
          rw [plane_cutoff_padding valid.2.2]
          exact ((planeMaximum_spec q.lat deg).2.1 W rank).trans prom)
      exact (Alg.prob_bind_le (E := gauss.fn 0) (ans := gauss.ans) law (r' := 0) (by
        intro a _ available
        cases a with
        | none => exact (available rfl).elim
        | some => simp)).trans_eq (add_zero _)
    · apply Alg.prob_bind_le_of_forall (E := gauss.fn 0) (ans := gauss.ans)
      intro a _
      cases a with
      | some => simp
      | none =>
        change (line.bind (fun b => pure (b.map Sum.inr))).prob gauss (· = none) ≤ _
        rw [show (line.bind (fun b => pure (b.map Sum.inr))).prob gauss (· = none) =
          line.prob gauss (fun b => b.map (Sum.inr (α := WrittenPlaneForm (n+1))) = none) from rfl]
        refine (Alg.prob_mono (ans := gauss.ans) (fun a _ eq => ?_)).trans (complete (lt_of_not_ge prom))
        cases a <;> simp_all

end SubexponentialFiltration
