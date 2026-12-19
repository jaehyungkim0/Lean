import PrimeFiltration.SmoothTotientTowerRun
import QL.P01.Oracle.VegasFamily

namespace PrimeFiltration

open QL QL.RankTwo QL.Tower QL.Boot Module NumberField OneField RankOne
open Alg hiding val
open scoped ENNReal

theorem smoothTowerBase_events {n : ℕ} (T : Fin n → Fin n → Fin n → ℚ) (one : Fin n → ℚ)
    (q : WrittenShearQuery n) (hp : (smoothTowerBaseGram T one q).PosDef)
    (L : Laws SamplingAndCoins) :
    (smoothTowerBase T one q).events L ≤ 2 * bits (smoothTowerBaseGram T one q) + 3 := by
  let G := smoothTowerBaseGram T one q
  simp only [smoothTowerBase, Alg.events, Alg.wp_bind, Alg.wp_pure]
  change (loop (gaussRound G) (![1,0],![0,1])).wp _ 1 0 ≤ _
  refine (wp_gaussRound fun _ => exchanges_le hp le_rfl).trans ?_
  push_cast
  rw [mul_one, add_assoc]
  gcongr
  norm_num

/-- The rational base compiles with polynomial work and space and a
polynomial expected count of Gauss reduction steps. -/
theorem smoothTowerBase_vegas {Γ : Ctx} {p cap n : Γ.ι → ℕ} [∀ i, NeZero (p i)]
    {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {F : ∀ i, IntermediateField ℚ (K i)} [∀ i, IsTotallyReal (F i)]
    {θ : ∀ i, Basis (Fin (n i)) ℚ (F i)} {T : ∀ i, Fin (n i) → Fin (n i) → Fin (n i) → ℚ}
    {one : ∀ i, Fin (n i) → ℚ} {q : ∀ i, SmoothPlaneQuery (p i) (cap i) (n i)}
    (cs : ℕ) (hn : PolyU Γ n) (hT : Poly Γ T) (ho : Poly Γ one) (hq : Poly Γ fun i => (q i).1)
    (products : ∀ i, IsMultiplicationTable (θ i) (T i))
    (unit : ∀ i, (θ i).equivFun.symm (one i) = 1) (dim : ∀ i, finrank ℚ (F i) = 1) :
    Vegas Γ (fun _ => QL.gaussian cs)
      (fun i => smoothTowerBase (T i) (one i) (writtenImprovementPlaneQuery (q i).1.1 (q i).1.2))
      (fun i => smoothPlaneCorrect (θ i) (q i)) 1 := by
  let w i := writtenImprovementPlaneQuery (q i).1.1 (q i).1.2
  let G i := smoothTowerBaseGram (T i) (one i) (w i)
  have written : Poly Γ w := writtenImprovementPlaneQuery_poly hq.fst hq.snd
  have pos (i : Γ.ι) : (G i).PosDef := by
    change (smoothTowerBaseGram (T i) (one i) (writtenImprovementPlaneQuery (q i).1.1 (q i).1.2)).PosDef
    rw [smoothTowerBaseGram_eq (products i) (one i) (unit i) (q i).1.1 (q i).2.1 (q i).1.2]
    exact posDef_gram (dim i) _
  refine (smoothTowerBase_feas hn hT ho written pos).vegas ?_ ?_
  · intro i a ran
    have ok := smoothTowerBase_sure (products i) (one i) (unit i) (dim i) (q i).1.1 (q i).2.1 (q i).1.2 a
      (ran.mono fun _ _ _ => trivial)
    have b : (6 : ℚ) ≤ primePowerTowerQuality (p i) (cap i) := by
      have h : 6 ≤ primePowerTowerQuality (p i) (cap i) := by
        unfold primePowerTowerQuality
        calc
          6 ≤ 2^224 := by decide
          _ ≤ 2^224*(p i)^64 := Nat.le_mul_of_pos_right _ (pow_pos (NeZero.pos (p i)) _)
          _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      exact_mod_cast h
    exact smoothPlaneCorrect_relax (θ i) (q i).2.1 (q i).1.2 b ok
  · have gram : Poly Γ G := (tableWrittenPlaneGram_poly hn hT ho written.fst written.snd.fst).matrix_map
      (periodNormalizedTrace_poly hn.toPoly.weaken hT.weaken Poly.var)
    have entry (i j : Fin 2) : PBd Γ fun q => HasBits.bits (G q i j) := by
      have val : Poly Γ fun q => G q i j := (gram.matrix_app (QL.Poly.const i)).app (QL.Poly.const j)
      refine (((PBd.const 1).add val.rat_num.int_natAbs.leafCount).add val.rat_den.leafCount).of_le fun q => ?_
      rw [bits_rat]
      have a := (size_lt_leafCount (G q i j).num.natAbs).le
      have b := (size_lt_leafCount (G q i j).den).le
      omega
    have bound : PBd Γ fun q => HasBits.bits (G q) :=
      (((entry 0 0).add (entry 0 1)).add ((entry 1 0).add (entry 1 1))).of_le
        fun q => by rw [bits_matrix, Fin.sum_univ_two]; simp only [Fin.sum_univ_two,le_refl]
    refine ⟨_, (PBd.const 2).mul bound |>.add (.const 3),fun i => ?_⟩
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      smoothTowerBase_events (T i) (one i) (w i) (pos i) (QL.gaussian cs).laws

end PrimeFiltration
