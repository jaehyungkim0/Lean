import SubexponentialFiltration.FiniteFiltration
import SubexponentialFiltration.ClockGrowth
import SubexponentialFiltration.FiltrationInput
import QL.P01.PartOneEnd

namespace SubexponentialFiltration

open QL QL.Alg QL.Common QL.P01 QL.Sampler QL.Tape Crypto PrimeFiltration ResourceGrowth

set_option maxHeartbeats 4800000 in
theorem exactCanonicalInputs (k : ℕ) :
    ∃ (P : Prog Empty Empty) (e : ℕ) (C : ℝ), 0 < C ∧ ∀ i : FiltrationInput k,
      let n : ℝ := i.instance'.1.input.1.totient
      let B : ℝ := 64*i.raw.length
      SolvesFiltrationWith P i.raw.length i.instance'.1.input
        (Real.exp (C*Real.sqrt (n*Real.log (2*n))) * (1+B)^e)
        (Real.exp (C*Real.log (2*n)^2) * (1+B)^e) i.instance'.1.valid := by
  obtain ⟨P₀,P₁,C₀,ePrep,e,_,hyp⟩ := IntLat.hyp_sampler
  let e₀ := (0,ePrep)
  obtain ⟨Aux,formats⟩ := exists_formats hyp
  obtain ⟨a,F,packed⟩ := exists_instanceClocks k (wordCs e)
  let ι := FiltrationInput k
  let data (i : ι) := i.instance'.1.input
  let size (i : ι) := leafCount (data i)
  let ambient (i : ι) := i.instance'.1.origin.conductor.totient
  let orig (i : ι) := i.instance'.1.input.1.totient
  let x (i : ι) := Real.sqrt ((ambient i : ℝ)*Real.log (2*(ambient i : ℝ)))
  let y (i : ι) := Real.log (2*(ambient i : ℝ))^2
  let b (i : ι) : ℝ := 64*i.raw.length
  let clocks (i : ι) := instanceClocks a e₀ C₀ (wordCs e) (ambient i) (size i)
  let R (i : ι) := (clocks i).localClock
  let B (i : ι) := (clocks i).request
  let W (i : ι) := (clocks i).readWidth
  let N (i : ι) := (clocks i).totalClock
  let sz (i : ι) := i.raw.length+R i+B i+W i+N i
  let Γ := fed sz (fun _ => 0) FiltrationInput.raw
  have hin : PBd (bare sz) (fun i => i.raw.length) := PBd.sz.of_le fun i => by change _ ≤ sz i; unfold sz; omega
  have input : Poly Γ (fun p => data p.1) := filtrationInput_poly sz
  have setup := SmoothTotientInstance.setup_poly (q := fun p : Γ.ι => p.1.instance'.1) input
  have hn : PolyU Γ (fun p => ambient p.1) := Poly.un_totient setup.1
  obtain ⟨hB,hR,hW,hN⟩ := instanceClocks_poly a e₀ C₀ (wordCs e) hn input.un_leafCount.toPoly
  have bdR : PBd Γ (fun p => R p.1) := PBd.sz.of_le fun p => by change _ ≤ sz p.1 + _; unfold sz; omega
  have bdW : PBd Γ (fun p => W p.1) := PBd.sz.of_le fun p => by change _ ≤ sz p.1 + _; unfold sz; omega
  have bdN : PBd Γ (fun p => N p.1) := PBd.sz.of_le fun p => by change _ ≤ sz p.1 + _; unfold sz; omega
  have short Cg : ∃ K, PBd (bare fun i : ι => R i+B i+1) K ∧
      ∀ i, (meteredFiltration e₀ e (R i) (W i) (N i) (B i) F (data i)).Asks timedProgramAnswers
        fun q => (wordsOf (samplerDial Cg q).1).length ≤ K i := by
    obtain ⟨c,d,le⟩ := meteredWidth_uniform e₀ Cg e
    refine ⟨fun i => 2^c*(R i+B i+3)^d, ?_, fun i => le (R i) (B i) F (data i) (W i) (N i)⟩
    exact (PBd.const (2^c)).mul ((PBd.sz.add (.const 2)).pow d)
  obtain ⟨P,Cg,K,z,U,hz,hU,hK,physical⟩ := exists_finiteFiltration
    (good := fun i : ι => i.instance'.1.valid)
    (t := fun i : ι => packedInstanceRun i.instance'.1) formats (fun i => (packed i.instance').1)
    (fun i => samplerLocalCap_ge e₀ C₀ _ _) (fun i => by unfold samplerLocalCap; omega)
    (fun _ => le_rfl) (fun i => (packed i.instance').2)
    hin input (.of_bd hR bdR) (.of_bd hW bdW) (.of_bd hN bdN) hB short
  have degree i : 2 ≤ ambient i := (weakTowerOrigin_arithmetic i.instance'.1.origin).1
  have nonneg i : 0 ≤ b i := by unfold b; positivity
  have raw : ∀ i, (i.raw.length : ℝ) ≤ b i := fun i => by unfold b; nlinarith [Nat.cast_nonneg (α := ℝ) i.raw.length]
  have written : ∀ i, (size i : ℝ) ≤ b i := fun i => by
    change (leafCount i.instance'.1.input : ℝ) ≤ 64 * i.raw.length
    exact_mod_cast filtrationInput_size i
  have hx i : 1 ≤ x i := (degreeExponents (degree i)).2.1
  have hy i : 1 ≤ y i := (degreeExponents (degree i)).1
  have ratio i : y i ≤ 8*x i := (degreeExponents (degree i)).2.2
  obtain ⟨growthR,growthB⟩ := localClock_growth degree nonneg written a e₀ C₀ (wordCs e)
  obtain ⟨growthW,growthN⟩ := totalClock_growth degree nonneg written a e₀ C₀ (wordCs e)
  have kGrowth := pbd hK hy nonneg (add hy nonneg (add hy nonneg growthR growthB) (const hy 1))
  let Q i := budgetTime Cg 1 1 (K i)
  have qGrowth : ResourceGrowth y b Q :=
    mul (const hy (budget 1 1 ^ Cg.1)) (pow (mul (const hy 64) kGrowth) Cg.2)
  have qTime := qGrowth.changeExponent (by norm_num : (0:ℝ) ≤ 8) nonneg ratio
  have rawGrowth : ResourceGrowth x b (fun i => i.raw.length) := length _ raw
  have sized : ResourceGrowth x b sz :=
    add hx nonneg (add hx nonneg (add hx nonneg (add hx nonneg rawGrowth
      (growthR.changeExponent (by norm_num : (0:ℝ) ≤ 8) nonneg ratio))
      (growthB.changeExponent (by norm_num : (0:ℝ) ≤ 8) nonneg ratio)) growthW) growthN
  have Z := pbd hz hx nonneg sized
  have E := pbd hU hx nonneg sized
  let steps i := P.length + ([(i.raw).length].map Prog.wt).sum + (z i+(z i+30*Q i+1)*U i) + 1
  have spent : ResourceGrowth x b steps := by
    have init : ResourceGrowth x b (fun i => ([(i.raw).length].map Prog.wt).sum) :=
      (add hx nonneg rawGrowth (const hx 1)).mono fun i => by simpa using Prog.wt_le_succ i.raw.length
    exact add hx nonneg (add hx nonneg (add hx nonneg (const hx P.length) init)
      (add hx nonneg Z (mul (add hx nonneg (add hx nonneg Z (mul (const hx 30) qTime)) (const hx 1)) E))) (const hx 1)
  have base i : 2 ≤ orig i := by
    have h := i.large
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
      (even_iff_two_dvd.mp (Nat.totient_even (by omega)))
  have doubled i : ambient i ≤ 2*orig i := by
    change i.instance'.1.origin.conductor.totient ≤ 2*i.instance'.1.input.1.totient
    rw [filtrationInput_ambient]
    exact hermitian_ambient_degree _
  let x₀ i := Real.sqrt ((orig i : ℝ)*Real.log (2*(orig i : ℝ)))
  let y₀ i := Real.log (2*(orig i : ℝ))^2
  have scale (i : ι) : x i ≤ 2*x₀ i ∧ y i ≤ 4*y₀ i :=
    enlarged_ambient_exponents (by exact_mod_cast base i)
      (by exact_mod_cast (show 1 ≤ ambient i from (by decide : 1 ≤ 2).trans (degree i))) (by exact_mod_cast doubled i)
  obtain ⟨aT,dT,hT,ht⟩ := spent.changeExponent (by norm_num : (0:ℝ) ≤ 2) nonneg fun i => (scale i).1
  obtain ⟨aQ,dQ,hQ,hq⟩ := qGrowth.changeExponent (by norm_num : (0:ℝ) ≤ 4) nonneg fun i => (scale i).2
  refine ⟨P,max dT dQ,1+max aT aQ,by linarith [le_max_left aT aQ],fun i raw' given => ?_⟩
  let j : ι := ⟨i.instance',raw',by simpa only [given.1] using given,i.large⟩
  have pos : 0 ≤ (b j) := nonneg j
  have grow {n d : ℕ} {M : ℝ} {c : ℝ} (hx : 0 ≤ c) (le : (n : ℝ) ≤ Real.exp (M*c)*(1+b j)^d)
      (hm : M ≤ 1+max aT aQ) (hd : d ≤ max dT dQ) :
      (n : ℝ) ≤ Real.exp ((1+max aT aQ)*c)*(1+b j)^(max dT dQ) :=
    le.trans (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hm hx))
      (pow_le_pow_right₀ (by linarith) hd) (by positivity) (by positivity))
  obtain ⟨space,halt,sound,success⟩ := physical j
  rw [← given.1]
  refine ⟨W j,space.mono (grow (sq_nonneg _) (hq j) (le_max_right .. |>.trans (by linarith)) (le_max_right ..)),
    steps j, grow (Real.sqrt_nonneg _) (ht j) (le_max_left .. |>.trans (by linarith)) (le_max_left ..),
    halt,sound,success⟩

set_option maxHeartbeats 2700000 in
theorem exactCanonicalFiltration : ExactCanonicalFiltration := by
  intro k _
  obtain ⟨P,e,C,pos,proof⟩ := exactCanonicalInputs k
  refine ⟨P,e,C,pos,?_⟩
  intro M inst hM K field nf cyc ζ root generators r N hr hk U basis G full gram κ
  let witness : SmoothTotientWitness :=
    ⟨M,by omega,K,ζ,root,generators,r,hr,N,U,basis,G,full,gram⟩
  let I : SmoothTotientInstance := ⟨witness.input,witness,rfl⟩
  have rank : I.rank = r := rfl
  intro n B raw given
  have code : I.input = smoothTotientInput root generators U basis G := rfl
  have givenI : Gives raw.length raw I.input := by
    rw [given.1,code]
    exact given
  let i : FiltrationInput k := ⟨⟨I,rank.symm ▸ hk⟩,raw,givenI,hM⟩
  have cert := proof i raw i.gives
  obtain ⟨width,result⟩ := cert
  rw [given.1] at result
  obtain ⟨q,S,time,halt,sound,success⟩ := result
  refine ⟨width,q,S,time,halt,?_,?_⟩
  · apply le_antisymm (outputWeight_le_one _)
    exact sound.ge.trans (outputWeight_mono (fun _ h => h.imp_right fun ⟨y,hy,spelt⟩ => ⟨y,hy witness rfl,spelt⟩))
  · exact success.trans (outputWeight_mono fun _ ⟨y,hy,spelt⟩ => ⟨y,hy witness rfl,spelt⟩)

end SubexponentialFiltration
