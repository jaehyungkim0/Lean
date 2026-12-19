import SubexponentialFiltration.ScheduledEventGrowth
import PrimeFiltration.RankOneScaleDescent

namespace SubexponentialFiltration

open QL QL.P01 QL.Square QL.Descent QL.Shape QL.Maps PrimeFiltration OneField RankOne

/-- A function has polynomial growth in the ambient degree uniformly
over the permitted auxiliary integer parameters. -/
def PolynomialNodeBudget (d : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ N n m J : ℕ, 2 ≤ N → n ≤ N → m ≤ 2*N^2 →
    J ≤ 2^(d*Nat.clog 2 (2*N)) → f N n m J ≤ 2^(c*Nat.clog 2 (2*N))

namespace PolynomialNodeBudget

variable {d : ℕ} {f g : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem map (h : PolynomialNodeBudget d f) (le : ∀ N n m J, g N n m J ≤ f N n m J) :
    PolynomialNodeBudget d g :=
  h.imp (fun _ bound N n m J hN hn hm hJ => (le N n m J).trans (bound N n m J hN hn hm hJ))

theorem const (v : ℕ) : PolynomialNodeBudget d (fun _ _ _ _ => v) := by
  refine ⟨Nat.clog 2 v,fun N _ _ _ hN _ _ _ => ?_⟩
  have pos : 1 ≤ Nat.clog 2 (2*N) := by
    have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*N)
    by_contra! eq
    have z : Nat.clog 2 (2*N) = 0 := by omega
    rw [z,pow_zero] at h
    omega
  exact (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_left (Nat.clog 2 v) pos))

theorem N : PolynomialNodeBudget d (fun N _ _ _ => N) :=
  ⟨1,fun N _ _ _ _ _ _ _ => by
    rw [one_mul]
    exact (by omega : N ≤ 2*N).trans (Nat.le_pow_clog (by decide) _)⟩

theorem n : PolynomialNodeBudget d (fun _ n _ _ => n) :=
  ⟨1,fun N n _ _ _ hn _ _ => by
    rw [one_mul]
    exact (hn.trans (by omega : N ≤ 2*N)).trans (Nat.le_pow_clog (by decide) _)⟩

theorem J : PolynomialNodeBudget d (fun _ _ _ J => J) :=
  ⟨d,fun _ _ _ _ _ _ _ h => h⟩

theorem add (hf : PolynomialNodeBudget d f) (hg : PolynomialNodeBudget d g) :
    PolynomialNodeBudget d (fun N n m J => f N n m J+g N n m J) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b+1,fun N n m J hN hn hm hJ => ?_⟩
  let l := Nat.clog 2 (2*N)
  have lm : 1 ≤ l := by
    have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (2*N)
    by_contra! small
    have zero : l = 0 := by omega
    change 2*N ≤ 2^l at h
    rw [zero,pow_zero] at h
    omega
  have fa := (ha N n m J hN hn hm hJ).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right l (le_max_left a b)))
  have gb := (hb N n m J hN hn hm hJ).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right l (le_max_right a b)))
  refine (Nat.add_le_add fa gb).trans ?_
  rw [← Nat.two_mul, Nat.add_mul,one_mul,pow_add]
  conv_lhs => rw [mul_comm]
  apply Nat.mul_le_mul_left
  exact (by rfl : 2 ≤ 2^1).trans (Nat.pow_le_pow_right (by decide) lm)

theorem mul (hf : PolynomialNodeBudget d f) (hg : PolynomialNodeBudget d g) :
    PolynomialNodeBudget d (fun N n m J => f N n m J*g N n m J) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b,fun N n m J hN hn hm hJ => ?_⟩
  rw [Nat.add_mul,pow_add]
  exact Nat.mul_le_mul (ha N n m J hN hn hm hJ) (hb N n m J hN hn hm hJ)

theorem pow (hf : PolynomialNodeBudget d f) (v : ℕ) :
    PolynomialNodeBudget d (fun N n m J => f N n m J ^ v) := by
  obtain ⟨c,h⟩ := hf
  refine ⟨c*v,fun N n m J hN hn hm hJ => ?_⟩
  rw [show c*v*Nat.clog 2 (2*N) = (c*Nat.clog 2 (2*N))*v by ring,pow_mul]
  exact Nat.pow_le_pow_left (h N n m J hN hn hm hJ) _

theorem m : PolynomialNodeBudget d (fun _ _ m _ => m) :=
  (mul (const 2) (N.pow 2)).imp fun _ h N n m J hN hn hm hJ =>
    hm.trans (h N n m J hN hn hm hJ)

theorem log2 (hf : PolynomialNodeBudget d f) :
    PolynomialNodeBudget d (fun N n m J => (f N n m J).log2) :=
  hf.map fun _ _ _ _ => Nat.log2_le_self _

end PolynomialNodeBudget

namespace PolynomialNodeBudget

variable {d : ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem history (hf : PolynomialNodeBudget d f) :
    PolynomialNodeBudget d (fun N n m J => scalarChainEvents (f N n m J)) :=
  (const 1).add (hf.mul ((const 1).add (((hf.add (const 1)).mul (const 2)).add (const 1))))

theorem filter (hf : PolynomialNodeBudget d f) :
    PolynomialNodeBudget d (fun N n m J => filteredEventBudget (f N n m J)) :=
  (const 1).add (hf.mul ((const 1).add (((hf.add (const 2)).mul (const 2)).add (const 1))))

theorem depth : PolynomialNodeBudget d (fun _ n m _ => PrimeFiltration.RankOne.periodSeedDepth m n) :=
  (n.add ((const 2).mul m)).log2.add (const 1)

theorem retries : PolynomialNodeBudget d (fun _ _ _ J => binaryAttempts J) :=
  (const 64).mul (J.add (const 1))

set_option maxHeartbeats 2200000 in
theorem ascent : PolynomialNodeBudget d (fun _ _ _ J => ascendEventsMajor J) := by
  have A : PolynomialNodeBudget d (fun _ _ _ J => (1+2*J)^4) := ((const 1).add ((const 2).mul J)).pow 4
  have R : PolynomialNodeBudget d (fun _ _ _ J => 48*(2*J+1)*(cLow 2+1)+1) :=
    (((const 48).mul (((const 2).mul J).add (const 1))).mul (const (cLow 2+1))).add (const 1)
  have low := A.filter
  have high := (const 3).mul (((R.history.add A.filter).add (const 1)))
  exact (((const 7).add (low.add (((const 3).mul ((high.add (const 1)).add (const 1))).add (const 1)))).add (const 2))

theorem determinants : PolynomialNodeBudget d (fun _ n m J => detTableEvents n m (2*J) (binaryAttempts J)) :=
  (const 1).add ((((const 2).mul J).add (const 1)).mul
    ((const 1).add ((retries.mul (depth.history.add (const 1))).add (const 1))))

theorem pass (hf : PolynomialNodeBudget d f) :
    PolynomialNodeBudget d (fun N n m J => 1+J*(1+(binaryAttempts J*((J+1)*f N n m J+1)+1))) :=
  (const 1).add (J.mul ((const 1).add
    ((retries.mul (((J.add (const 1)).mul hf).add (const 1))).add (const 1))))

end PolynomialNodeBudget

open PolynomialNodeBudget in
theorem scheduledNodeBudget (d : ℕ) :
    PolynomialNodeBudget d (fun _ n m J => 2*binaryBodyMajor n m J+2) := by
  have desc : PolynomialNodeBudget d (fun _ _ _ J => filteredEventBudget (J+1)) := (J.add (const 1)).filter
  have ending := (retries.mul (desc.add (const 1))).add (const 1)
  have improve := determinants.add (ascent.pass.add (desc.pass.add ending))
  have body := (const 2).mul ((((retries.mul (const 2)).add (const 1)).add ((const 2).mul improve)).add (const 1))
  exact ((const 2).mul (body.add (const 1))).add (const 2)

open PolynomialNodeBudget in
theorem scheduledSeedBudget (d : ℕ) :
    PolynomialNodeBudget d (fun _ n m _ => 3*splitProductEvents n m 6+1) :=
  ((const 3).mul ((((const 6).mul (depth.history.add (const 1))).add (const 1)).add (const (2*6+1)))).add (const 1)

theorem scheduledPlaneEvents_uniform :
    ∃ c : ℕ, ∀ {N n m k : ℕ}, 2 ≤ N → n ≤ N → m ≤ 2*N^2 →
      scheduledPlaneEvents N n m k ≤ 2^(c*(2*seedExponent n m k+3*Nat.clog 2 (2*N))) := by
  let d := 4*weakGainExponent
  obtain ⟨a,ha⟩ := scheduledNodeBudget d
  obtain ⟨b,hb⟩ := scheduledSeedBudget d
  refine ⟨max a b,?_⟩
  intro N n m k hN hn hm
  let l := Nat.clog 2 (2*N)
  let J := gainLastIndex N weakGainExponent
  have jcap : J ≤ 2^(d*l) := by
    unfold J gainLastIndex gainDyadicBase
    rw [← pow_mul,Nat.mul_comm l d]
    exact Nat.div_le_self _ _
  apply scheduledPlaneEvents_dyadic hN
  · exact ((hb N n m J hN hn hm jcap).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right l (le_max_right a b))))
  · exact ((ha N n m J hN hn hm jcap).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right l (le_max_left a b))))

end SubexponentialFiltration
