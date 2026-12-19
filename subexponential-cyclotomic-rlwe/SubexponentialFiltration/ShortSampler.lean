/-
Sampling-format lemmas adapted from QL/P01/Zero/Total/Mean.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0. SPDX-License-Identifier: Apache-2.0
-/
import SubexponentialFiltration.SamplerCutoff
import QL.Text.Alg.Loops.Attempts

namespace SubexponentialFiltration

open QL QL.Alg QL.Sampler QL.ModuleLattices Crypto
open scoped ENNReal

/-- The prep uses a fixed local clock. The next attempt has the same encoded
size, even late in the outer execution. -/
noncomputable def shortPrep (e₀ : ℕ × ℕ) (R : ℕ) (k : GramKey) :
    Alg Programs (Option (GramAux k)) :=
  (Alg.ask (S := Programs) (.inl (.inl (prepRun e₀ R k)))).bind
    fun a : Option (AuxWord e₀ R k × ℕ) => .pure (a.map fun χ => χ.1.mat)

/-- The sampling call keeps its own local clock, even when the outer
remaining allowance is much larger. -/
noncomputable def shortDraw (e₀ : ℕ × ℕ) (e R : ℕ) (I : SamplingInstance) (X : GramAux I.key) :
    Alg Programs (Option (Fin I.D → ℤ)) :=
  (Alg.ask (S := Programs) (.inl (.inr (drawRun e₀ e R I X)))).bind
    fun a : Option (DrawWord e I × ℕ) => .pure (a.map fun χ => χ.1.mat 0)

private theorem shortDraw_size (e : ℕ) (I : SamplingInstance) (y : DrawWord e I) :
    bitSize (y.mat 0) ≤ bitSize I ^ wordCs e := by
  have vector : bitSize (y.mat 0) + 1 = 2 * leafCount (y.mat 0) := length_bitsOf _
  have whole : bitSize I + 1 = 2 * leafCount I := length_bitsOf I
  have parts : 3 ≤ leafCount I := (Nat.le_add_left ..).trans leafCount_b_add_le
  have short : leafCount (y.mat 0) ≤ bitSize I ^ csOf e :=
    (sampAns_drawWord e I y).trans (Nat.pow_le_pow_left (by omega) _)
  have twice : bitSize I ^ csOf e * 2 ≤ bitSize I ^ csOf e * bitSize I := Nat.mul_le_mul_left _ (by omega)
  rw [wordCs, pow_succ]
  omega

theorem shortDraw_brief (e₀ : ℕ × ℕ) (e R : ℕ) (I : SamplingInstance) (X : GramAux I.key)
    (ans : AllowedAnswers Programs) :
    (shortDraw e₀ e R I X).Sure ans
      (fun out => ∀ a ∈ out, Common.Letter.possible (samplers (wordCs e)) (.inr I) (some a)) := by
  rintro _ ⟨o,_,eq⟩ z mem
  have valid : (o.map fun y : DrawWord e I × ℕ => y.1.mat 0) = _ := (Alg.out_pure.mp eq).symm
  obtain ⟨y,_,rfl⟩ := Option.mem_map.mp (valid.symm ▸ mem)
  exact ⟨_, ⟨.pure (y.1.mat 0),
    fun v hv _ _ => (PMF.mem_support_pure_iff ..).1 hv ▸ shortDraw_size e I y.1,rfl⟩,by simp⟩

section Law

variable {e₀ : ℕ × ℕ} {e C M R retries : ℕ} {A₀ A₁ : Prog Empty Empty} {I : SamplingInstance}
  {Aux} (valid : I.Valid) (dim : I.D ≠ 0) (formats : Formats e₀ e C A₀ A₁ Aux)
  (need : needOf e₀ C I ≤ M) (cut : 2*M ≤ R)
include valid dim formats need cut

private theorem shortPrep_cert (μ : PMF (Option (AuxWord e₀ R I.key × ℕ)))
    (law : (prepRun e₀ R I.key).IsLaw A₀ μ) :
    (∀ o ∈ μ.support, ∀ y ∈ o, Aux I.key y.1.mat) ∧ μ none ≤ (1/2 : ℝ≥0∞) := by
  have vegas := formats.prep I valid dim need (show M ≤ R by omega)
  refine ⟨?_,law.none_le vegas |>.trans ?_⟩
  · rintro (_ | y) occurs a mem
    · cases mem
    · obtain rfl : y = a := by simpa using mem
      exact law.good_of_ne_zero vegas occurs
  · have q : (M : ℝ)/((R : ℝ)+1) ≤ 1/2 := by
      apply (div_le_iff₀ (by positivity : 0 < (R : ℝ)+1)).2
      have h : 2*(M : ℝ) ≤ R := by exact_mod_cast cut
      linarith
    change ENNReal.ofReal ((M : ℝ)/((R : ℝ)+1)) ≤ _
    exact (ENNReal.ofReal_le_ofReal q).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)

theorem shortPrep_half :
    (shortPrep e₀ R I.key).prob (programLaws A₀ A₁) (· = none) ≤ (1/2 : ℝ≥0∞) := by
  classical
  unfold shortPrep
  rw [Alg.prob_def]
  erw [Alg.wp_bind,Alg.wp_ask]
  refine (Laws.fn_le (p := 0) fun μ law => ?_).trans_eq (zero_add _)
  change PMF (Option (AuxWord e₀ R I.key × ℕ)) at μ
  simp only [Alg.wp_pure]
  change (∑' a : Option (AuxWord e₀ R I.key × ℕ), μ a * @ite ℝ≥0∞ (a.map (fun χ => χ.1.mat) = none) (Classical.propDecidable _) 1 0) ≤ _
  rw [tsum_eq_single none (by rintro (_ | a) ha <;> simp_all)]
  simp only [Option.map_none,ite_true,mul_one]
  exact (shortPrep_cert valid dim formats need cut μ law).2

theorem shortPrep_correct :
    (shortPrep e₀ R I.key).Sure (programLaws A₀ A₁).ans (fun o => ∀ y ∈ o, Aux I.key y) := by
  rintro _ ⟨o,⟨μ,law,occurs⟩,rfl⟩ a mem
  obtain ⟨y,hy,rfl⟩ := Option.mem_map.mp mem
  exact (shortPrep_cert valid dim formats need cut μ law).1 _ occurs y hy

theorem shortDraw_gaussian {X : GramAux I.key} (aux : Aux I.key X) (g : (Fin I.D → ℤ) → ℝ≥0∞) :
    (shortDraw e₀ e R I X).wp ((programLaws A₀ A₁).fn 0) 0 (·.elim 0 g) ≤
      ⨆ ν ∈ gaussians (wordCs e) I, ∑' o, ν o * o.elim 0 g := by
  have ready : needOf e₀ C I ≤ R := need.trans (by omega)
  unfold shortDraw
  erw [Alg.wp_bind,Alg.wp_ask]
  refine (Laws.fn_le (p := 0) fun μ law => ?_).trans_eq (zero_add _)
  change PMF (Option (DrawWord e I × ℕ)) at μ
  have ends := law.none_eq_zero (formats.ends I valid dim X aux R ready)
  let f : Option (DrawWord e I × ℕ) → (Fin I.D → ℤ) := fun o => (o.elim 0 (·.1)).mat 0
  have near : μ.map f ∈ gaussOn (IsBrief (wordCs e)) I := by
    refine ⟨fun _ => law.tv_le ends (fun y : DrawWord e I => y.mat 0) (fun _ => rfl)
      (formats.close I valid dim X aux R ready),fun a ha _ _ => ?_⟩
    obtain ⟨o,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 ha
    exact shortDraw_size e I _
  refine le_iSup₂_of_le _ ⟨_,near,rfl⟩ ?_
  change (∑' a : Option (DrawWord e I × ℕ), μ a * (a.map (fun w => w.1.mat 0)).elim 0 g) ≤
    ∑' a : Option (Fin I.D → ℤ), (PMF.map some (μ.map f)) a * a.elim 0 g
  rw [PMF.tsum_map_mul,PMF.tsum_map_mul]
  refine ENNReal.tsum_le_tsum ?_
  rintro (_ | y)
  exacts [mul_le_mul_right zero_le _, le_rfl]

theorem shortDraw_total {X : GramAux I.key} (aux : Aux I.key X) :
    (shortDraw e₀ e R I X).prob (programLaws A₀ A₁) (· = none) ≤ 0 := by
  classical
  have ready : needOf e₀ C I ≤ R := need.trans (by omega)
  unfold shortDraw
  rw [Alg.prob_def]
  erw [Alg.wp_bind,Alg.wp_ask]
  refine (Laws.fn_le (p := 0) fun μ law => ?_).trans_eq (zero_add _)
  change PMF (Option (DrawWord e I × ℕ)) at μ
  simp only [Alg.wp_pure]
  change (∑' a : Option (DrawWord e I × ℕ), μ a * @ite ℝ≥0∞ (a.map (fun χ => χ.1.mat 0) = none) (Classical.propDecidable _) 1 0) ≤ _
  rw [tsum_eq_single none (by rintro (_ | a) ha <;> simp_all)]
  simp only [Option.map_none,ite_true,mul_one]
  exact (law.none_eq_zero (formats.ends I valid dim X aux R ready)).le

end Law

end SubexponentialFiltration
