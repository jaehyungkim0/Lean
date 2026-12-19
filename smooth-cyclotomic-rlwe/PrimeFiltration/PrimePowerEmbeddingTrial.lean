import PrimeFiltration.TableEmbeddingTrial

namespace PrimeFiltration

open QL QL.Descent Module NumberField Matrix Finset ProbabilityTheory OneField
open scoped MatrixOrder

variable {p n m r L s : ℕ} [NeZero p] {K : Type} [Field K] [NumberField K]
    {ζ : K} {F : IntermediateField ℚ K} {θ : Basis (Fin n) ℚ F}
    {A : Fin n → Finset (ZMod p)}

theorem primePowerWriteInterpolant_error (hz : IsPrimitiveRoot ζ p) (pres : IsPrimePowerPeriodPresentation ζ F θ A)
    (places : Fin m ↪ Place F) (Q : ℕ) (hQ : 0 < Q)
    (dual : Matrix (Fin n) (Fin m) ℚ) (y : Fin m → ℚ) (target : Fin m → ℝ)
    {d e U V : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (dualErr : ∀ j w, |(dual j w : ℝ) - places w (θ.traceDual j)| ≤ d)
    (valueErr : ∀ w, |(y w : ℝ) - target w| ≤ e)
    (valueBound : ∀ w, |(y w : ℝ)| ≤ U)
    (dualBound : ∀ j w, |places w (θ.traceDual j)| ≤ V)
    (v : Fin m) :
    |places v (θ.equivFun.symm (writeInterpolant Q dual y)) - target v| ≤
      (p : ℝ) * ((m : ℝ) * (d * U + V * e)) + (p : ℝ) / (2 * Q) :=
  tableWriteInterpolant_error (fun v => primePower_periodRowBound hz pres v)
    places Q hQ dual y target hd he hU hV dualErr valueErr valueBound dualBound v

theorem primePowerWriteEmbeddingTrial_error (hz : IsPrimitiveRoot ζ p) (pres : IsPrimePowerPeriodPresentation ζ F θ A)
    (places : Fin m ↪ Place F) (Q : ℕ) (hQ : 0 < Q)
    (dual : Matrix (Fin n) (Fin m) ℚ) (f : Fin L → Fin r → Fin m → ℚ)
    (exactF : Fin m → Fin L → Fin r → ℝ) (bits : Fin s → Fin L → Bool)
    {d e U V : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (dualErr : ∀ j w, |(dual j w : ℝ) - places w (θ.traceDual j)| ≤ d)
    (factorErr : ∀ w l j, |(f l j w : ℝ) - exactF w l j| ≤ e)
    (signedBound : ∀ w i j, |(signedRows f bits i j w : ℝ)| ≤ U)
    (dualBound : ∀ j w, |places w (θ.traceDual j)| ≤ V)
    (w : Fin m) (i : Fin s) (j : Fin r) :
    |readFun θ (places w) (writeEmbeddingTrial Q dual f bits i) j - signedFun (exactF w) (bits i) j| ≤
      (p : ℝ) * ((m : ℝ) * (d * U + V * ((L : ℝ) * e))) + (p : ℝ) / (2 * Q) :=
  tableWriteEmbeddingTrial_error (fun v => primePower_periodRowBound hz pres v)
    places Q hQ dual f exactF bits hd he hU hV dualErr factorErr signedBound dualBound w i j

theorem primePowerWriteEmbeddingTrial_failure (hz : IsPrimitiveRoot ζ p) (pres : IsPrimePowerPeriodPresentation ζ F θ A)
    (places : Fin m ↪ Place F) (Q : ℕ) (hQ : 0 < Q)
    (dual : Matrix (Fin n) (Fin m) ℚ) (f : Fin L → Fin r → Fin m → ℚ)
    (exactF : Fin m → Fin L → Fin r → ℝ)
    {d e U V H loss b ε : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hH : 0 ≤ H) (hLoss : 0 ≤ loss) (hb : 0 < b) (hε : 0 < ε) (hε4 : ε ≤ 4) (hs : 0 < s)
    (dualErr : ∀ j w, |(dual j w : ℝ) - places w (θ.traceDual j)| ≤ d)
    (factorErr : ∀ w l j, |(f l j w : ℝ) - exactF w l j| ≤ e)
    (signedBound : ∀ (bits : Fin s → Fin L → Bool) w i j, |(signedRows f bits i j w : ℝ)| ≤ U)
    (dualBound : ∀ j w, |places w (θ.traceDual j)| ≤ V)
    (B T : Fin m → Matrix (Fin r) (Fin r) ℝ)
    (squares : ∀ w, ∑ l, sqf (exactF w l) = B w)
    (upper : ∀ w, B w ≤ b • T w)
    (Z : Fin m → Finset (Fin r → ℂ)) (pairs : Fin m → Finset ((Fin r → ℂ) × (Fin r → ℂ)))
    (M : ℕ) (num : ∀ w, (Z w).card ≤ M) (num₂ : ∀ w, (pairs w).card ≤ M)
    (unit : ∀ w, ∀ z ∈ Z w, hermitianProduct (T w) z = 1)
    (unit₂ : ∀ w, ∀ z ∈ pairs w, hermitianProduct (T w) z.1 = 1 ∧ hermitianProduct (T w) z.2 = 1)
    (included : ∀ w, ∀ z ∈ pairs w, z.1 ∈ Z w ∧ z.2 ∈ Z w)
    (evalBound : ∀ w, ∀ z ∈ Z w,
      ((p : ℝ) * ((m : ℝ) * (d * U + V * ((L : ℝ) * e))) + (p : ℝ) / (2 * Q)) *
        (∑ j, ‖z j‖) ≤ loss) :
    (PMF.uniformOfFintype (Fin s → Fin L → Bool)).prob {bits |
      ¬ SketchEvent B Z pairs ((H + loss)^2) (√2 * ε * b + loss * (2 * H + loss))
        (fun w i => readFun θ (places w) (writeEmbeddingTrial Q dual f bits i))} ≤
      2 * Fintype.card (Fin m) * M * s * Real.exp (-(H^2) / (4 * b)) +
        4 * Fintype.card (Fin m) * M * Real.exp (-(ε^2 * s) / 32) :=
  tableWriteEmbeddingTrial_failure (fun v => primePower_periodRowBound hz pres v)
    places Q hQ dual f exactF hd he hU hV hH hLoss hb hε hε4 hs dualErr factorErr signedBound dualBound B T squares upper Z pairs M num num₂ unit unit₂ included evalBound

end PrimeFiltration
