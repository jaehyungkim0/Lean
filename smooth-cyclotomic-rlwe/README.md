# Quasi-Polynomial Quantum Attack on Ring-LWE over Subfields of Smooth-Degree Cyclotomic Fields — Lean 4 Formalization

Lean 4 formalization accompanying:

> **Quasi-polynomial Quantum Attack on RLWE over Subfields of Smooth-Degree Cyclotomic Fields**  
> Jaehyung Kim (Stanford University)

This directory is a self-contained Lake project that formally verifies—end to end in Lean 4 with zero `sorry`s and no custom axioms—the exact canonical $\mathcal{O}_F$-module filtration algorithm over arbitrary cyclotomic subfields, the certified two-filtration recovery pipeline, the scalar module-isolation and public-determinant concentration bounds, and the main one-filtration and certified two-filtration scalar Ring-LWE recovery theorems.

## Verified Results

All theorems below are machine-checked in Lean 4.34.1 and depend strictly on the standard foundational axioms `[propext, Classical.choice, Quot.sound]`.

| Paper result | Formalization summary | Lean declaration(s) |
| --- | --- | --- |
| **Theorem 1** (One-filtration scalar RLWE recovery) | Uniform quantum program (`Prog Empty Empty`) recovering a fixed secret $`s \in R/qR`$ from two scalar RLWE samples over any cyclotomic subfield $`F = \mathbb{Q}(\zeta_M)^J`$ ($`M \ge 2`$, prime $`q \ge 2^{20} M^4 H^2`$, bounded error coefficients $`\le H`$) with probability $`\ge \frac{15}{32}(1 - n/q) > \frac{945}{2048}`$ and worst-case time & qubits $`\exp(C S_M^2)(1 + B)^E`$, plus the quasi-polynomial polylogarithmic-smoothness specialization and the sharper intrinsic-degree version. | [`rlweScalarRecovery_theorem1`](PrimeFiltration/MainRLWETheorem.lean), [`rlweScalarRecovery_theorem1_degree`](PrimeFiltration/MainRLWETheorem.lean), [`rlweScalarRecovery_theorem1_polylog`](PrimeFiltration/MainRLWETheorem.lean) |
| **Theorem 2** (Exact canonical filtration over cyclotomic subfields) | Zero-error uniform quantum program computing the exact canonical $`\mathcal{O}_F`$-filtration in the caller's integer basis over both totally real and CM subfields of $`\mathbb{Q}(\zeta_M)`$, failing with probability $`\le 1/2`$, in worst-case time & qubits $`\exp(C_k S_M^2)(1 + B_{\mathrm{lat}})^{e_0}`$. Also proved with the sharper intrinsic degree cap $`b = \max\{2, P^+([F:\mathbb{Q}])\}`$. | [`smoothTotientFiltration_explicit`](PrimeFiltration/SmoothTotientTheorem.lean), [`smoothTotientFiltration`](PrimeFiltration/SmoothTotientTheorem.lean), [`smoothDegreeFiltration_explicit_within`](PrimeFiltration/SmoothTotientTheorem.lean) |
| **Theorem 3 & Remark 1** (Certified two-filtration recovery) | Zero-error two-filtration recovery pipeline with both soundness (every positive-weight run outputs failure or the exact secret) and liveness/completeness (recovering the secret with probability $`\ge 1/4`$ with 1 trial per query and $`\ge 9/16`$ with 2 trials per query on certifiable instances), in worst-case time & qubits $`\exp(C S_M^2)(1 + B)^E`$. | [`certifiedRecovery`](PrimeFiltration/CertifiedRecovery.lean), [`certifiedRecovery_degree`](PrimeFiltration/CertifiedRecovery.lean), [`certifiedRecovery_originalSamples`](PrimeFiltration/RecoveryWrittenTheorem.lean), [`certifiedRecovery_originalSamples_degree`](PrimeFiltration/RecoveryWrittenTheorem.lean), [`certifiedRecovery_originalSamples_twoTrials`](PrimeFiltration/RecoveryWrittenTheorem.lean), [`certifiedRecovery_originalSamples_twoTrials_degree`](PrimeFiltration/RecoveryWrittenTheorem.lean) |
| **Lemma 19 & Section 2.1 integral basis** | Scalar module isolation ($`a^2/w < \delta_R(\Lambda_A) \implies`$ first nonzero canonical module term of $`X_{A,u}`$ is $`\mathcal{O}_F z_*`$, uniquely isolating $`z_*`$ over $`h = 1`$), existence of an integral basis of $`\mathcal{O}_F`$ with $`\lvert \sigma(b_j) \rvert \le M`$ at every complex embedding, and the error-box ratio bound $`a^2/w \le 2w`$. | [`scalarModuleIsolation`](PrimeFiltration/ScalarModuleIsolation.lean), [`cyclotomic_subfield_small_integerBasis_complex`](PrimeFiltration/ScalarModuleIsolation.lean), [`scalarLine_plantedRatio_le`](PrimeFiltration/ScalarModuleIsolation.lean) |
| **Lemma 20** (Public-determinant concentration) | For every cyclotomic subfield $`F = \mathbb{Q}(\zeta_M)^J`$, prime $`q \ge n+1`$ with $`\sqrt{q} \ge 2(20M)^2`$, and $`\eta > 0`$, proves $`\Pr_{A \sim \mathrm{unif}(R/qR)}[\delta_R(\Lambda_A) \le e^{-\eta}\sqrt{q}] \le \frac{9}{4}(2e+1)e^{-\eta n}`$. | [`scalarPublicLattice_concentration`](PrimeFiltration/ScalarPublicConcentration.lean) |
| **Lemma 21** (Query & readout cost) | Concrete polynomial-time compilation of normal-form inversion, congruence-lattice basis & Gram matrix encoding, exact rational certificate checking, and integer-linear-algebra secret readout. | [`RecoveryWrittenFinish`](PrimeFiltration/RecoveryWrittenFinish.lean), [`OneFiltrationScalarInput`](PrimeFiltration/OneFiltrationScalarInput.lean) |
| **Corollaries 1 & 2** | Conditional union-bound recovery probability inequality and independent-repetition amplification bound $`p(1 - 2^{-j})`$. | [`certifiedRecovery_oneTrial_probability`](PrimeFiltration/CertifiedRecovery.lean), [`certified_twoPhase_probability`](PrimeFiltration/ScalarSampleProbability.lean), [`corollary2_repetition_bound`](PrimeFiltration/ScalarSampleProbability.lean) |
| **Corollary 3** (Certified bounded-error RLWE recovery) | End-to-end uniform quantum program allowing up to 2 fresh trials per query, certified zero-error on every sample pair $`\omega`$ (every positive-weight output is either failure `0` or the exact secret $`s`$), with overall recovery probability $`\ge \frac{8505}{16384} > \frac{1}{2}`$ and worst-case time & qubits $`\exp(C S_M^2)(1 + B)^E`$. | [`rlweScalarCertified_corollary3`](PrimeFiltration/MainRLWETheorem.lean), [`rlweScalarCertified_corollary3_degree`](PrimeFiltration/MainRLWETheorem.lean) |

### Intrinsic-Degree Sharpening

In addition to the ambient-totient parameter $b = \max\{2, P^+(\varphi(M))\}$ from the paper, the formalization proves the strictly stronger intrinsic-degree counterparts using

$$
n = [F:\mathbb{Q}], \qquad b = \max\{2, P^+(n)\}, \qquad S_{F,M} = b^2 \log(2M) + b^4,
$$

where the program computes $n$ and its prime cap directly from the supplied stabilizer generators $J \le (\mathbb{Z}/M\mathbb{Z})^\times$ (`writtenTowerExponents_degree_spec`, `hermitianFieldData_degree_dvd`, `smoothDegreeFiltration_explicit_within`, `rlweScalarRecovery_theorem1_degree`, `rlweScalarCertified_corollary3_degree`).

## Directory Layout

- [`PrimeFiltration.lean`](PrimeFiltration.lean) — root library entry point importing the main filtration, recovery, and RLWE theorems.
- [`MainRLWETheoremCheck.lean`](MainRLWETheoremCheck.lean) — single-file verification audit (`#check` and `#print axioms`) for Theorems 1–3, Remark 1, Lemmas 19–20, Corollaries 2–3, and all intrinsic-degree variants.
- [`SmoothDegreeTheoremCheck.lean`](SmoothDegreeTheoremCheck.lean) — focused verification audit for the intrinsic-degree tower, filtration, and certified-recovery statements.
- `PrimeFiltration/` — Lean 4 proof modules for the exact filtration tower, compiled quantum machine bounds, certified two-filtration pipeline, scalar isolation & concentration, and end-to-end RLWE recovery.
- [`LinnikPort/`](LinnikPort/) — build helper (`lakefile.lean`, `lake-manifest.json`, `prepare.py`, `sources.json`) that fetches and SHA-256-verifies the pinned upstream Lean sources of Linnik's theorem for Lean 4.34.1.
- [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) — pinned Lean 4.34.1 and Lake package configuration.

## Build and Verification

### Prerequisites

- **Lean 4.34.1** (installed automatically via [`elan`](https://github.com/leanprover/elan) from [`lean-toolchain`](lean-toolchain)).
- **Python 3** and network access on the first build (to fetch pinned Lake dependencies and the SHA-256-verified Linnik proof sources via [`LinnikPort/prepare.py`](LinnikPort/prepare.py)).

### Commands

Run from this directory (`smooth-cyclotomic-rlwe/`):

```sh
# 1. Fetch precompiled Mathlib cache (optional, strongly recommended)
lake exe cache get

# 2. Build the Lean library (automatically materializes LinnikPort sources)
lake build

# 3. Check all main theorem statements and verify axiom footprints
lake env lean -DautoImplicit=false -DwarningAsError=true MainRLWETheoremCheck.lean
lake env lean -DautoImplicit=false -DwarningAsError=true SmoothDegreeTheoremCheck.lean

# 4. Independently replay the compiled proofs through Lean's external kernel checker
lake env leanchecker PrimeFiltration.MainRLWETheorem
lake env leanchecker PrimeFiltration.SmoothTotientTheorem
lake env leanchecker PrimeFiltration.CertifiedRecovery
lake env leanchecker PrimeFiltration.RecoveryWrittenTheorem
```

Every `#print axioms` check outputs strictly:

```text
[propext, Classical.choice, Quot.sound]
```

## How to Audit / Trusted Definitions

Lean's kernel (and `leanchecker`) verifies every proof step; auditing the formalization therefore reduces to inspecting the theorem statements and the definitions they reference:

- **Main RLWE statements (Theorem 1 & Corollary 3)**: [`PrimeFiltration/MainRLWETheorem.lean`](PrimeFiltration/MainRLWETheorem.lean) (`rlweScalarRecovery_theorem1`, `rlweScalarRecovery_theorem1_degree`, `rlweScalarRecovery_theorem1_polylog`, `rlweScalarCertified_corollary3`, `rlweScalarCertified_corollary3_degree`).
- **Error-box and input/output definitions**: `InErrorBox` in [`PrimeFiltration/ScalarModuleIsolation.lean`](PrimeFiltration/ScalarModuleIsolation.lean), `RLWEOriginalScalar` and `Correct` in [`PrimeFiltration/OneFiltrationScalarInput.lean`](PrimeFiltration/OneFiltrationScalarInput.lean), and `RecoveryOriginalScalar` / `Certifiable` in [`PrimeFiltration/RecoveryWrittenTheorem.lean`](PrimeFiltration/RecoveryWrittenTheorem.lean).
- **Exact filtration target (Theorem 2)**: [`PrimeFiltration/SmoothTotientTarget.lean`](PrimeFiltration/SmoothTotientTarget.lean) (`SmoothTotientFiltrationExplicit`, `SmoothDegreeFiltrationExplicitWithin`).
- **Quantum machine and complexity model**: upstream `CryptoDefs/` and `PaperDefs/` in [`anthropics/formal-math`](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/lattices) (`Crypto.Prog`, `QL.QubitsOn`, `QL.HaltsOn`, `QL.outputWeight`, `QL.runs`, `QL.Says`).

## Dependencies

This project builds on three pinned, publicly available Lean 4 formalizations:

1. **[`anthropics/formal-math`](https://github.com/anthropics/formal-math)** (`lattices/`, pinned at commit `487d55985d80f85f6b749248c513ec43eae38336`) — provides the quantum machine model (`Crypto.Prog`), discrete Gaussian sampler, canonical filtration framework, and Weyl-module machinery.
2. **[`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4)** (pinned at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`) — algebraic number theory, cyclotomic fields, measure theory, and lattice foundations.
3. **[`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis/tree/e50d09817ad81469f737e8f637561e6ccf86c670)** (hash-verified in [`LinnikPort/sources.json`](LinnikPort/sources.json)) — supplies the formal proof of Linnik's theorem used to bound the split prime $P \equiv 1 \pmod M$ in Lemma 14.

## Scope & Conventions

- **Input/output representation**: Inputs encode the conductor $`M \ge 2`$, stabilizer generators of $`J \le (\mathbb{Z}/M\mathbb{Z})^\times`$, modulus $`q`$, sample lifts $`a_1, a_2, u_1, u_2 \in \mathcal{O}_F`$ in the ambient power basis of $`\mathbb{Q}(\zeta_M)`$, and error bound $`H \ge 1`$. On success, the algorithm outputs integer coordinates of a lift of the secret $`s \in R/qR`$ in its computed integral basis (`fixedIntegerRows`, proved to be a valid $`\mathbb{Z}`$-basis of $`\mathcal{O}_F`$ whose coordinates reduce to $`s \bmod qR`$).
- **Corollary 2**: `corollary2_repetition_bound` formalizes the repetition amplification inequality $p(1 - 2^{-j})$ for $j$ independent trials; a separate compiled $j$-iteration wrapper around Corollary 3 is not included.
- **Expository example**: Example 1 ($\mathbb{Q}(\sqrt{17})$, illustrating how Euclidean and module filtrations can differ in proper subfields) is expository and omitted from the formalization.

## License

Licensed under the [Apache License 2.0](../LICENSE).
