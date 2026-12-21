# A Subexponential Quantum Attack on RLWE over Arbitrary Cyclotomic Fields — Lean 4 Formalization

Lean 4 formalization accompanying:

> **A Subexponential Quantum Attack on RLWE over Arbitrary Cyclotomic Fields**  
> Jaehyung Kim (Stanford University)

This directory is a Lake project (depending locally on [`../smooth-cyclotomic-rlwe`](../smooth-cyclotomic-rlwe) and pinned public upstream packages) that formally verifies—end to end in Lean 4 with zero `sorry`s and no custom axioms—all main theorems of the paper: the two-sample scalar Ring-LWE recovery theorem across all three modulus regimes with separate subexponential time and quasi-polynomial simultaneous qubit bounds (Theorem 1), the exact canonical $\mathcal{O}_F$-module filtration algorithm at fixed rank without any smoothness restriction (Theorem 2), the mean-square coefficient bounds and specified integral basis construction (Lemma 1), and the sharp random graph-lattice separation bound (Lemma 12).

## Verified Results

All theorems below are machine-checked in Lean 4.34.1 (`-DautoImplicit=false -DwarningAsError=true`), depend strictly on the standard foundational axioms `[propext, Classical.choice, Quot.sound]`, and replay cleanly in a fresh Lean kernel environment (`ReplayDeclaration.lean`).

| Paper result | Formalization summary | Lean declaration(s) |
| --- | --- | --- |
| **Theorem 1** (Recovery of scalar Ring-LWE) | One uniform quantum program (`Prog Empty Empty`) recovering an arbitrary secret $`s \in \mathcal{O}_F/q\mathcal{O}_F`$ from two scalar RLWE samples over any cyclotomic subfield $`F = \mathbb{Q}(\zeta_M)^J`$ ($`M \ge 3`$, $`n = \varphi(M)`$, $`d = [F:\mathbb{Q}]`$, $`H \ge 1`$) under all three modulus regimes of eq. (1) and the specified integral basis, with probability $`\ge (1 - d/q)(15/16)(2/3)`$, worst-case running time $`\exp(C\sqrt{n\log(2n)})\,(1+B)^E`$, and **separate** simultaneous qubit count $`\exp(C\log^2(2n))\,(1+B)^E`$. Includes explicit specializations for all three cases of eq. (1). | [`subexpRLWE_theorem1`](SubexponentialFiltration/MainRLWETheorem.lean), [`subexpRLWE_theorem1_pow2`](SubexponentialFiltration/MainRLWETheorem.lean), [`subexpRLWE_theorem1_full`](SubexponentialFiltration/MainRLWETheorem.lean), [`subexpRLWE_theorem1_subfield`](SubexponentialFiltration/MainRLWETheorem.lean), [`subexpRLWE_instance_recovery`](SubexponentialFiltration/SubexpRLWECompile.lean) |
| **Theorem 2** (Exact filtration at fixed rank) | For every fixed rank cap $`k \ge 1`$, a uniform zero-error quantum program computing the exact canonical $`\mathcal{O}_F`$-filtration in the supplied integer basis over any subfield $`F \subseteq \mathbb{Q}(\zeta_M)`$ ($`M \ge 3`$, no smoothness condition), succeeding with probability $`\ge 2/3`$ on every input in worst-case time $`\exp(C\sqrt{n\log(2n)})\,(1+B)^e`$ and at most $`\exp(C\log^2(2n))\,(1+B)^e`$ simultaneous qubits. | [`exactCanonicalFiltration`](SubexponentialFiltration/Complete.lean) |
| **Lemma 1** (Mean-square coefficient bounds & specified basis) | Existence of the specified integral basis (`IsPowerIntegralBasis` for $`F = K`$, `IsTraceHermiteBasis` for $`F \subsetneq K`$), Fourier orthogonality bounds $`\tau_F(\bar e e) \le n H^2`$ (power-of-two full cyclotomic), $`\le M H^2`$ (general full cyclotomic), $`\le M n d H^2`$ (proper subfield), and the AM-GM planted-line ratio bound $`w^2 \le a^2 \le 2w^2`$, $`a^2/w \le 2w`$. | [`exists_specifiedBasis`](SubexponentialFiltration/ErrorEnergy.lean), [`lemma1_full_pow2`](SubexponentialFiltration/ErrorEnergy.lean), [`lemma1_full_general`](SubexponentialFiltration/ErrorEnergy.lean), [`lemma1_subfield`](SubexponentialFiltration/ErrorEnergy.lean), [`lemma1_errorEnergy`](SubexponentialFiltration/ErrorEnergy.lean), [`scalarLine_plantedRatio_le_of_meanSquare`](SubexponentialFiltration/ErrorEnergy.lean) |
| **Lemma 12** (Sharp separation in a random graph lattice) | For any $`D \ge \Delta = \lvert \operatorname{disc} F \rvert^{1/d}`$, prime $`q \ge \max\{4D^2, d+1\}`$, and $`\gamma > 1`$, proves $`\Pr_{A \sim \mathrm{unif}(\mathcal{O}_F/q\mathcal{O}_F)}[\nu_{\min}(\Lambda_A) \le \sqrt{q}/\gamma] \le (9/4)(2e+1)\gamma^{-d}`$, together with the sharp root-discriminant bound $`\Delta \le n`$ for power-of-two cyclotomics and the $`< 1/16`$ separation event bound under $`\gamma_d = 2^{\lceil 8/d\rceil}`$. | [`lemma12_separation`](SubexponentialFiltration/SharpSeparation.lean), [`cyclotomic_pow2_rootDiscr_le`](SubexponentialFiltration/SharpSeparation.lean), [`cyclotomic_subexpDiscrCap_ge`](SubexponentialFiltration/SharpSeparation.lean), [`gammaD_separation_prob_lt`](SubexponentialFiltration/SharpSeparation.lean), [`subexp_good_event_bounds`](SubexponentialFiltration/SharpSeparation.lean) |

## Directory Layout

- [`SubexponentialFiltration.lean`](SubexponentialFiltration.lean) — root library entry point importing all main theorems.
- [`MainTheoremCheck.lean`](MainTheoremCheck.lean) — single-file verification audit (`#check` and `#print axioms`) for Theorems 1–2, Lemma 1, and Lemma 12.
- [`ReplayDeclaration.lean`](ReplayDeclaration.lean) — standalone fresh-kernel replay script verifying the complete proof closure of all exported theorems from an empty environment.
- `SubexponentialFiltration/` — Lean 4 proof modules:
  - [`SubexpParams.lean`](SubexponentialFiltration/SubexpParams.lean) — `isPow2Nat`, `gammaD`, `subexpErrorEnergyCap`, `subexpDiscrCap`, and the three-branch `SubexpModulusCond` (eq. (1)).
  - [`ErrorEnergy.lean`](SubexponentialFiltration/ErrorEnergy.lean) — Lemma 1, Fourier orthogonality, specified integral basis existence, and the AM-GM planted-line bound.
  - [`SharpSeparation.lean`](SubexponentialFiltration/SharpSeparation.lean) — Lemma 12, sharp power-of-two root discriminant bound, and good-event probability bounds.
  - [`SubexpRLWECompile.lean`](SubexponentialFiltration/SubexpRLWECompile.lean) — host-guest compilation of the uniform RLWE quantum program preserving separate worst-case time and simultaneous qubit bounds.
  - [`MainRLWETheorem.lean`](SubexponentialFiltration/MainRLWETheorem.lean) — end-to-end Theorem 1 (`subexpRLWE_theorem1`) and explicit branch corollaries for Cases 1–3 of eq. (1).
  - [`Complete.lean`](SubexponentialFiltration/Complete.lean) & [`Target.lean`](SubexponentialFiltration/Target.lean) — end-to-end Theorem 2 (`exactCanonicalFiltration`) and supporting recursion, reconstruction, and host-compilation modules.
- [`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json), [`lean-toolchain`](lean-toolchain) — pinned Lean 4.34.1 and Lake package configuration (referencing `../smooth-cyclotomic-rlwe`).

## Build and Verification

### Prerequisites

- **Lean 4.34.1** (installed automatically via [`elan`](https://github.com/leanprover/elan) from [`lean-toolchain`](lean-toolchain)).
- The sibling directory [`../smooth-cyclotomic-rlwe`](../smooth-cyclotomic-rlwe) present in the same repository checkout (declared as a local path dependency in [`lakefile.toml`](lakefile.toml)).

### Commands

Run from this directory (`subexponential-cyclotomic-rlwe/`):

```sh
# 1. Fetch precompiled Mathlib cache (optional, strongly recommended)
lake exe cache get

# 2. Build the Lean library
lake build

# 3. Check all main theorem statements and verify axiom footprints
lake env lean -DautoImplicit=false -DwarningAsError=true MainTheoremCheck.lean

# 4. Replay all main theorem proof closures in a fresh Lean kernel environment
lake env lean --run ReplayDeclaration.lean

# 5. Independently verify the compiled proofs through Lean's external kernel checker
lake env leanchecker SubexponentialFiltration.MainRLWETheorem
```

Every `#print axioms` check outputs strictly:

```text
[propext, Classical.choice, Quot.sound]
```

## How to Audit / Trusted Definitions

Because Lean's kernel (and `ReplayDeclaration.lean`) mechanically checks every proof step, auditing the formalization reduces to checking the theorem statements and the definitions they reference:

- **Theorem 1 statement & modulus regimes**: `SubexpModulusCond`, `gammaD`, `subexpErrorEnergyCap`, `subexpDiscrCap` in [`SubexponentialFiltration/SubexpParams.lean`](SubexponentialFiltration/SubexpParams.lean); `IsSpecifiedBasis`, `IsPowerIntegralBasis`, `IsTraceHermiteBasis`, `meanSquareTrace` in [`SubexponentialFiltration/ErrorEnergy.lean`](SubexponentialFiltration/ErrorEnergy.lean); `subexpRLWE_theorem1` and its three branch corollaries in [`SubexponentialFiltration/MainRLWETheorem.lean`](SubexponentialFiltration/MainRLWETheorem.lean).
- **RLWE input/output encoding**: `SubexpRLWEOriginalScalar`, `input`, and `Correct` in [`SubexponentialFiltration/SubexpRLWECompile.lean`](SubexponentialFiltration/SubexpRLWECompile.lean) (reusing `RLWEScalarInput`, `InErrorBox`, and `RecoveryOriginalScalar.Correct` from `smooth-cyclotomic-rlwe`).
- **Theorem 2 statement**: `ExactCanonicalFiltration`, `ExactCanonicalFiltrationAt`, and `SolvesFiltrationWith` in [`SubexponentialFiltration/Target.lean`](SubexponentialFiltration/Target.lean).
- **Quantum machine and separate time/qubit semantics**: upstream `CryptoDefs/` and `PaperDefs/` in [`anthropics/formal-math`](https://github.com/anthropics/formal-math/tree/487d55985d80f85f6b749248c513ec43eae38336/lattices) (`Crypto.Prog`, `QL.QubitsOn`, `QL.HaltsOn`, `QL.Within`, `QL.outputWeight`, `QL.Says`), where classical memory/steps are accounted for separately from simultaneous qubits (`QubitsOn`).

## Dependencies

This project builds on [`../smooth-cyclotomic-rlwe`](../smooth-cyclotomic-rlwe) (`prime-filtration`) and its pinned public dependencies:

1. **[`smooth-cyclotomic-rlwe/`](../smooth-cyclotomic-rlwe/)** — cyclotomic subfield setup, exact filtration scheduler, scalar module isolation, Gaussian-mass concentration machinery, and polynomial-time RLWE congruence/readout routines.
2. **[`anthropics/formal-math`](https://github.com/anthropics/formal-math)** (`lattices/`, commit `487d55985d80f85f6b749248c513ec43eae38336`) — quantum machine model, discrete Gaussian sampler, Hermitian lattices, and canonical filtrations.
3. **[`leanprover-community/mathlib4`](https://github.com/leanprover-community/mathlib4)** (commit `d13f23b723b8a846827a245b89c10fc7d3f11612`) — algebraic number theory, cyclotomic fields, discriminants, measure theory, and analysis.
4. **[`leanprover-community/riemann-hypothesis`](https://github.com/leanprover-community/riemann-hypothesis/tree/e50d09817ad81469f737e8f637561e6ccf86c670)** (via `../smooth-cyclotomic-rlwe/LinnikPort`) — Linnik's theorem for bounding the least split prime $`\ell \equiv 1 \pmod M`$.

## Scope & Conventions

- **End-to-end machine compilation (Theorems 1 & 2)**: Both `subexpRLWE_theorem1` and `exactCanonicalFiltration` compile the recursive promised-form routine, line-recovery plane oracle, and exact filtration scheduler down to concrete zero-oracle quantum programs (`Crypto.Prog Empty Empty`) with separate worst-case halting time (`HaltsOn`) and simultaneous qubit bounds (`QubitsOn`), together with explicit success-probability lower bounds (`exactCanonicalFiltration` and `subexpRLWE_instance_recovery` on isolated instances additionally prove zero-error soundness).
- **Specified integral basis (Lemma 1 & Theorem 1)**: For $`F = K`$, `IsSpecifiedBasis` pins down the exact power basis $`1, \zeta_M, \dots, \zeta_M^{n-1}`$ (`IsPowerIntegralBasis`); for $`F \subsetneq K`$, `IsTraceHermiteBasis` captures any integral basis whose coordinates in $`d`$ independent relative traces $`\operatorname{Tr}_{K/F}(\zeta_M^{r_i})`$ lie in $`[-1, 1]`$ (satisfied in particular by the Hermite-reduced trace basis of Section 2, with existence proved unconditionally by `exists_specifiedBasis`).
- **Input/output representation**: Inputs encode `(M, q, J, a₁, a₂, u₁, u₂, H)` with field elements in ambient power coordinates of $`\mathbb{Q}(\zeta_M)`$. On success, Theorem 1 outputs integer coordinates of a lift of $`s \in \mathcal{O}_F/q\mathcal{O}_F`$ in the algorithm's deterministic canonical integral basis `fixedIntegerRows` (whose ambient power-basis matrix depends only on `(M, J)`).

## License

Licensed under the [Apache License 2.0](../LICENSE).
