# Lean

A collection of machine-checked Lean 4 formalizations accompanying research papers by Jaehyung Kim (Stanford University).

Each paper lives in its own self-contained subdirectory with a pinned Lean toolchain, Lake manifest, axiom-audit scripts, and detailed documentation.

## Projects

1. **[`smooth-cyclotomic-rlwe/`](smooth-cyclotomic-rlwe/)** — *Quasi-polynomial Quantum Attack on RLWE over Subfields of Smooth-Degree Cyclotomic Fields*  
   End-to-end Lean 4.34.1 formalization of the exact canonical $\mathcal{O}_F$-module filtration over arbitrary cyclotomic subfields (Theorem 2), the certified two-filtration recovery pipeline with soundness and liveness/completeness (Theorem 3, Remark 1), scalar module isolation and public-determinant concentration (Lemmas 19–20), and both the one-filtration and certified two-filtration scalar Ring-LWE recovery theorems (Theorem 1, Corollaries 1–3, plus intrinsic-degree strengthenings).  
   See [`smooth-cyclotomic-rlwe/README.md`](smooth-cyclotomic-rlwe/README.md) for the full theorem mapping, trusted-definition audit guide, and build/verification instructions.

2. **[`subexponential-cyclotomic-rlwe/`](subexponential-cyclotomic-rlwe/)** — *A Subexponential Quantum Attack on RLWE over Arbitrary Cyclotomic Fields*  
   End-to-end Lean 4.34.1 formalization removing the degree-smoothness restriction: covers the main two-sample scalar Ring-LWE recovery theorem across all three modulus regimes with subexponential worst-case running time and separate quasi-polynomial simultaneous qubit bounds (Theorem 1), exact canonical $\mathcal{O}_F$-module filtration at fixed rank (Theorem 2), the promised-form recursion and complete plane oracle (Theorem 3, Propositions 1–2), mean-square coefficient bounds and specified integral basis construction (Lemma 1), and the sharp random graph-lattice separation estimate (Lemma 12).  
   See [`subexponential-cyclotomic-rlwe/README.md`](subexponential-cyclotomic-rlwe/README.md) for the full theorem mapping, trusted-definition audit guide, and build/verification instructions.

## Conventions

- Every project directory is an independent Lake package that builds from public, commit-pinned dependencies.
- All verified main theorems are checked with `-DautoImplicit=false -DwarningAsError=true`, have zero `sorry`s, depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`, and replay cleanly through `leanchecker`.

## License

Licensed under the [Apache License 2.0](LICENSE).
