# The L¹ Poincaré constant of the Hamming cube, in Lean

This repository is a Lean 4 and Mathlib proof that for every dimension `n` and every function
`f : {−1, 1}ⁿ → ℝ`,

    E|f − Ef| ≤ √(π/2) · E|∇f|,

and that every constant for which the inequality holds in all dimensions at once is at least `√(π/2)`. Here `E` is the uniform
average over the cube, `D_j f(x) = (f(x) − f(x⁽ʲ⁾))/2` (where `x⁽ʲ⁾` is `x` with its `j`-th coordinate changed),
and `|∇f|` is the Euclidean length of `(D_1 f, …, D_n f)`. This result is Theorem 1.1 of the paper
*The L¹ Poincaré constant of the Hamming cube*, version 4 ([doi:10.5281/zenodo.24644680](https://doi.org/10.5281/zenodo.24644680);
concept DOI of all versions [10.5281/zenodo.23524863](https://doi.org/10.5281/zenodo.23524863), whose first version is the
earlier paper on the bound `71/50`), without the paper's explicit constants `c_n`
for fixed `n`.

Ben Efraim and Lust-Piquard proved the inequality with the constant `π/2` (`π/4` in their normalization, without the
factor 1/2); Ivanisvili, Li, van Handel and Volberg
proved that the best constant is smaller than `π/2` and asked whether it equals `√(π/2)`; Ivanisvili and Stone proved
the bound `π/2 − 1.3 · 10⁻⁴`. By the central limit theorem the inequality passes to Gauss space, where `√(π/2)` is
sharp, so no constant below `√(π/2)` works in all dimensions. The paper proves that `√(π/2)` works.

Both Lean theorems are unconditional, and their proofs are checked by Lean's kernel with only Lean's three standard
axioms. The paper is a preprint and has not been peer reviewed. The Lean proofs were written with the help of
generative AI tools (publicly available models); the author is responsible for the statements in `Challenge.lean`
and for their correspondence with the paper.

## Main statements

`Challenge.lean` states the result with `sorry`; `Solution.lean` imports the proofs, and `comparator.json` lists
the two compared theorems.

### Definitions

The six definitions that the statements use are copied verbatim (with their docstrings) in `Challenge.lean` from
`Poincare11a/Defs.lean`, namespace `Poincare11a`. Below, docstrings and the `variable {n : ℕ}` line are omitted, and a
comment replaces the docstring of `Cube`:

```lean
abbrev Cube (n : ℕ) := Fin n → Bool                      -- true ↦ +1, false ↦ -1
def flip (j : Fin n) (x : Cube n) : Cube n := Function.update x j (!x j)
noncomputable def avg (g : Cube n → ℝ) : ℝ := (∑ x, g x) / 2 ^ n
noncomputable def D (f : Cube n → ℝ) (j : Fin n) (x : Cube n) : ℝ := (f x - f (flip j x)) / 2
noncomputable def gradNorm (f : Cube n → ℝ) (x : Cube n) : ℝ := Real.sqrt (∑ j, D f j x ^ 2)
noncomputable def C11a : ℝ :=
  sInf {C : ℝ | ∀ (m : ℕ) (f : Cube m → ℝ), avg (fun x => |f x - avg f|) ≤ C * avg (gradNorm f)}
```

### The theorems

| statement | Lean (namespace `Poincare11b`) | file |
|---|---|---|
| the inequality with the constant `√(π/2)`, for every `n` and `f` | `poincare_L1_sharp (n : ℕ) (f : Cube n → ℝ) : avg (fun x => \|f x - avg f\|) ≤ Real.sqrt (Real.pi / 2) * avg (gradNorm f)` | `Poincare11b/Main.lean` |
| the best constant | `C11a_eq : C11a = Real.sqrt (Real.pi / 2)` | `Poincare11b/LB3.lean` |

`C11a` is the infimum (`sInf`) of the set of constants for which the inequality holds in all dimensions. In Mathlib
the infimum is `0` for a set of reals that is empty or not bounded below. Since `√(π/2) ≠ 0`, `C11a_eq` also shows
that the set of constants is nonempty and bounded below, so that every constant that works in all dimensions is at least
`√(π/2)`; with `poincare_L1_sharp`, the infimum is attained. The statements allow `n = 0`, where the cube is a single
point and both sides are `0`; the paper takes `n ≥ 1`, and the case `n = 0` does not change the set of constants.
The encoding of `±1` by `Bool` does not affect the statements, since no definition used by the statements depends on
which value stands for `+1`.

### Not formalized

In particular: Theorem 4.1 of the paper (the comparison `J(λ) ≤ J(|λ_1|, …, |λ_n|)`, which the formal proof does not
need), Theorem 3.6 and its corollaries, the constants `c_n`, the second inequality of Theorem 2.2, Theorem 6.1 beyond
its frequency form, the transfer of Section 5 for derivatives `g′` that are only uniformly continuous (the formal
proof assumes `g′` Lipschitz), the strict inequalities in Lemmas 4.5 and 4.6, Appendix A, and the remarks other than
the value `J(e_1) = 1` in Remark 2.3(i) (`Poincare11a.J_e1`, in `Poincare11a/KLe.lean`).

## Proof outline

The formal proof follows Sections 2 and 4 to 6 of the paper; the module docstrings give the details. Some docstrings
and names use the numbering of the paper's first version, `doi:10.5281/zenodo.23524864` (for example "Theorem 4.2" for
the bound `K ≤ 71/50` in `Poincare11a/KLe.lean`), and the names `TheoremB`, `hB` and `hPFA` refer to steps 3 and 4
below. Write
`J(λ) = ∫_0^{π/2} E|∑_j λ_j ξ_j^{(p(θ))}| dθ`, with `p(θ) = (1 + sin θ)/2` and independent standardized biased signs
`ξ_j^{(p)}`; `C_v(λ) = ∫_0^1 E(1 − cos(v S_q)) dq/(q(1 − q))`, with `S_q = ∑_j λ_j (η_j − q)` for independent
Bernoulli(`q`) variables `η_j`; and `C_G(r) = ∫_0^1 (1 − exp(−r² q(1 − q)/2)) dq/(q(1 − q))`.

1. **Reduction** (`Poincare11a/Reduction.lean`, `Poincare11b/Assemble.lean`): `E|f − Ef| ≤ E_y[|∇f(y)| J(∇f(y)/|∇f(y)|)]`,
   with the term `0` where `∇f(y) = 0` (the first inequality of Theorem 2.2, in this normalized form), so that a bound `J(λ) ≤ c` for unit vectors `λ` gives the inequality with
   the constant `c`.
2. **Frequency representation** (`Poincare11b/Freq.lean`): `J(λ) = (1/π) ∫_0^∞ v⁻² C_v(λ) dv` (equation (4.5)),
   from `|x| = (2/π) ∫_0^∞ (1 − cos vx) v⁻² dv`.
3. **Absolute values** (`Poincare11b/TheoremB.lean`): `C_v(λ) ≤ C_v(|λ_1|, …, |λ_n|)` for every frequency `v > 0`
   (Corollary 4.7), from sine series with nonnegative coefficients (`Poincare11b/SSL.lean` and the modules it imports).
4. **Gaussian comparison** (`Poincare11b/PFA1.lean`–`PFA3.lean`): `C_v(λ) ≤ C_G(v‖λ‖)` for every `v > 0` and every `λ`
   with nonnegative coordinates (the frequency form of Theorem 6.1), where `‖λ‖` is the Euclidean norm.
5. **Gaussian frequency integral** (`Poincare11b/Gauss.lean`): `∫_0^∞ v⁻² C_G(vρ) dv = π √(π/2) ρ` for `ρ ≥ 0`
   (Lemma 6.6). Steps 2–5 give `J(λ) ≤ √(π/2) ‖λ‖` (Corollary 6.7) and, with step 1, `poincare_L1_sharp`.
6. **Lower bound** (`Poincare11b/LB1.lean`–`LB3.lean`, Section 5 of the paper): for a valid constant `C`, the test
   functions `f_n(x) = g((x_1 + ⋯ + x_n)/√n)` and the central limit theorem on the cube give
   `E|g(Z) − E g(Z)| ≤ C E|g′(Z)|` for a standard Gaussian `Z` and every bounded continuous `g` with a bounded,
   continuous, Lipschitz derivative; the central limit theorem on the cube is derived from Lévy's continuity theorem in
   Mathlib. Integrals of tent functions as `g` then give `√(π/2) ≤ C` for every valid constant `C`, hence
   `√(π/2) ≤ C11a`, since the set of valid constants is nonempty by `poincare_L1_sharp`; with the upper bound this is
   `C11a_eq`.

### Differences from the paper's text

The formal proof is arranged differently from the text in seven places. Here
`f_c(q) = (1 − q)e^{icq} + q e^{−ic(1−q)}` for `q ∈ [0, 1]`, `F_θ = ∏_j f_{θ_j}`, and `κ_c(k) = (2 − 2 cos c)/(c − 2πk)²` are
the Fourier coefficients of `f_c` on `[0, 1]` (for `c ∉ 2πℤ`, and by continuity otherwise).

1. **Positive skew.** Instead of the continuous mixture of discrete Laplace laws, `κ_c = shift_m s₀ + shift_{m+1} s₁`
   with explicit symmetric unimodal sequences `s₀, s₁` given by telescoping series and `shift_m` the shift of a
   sequence by `m` (`kap_decomp`). The convolution of
   two symmetric unimodal sequences is symmetric unimodal by a direct pairing argument (`SU_conv`).
2. **Fourier inversion** of `f_c` is Mathlib's theorem for continuous functions on the circle with summable
   coefficients (`fc_hasSum`).
3. **Corollary 4.7.** The double series is used as two iterated sums, dominated by the constants coming from
   `|sin 2πlq|/(q(1−q)) ≤ 4π|l|` and `|Im F_θ(q)| ≤ 2|θ|₁ q(1−q)`; no logarithmic moment bound is needed.
4. **The constant π/2** in the formula for `|x|` comes from `1/v² = ∫_0^∞ t e^{−tv} dt`, Tonelli and `arctan`.
5. **Lower bound.** Instead of the family `2Φ(s/ε) − 1`, the test functions are the integrals of tent functions, for
   which only the bounds `E|g_ε'(Z)| ≤ 2φ(0)` and `E|g_ε(Z) − c| ≥ 1 − εφ(0)` for every real `c` are needed. The transfer from the cube
   to the Gaussian measure assumes that `g'` is Lipschitz, a property that holds for these functions.
6. **Frequency inequality for nonnegative vectors.** It is proved by induction on the number of coordinates: all
   coordinates decrease together until the smallest one reaches 0, and then this coordinate is removed.
7. **Formula for J and the Gaussian factor.** The frequency formula for `J` is derived directly from the definition
   of `J`, by the substitution `q = (1 + sin θ)/2` and the symmetry `q ↔ 1 − q`; the lemma on the Gaussian factor
   is computed through `(1 − e^{−kc})/k = ∫_0^c e^{−ku} du` and the Gaussian integral.

## Trust base

Lean's kernel, Lean 4 `v4.35.0-rc3` and Mathlib at commit `c55e6e786f49471c72fbddbec5415808896aec1e` (see
`lean-toolchain` and `lake-manifest.json`). The only `sorry` terms are the proofs of the two theorems in `Challenge.lean`, and no
source file declares an `axiom` or uses `native_decide` or `implemented_by` outside comments. `Axioms.lean` prints the axioms of the main
theorems.

## Building

```sh
lake exe cache get     # Mathlib's prebuilt files
lake build             # about 45 seconds on 16 cores once Mathlib is in place
lake env lean Axioms.lean
```

Each of the seven theorems named in `Axioms.lean` depends on `propext`, `Classical.choice` and `Quot.sound` only.

## Comparator

`lake comparator` (in its sandbox, with `comparator.json`) builds and exports `Challenge` and `Solution`, checks
that the statements and the definitions they use are identical and that only the permitted axioms occur, and
replays the Solution export through nanoda and Lean's kernel. On the build machine (16 cores) `lake comparator` printed
"Your solution is okay!" after about 2 minutes. With `--paranoid` it also ran lean4lean, con-leche, con-ron and
Lean's paranoid kernel, and every checker accepted the export (about 6 minutes).

## Negative controls

`lake comparator` rejects a Solution in which the proof of `C11a_eq` is replaced by `sorry`
("Illegal axiom detected: 'sorryAx'"), and a Challenge in which `C11a_eq` states `√(π/3)` instead of `√(π/2)`
("Challenge and solution theorem statement do not match: 'Poincare11b.C11a_eq'"), and a Challenge in which the copy of
`gradNorm` uses fourth powers instead of squares ("Const does not match between challenge and target
'Poincare11a.gradNorm'").

## Provenance

This is the Lean project in the directory `lean/sharp` of
[tejasvi/hamming-cube-poincare](https://github.com/tejasvi/hamming-cube-poincare/tree/3acfd50db9c0bde9f3f80f08f254236f07416782),
tag `v3`, commit `3acfd50db9c0bde9f3f80f08f254236f07416782`. The paper cites that repository under its former name
`hamming-cube-poincare-v2` (GitHub redirects that name), together with the repository's Zenodo archive
[doi:10.5281/zenodo.23715901](https://doi.org/10.5281/zenodo.23715901). For the registry the project was ported to
Lean's module system: each source file has a `module` header after its leading comment, imports modules with
`public import` and opens an `@[expose] public section`; nothing else in the proofs changed. `Challenge.lean`,
`Solution.lean`, `comparator.json`, `formalization.yaml` and this README are new. The modules in `Poincare11a/` are
ported copies of modules of the author's earlier Lean project for the bound `71/50` (directory `lean` of the same
repository, outside `lean/sharp`); they provide the definitions and the reduction.

## Citation and licence

Please cite the paper: T. S. Tomar, *The L¹ Poincaré constant of the Hamming cube*, Zenodo,
[doi:10.5281/zenodo.23524863](https://doi.org/10.5281/zenodo.23524863). The code is licensed under the Apache
License 2.0 (`LICENSE`).
