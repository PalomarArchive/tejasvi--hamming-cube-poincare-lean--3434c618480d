module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The L¹ Poincaré constant of the Hamming cube: the statements

For every dimension `n` and every function `f : {-1,1}^n → ℝ`,

    E|f − Ef| ≤ √(π/2) · E|∇f|,

where `E` is the uniform average over the cube, `D_j f(x) = (f(x) − f(x^(j)))/2` with `x^(j)` the point `x`
with its `j`-th coordinate changed, and `|∇f|` is the Euclidean length of `(D_1 f, …, D_n f)`
(`Poincare11b.poincare_L1_sharp`). The constant is optimal: the infimum of the constants that work in every
dimension, `Poincare11a.C11a`, equals `√(π/2)` (`Poincare11b.C11a_eq`), and by `poincare_L1_sharp` it is attained.

The six definitions used by the statements are copied verbatim from `Poincare11a/Defs.lean`; Comparator checks that
the copies are identical to the definitions that the proofs use. `Solution.lean` imports the proofs, and `comparator.json` lists the compared
theorems.

The cube `{-1,1}^n` is encoded as `Fin n → Bool`, with `true` for `+1` and `false` for `−1`. `C11a` is the infimum
(`sInf`) of the set of constants `C` for which the inequality holds in every dimension. In Mathlib the infimum of a
real set that is empty or not bounded below is `0`; since `√(π/2) ≠ 0`, `C11a_eq` also shows that the set is
nonempty and bounded below, so that `C11a` is a genuine infimum and no constant below `√(π/2)` works in every
dimension.
-/

@[expose] public section

namespace Poincare11a

open scoped BigOperators

/-- The Hamming cube `{-1,1}^n`, coordinates encoded as `Bool` (`true` ↦ +1, `false` ↦ -1). -/
abbrev Cube (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- `x^(j)`: the point `x` with coordinate `j` changed. -/
def flip (j : Fin n) (x : Cube n) : Cube n := Function.update x j (!x j)

/-- Uniform average `E g = 2^{-n} ∑_x g(x)` over the cube. -/
noncomputable def avg (g : Cube n → ℝ) : ℝ := (∑ x, g x) / 2 ^ n

/-- Discrete partial derivative `D_j f(x) = (f(x) - f(x^(j)))/2`. -/
noncomputable def D (f : Cube n → ℝ) (j : Fin n) (x : Cube n) : ℝ := (f x - f (flip j x)) / 2

/-- Length of the discrete gradient `|∇f|(x) = (∑_j D_j f(x)^2)^{1/2}`. -/
noncomputable def gradNorm (f : Cube n → ℝ) (x : Cube n) : ℝ := Real.sqrt (∑ j, D f j x ^ 2)

/-- The L¹ Poincaré constant: the infimum of the constants `C` with `E|f - Ef| ≤ C E|∇f|` for all `n` and `f`. -/
noncomputable def C11a : ℝ :=
  sInf {C : ℝ | ∀ (m : ℕ) (f : Cube m → ℝ), avg (fun x => |f x - avg f|) ≤ C * avg (gradNorm f)}

end Poincare11a

namespace Poincare11b

open Poincare11a

/-- The sharp L¹ Poincaré inequality on the Hamming cube: `E|f − Ef| ≤ √(π/2) E|∇f|` for every `n` and every
`f : {-1,1}^n → ℝ`. -/
theorem poincare_L1_sharp (n : ℕ) (f : Cube n → ℝ) :
    avg (fun x => |f x - avg f|) ≤ Real.sqrt (Real.pi / 2) * avg (gradNorm f) := by
  sorry

/-- The best constant: the L¹ Poincaré constant of the Hamming cube is `√(π/2)`. -/
theorem C11a_eq : C11a = Real.sqrt (Real.pi / 2) := by
  sorry

end Poincare11b
