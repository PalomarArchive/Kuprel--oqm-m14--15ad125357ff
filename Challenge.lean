/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# Challenge: Open Quantum Problem 40, the lower bound of the refined BMV conjecture

The declarations below are copied from `FormalConjectures/OpenQuantumProblems/40.lean` of Google
DeepMind's formal-conjectures repository at commit `b1c0814cc18e4a2e62cbec6ff1b278384a8806c2`
(unchanged on its `main` branch on 24 December 2026). Changes: the import `FormalConjecturesUtil` is
replaced by `Mathlib`; the attribute `@[category research open, question, AMS 15 47 81]` of
`refined_bmv.parts.lower` is removed; the module docstring is replaced by this one; and the test
lemmas `wordTraceSum_zero_zero` and `wordTraceAverage_one_one`, the theorems
`refined_bmv.parts.upper` and `refined_bmv.variants.golden_thompson` are left out. The definitions,
the statement and the docstrings are otherwise unchanged.

For positive definite `d × d` complex matrices `A, B` and natural numbers `n, m`, the theorem says
that the average trace of the words with `n` letters `A` and `m` letters `B` is at least
`tr exp(n log A + m log B)`, with `exp` and `log` taken by the continuous functional calculus.
The `sorry` marks the statement to be proved; it is not a proof.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem40

variable {d : ℕ}

/-- The sum of $\operatorname{tr} W$ over all words $W$ with $n$ letters $A$ and $m$ letters $B$.
A word is a map `w : Fin (n + m) → Bool` with exactly $n$ values `true`, where `true` stands for
$A$. This sum is the coefficient of $t^n s^m$ in $\operatorname{tr}(tA + sB)^{n+m}$. -/
noncomputable def wordTraceSum (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℂ :=
  ∑ w ∈ Finset.univ.filter
      (fun w : Fin (n + m) → Bool => (Finset.univ.filter (w · = true)).card = n),
    (List.ofFn fun i => if w i then A else B).prod.trace

/-- The average $p_{nm}(A, B)$ of $\operatorname{tr} W$ over all $\binom{n+m}{n}$ words $W$ with
$n$ letters $A$ and $m$ letters $B$. -/
noncomputable def wordTraceAverage (A B : Matrix (Fin d) (Fin d) ℂ) (n m : ℕ) : ℂ :=
  wordTraceSum A B n m / (n + m).choose n

/--
**Open Quantum Problem 40, lower bound.** Is
$p_{nm}(A, B) \ge \operatorname{tr} \exp(n \log A + m \log B)$ for all positive definite $A, B$
and $n, m \ge 0$?

The problem page states the conjecture for positive semidefinite matrices. We take $A, B$ positive
definite, so that $\log A$ and $\log B$ are defined. Both sides are real, so we compare real parts.
-/
theorem refined_bmv.parts.lower :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef → ∀ n m : ℕ,
      (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
        (wordTraceAverage A B n m).re := by
  sorry

end OpenQuantumProblem40

end
