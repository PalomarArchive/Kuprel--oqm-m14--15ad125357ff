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
-- Changes from the original file (`FormalConjectures/OpenQuantumProblems/40.lean` of
-- google-deepmind/formal-conjectures at commit b1c0814cc18e4a2e62cbec6ff1b278384a8806c2): the
-- import `FormalConjecturesUtil` is replaced by `M14.FC40A`, and all attributes (`category`, `AMS`,
-- `formal_proof`) are removed, because they need `FormalConjecturesUtil`; the module docstring is
-- replaced; `wordTraceSum_zero_zero` and `refined_bmv.parts.upper` are left out; the docstring of
-- `wordTraceAverage_one_one` is wrapped to fit in 100 columns; `refined_bmv.parts.lower` and
-- `refined_bmv.variants.golden_thompson`, left unproved in the original, are proved here.
-- Otherwise the definitions and statements are unchanged.

module

public import M14.FC40A

/-!
# Solution: Open Quantum Problem 40, the lower bound of the refined BMV conjecture

The definitions and the statement of `refined_bmv.parts.lower` are those of `Challenge.lean`, copied
from Google DeepMind's formal-conjectures file for Open Quantum Problem 40. The proof reduces the
theorem to `M14.wordMeanLower_holds` (in `M14/Main.lean`) with the helper lemmas of `M14.FC40A`:
for positive definite `A`, `cfc Real.log A` is Hermitian with exponential `A`; for Hermitian `H`,
`cfc Real.exp H` is the matrix exponential of `H`; and the real part of `wordTraceAverage` is the
word mean `M14.wordMean` of the library. As corollaries we also get `wordTraceAverage_one_one`
(with its original proof) and the Golden–Thompson case `refined_bmv.variants.golden_thompson`
[Go65, Th65].

*References:*
- [Go65] S. Golden, *Lower bounds for the Helmholtz function*, Phys. Rev. 137, B1127–B1128 (1965).
- [Th65] C. J. Thompson, *Inequality with applications in statistical mechanics*,
  J. Math. Phys. 6, 1812–1813 (1965).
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

/-- $p_{11}(A, B) = \operatorname{tr}(AB)$, since
$\operatorname{tr}(BA) = \operatorname{tr}(AB)$. -/
theorem wordTraceAverage_one_one (A B : Matrix (Fin d) (Fin d) ℂ) :
    wordTraceAverage A B 1 1 = (A * B).trace := by
  have h : Finset.univ.filter (fun w : Fin (1 + 1) → Bool =>
      (Finset.univ.filter (w · = true)).card = 1) = {![true, false], ![false, true]} := by
    decide
  rw [wordTraceAverage, wordTraceSum, h, Finset.sum_pair (by decide)]
  simp [Matrix.trace_mul_comm B A]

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
  intro d A B hA hB n m
  rw [M14.fc_cfc_exp_lin (M14.fc_log_herm A) (M14.fc_log_herm B), wordTraceAverage,
    wordTraceSum, M14.fc_word_mean]
  have key := M14.wordMeanLower_holds d n m _ _ (M14.fc_log_herm A) (M14.fc_log_herm B)
  rwa [M14.fc_exp_log hA, M14.fc_exp_log hB] at key

/--
The case $n = m = 1$ of the lower bound is the Golden–Thompson inequality
$\operatorname{tr} \exp(\log A + \log B) \le \operatorname{tr}(AB)$ [Go65, Th65].
-/
theorem refined_bmv.variants.golden_thompson :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef →
      (cfc Real.exp (cfc Real.log A + cfc Real.log B)).trace.re ≤ (A * B).trace.re := by
  intro d A B hA hB
  have h := refined_bmv.parts.lower d A B hA hB 1 1
  rw [wordTraceAverage_one_one] at h
  simpa using h

end OpenQuantumProblem40

end
