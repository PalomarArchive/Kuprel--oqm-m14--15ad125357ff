# M14 in Lean: the lower bound of the refined Bessis–Moussa–Villani conjecture

This repository is a complete Lean 4 proof of the lower bound of the refined Bessis–Moussa–Villani
conjecture, OQM M14 (the lower half of IQOQI Vienna problem 40). For positive definite `d×d` matrices
`A, B` and natural numbers `n, m`, the mean trace of the words with `n` letters `A` and `m` letters `B`
is at least `Tr exp(n log A + m log B)`. Equivalently, with `A = e^α` and `B = e^β` for Hermitian `α, β`,
the mean is at least `Tr e^{nα+mβ}`. Two formal statements are proved:

- **`OpenQuantumProblem40.refined_bmv.parts.lower`** (stated in [Challenge.lean](Challenge.lean), proved in
  [Solution.lean](Solution.lean)), the statement of Google DeepMind's formal-conjectures repository, copied
  verbatim;
- **`M14.wordMeanLower_holds : wordMeanLower`** ([Main.lean](M14/Main.lean)), the statement in the
  submitter's Lean library.

The proof uses Lean 4.37.1 and Mathlib v4.37.1, with Lean's module system. It contains no `sorry`, adds no axiom and uses no
`native_decide`. Both theorems depend only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`, and every module is replayed in the Lean kernel by `leanchecker`.

The theorem is not ours. It is the claimed solution that OQM lists for M14: the preprint of the GitHub
account Saturnboots ([commit 7c09313](https://github.com/Saturnboots/quantum-research-notes/blob/7c093134d02286a9259ee4ffac502f908efd7479/M14-refined-bmv/paper.pdf),
21 December 2026). The proof follows its architecture. What is new is the machine-checked proof, with
one ingredient replaced, as described below.

## The statements

**Google DeepMind's statement.** [Challenge.lean](Challenge.lean) restates the two definitions
`wordTraceSum`, `wordTraceAverage` and the theorem `refined_bmv.parts.lower` of
[FormalConjectures/OpenQuantumProblems/40.lean](https://github.com/google-deepmind/formal-conjectures/blob/b1c0814cc18e4a2e62cbec6ff1b278384a8806c2/FormalConjectures/OpenQuantumProblems/40.lean)
(commit b1c0814, the file that the OQM entry links, where the theorem is marked open), with the
theorem left as `sorry`. It imports only Mathlib. [Solution.lean](Solution.lean) restates the same
declarations and proves the theorem:

```lean
theorem refined_bmv.parts.lower :
    ∀ (d : ℕ) (A B : Matrix (Fin d) (Fin d) ℂ), A.PosDef → B.PosDef → ∀ n m : ℕ,
      (cfc Real.exp ((n : ℝ) • cfc Real.log A + (m : ℝ) • cfc Real.log B)).trace.re ≤
        (wordTraceAverage A B n m).re
```

Here `wordTraceAverage A B n m` is the sum of the traces of the words, written as maps
`Fin (n + m) → Bool` with exactly `n` values `true`, divided by `C(n+m, n)`. The import of that
repository's own utilities is replaced and the attributes, which need them, are removed; both files
list every change. Both keep the repository's Apache 2.0 notice. Lean checks the copied text against
Mathlib v4.37.1; at that commit formal-conjectures pins Lean and Mathlib v4.33.1. Comparator
(`lake comparator`) checks that the theorem of Solution.lean has the statement of Challenge.lean
and uses only the standard axioms. Solution.lean also proves
`refined_bmv.variants.golden_thompson`, the case `n = m = 1`.

**The statement of the submitter's library.** [Defs.lean](M14/Defs.lean) copies the statement without
change from the submitter's Lean library (`lean/math/UnsolvedTargets.lean` for `Mat`;
`lean/math/ViennaTargets.lean`, section 26, for the rest; the second file was written before this proof
and is not yet public):

```lean
abbrev Mat (ι : Type) := Matrix ι ι ℂ

/-- The mean trace of all words with `n` letters `A` and `m` letters `B`. -/
def wordMean {d : ℕ} (n m : ℕ) (A B : Mat (Fin d)) : ℝ :=
  (∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n,
    ((List.ofFn fun i => if i ∈ S then A else B).prod).trace.re) / ((n + m).choose n : ℝ)

/-- The lower half. Claimed. -/
def wordMeanLower : Prop :=
  ∀ (d n m : ℕ) (α β : Mat (Fin d)), α.IsHermitian → β.IsHermitian →
    (NormedSpace.exp ((n : ℂ) • α + (m : ℂ) • β)).trace.re ≤
      wordMean n m (NormedSpace.exp α) (NormedSpace.exp β)
```

A word is described by the set `S` of the positions that carry the letter `A`. Both statements allow
every `d`, `n` and `m`, including `0`; when `n = 0` or `m = 0` both sides are equal. The docstring
"Claimed." is the library's and is kept unchanged.

## Building

```sh
lake exe cache get
lake build
```

`lake build` builds every module, [Audit.lean](M14/Audit.lean) included, which prints the axioms of the
main theorems. `lake comparator` then compares Solution.lean with Challenge.lean, as configured in
[comparator.json](comparator.json); `lake comparator --paranoid` also runs the other kernels shipped
with Lean. [build.sh](build.sh) builds with plain `lean` and without Lake, with warnings treated as
errors (except the intended `sorry` of Challenge.lean), and then replays each module with
`leanchecker`. Its default paths are those of the machine where the proof was checked; set `LEAN` to a
Lean 4.37.1 binary, `PKG` to a directory of built Lake packages (Mathlib and its dependencies) and, if
needed, `EXTRA` to further `LEAN_PATH` entries. [output/audit.txt](output/audit.txt) is its output on
a fresh copy, followed by the output of `lake comparator --paranoid`.

The repository follows the layout of the [Palomar](https://palomar-registry.org) registry:
Challenge.lean, Solution.lean, comparator.json and [formalization.yaml](formalization.yaml), which
records the sources, the authorship and the AI use.

## How the proof goes

The architecture is that of the Saturnboots proof. A positive planar measure turns traces of functions
of `sA + tB` into a functional `T`. The test function `ψ(x) = x − 1 − log x` is split at its minimum,
the lower piece is monotone in `B`, and a threshold comparison and the gap formula give the evenly
spread inequality. The main change of route is that **the planar pinching measure of Dinh, Le and Vuong
is replaced by a different positive measure**, built from Jensen's formula. Its marginal identity and
its formula for all directions follow from Jensen's formula for polynomials, which Mathlib provides, by
real-variable arguments: the proof uses no contour integral, no argument principle and no continuity of
non-real eigenvalues. This brings smaller changes, described in steps 2–4 and 6. The functional uses
the Laplacian, the monotonicity of the lower piece is proved from its moments without the interval
formula, and the evenly spread inequality is proved only for `m ≤ n`; the case `m > n` of M14 is
obtained by exchanging `α` and `β`.

1. **A planar measure** ([Kappa](M14/Kappa.lean), [KapCau](M14/KapCau.lean), [Marginal](M14/Marginal.lean),
   [Vertical](M14/Vertical.lean), [Exists](M14/Exists.lean)). For Hermitian `A, B` put `Z = A + iB` and, for
   `z ∈ ℂ` with `M = Z − z`,
   ```
   κ(z) = (average over |u| = 1 of log |det(M + u M*)|) − log |det M|.
   ```
   By Jensen's formula `κ ≥ 0` wherever `det M ≠ 0` (`kap_nonneg`). The half-angle substitution
   `u = (1 + iy)/(1 − iy)` turns the circle average into an average of `log |det(A − a + y(B − b))|`
   against the Cauchy density in `y` (`kap_line`, with `z = a + ib`). Averaging that in `a` against a
   Cauchy density of width `η`, which integrates `log |a − w|` in closed form, and letting `η → ∞` gives
   the marginal identity
   ```
   ∫ κ(a + ib) da = π (Σ_i |β_i − b| − Σ_j |Im z_j − b|)        (integral_marginal),
   ```
   where `β_i` are the eigenvalues of `B` and `z_j` those of `Z`. Integrating by parts in `b` gives the
   formula for the vertical direction (`integral_vertical`). `κ` is invariant under the rotation
   `Z ↦ wZ`, `z ↦ wz` (`kap_smul`), and this gives every direction. For positive definite `A, B` the
   result is the structure `Planar A B` ([Struct.lean](M14/Struct.lean), built by `exists_planar`): the
   points `(Re z_j, Im z_j)`, the finite positive measure `μ = κ/2π · da db`, a box `[lo, hi]²` with
   `lo > 0` that carries both, and the wave formula
   ```
   Σ_j h(s Re z_j + t Im z_j) + (s² + t²) ∫ h''(sa + tb) dμ = Tr h(sA + tB)
   ```
   for `s, t ≥ 0` with `s + t > 0` and every `h` that is `C²` on `(0, ∞)`. In the planar pinching
   formula that the Saturnboots proof uses (Dinh, Le and Vuong, Theorem 3.1) the points are instead the
   pairs `(a_i, d_i)` of eigenvalues of `A` and of the pinching of `B`, and the factor is `t²`: there
   the functional uses `∂_b²`, here the Laplacian `∂_a² + ∂_b²`. We have not checked whether the measure
   `κ` appears in the literature.
2. **The functional** ([Monomial](M14/Monomial.lean), [Exact](M14/Exact.lean)). For a function `g`
   with Laplacian `l`, `P.T g l = Σ_j g(Re z_j, Im z_j) + ∫ l dμ`. Comparing coefficients of the
   polynomials in `s` gives `T(aⁿbᵐ) = wordMean n m A B` (`Planar.T_monomial`). For diagonal positive
   definite `A`, positive definite `B` and `C = A^{p/2} B A^{p/2}`, `T(ψ(aᵖb/r)) = Σ_i ψ(c_i/r)` over
   the eigenvalues `c_i` of `C` (`Planar.T_psi`); the real power `aᵖ` is handled by polynomial
   approximation of its second derivative.
3. **The lower piece is monotone in `B`** ([Raney](M14/Raney.lean), [Beta](M14/Beta.lean),
   [Moments](M14/Moments.lean), [Lower](M14/Lower.lean)). Write the lower piece `T(ψ₋(aᵖb/r))` as a
   function `F` of `v = r^{−m}`. Beta integrals and the wave formula in the directions `(t, 1)` give
   its moments,
   `∫ v^{k−1} F(v) dv = (n/(Nk)) · C(Nk, nk)/(mk + 1) · ∫ t^{nk−1} Tr (tA + B)^{−Nk} dt` with
   `N = n + m` (`Planar.moment_F`). The numbers `C(Nk, nk)/(mk + 1)` are the moments of a probability
   measure on a bounded interval, a product of Beta laws (`exists_raney`). The eigenvalues of `tA + B`
   do not decrease when `B` increases. Testing against polynomials that are nonnegative on the
   interval, then Weierstrass approximation and right continuity of `F`, give `F_{B₁} ≥ F_{B₂}` for
   `B₁ ⪯ B₂` (`lower_mono`). The interval formula of the Saturnboots preprint is not used; its content
   enters through these moments.
4. **Threshold comparison and the gap formula** ([Gap](M14/Gap.lean)), as in the Saturnboots preprint.
   They prove the evenly spread inequality `Tr (A^{p/2} B A^{p/2})^m ≤ wordMean n m A B` for diagonal
   positive definite `A`, positive definite `B` and `1 ≤ m ≤ n` (`evenly_spread`). The Laplacian of
   `ψ(aᵖb/r)` is nonnegative only for `p = n/m ≥ 1`; this is why the theorem assumes `m ≤ n`.
5. **Araki–Lieb–Thirring and Lie–Trotter** ([Trotter](M14/Trotter.lean)). Schur triangularization,
   proved by induction on the dimension, gives `Re Tr W^{2k} ≤ Tr (W*W)^k` and hence the doubling step
   `Tr (e^{H/2k} e^{J/2k})^{2k} ≤ Tr (e^{H/k} e^{J/k})^k`. With the Lie–Trotter product formula this
   gives `Tr e^{H+J} ≤ Tr (e^{H/m} e^{J/m})^m` (`trotter_le`).
6. **Assembly** ([Main](M14/Main.lean)). Diagonalize `α` by a unitary; the word mean is invariant under
   unitary conjugation. If `m > n`, exchange the roles of `α` and `β`, using
   `wordMean n m A B = wordMean m n B A`. Then steps 4 and 5 give
   `Tr e^{nα+mβ} ≤ Tr (e^{nα/m} e^β)^m ≤ wordMean n m (e^α) (e^β)`.
7. **Google DeepMind's statement** ([FC40A](M14/FC40A.lean), [Solution](Solution.lean)). For positive
   definite `A`, the matrix `cfc Real.log A` is Hermitian with exponential `A`; for Hermitian `H`,
   `cfc Real.exp H` is the matrix exponential of `H`; and the real part of `wordTraceAverage` equals
   `wordMean`, by the bijection between words and the sets of positions of the letter `A`. So
   `refined_bmv.parts.lower` follows from `wordMeanLower_holds`.

## Files

| Module | Lines | Content |
|---|---|---|
| [Defs](M14/Defs.lean) | 31 | the statement of the submitter's library |
| [Struct](M14/Struct.lean) | 62 | the structure `Planar A B` and the functional `Planar.T` |
| [Test](M14/Test.lean) | 56 | `ψ`, its Laplacian and the two pieces at the cut |
| [Spec](M14/Spec.lean) | 278 | eigenvalues of Hermitian matrices: Weyl's inequality, continuity, sums over the spectrum |
| [HalfA](M14/HalfA.lean), [Half](M14/Half.lean) | 519 | the half-angle substitution and Cauchy averages of `log \|a − w\|` |
| [Kappa](M14/Kappa.lean) | 316 | the Jensen defect `κ`: sign, rotation invariance, line formula |
| [KapCau](M14/KapCau.lean) | 228 | the Cauchy average of `κ` along a horizontal line |
| [MarginalA](M14/MarginalA.lean), [Marginal](M14/Marginal.lean) | 466 | the marginal identity |
| [VerticalA](M14/VerticalA.lean), [VerticalB](M14/VerticalB.lean), [Vertical](M14/Vertical.lean) | 343 | support of `κ`, integrability over the plane, the vertical wave formula |
| [Exists](M14/Exists.lean) | 206 | the measure and the formula for all directions: `exists_planar` |
| [Words](M14/Words.lean), [Monomial](M14/Monomial.lean) | 411 | sums of words, `T(aⁿbᵐ) = wordMean` |
| [ExactA](M14/ExactA.lean), [Exact](M14/Exact.lean) | 409 | `T(ψ(aᵖb/r)) = Σ ψ(c_i/r)` |
| [Raney](M14/Raney.lean) | 248 | a probability measure with the moments `C(Nk, nk)/(mk + 1)` |
| [BetaA](M14/BetaA.lean), [Beta](M14/Beta.lean) | 569 | one-variable integrals |
| [MomentsA](M14/MomentsA.lean), [MomentsB](M14/MomentsB.lean), [Moments](M14/Moments.lean) | 353 | the moments of the lower piece |
| [LowerA](M14/LowerA.lean), [LowerB](M14/LowerB.lean), [Lower](M14/Lower.lean) | 384 | the lower piece is monotone in `B` |
| [GapA](M14/GapA.lean), [GapB](M14/GapB.lean), [Gap](M14/Gap.lean) | 431 | threshold comparison, gap formula, the evenly spread inequality |
| [TrotterA](M14/TrotterA.lean), [TrotterB](M14/TrotterB.lean), [Trotter](M14/Trotter.lean) | 414 | Schur form, Araki–Lieb–Thirring doubling, Lie–Trotter |
| [Main](M14/Main.lean) | 168 | assembly: `wordMeanLower_holds` |
| [FC40A](M14/FC40A.lean) | 110 | the bridge to Google DeepMind's statement |
| [Challenge](Challenge.lean) | 76 | Google DeepMind's statement, with `sorry` |
| [Solution](Solution.lean) | 110 | Google DeepMind's statement, proved: `refined_bmv.parts.lower` |
| [Audit](M14/Audit.lean) | 12 | prints the axioms of the main theorems |

## What this does and does not show

- Lean checks the proofs of the statements in [Challenge.lean](Challenge.lean) and [Defs.lean](M14/Defs.lean).
  Whether they say what OQM M14 asks is a matter of reading them. The first is copied verbatim from
  Google DeepMind's formal-conjectures repository, the second from the submitter's library.
- The evenly spread inequality, formulated by Hägele, is proved only in the form needed here: `A`
  diagonal and positive definite, `B` positive definite, `1 ≤ m ≤ n`. Non-diagonal `A`, the case
  `m > n`, the positive semidefinite case and the equality cases are not formalized.
- The interval formula, the equality cases and the two-sided commutator bounds of the Saturnboots
  preprint are not formalized.
- The planar pinching formula of Dinh, Le and Vuong is not formalized; the Lean proof does not need it.

## Credits

The mathematics follows the proof of the GitHub account Saturnboots (commit 7c09313, 21 December 2026):
the functional `T` beyond polynomials, the choice of `ψ` and its split, the Raney variable and the
monotone lower piece, the threshold comparison and the gap formula. D. Hägele posed the problem (Vienna
problem 40, communicated by R. F. Werner) and formulated the evenly spread inequality and its reduction
by Araki–Lieb–Thirring ([arXiv:2611.00129](https://arxiv.org/abs/2611.00129)). Dinh, Le and Vuong
([arXiv:2610.31851](https://arxiv.org/abs/2610.31851)) built the planar pinching measure that the
Saturnboots proof uses; the Lean proof replaces it, as described above. The statement in
[Challenge.lean](Challenge.lean) and [Solution.lean](Solution.lean) is by The Formal Conjectures Authors
(Google DeepMind), under the Apache License 2.0. The word-sum recursion in [Words.lean](M14/Words.lean) follows the submitter's earlier Lean
package for the upper half of the problem.

**AI use.** Claude (Anthropic) wrote the Lean code on 24 December 2026: a plan with fixed module
statements, then one agent per module, then integration and the checks, and finally the port from
Lean 4.33.0 to Lean 4.37.1 with the module system. Claude chose the replacement
measure during this work; we have not checked whether it is known. No human has read the Lean code. We
claim no priority for the theorem.

## License

[Apache License 2.0](LICENSE). The definitions and statements copied from Google DeepMind's
formal-conjectures repository carry their original notice.
