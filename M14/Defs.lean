module

public import Mathlib

/-!
# The statement of OQM M14 (lower half of the refined Bessis–Moussa–Villani conjecture)

The definitions `Mat`, `wordMean` and `wordMeanLower` are copied without change from the quantum
library (`lean/math/UnsolvedTargets.lean` and section 26 of `lean/math/ViennaTargets.lean`).
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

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

end M14
