module

public import M14.Main

/-!
# Helper lemmas for the formal-conjectures form of OQM M14

The formal-conjectures statement uses `cfc Real.exp` and `cfc Real.log` of positive definite
matrices, and sums over Bool words. Here we relate these to `NormedSpace.exp`, Hermitian
logarithms and `wordMean`, so that `wordMeanLower_holds` applies. We compute every `cfc` through
the spectral theorem (`Matrix.IsHermitian.cfc_eq`).
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The exponential of `U D U*`, with `U` unitary and `D` real diagonal, is `U (exp D) U*`. -/
theorem fc_exp_conj_diag (U : unitary (Mat (Fin d))) (f : Fin d → ℝ) :
    NormedSpace.exp (Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ f))) =
      Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ (Real.exp ∘ f))) := by
  have hinv : (U : Mat (Fin d))⁻¹ = star (U : Mat (Fin d)) :=
    Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self U)
  have hunit : IsUnit (U : Mat (Fin d)) := ⟨Unitary.toUnits U, rfl⟩
  rw [Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply, ← hinv,
    Matrix.exp_conj _ _ hunit, Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.coe_exp, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    ← Complex.exp_eq_exp_ℂ]
  exact (Complex.ofReal_exp (f i)).symm

/-- For a Hermitian matrix, the `cfc` exponential is the power series exponential. -/
theorem fc_cfc_exp {H : Mat (Fin d)} (hH : H.IsHermitian) :
    cfc Real.exp H = NormedSpace.exp H := by
  rw [hH.cfc_eq, IsHermitian.cfc]
  conv_rhs => rw [hH.spectral_theorem]
  rw [fc_exp_conj_diag]

/-- The `cfc` logarithm of any matrix is Hermitian. -/
theorem fc_log_herm (A : Mat (Fin d)) : (cfc Real.log A).IsHermitian :=
  Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log A)

/-- For a positive definite matrix, the exponential of its `cfc` logarithm is the matrix. -/
theorem fc_exp_log {A : Mat (Fin d)} (hA : A.PosDef) :
    NormedSpace.exp (cfc Real.log A) = A := by
  rw [hA.isHermitian.cfc_eq, IsHermitian.cfc, fc_exp_conj_diag]
  have h : Real.exp ∘ Real.log ∘ hA.isHermitian.eigenvalues = hA.isHermitian.eigenvalues :=
    funext fun i => Real.exp_log (hA.eigenvalues_pos i)
  rw [h]
  exact hA.isHermitian.spectral_theorem.symm

/-- A real natural-number multiple equals the complex one. -/
theorem fc_real_smul (n : ℕ) (X : Mat (Fin d)) : (n : ℝ) • X = (n : ℂ) • X := by
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- The `cfc` exponential of `n α + m β` (real scalars) for Hermitian `α, β`. -/
theorem fc_cfc_exp_lin {α β : Mat (Fin d)} (hα : α.IsHermitian) (hβ : β.IsHermitian)
    (n m : ℕ) :
    cfc Real.exp ((n : ℝ) • α + (m : ℝ) • β) =
      NormedSpace.exp ((n : ℂ) • α + (m : ℂ) • β) := by
  have h : ((n : ℝ) • α + (m : ℝ) • β).IsHermitian :=
    (hα.smul (IsSelfAdjoint.all _)).add (hβ.smul (IsSelfAdjoint.all _))
  rw [fc_cfc_exp h, fc_real_smul, fc_real_smul]

/-- Bool words with `n` letters `true` correspond to `n`-subsets, so the two word sums agree. -/
theorem fc_word_sum (A B : Mat (Fin d)) (n m : ℕ) :
    (∑ w ∈ Finset.univ.filter
        (fun w : Fin (n + m) → Bool => (Finset.univ.filter (w · = true)).card = n),
      (List.ofFn fun i => if w i then A else B).prod.trace) =
    ∑ S ∈ (Finset.univ : Finset (Fin (n + m))).powersetCard n,
      (List.ofFn fun i => if i ∈ S then A else B).prod.trace := by
  refine Finset.sum_bij' (fun w _ => Finset.univ.filter (w · = true))
    (fun S _ i => decide (i ∈ S)) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hw.2⟩
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    have hS' : Finset.univ.filter (fun i => decide (i ∈ S) = true) = S := by
      ext i
      simp
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hS']
    exact hS.2
  · intro w _
    funext i
    simp
  · intro S _
    ext i
    simp
  · intro w _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The real part of the Bool-word average is `wordMean`. -/
theorem fc_word_mean (A B : Mat (Fin d)) (n m : ℕ) :
    ((∑ w ∈ Finset.univ.filter
        (fun w : Fin (n + m) → Bool => (Finset.univ.filter (w · = true)).card = n),
      (List.ofFn fun i => if w i then A else B).prod.trace) / ((n + m).choose n : ℂ)).re =
    wordMean n m A B := by
  rw [fc_word_sum, Complex.div_natCast_re, Complex.re_sum]
  rfl

end M14
