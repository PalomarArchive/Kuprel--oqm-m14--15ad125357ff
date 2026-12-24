module

public import M14.Gap
public import M14.Trotter

/-!
# The lower half of the refined Bessis–Moussa–Villani conjecture

`wordMeanLower_holds` proves OQM M14: the mean trace of all words with `n` letters `exp α` and `m`
letters `exp β` is at least `Tr exp (n α + m β)`, for Hermitian `α, β` of any size.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The exponential of a Hermitian matrix is positive definite. -/
theorem posDef_exp {β : Mat (Fin d)} (hβ : β.IsHermitian) : (NormedSpace.exp β).PosDef := by
  have h2 : NormedSpace.exp β = (NormedSpace.exp ((1 / 2 : ℂ) • β))ᴴ *
      NormedSpace.exp ((1 / 2 : ℂ) • β) := by
    have hh : ((1 / 2 : ℂ) • β)ᴴ = (1 / 2 : ℂ) • β := by
      rw [conjTranspose_smul, hβ.eq]
      simp
    rw [← Matrix.exp_conjTranspose, hh, ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
      ← add_smul]
    norm_num
  rw [h2]
  exact Matrix.PosDef.conjTranspose_mul_self _
    (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _))

theorem exp_diag (x : Fin d → ℝ) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • (diagonal fun i => (x i : ℂ) : Mat (Fin d))) =
      dpow (fun i => Real.exp (x i)) s := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  unfold dpow
  congr 1
  ext i
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.exp_eq_exp_ℂ,
    ← Complex.ofReal_exp, ← Real.exp_mul, mul_comm]

theorem dpow_mul_dpow {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (s t : ℝ) :
    dpow a s * dpow a t = dpow a (s + t) := by
  unfold dpow
  rw [diagonal_mul_diagonal]
  congr 1
  ext i
  rw [Real.rpow_add (ha i), Complex.ofReal_mul]

/-- Cyclicity: `Tr (D B D) ^ m = Tr (D D B) ^ m`. -/
theorem trace_sand_pow {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (p : ℝ) (B : Mat (Fin d)) (m : ℕ) :
    ((sand a p B) ^ m).trace = ((dpow a p * B) ^ m).trace := by
  have key : ∀ k : ℕ, (dpow a (p / 2) * B * dpow a (p / 2)) ^ (k + 1) =
      dpow a (p / 2) * B * (dpow a p * B) ^ k * dpow a (p / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h := dpow_mul_dpow ha (p / 2) (p / 2)
      rw [add_halves] at h
      rw [pow_succ, ih, pow_succ (dpow a p * B) k, ← h]
      simp only [Matrix.mul_assoc]
  cases m with
  | zero => simp
  | succ k =>
    have h := dpow_mul_dpow ha (p / 2) (p / 2)
    rw [add_halves] at h
    unfold sand
    rw [key, Matrix.trace_mul_comm, pow_succ' (dpow a p * B) k]
    nth_rewrite 2 [← h]
    simp only [Matrix.mul_assoc]

/-- The case of a diagonal first matrix and `1 ≤ m ≤ n`. -/
theorem lower_diag (x : Fin d → ℝ) {β : Mat (Fin d)} (hβ : β.IsHermitian) {n m : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    (NormedSpace.exp ((n : ℂ) • (diagonal fun i => (x i : ℂ) : Mat (Fin d)) +
      (m : ℂ) • β)).trace.re ≤
      wordMean n m (NormedSpace.exp (diagonal fun i => (x i : ℂ) : Mat (Fin d)))
        (NormedSpace.exp β) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hX : (diagonal fun i => (x i : ℂ) : Mat (Fin d)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [diagonal_conjTranspose]
    congr 1
    ext i
    simp
  have hn' : ((n : ℂ) • (diagonal fun i => (x i : ℂ) : Mat (Fin d))).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hX.eq]
    simp
  have hm' : ((m : ℂ) • β).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul, hβ.eq]
    simp
  have h1 := trotter_le hn' hm' hm
  have h2 := evenly_spread (a := fun i => Real.exp (x i)) (fun i => Real.exp_pos _)
    (posDef_exp hβ) hm hmn
  rw [trace_sand_pow (fun i => Real.exp_pos _)] at h2
  have e1 : NormedSpace.exp ((1 / m : ℂ) • (n : ℂ) • (diagonal fun i => (x i : ℂ) : Mat (Fin d))) =
      dpow (fun i => Real.exp (x i)) (n / m) := by
    rw [← exp_diag, smul_smul]
    congr 2
    push_cast
    ring
  have e2 : (1 / m : ℂ) • (m : ℂ) • β = β := by
    rw [smul_smul, one_div, inv_mul_cancel₀ hm0, one_smul]
  have e3 : dpow (fun i => Real.exp (x i)) 1 =
      NormedSpace.exp (diagonal fun i => (x i : ℂ) : Mat (Fin d)) := by
    rw [← exp_diag]
    simp
  rw [e1, e2] at h1
  rw [e3] at h2
  exact h1.trans h2

/-- The case `1 ≤ m ≤ n`. -/
theorem lower_of_le {α β : Mat (Fin d)} (hα : α.IsHermitian) (hβ : β.IsHermitian) {n m : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (NormedSpace.exp ((n : ℂ) • α + (m : ℂ) • β)).trace.re ≤
      wordMean n m (NormedSpace.exp α) (NormedSpace.exp β) := by
  obtain ⟨U, hU, x, hx⟩ : ∃ U : Mat (Fin d), U ∈ Matrix.unitaryGroup (Fin d) ℂ ∧
      ∃ x : Fin d → ℝ, α = U * (diagonal fun i => (x i : ℂ)) * Uᴴ := by
    refine ⟨hα.eigenvectorUnitary, hα.eigenvectorUnitary.2, hα.eigenvalues, ?_⟩
    have h := hα.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hUU' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hUU'
  have hunit : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse hUU')
  have hconj : ∀ Y : Mat (Fin d), NormedSpace.exp (U * Y * Uᴴ) = U * NormedSpace.exp Y * Uᴴ := by
    intro Y
    rw [← hinv]
    exact Matrix.exp_conj U Y hunit
  have hγ : (Uᴴ * β * U).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hβ.eq, Matrix.mul_assoc]
  have eβ : β = U * (Uᴴ * β * U) * Uᴴ := by
    calc β = (U * Uᴴ) * β * (U * Uᴴ) := by rw [hUU']; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have eS : (n : ℂ) • α + (m : ℂ) • β =
      U * ((n : ℂ) • (diagonal fun i => (x i : ℂ)) + (m : ℂ) • (Uᴴ * β * U)) * Uᴴ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, ← hx, ← eβ]
  rw [eS, hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [hx]
  nth_rewrite 2 [eβ]
  rw [hconj, hconj, wordMean_conj n m _ _ hU]
  exact lower_diag x hγ hm hmn

/-- OQM M14, the lower half of the refined Bessis–Moussa–Villani conjecture. -/
theorem wordMeanLower_holds : wordMeanLower := by
  intro d n m α β hα hβ
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [wordMean_zero_right, Nat.cast_zero, zero_smul, add_zero, Nat.cast_smul_eq_nsmul,
      Matrix.exp_nsmul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [wordMean_zero_left, Nat.cast_zero, zero_smul, zero_add, Nat.cast_smul_eq_nsmul,
      Matrix.exp_nsmul]
  rcases le_total m n with h | h
  · exact lower_of_le hα hβ hm h
  · rw [wordMean_comm, add_comm]
    exact lower_of_le hβ hα hn h

end M14
