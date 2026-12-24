module

public import M14.Defs

/-! # Schur form, Weyl trace bound and Araki–Lieb–Thirring doubling -/

open Matrix
open scoped InnerProductSpace ComplexOrder

@[expose] public noncomputable section
namespace M14

/-- An orthonormal family in which the operator `T` is upper triangular. -/
theorem exists_schur_family (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E], Module.finrank ℂ E = n →
    ∀ T : E →ₗ[ℂ] E, ∃ b : Fin n → E, Orthonormal ℂ b ∧ ∀ i j, j < i → ⟪b i, T (b j)⟫_ℂ = 0 := by
  induction n with
  | zero =>
    intro E _ _ _ _ T
    exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    intro E _ _ _ hE T
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hv0 : v ≠ 0 := hv.2
    have hTv : T v = c • v := hv.apply_eq_smul
    set u : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v with hu
    have hun : ‖u‖ = 1 := by
      have h0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
      rw [hu, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hun
      exact zero_ne_one hun
    have hTu : T u = c • u := by
      rw [hu, map_smul, hTv, smul_comm]
    have : Fact (Module.finrank ℂ E = n + 1) := ⟨hE⟩
    let K : Submodule ℂ E := (Submodule.span ℂ {u})ᗮ
    have hK : Module.finrank ℂ K = n := Submodule.finrank_orthogonal_span_singleton hu0
    let T' : K →ₗ[ℂ] K := K.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ K.subtype
    obtain ⟨b, hb, hbT⟩ := ih K hK T'
    have hub : ∀ i, ⟪u, (b i : E)⟫_ℂ = 0 := fun i =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b i).2
    have hbu : ∀ i, ⟪(b i : E), u⟫_ℂ = 0 := fun i =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 (b i).2
    refine ⟨Fin.cons u fun i => (b i : E), ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hun
      · simpa using hb.1 i
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa using hub j
      | succ i =>
        induction j using Fin.cases with
        | zero => simpa using hbu i
        | succ j =>
          have h := hb.2 (i := i) (j := j) (fun h => hij (by rw [h]))
          simpa using h
    · intro i j hij
      induction i using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_succ, Fin.cons_zero]
          rw [hTu, inner_smul_right, hbu, mul_zero]
        | succ j =>
          have h := hbT i j (Fin.succ_lt_succ_iff.1 hij)
          simp only [Fin.cons_succ]
          rw [← h]
          exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (T (b j))).symm

variable {d : ℕ}

/-- Schur form of a complex matrix. -/
theorem exists_schur (W : Mat (Fin d)) : ∃ V U : Mat (Fin d), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
    (∀ i j, j < i → U i j = 0) ∧ W = V * U * Vᴴ := by
  obtain ⟨b, hb, hbT⟩ := exists_schur_family d (EuclideanSpace ℂ (Fin d)) (by simp)
    (Matrix.toLpLin 2 2 W)
  let V : Mat (Fin d) := Matrix.of fun i j => b j i
  have hV : Vᴴ * V = 1 := by
    ext i j
    have h := (orthonormal_iff_ite.1 hb) i j
    rw [PiLp.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, mul_comm]
  have hV' : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  refine ⟨V, Vᴴ * W * V, hV, hV', ?_, ?_⟩
  · intro i j hij
    have h := hbT i j hij
    rw [PiLp.inner_apply] at h
    rw [Matrix.mul_assoc, Matrix.mul_apply, ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  · calc W = (V * Vᴴ) * W * (V * Vᴴ) := by rw [hV', Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * W * V) * Vᴴ := by simp only [Matrix.mul_assoc]

theorem conj_pow {V : Mat (Fin d)} (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1) (X : Mat (Fin d))
    (k : ℕ) : (V * X * Vᴴ) ^ k = V * X ^ k * Vᴴ := by
  induction k with
  | zero => simp [hV']
  | succ k ih =>
    calc (V * X * Vᴴ) ^ (k + 1) = V * X ^ k * (Vᴴ * V) * X * Vᴴ := by
          rw [pow_succ, ih]; simp only [Matrix.mul_assoc]
      _ = V * X ^ (k + 1) * Vᴴ := by
          rw [hV, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]

theorem trace_conj {V : Mat (Fin d)} (hV : Vᴴ * V = 1) (X : Mat (Fin d)) :
    (V * X * Vᴴ).trace = X.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]

theorem upper_pow {U : Mat (Fin d)} (hU : ∀ i j, j < i → U i j = 0) (k : ℕ) :
    ∀ i j, j < i → (U ^ k) i j = 0 := by
  have h : U.BlockTriangular id := fun i j hij => hU i j hij
  exact fun i j hij => h.pow k hij

theorem upper_pow_diag {U : Mat (Fin d)} (hU : ∀ i j, j < i → U i j = 0) (k : ℕ) (i : Fin d) :
    (U ^ k) i i = U i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih, pow_succ]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h | h
      · rw [upper_pow hU k i j h, zero_mul]
      · rw [hU j i h, mul_zero]
    · simp

/-- Jensen: the powers of the diagonal entries of a positive semidefinite matrix. -/
theorem diag_pow_le {P : Mat (Fin d)} (hP : P.PosSemidef) (k : ℕ) (i : Fin d) :
    (P i i).re ^ k ≤ ((P ^ k) i i).re := by
  let Q : Mat (Fin d) := hP.1.eigenvectorUnitary
  let l : Fin d → ℝ := hP.1.eigenvalues
  have hQ : Qᴴ * Q = 1 := Unitary.coe_star_mul_self hP.1.eigenvectorUnitary
  have hQ' : Q * Qᴴ = 1 := Unitary.coe_mul_star_self hP.1.eigenvectorUnitary
  have hPQ : P = Q * diagonal (fun j => (l j : ℂ)) * Qᴴ := hP.1.spectral_theorem
  have key : ∀ n : ℕ, ((P ^ n) i i).re = ∑ j, Complex.normSq (Q i j) * l j ^ n := by
    intro n
    rw [hPQ, conj_pow hQ hQ', Matrix.diagonal_pow, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : (Q * diagonal ((fun j => (l j : ℂ)) ^ n)) i j * Qᴴ j i =
        ((Complex.normSq (Q i j) * l j ^ n : ℝ) : ℂ) := by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Pi.pow_apply]
      push_cast
      rw [← Complex.mul_conj]
      simp only [Complex.star_def]
      ring
    rw [h, Complex.ofReal_re]
  have h1 : ∑ j, Complex.normSq (Q i j) = 1 := by
    have h := key 0
    simpa using h.symm
  have h2 := key 1
  simp only [pow_one] at h2
  rw [h2, key k]
  exact Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun j _ => Complex.normSq_nonneg _) h1
    (fun j _ => hP.eigenvalues_nonneg j) k

/-- Weyl: the trace of an even power is at most the trace of the power of `Wᴴ * W`. -/
theorem trace_pow_two_mul_le (W : Mat (Fin d)) (k : ℕ) :
    (W ^ (2 * k)).trace.re ≤ ((Wᴴ * W) ^ k).trace.re := by
  obtain ⟨V, U, hV, hV', hU, hW⟩ := exists_schur W
  have hWW : Wᴴ * W = V * (Uᴴ * U) * Vᴴ := by
    calc Wᴴ * W = V * Uᴴ * (Vᴴ * V) * U * Vᴴ := by
          rw [hW]
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
      _ = V * (Uᴴ * U) * Vᴴ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hWW, conj_pow hV hV', trace_conj hV]
  conv_lhs => rw [hW, conj_pow hV hV', trace_conj hV]
  rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply]
  refine le_trans ?_ (diag_pow_le (Matrix.posSemidef_conjTranspose_mul_self U) k i)
  rw [upper_pow_diag hU]
  have h1 : (U i i ^ (2 * k)).re ≤ (Complex.normSq (U i i)) ^ k := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_pow, pow_mul, Complex.normSq_eq_norm_sq]
  have h2 : Complex.normSq (U i i) ≤ ((Uᴴ * U) i i).re := by
    have h3 : ((Uᴴ * U) i i).re = ∑ j, Complex.normSq (U j i) := by
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_re]
    rw [h3]
    exact Finset.single_le_sum (f := fun j => Complex.normSq (U j i))
      (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  exact h1.trans (pow_le_pow_left₀ (Complex.normSq_nonneg _) h2 k)

/-- Cyclicity of the trace for powers of a product. -/
theorem trace_mul_pow_comm (A B : Mat (Fin d)) (k : ℕ) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have h : A * (B * A) ^ k = (A * B) ^ k * A := by
      have h0 : SemiconjBy A (B * A) (A * B) := (Matrix.mul_assoc A B A).symm
      exact (h0.pow_right k)
    rw [pow_succ', Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← h,
      ← Matrix.mul_assoc, ← pow_succ']

/-- One doubling step. -/
theorem doubling {X Y : Mat (Fin d)} (hX : X.IsHermitian) (hY : Y.IsHermitian) (k : ℕ) :
    ((X * Y) ^ (2 * k)).trace.re ≤ ((X * X * (Y * Y)) ^ k).trace.re := by
  have h := trace_pow_two_mul_le (X * Y) k
  have e : (X * Y)ᴴ * (X * Y) = Y * (X * X * Y) := by
    rw [Matrix.conjTranspose_mul, hX.eq, hY.eq]
    simp only [Matrix.mul_assoc]
  rw [e, trace_mul_pow_comm Y (X * X * Y)] at h
  rwa [← Matrix.mul_assoc (X * X) Y Y]

end M14
