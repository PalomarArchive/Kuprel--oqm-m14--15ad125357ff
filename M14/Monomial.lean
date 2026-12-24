module

public import M14.Words
public import M14.Spec

/-!
# The planar functional of a monomial is a mean of words

The waves `(s a + b) ^ N` give, for every `s ≥ 0`, an identity between two polynomials in `s`.
Comparing coefficients gives the value of the functional at every monomial.
-/

open Matrix MeasureTheory Set

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem hasDerivAt_pow_two (c : ℝ) (e : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => c * (e * y ^ (e - 1))) (c * (e * (e - 1) * x ^ (e - 2))) x := by
  refine (((hasDerivAt_pow (e - 1) x).const_mul (e : ℝ)).const_mul c).congr_deriv ?_
  rcases e with _ | e
  · simp
  · rw [Nat.add_sub_cancel, show e + 1 - 2 = e - 1 by omega]
    push_cast
    ring

/-- Differentiate a polynomial identity twice. -/
theorem second_deriv_sum (S : Finset ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ) (N : ℕ) (p q : ℝ)
    (h : ∀ x : ℝ, ∑ k ∈ S, c k * x ^ e k = (p * x + q) ^ N) (x : ℝ) :
    ∑ k ∈ S, c k * (e k * (e k - 1) * x ^ (e k - 2)) =
      p ^ 2 * (N * (N - 1) * (p * x + q) ^ (N - 2)) := by
  have hl : ∀ y : ℝ, HasDerivAt (fun x : ℝ => p * x + q) p y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul p).add_const q
  have h1 : ∀ y : ℝ, ∑ k ∈ S, c k * (e k * y ^ (e k - 1)) =
      p * (N * (p * y + q) ^ (N - 1)) := by
    intro y
    have a1 : HasDerivAt (fun x : ℝ => ∑ k ∈ S, c k * x ^ e k)
        (∑ k ∈ S, c k * (e k * y ^ (e k - 1))) y :=
      HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow (e k) y).const_mul (c k)
    have a2 : HasDerivAt (fun x : ℝ => (p * x + q) ^ N) (N * (p * y + q) ^ (N - 1) * p) y :=
      (hl y).fun_pow N
    rw [funext h] at a1
    rw [a1.unique a2]
    ring
  have a1 : HasDerivAt (fun x : ℝ => ∑ k ∈ S, c k * (e k * x ^ (e k - 1)))
      (∑ k ∈ S, c k * (e k * (e k - 1) * x ^ (e k - 2))) x :=
    HasDerivAt.fun_sum fun k _ => hasDerivAt_pow_two (c k) (e k) x
  have a2 := (hasDerivAt_pow_two p N (p * x + q)).comp x (hl x)
  rw [funext h1] at a1
  rw [a1.unique a2]
  ring

theorem wave_pow_eq (N : ℕ) (s a b : ℝ) :
    (s * a + b) ^ N = ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ℝ) * s ^ k * (a ^ k * b ^ (N - k)) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]
  ring

/-- The Laplacian of the binomial formula. -/
theorem wave_laplace_eq (N : ℕ) (s a b : ℝ) :
    (s ^ 2 + 1 ^ 2) * (N * (N - 1) * (s * a + b) ^ (N - 2)) = ∑ k ∈ Finset.range (N + 1),
      (N.choose k : ℝ) * s ^ k * (k * (k - 1) * a ^ (k - 2) * b ^ (N - k) +
        ((N - k : ℕ) : ℝ) * (((N - k : ℕ) : ℝ) - 1) * a ^ k * b ^ (N - k - 2)) := by
  have h1 := second_deriv_sum (Finset.range (N + 1))
    (fun k => (N.choose k : ℝ) * s ^ k * b ^ (N - k)) (fun k => k) N s b
    (fun x => by
      rw [wave_pow_eq]
      exact Finset.sum_congr rfl fun k _ => by ring) a
  have h2 := second_deriv_sum (Finset.range (N + 1))
    (fun k => (N.choose k : ℝ) * s ^ k * a ^ k) (fun k => N - k) N 1 (s * a)
    (fun x => by
      rw [one_mul, add_comm x, wave_pow_eq]
      exact Finset.sum_congr rfl fun k _ => by ring) b
  rw [one_mul, add_comm b] at h2
  rw [add_mul, ← h1, ← h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A continuous function is integrable for the planar measure. -/
theorem Planar.integrable_of_continuous {A B : Mat (Fin d)} (P : Planar A B) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) : Integrable f P.mu := by
  have := P.fin
  have h : IntegrableOn f (Icc P.lo P.hi ×ˢ Icc P.lo P.hi) P.mu :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem P.supp] at h

/-- The Laplacian of the monomial `a ^ k * b ^ j`. -/
def lapMono (k j : ℕ) (x : ℝ × ℝ) : ℝ :=
  k * (k - 1) * x.1 ^ (k - 2) * x.2 ^ j + j * (j - 1) * x.1 ^ k * x.2 ^ (j - 2)

theorem continuous_lapMono (k j : ℕ) : Continuous (lapMono k j) := by
  unfold lapMono
  fun_prop

/-- The generating identity in `s`. -/
theorem Planar.wave_sum {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (N : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) *
        P.T (fun x => x.1 ^ k * x.2 ^ (N - k)) (lapMono k (N - k)) * s ^ k =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * wordMean k (N - k) A B * s ^ k := by
  have hw := P.wave s 1 hs zero_le_one (by linarith) (fun v => v ^ N)
    (fun v => 1 * (N * v ^ (N - 1))) (fun v => 1 * (N * (N - 1) * v ^ (N - 2)))
    (fun v _ => by simpa only [one_mul] using hasDerivAt_pow N v)
    (fun v _ => hasDerivAt_pow_two 1 N v) (by fun_prop) (pencil_herm hA hB s 1)
  rw [sum_eigenvalues_pow, trace_pencil_pow] at hw
  simp only [one_mul, one_pow, mul_one] at hw
  have hl : ∀ x : ℝ × ℝ, (s ^ 2 + 1) * (N * (N - 1) * (s * x.1 + x.2) ^ (N - 2)) =
      ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * s ^ k * lapMono k (N - k) x := by
    intro x
    have := wave_laplace_eq N s x.1 x.2
    rwa [one_pow] at this
  simp only [hl] at hw
  simp only [wave_pow_eq] at hw
  rw [integral_finsetSum _ fun k _ =>
    (P.integrable_of_continuous (continuous_lapMono k (N - k))).const_mul _,
    Finset.sum_comm, ← Finset.sum_add_distrib] at hw
  calc _ = _ := Finset.sum_congr rfl fun k _ => by
        rw [integral_const_mul, ← Finset.mul_sum, ← mul_add]
        unfold Planar.T
        ring
    _ = _ := hw
    _ = _ := Finset.sum_congr rfl fun k _ => by ring

theorem coeff_eq_of_sum_eq {N : ℕ} {u v : ℕ → ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → ∑ k ∈ Finset.range (N + 1), u k * s ^ k =
      ∑ k ∈ Finset.range (N + 1), v k * s ^ k) {n : ℕ} (hn : n ≤ N) : u n = v n := by
  let p : (ℕ → ℝ) → Polynomial ℝ := fun w =>
    ∑ k ∈ Finset.range (N + 1), Polynomial.C (w k) * Polynomial.X ^ k
  have hc : ∀ w, (p w).coeff n = w n := by
    intro w
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega))]
  have hp : p u = p v := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ici_infinite (0 : ℝ)).mono fun s hs => ?_)
    simpa [p, Polynomial.eval_finsetSum] using h s hs
  rw [← hc u, hp, hc v]

theorem Planar.T_monomial {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (n m : ℕ) :
    P.T (fun x => x.1 ^ n * x.2 ^ m)
      (fun x => n * (n - 1) * x.1 ^ (n - 2) * x.2 ^ m + m * (m - 1) * x.1 ^ n * x.2 ^ (m - 2)) =
    wordMean n m A B := by
  have h := coeff_eq_of_sum_eq (fun s hs => P.wave_sum hA hB (n + m) hs) (Nat.le_add_right n m)
  rw [Nat.add_sub_cancel_left] at h
  have hc : ((n + m).choose n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right n m)).ne'
  exact mul_left_cancel₀ hc h

end M14
