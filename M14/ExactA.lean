module

public import M14.Monomial
public import M14.Test

/-! # Linearity of the planar functional and its value on `f a * b` -/

open Matrix MeasureTheory Set Polynomial
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- A function that is continuous on the box is integrable. -/
theorem Planar.integrable_of_contOn_box {A B : Mat (Fin d)} (P : Planar A B) {l : ℝ × ℝ → ℝ}
    (hl : ContinuousOn l (Icc P.lo P.hi ×ˢ Icc P.lo P.hi)) : Integrable l P.mu := by
  have := P.fin
  have h := hl.integrableOn_compact (μ := P.mu) (isCompact_Icc.prod isCompact_Icc)
  unfold IntegrableOn at h
  rwa [Measure.restrict_eq_self_of_ae_mem P.supp] at h

/-- Linearity of the functional, with equations that are needed only on the box. -/
theorem Planar.T_comb {A B : Mat (Fin d)} (P : Planar A B) {g l g1 l1 g2 l2 g3 l3 : ℝ × ℝ → ℝ}
    (c1 c2 c3 c0 : ℝ) (h1 : Integrable l1 P.mu) (h2 : Integrable l2 P.mu)
    (h3 : Integrable l3 P.mu)
    (hg : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, g x = c1 * g1 x + c2 * g2 x + c3 * g3 x + c0)
    (hl : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, l x = c1 * l1 x + c2 * l2 x + c3 * l3 x) :
    P.T g l = c1 * P.T g1 l1 + c2 * P.T g2 l2 + c3 * P.T g3 l3 + d * c0 := by
  have e1 : ∑ j, g (P.pt j) = c1 * ∑ j, g1 (P.pt j) + c2 * ∑ j, g2 (P.pt j) +
      c3 * ∑ j, g3 (P.pt j) + d * c0 := by
    rw [Finset.sum_congr rfl fun j _ => hg _ (P.pt_mem j)]
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have e2 : ∫ x, l x ∂P.mu = c1 * ∫ x, l1 x ∂P.mu + c2 * ∫ x, l2 x ∂P.mu +
      c3 * ∫ x, l3 x ∂P.mu := by
    have e : ∫ x, l x ∂P.mu = ∫ x, (c1 * l1 x + c2 * l2 x + c3 * l3 x) ∂P.mu :=
      integral_congr_ae (P.supp.mono fun x hx => hl x hx)
    have i1 := h1.const_mul c1
    have i2 := h2.const_mul c2
    have i3 := h3.const_mul c3
    have i12 : Integrable (fun x => c1 * l1 x + c2 * l2 x) P.mu := i1.add i2
    rw [e, integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  unfold Planar.T
  rw [e1, e2]
  ring

/-- The functional is bounded by the bounds of its two arguments on the box. -/
theorem Planar.abs_T_le {A B : Mat (Fin d)} (P : Planar A B) {g l : ℝ × ℝ → ℝ} {K L : ℝ}
    (hg : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, |g x| ≤ K)
    (hl : ∀ x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi, |l x| ≤ L) :
    |P.T g l| ≤ d * K + L * P.mu.real univ := by
  have := P.fin
  have e1 : |∑ j, g (P.pt j)| ≤ d * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hg _ (P.pt_mem j)).trans ?_
    simp
  have e2 : ‖∫ x, l x ∂P.mu‖ ≤ L * P.mu.real univ :=
    norm_integral_le_of_norm_le_const (P.supp.mono fun x hx => hl x hx)
  rw [Real.norm_eq_abs] at e2
  exact (abs_add_le _ _).trans (add_le_add e1 e2)

theorem exists_antideriv (q : ℝ[X]) : ∃ Q : ℝ[X], derivative Q = q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, hP⟩ := hp
    obtain ⟨Q, hQ⟩ := hq
    exact ⟨P + Q, by rw [derivative_add, hP, hQ]⟩
  | monomial n a =>
    refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
    rw [derivative_monomial]
    have h : (n : ℝ) + 1 ≠ 0 := by positivity
    congr 1
    push_cast
    field_simp

/-- A polynomial with a given derivative that is close to the derivative of `f` is close to `f`. -/
theorem exists_antideriv_near {f f₁ : ℝ → ℝ} {lo hi ε : ℝ} (hε : 0 ≤ ε)
    (hf : ∀ x ∈ Icc lo hi, HasDerivAt f (f₁ x) x) (q : ℝ[X])
    (hq : ∀ x ∈ Icc lo hi, |q.eval x - f₁ x| ≤ ε) :
    ∃ Q : ℝ[X], derivative Q = q ∧ ∀ x ∈ Icc lo hi, |Q.eval x - f x| ≤ ε * (hi - lo) := by
  obtain ⟨R, hR⟩ := exists_antideriv q
  refine ⟨R + C (f lo - R.eval lo), by simp [hR], fun x hx => ?_⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := lo) (b := hi)
    (f := fun y => R.eval y - f y) (f' := fun y => q.eval y - f₁ y) (C := ε)
    (fun y hy => by
      have := R.hasDerivAt y
      rw [hR] at this
      exact (this.sub (hf y hy)).hasDerivWithinAt)
    (fun y hy => hq y (Ico_subset_Icc_self hy)) x hx
  rw [Real.norm_eq_abs] at h
  have e : (R + C (f lo - R.eval lo)).eval x - f x = R.eval x - f x - (R.eval lo - f lo) := by
    simp only [eval_add, eval_C]
    ring
  rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2]) hε)

/-- Approximation of a `C²` function by a polynomial together with the second derivative. -/
theorem exists_poly_C2 {f f₁ f₂ : ℝ → ℝ} {lo hi ε : ℝ} (hε : 0 < ε) (hle : lo ≤ hi)
    (hf : ∀ x ∈ Icc lo hi, HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x ∈ Icc lo hi, HasDerivAt f₁ (f₂ x) x) (hf₂ : ContinuousOn f₂ (Icc lo hi)) :
    ∃ Q : ℝ[X], (∀ x ∈ Icc lo hi, |(derivative (derivative Q)).eval x - f₂ x| ≤ ε) ∧
      ∀ x ∈ Icc lo hi, |Q.eval x - f x| ≤ ε * (hi - lo) * (hi - lo) := by
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn lo hi f₂ hf₂ ε hε
  have hq' : ∀ x ∈ Icc lo hi, |q.eval x - f₂ x| ≤ ε := fun x hx => (hq x hx).le
  obtain ⟨Q₁, h1, h2⟩ := exists_antideriv_near hε.le hf₁ q hq'
  have h0 : 0 ≤ ε * (hi - lo) := mul_nonneg hε.le (by linarith)
  obtain ⟨Q, h3, h4⟩ := exists_antideriv_near h0 hf Q₁ h2
  exact ⟨Q, by rwa [h3, h1], h4⟩

/-- The functional of `Q a * b` for a polynomial `Q`. -/
theorem Planar.T_poly {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {a : Fin d → ℝ} (hd : A = diagonal fun i => (a i : ℂ)) (Q : ℝ[X]) :
    P.T (fun x => Q.eval x.1 * x.2) (fun x => (derivative (derivative Q)).eval x.1 * x.2) =
      ∑ i, Q.eval (a i) * (B i i).re := by
  have hi : ∀ Q : ℝ[X], Integrable (fun x : ℝ × ℝ => Q.eval x.1 * x.2) P.mu := fun Q =>
    P.integrable_of_contOn_box ((Q.continuous.comp continuous_fst).mul continuous_snd).continuousOn
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [P.T_comb (g1 := fun x => p.eval x.1 * x.2) (g2 := fun x => q.eval x.1 * x.2)
      (g3 := fun _ => 0) (l3 := fun _ => 0) 1 1 0 0 (hi (derivative (derivative p)))
      (hi (derivative (derivative q))) (integrable_zero _ _ _)
      (fun x _ => by simp only [eval_add]; ring)
      (fun x _ => by simp only [derivative_add, eval_add]; ring), hp, hq]
    simp only [eval_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n c =>
    have hc : Continuous fun x : ℝ × ℝ =>
        ((n : ℝ) * (n - 1) * x.1 ^ (n - 2) * x.2 ^ 1 +
          ((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) - 1) * x.1 ^ n * x.2 ^ (1 - 2)) := by fun_prop
    have h := P.T_monomial hA hB n 1
    rw [wordMean_one] at h
    have ht : (A ^ n * B).trace.re = ∑ i, a i ^ n * (B i i).re := by
      rw [hd, diagonal_pow, Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, diagonal_mul, Pi.pow_apply, ← Complex.ofReal_pow,
        Complex.re_ofReal_mul]
    rw [P.T_comb (g1 := fun x => x.1 ^ n * x.2 ^ 1) (g2 := fun _ => 0) (l2 := fun _ => 0)
      (g3 := fun _ => 0) (l3 := fun _ => 0) c 0 0 0 (P.integrable_of_contOn_box hc.continuousOn)
      (integrable_zero _ _ _) (integrable_zero _ _ _)
      (fun x _ => by simp only [eval_monomial]; ring)
      (fun x _ => ?_), h, ht]
    · simp only [eval_monomial, Finset.mul_sum, zero_mul, add_zero, mul_zero]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [derivative_monomial, derivative_monomial, eval_monomial, Nat.sub_sub]
      rcases n with _ | n
      · simp
      · push_cast
        ring

/-- The diagonal entries lie in the box. -/
theorem Planar.diag_mem {A B : Mat (Fin d)} (P : Planar A B) {a : Fin d → ℝ}
    (hd : A = diagonal fun i => (a i : ℂ)) (i : Fin d) : a i ∈ Icc P.lo P.hi := by
  have h := P.formA (Pi.single i 1)
  have e1 : (star (Pi.single i 1 : Fin d → ℂ) ⬝ᵥ (Pi.single i 1 : Fin d → ℂ)).re = 1 := by
    simp
  have e2 : (star (Pi.single i 1 : Fin d → ℂ) ⬝ᵥ A *ᵥ (Pi.single i 1 : Fin d → ℂ)).re = a i := by
    rw [hd]
    simp
  rw [e1, e2, mul_one, mul_one] at h
  exact h

/-- The functional of `f a * b` for a `C²` function `f`. -/
theorem Planar.T_line {A B : Mat (Fin d)} (P : Planar A B) (hA : A.IsHermitian)
    (hB : B.IsHermitian) {a : Fin d → ℝ} (hd : A = diagonal fun i => (a i : ℂ))
    {f f₁ f₂ : ℝ → ℝ} (hf : ∀ x, 0 < x → HasDerivAt f (f₁ x) x)
    (hf₁ : ∀ x, 0 < x → HasDerivAt f₁ (f₂ x) x) (hf₂ : ContinuousOn f₂ (Ioi 0)) :
    P.T (fun x => f x.1 * x.2) (fun x => f₂ x.1 * x.2) = ∑ i, f (a i) * (B i i).re := by
  have hlo := P.lo_pos
  have hle := P.lo_le
  have hs : ∀ x ∈ Icc P.lo P.hi, 0 < x := fun x hx => hlo.trans_le hx.1
  have hc : ContinuousOn f₂ (Icc P.lo P.hi) := hf₂.mono hs
  have i1 : Integrable (fun x : ℝ × ℝ => f₂ x.1 * x.2) P.mu :=
    P.integrable_of_contOn_box ((hc.comp continuousOn_fst
      fun x (hx : x ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi) => hx.1).mul continuousOn_snd)
  set w := P.hi - P.lo with hw
  have hw0 : 0 ≤ w := by linarith
  set M := d * (w * w * P.hi) + P.hi * P.mu.real univ + w * w * ∑ i, |(B i i).re| with hM
  have hM0 : 0 ≤ M := by
    have : 0 ≤ P.hi := by linarith
    have : 0 ≤ ∑ i, |(B i i).re| := Finset.sum_nonneg fun i _ => abs_nonneg _
    positivity
  set K := P.T (fun x => f x.1 * x.2) (fun x => f₂ x.1 * x.2) - ∑ i, f (a i) * (B i i).re with hK
  have key : ∀ ε : ℝ, 0 < ε → |K| ≤ ε * M := by
    intro ε hε
    obtain ⟨Q, h2, h0⟩ := exists_poly_C2 hε hle (fun x hx => hf x (hs x hx))
      (fun x hx => hf₁ x (hs x hx)) hc
    have i2 : Integrable (fun x : ℝ × ℝ => (derivative (derivative Q)).eval x.1 * x.2) P.mu :=
      P.integrable_of_contOn_box
        (((derivative (derivative Q)).continuous.comp continuous_fst).mul
          continuous_snd).continuousOn
    have e1 := P.T_comb (g := fun x => (Q.eval x.1 - f x.1) * x.2)
      (l := fun x => ((derivative (derivative Q)).eval x.1 - f₂ x.1) * x.2)
      (g1 := fun x => Q.eval x.1 * x.2) (g2 := fun x => f x.1 * x.2)
      (g3 := fun _ => 0) (l3 := fun _ => 0) 1 (-1) 0 0 i2 i1 (integrable_zero _ _ _)
      (fun x _ => by ring) (fun x _ => by ring)
    rw [P.T_poly hA hB hd Q] at e1
    have b1 := P.abs_T_le (g := fun x => (Q.eval x.1 - f x.1) * x.2)
      (l := fun x => ((derivative (derivative Q)).eval x.1 - f₂ x.1) * x.2)
      (K := ε * w * w * P.hi) (L := ε * P.hi)
      (fun x hx => by
        rw [abs_mul, abs_of_pos (hs _ hx.2)]
        exact mul_le_mul (h0 _ hx.1) hx.2.2 (hs _ hx.2).le (by positivity))
      (fun x hx => by
        rw [abs_mul, abs_of_pos (hs _ hx.2)]
        exact mul_le_mul (h2 _ hx.1) hx.2.2 (hs _ hx.2).le hε.le)
    have b2 : |∑ i, (Q.eval (a i) - f (a i)) * (B i i).re| ≤
        ε * w * w * ∑ i, |(B i i).re| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (h0 _ (P.diag_mem hd i)) (abs_nonneg _)
    have e2 : K = ∑ i, (Q.eval (a i) - f (a i)) * (B i i).re -
        P.T (fun x => (Q.eval x.1 - f x.1) * x.2)
          (fun x => ((derivative (derivative Q)).eval x.1 - f₂ x.1) * x.2) := by
      rw [e1, hK]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e2]
    refine (abs_sub _ _).trans ((add_le_add b2 b1).trans (le_of_eq ?_))
    rw [hM]
    ring
  have hK0 : K = 0 := by
    by_contra hne
    have hp : 0 < |K| := abs_pos.mpr hne
    have h := key (|K| / (2 * (M + 1))) (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h
    nlinarith
  linarith

end M14
