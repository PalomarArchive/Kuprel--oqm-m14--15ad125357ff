module

public import M14.Moments

/-! # Testing a right continuous function against polynomials -/

open MeasureTheory Set Topology

@[expose] public noncomputable section
namespace M14

/-- A continuous factor keeps integrability on `(0, V)`. -/
theorem integrableOn_cont_mul {D : ℝ → ℝ} {V : ℝ} (hD : IntegrableOn D (Ioo 0 V)) {f : ℝ → ℝ}
    (hf : Continuous f) : IntegrableOn (fun v => f v * D v) (Ioo 0 V) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := V)).exists_bound_of_continuousOn
    hf.continuousOn
  refine Integrable.bdd_mul (c := C) hD hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using hC x (Ioo_subset_Icc_self hx)

/-- Nonnegativity against nonnegative polynomials passes to nonnegative continuous functions. -/
theorem cont_test {D : ℝ → ℝ} {V : ℝ} (hD : IntegrableOn D (Ioo 0 V))
    (h : ∀ q : Polynomial ℝ, (∀ x ∈ Icc 0 V, 0 ≤ q.eval x) →
      0 ≤ ∫ v in Ioo 0 V, q.eval v * D v)
    {χ : ℝ → ℝ} (hc : Continuous χ) (h0 : ∀ x, 0 ≤ χ x) : 0 ≤ ∫ v in Ioo 0 V, χ v * D v := by
  have hM : 0 ≤ ∫ v in Ioo 0 V, |D v| := integral_nonneg fun _ => abs_nonneg _
  by_contra hneg
  push Not at hneg
  set M := ∫ v in Ioo 0 V, |D v|
  set c := ∫ v in Ioo 0 V, χ v * D v
  have hε : 0 < -c / (4 * (M + 1)) := div_pos (by linarith) (by linarith)
  have hεe : -c / (4 * (M + 1)) * (4 * (M + 1)) = -c := div_mul_cancel₀ _ (by linarith)
  set ε := -c / (4 * (M + 1))
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 V χ hc.continuousOn ε hε
  have h1 := h (p + Polynomial.C ε) (fun x hx => by
    have h2 := abs_lt.1 (hp x hx)
    have h3 := h0 x
    rw [Polynomial.eval_add, Polynomial.eval_C]
    linarith)
  have hI1 := integrableOn_cont_mul hD hc
  have hI2 : IntegrableOn (fun v => 2 * ε * |D v|) (Ioo 0 V) := hD.abs.const_mul _
  have h2 : ∫ v in Ioo 0 V, (p + Polynomial.C ε).eval v * D v ≤
      ∫ v in Ioo 0 V, (χ v * D v + 2 * ε * |D v|) := by
    refine setIntegral_mono_on (integrableOn_cont_mul hD (Polynomial.continuous _))
      (hI1.add hI2) measurableSet_Ioo fun x hx => ?_
    have a := abs_lt.1 (hp x (Ioo_subset_Icc_self hx))
    rw [Polynomial.eval_add, Polynomial.eval_C]
    have b : (p.eval x + ε - χ x) * D x ≤ 2 * ε * |D x| := by
      calc (p.eval x + ε - χ x) * D x ≤ |(p.eval x + ε - χ x) * D x| := le_abs_self _
        _ = |p.eval x + ε - χ x| * |D x| := abs_mul _ _
        _ ≤ 2 * ε * |D x| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_le]
          constructor <;> linarith
    linarith
  rw [integral_add hI1 hI2, integral_const_mul] at h2
  have h3 : 0 ≤ ε * M := mul_nonneg hε.le hM
  have h4 : 0 ≤ c + 2 * ε * M := h1.trans h2
  nlinarith

/-- A right continuous function that is nonnegative against all bumps is nonnegative. -/
theorem nonneg_of_test {D : ℝ → ℝ} {V v₀ : ℝ} (hD : IntegrableOn D (Ioo 0 V))
    (h : ∀ χ : ℝ → ℝ, Continuous χ → (∀ x, 0 ≤ χ x) → 0 ≤ ∫ v in Ioo 0 V, χ v * D v)
    (h0 : 0 < v₀) (hV : v₀ < V) (hr : ContinuousWithinAt D (Ici v₀) v₀) : 0 ≤ D v₀ := by
  by_contra hneg
  push Not at hneg
  have ev : ∀ᶠ v in 𝓝[≥] v₀, D v < D v₀ / 2 :=
    Filter.Tendsto.eventually_lt_const (by linarith) hr
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 ev
  have hw : v₀ < min u V := lt_min hu hV
  have hwu : min u V ≤ u := min_le_left _ _
  have hwV : min u V ≤ V := min_le_right _ _
  set w := min u V
  have hc : Continuous fun v : ℝ => max 0 ((v - v₀) * (w - v)) := by fun_prop
  have hn : ∀ v : ℝ, 0 ≤ max 0 ((v - v₀) * (w - v)) := fun v => le_max_left _ _
  have h1 := h _ hc hn
  have hi : IntegrableOn (fun v : ℝ => max 0 ((v - v₀) * (w - v))) (Ioo 0 V) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpos : 0 < ∫ v in Ioo 0 V, max 0 ((v - v₀) * (w - v)) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn) hi]
    have hs : Ioo v₀ w ⊆ (Function.support fun v : ℝ => max 0 ((v - v₀) * (w - v))) ∩ Ioo 0 V := by
      intro v hv
      refine ⟨?_, h0.trans hv.1, hv.2.trans_le hwV⟩
      have h2 : 0 < (v - v₀) * (w - v) := mul_pos (by linarith [hv.1]) (by linarith [hv.2])
      exact (lt_max_of_lt_right h2).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have h2 : ∫ v in Ioo 0 V, max 0 ((v - v₀) * (w - v)) * D v ≤
      ∫ v in Ioo 0 V, max 0 ((v - v₀) * (w - v)) * (D v₀ / 2) := by
    refine setIntegral_mono_on (integrableOn_cont_mul hD hc) (hi.mul_const _)
      measurableSet_Ioo fun x _ => ?_
    by_cases hx : x ∈ Ico v₀ u
    · exact mul_le_mul_of_nonneg_left (le_of_lt (hsub hx)) (hn x)
    · have h3 : (x - v₀) * (w - x) ≤ 0 := by
        rcases lt_or_ge x v₀ with h4 | h4
        · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        · have h5 : u ≤ x := by
            by_contra h6
            exact hx ⟨h4, not_le.1 h6⟩
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rw [max_eq_left h3]
      simp
  rw [integral_mul_const] at h2
  nlinarith

/-- The primitive of a polynomial that is nonnegative on `[0, V]` is monotone there. -/
theorem prim_mono (q : Polynomial ℝ) {V : ℝ} (hq : ∀ x ∈ Icc 0 V, 0 ≤ q.eval x) :
    MonotoneOn (fun w : ℝ => ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j / (j + 1) * w ^ (j + 1)) (Icc 0 V) := by
  have hd : ∀ w : ℝ, HasDerivAt (fun w : ℝ => ∑ j ∈ Finset.range (q.natDegree + 1),
      q.coeff j / (j + 1) * w ^ (j + 1)) (q.eval w) w := by
    intro w
    rw [Polynomial.eval_eq_sum_range]
    refine HasDerivAt.fun_sum fun j _ => ?_
    have h1 := (hasDerivAt_pow (j + 1) w).const_mul (q.coeff j / (j + 1))
    have h2 : q.coeff j / (j + 1) * (((j + 1 : ℕ) : ℝ) * w ^ (j + 1 - 1)) =
        q.coeff j * w ^ j := by
      have h3 : (j : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    rwa [h2] at h1
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 V)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [(hd x).deriv]
  exact hq x (interior_subset hx)

end M14
