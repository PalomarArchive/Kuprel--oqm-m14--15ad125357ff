module

public import M14.Defs

/-! # The Lie–Trotter product formula -/

open Filter Topology

@[expose] public noncomputable section
namespace M14

section Banach

variable {R : Type*} [NormedRing R] [NormOneClass R]

theorem norm_pow_sub_pow_le {P Q : R} {M : ℝ} (hM : 1 ≤ M) (hP : ‖P‖ ≤ M) (hQ : ‖Q‖ ≤ M)
    (k : ℕ) : ‖P ^ k - Q ^ k‖ ≤ k * M ^ k * ‖P - Q‖ := by
  have hM0 : 0 ≤ M := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    have e : P ^ (k + 1) - Q ^ (k + 1) = P ^ k * (P - Q) + (P ^ k - Q ^ k) * Q := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖P ^ k * (P - Q)‖ ≤ M ^ (k + 1) * ‖P - Q‖ := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact ((norm_pow_le P k).trans (pow_le_pow_left₀ (norm_nonneg _) hP k)).trans
        (pow_le_pow_right₀ hM (Nat.le_succ k))
    have h2 : ‖(P ^ k - Q ^ k) * Q‖ ≤ (k * M ^ k * ‖P - Q‖) * M :=
      (norm_mul_le _ _).trans (mul_le_mul ih hQ (norm_nonneg _) (by positivity))
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast
    ring

variable [NormedAlgebra ℂ R]

/-- Two curves through `1` with the same derivative have the same scaled powers in the limit. -/
theorem tendsto_pow_sub_pow {F G : ℂ → R} {D : R} (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hF : HasDerivAt F D 0) (hG : HasDerivAt G D 0) :
    Tendsto (fun k : ℕ => F (1 / (k : ℂ)) ^ k - G (1 / (k : ℂ)) ^ k) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ => (1 / (k : ℂ))) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have bound : ∀ {F : ℂ → R}, F 0 = 1 → HasDerivAt F D 0 →
      ∀ᶠ t in 𝓝 (0 : ℂ), ‖F t‖ ≤ 1 + (‖D‖ + 1) * ‖t‖ := by
    intro F hF0 hF
    have h := (hasDerivAt_iff_isLittleO.1 hF).def (c := 1) one_pos
    filter_upwards [h] with t ht
    rw [hF0, sub_zero, one_mul] at ht
    have e : F t = 1 + t • D + (F t - 1 - t • D) := by abel
    calc ‖F t‖ = ‖1 + t • D + (F t - 1 - t • D)‖ := by rw [← e]
      _ ≤ ‖(1 : R)‖ + ‖t • D‖ + ‖F t - 1 - t • D‖ := norm_add₃_le
      _ ≤ 1 + ‖t‖ * ‖D‖ + ‖t‖ := by
        rw [norm_one, norm_smul]; linarith
      _ = 1 + (‖D‖ + 1) * ‖t‖ := by ring
  have hdiff : (fun t => F t - G t) =o[𝓝 0] fun t : ℂ => t := by
    have h := hasDerivAt_iff_isLittleO.1 (hF.sub hG)
    simpa [hF0, hG0] using h
  set C := ‖D‖ + 1 with hC
  have hC0 : 0 ≤ C := by positivity
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
  intro ε hε
  have hc : 0 < ε / (2 * Real.exp C) := by positivity
  have hev := hlim.eventually
    ((bound hF0 hF).and ((bound hG0 hG).and (hdiff.def hc)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 1))
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, hk1⟩ := hN k hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hnk : ‖(1 / (k : ℂ))‖ = 1 / (k : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [hnk] at h1 h2 h3
  have hM : 1 ≤ 1 + C * (1 / (k : ℝ)) := by
    have : 0 ≤ C * (1 / (k : ℝ)) := by positivity
    linarith
  have hexp : (1 + C * (1 / (k : ℝ))) ^ k ≤ Real.exp C := by
    have h4 : 1 + C * (1 / (k : ℝ)) ≤ Real.exp (C * (1 / (k : ℝ))) := by
      have := Real.add_one_le_exp (C * (1 / (k : ℝ)))
      linarith
    calc (1 + C * (1 / (k : ℝ))) ^ k ≤ Real.exp (C * (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by linarith) h4 k
      _ = Real.exp C := by
          rw [← Real.exp_natCast_mul]; congr 1; field_simp
  have h5 := norm_pow_sub_pow_le hM h1 h2 k
  rw [dist_zero_right, norm_norm]
  refine h5.trans_lt ?_
  calc (k : ℝ) * (1 + C * (1 / (k : ℝ))) ^ k * ‖F (1 / (k : ℂ)) - G (1 / (k : ℂ))‖
      ≤ (k : ℝ) * Real.exp C * (ε / (2 * Real.exp C) * (1 / (k : ℝ))) := by gcongr
    _ = ε / 2 := by
        have := (Real.exp_pos C).ne'
        field_simp
    _ < ε := by linarith

/-- The Lie–Trotter formula in a Banach algebra. -/
theorem lie_trotter [CompleteSpace R] (H J : R) :
    Tendsto (fun k : ℕ => (NormedSpace.exp ((1 / k : ℂ) • H) *
      NormedSpace.exp ((1 / k : ℂ) • J)) ^ k) atTop (𝓝 (NormedSpace.exp (H + J))) := by
  have hF : HasDerivAt (fun t : ℂ => NormedSpace.exp (t • H) * NormedSpace.exp (t • J))
      (H + J) 0 := by
    have h := (hasDerivAt_exp_smul_const (𝕂 := ℂ) H 0).mul
      (hasDerivAt_exp_smul_const (𝕂 := ℂ) J 0)
    refine HasDerivAt.congr_deriv (f := fun t : ℂ => _) h ?_
    simp [NormedSpace.exp_zero]
  have hG : HasDerivAt (fun t : ℂ => NormedSpace.exp (t • (H + J))) (H + J) 0 := by
    have h := hasDerivAt_exp_smul_const (𝕂 := ℂ) (H + J) 0
    simpa [NormedSpace.exp_zero] using h
  have h := tendsto_pow_sub_pow (by simp [NormedSpace.exp_zero]) (by simp [NormedSpace.exp_zero])
    hF hG
  have h2 := h.add_const (NormedSpace.exp (H + J))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have e : NormedSpace.exp ((1 / (k : ℂ)) • (H + J)) ^ k = NormedSpace.exp (H + J) := by
    let _ : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_one_div_cancel hk0,
      one_smul]
  rw [e, sub_add_cancel]

end Banach

variable {d : ℕ}

open scoped Matrix.Norms.Operator in
/-- The Lie–Trotter formula for the real part of the trace. -/
theorem trotter_trace_tendsto (H J : Mat (Fin d)) :
    Tendsto (fun k : ℕ => ((NormedSpace.exp ((1 / k : ℂ) • H) *
      NormedSpace.exp ((1 / k : ℂ) • J)) ^ k).trace.re) atTop
      (𝓝 (NormedSpace.exp (H + J)).trace.re) := by
  rcases isEmpty_or_nonempty (Fin d) with hd | hd
  · simp [Matrix.trace]
  · have : CompleteSpace (Mat (Fin d)) := FiniteDimensional.completeSpace ℂ _
    have h := lie_trotter H J
    have hc : Continuous fun A : Mat (Fin d) => A.trace.re :=
      Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)
    exact (hc.tendsto _).comp h

end M14
