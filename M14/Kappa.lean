module

public import M14.Struct
public import M14.Half

/-! # The Jensen defect of the pencil `(Z - z) + u (Z - z)ᴴ` -/

open Matrix MeasureTheory Set

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- Circle average of `log |det ((Z - z) + u (Z - z)ᴴ)|` minus its value at `u = 0`. -/
def kap (Z : Mat (Fin d)) (z : ℂ) : ℝ :=
  Real.circleAverage (fun u => Real.log ‖((Z - z • (1 : Mat (Fin d))) +
    u • (Z - z • (1 : Mat (Fin d)))ᴴ).det‖) 0 1 - Real.log ‖(Z - z • (1 : Mat (Fin d))).det‖

/-- The polynomial `u ↦ det (M + u N)`. -/
def pol (M N : Mat (Fin d)) : Polynomial ℂ :=
  (M.map Polynomial.C + (Polynomial.X : Polynomial ℂ) • N.map Polynomial.C).det

theorem eval_pol (M N : Mat (Fin d)) (u : ℂ) : (pol M N).eval u = (M + u • N).det := by
  unfold pol
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [Polynomial.coe_evalRingHom, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]

theorem kap_eq_pol (Z : Mat (Fin d)) (z : ℂ) :
    kap Z z = (pol (Z - z • (1 : Mat (Fin d))) (Z - z • (1 : Mat (Fin d)))ᴴ).logMahlerMeasure -
      Real.log ‖(Z - z • (1 : Mat (Fin d))).det‖ := by
  unfold kap
  rw [Polynomial.logMahlerMeasure_def]
  simp only [eval_pol]

/-- `log |p(0)|` from the roots. -/
theorem log_eval_zero {p : Polynomial ℂ} (h : p.eval 0 ≠ 0) :
    Real.log ‖p.eval 0‖ = Real.log ‖p.leadingCoeff‖ +
      (p.roots.map fun a => Real.log ‖a‖).sum := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h
  have h1 : ‖p.eval 0‖ = ‖p.leadingCoeff‖ * (p.roots.map fun a => ‖a‖).prod := by
    rw [(IsAlgClosed.splits p).eval_eq_prod_roots 0, norm_mul]
    congr 1
    rw [← coe_nnNorm, ← nnNormHom_apply, map_multiset_prod, Multiset.map_map,
      NNReal.coe_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, zero_sub, nnNormHom_apply, coe_nnNorm, norm_neg]
  have h2 : ∀ x ∈ p.roots.map (fun a => ‖a‖), x ≠ 0 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    intro h0
    rw [norm_eq_zero] at h0
    subst h0
    exact h (Polynomial.isRoot_of_mem_roots ha)
  rw [h1, Real.log_mul (by simpa using hp) (Multiset.prod_ne_zero fun h0 => h2 0 h0 rfl),
    Real.log_multiset_prod h2, Multiset.map_map]
  rfl

theorem kap_nonneg (Z : Mat (Fin d)) {z : ℂ} (h : (Z - z • (1 : Mat (Fin d))).det ≠ 0) :
    0 ≤ kap Z z := by
  have h0 : (pol (Z - z • (1 : Mat (Fin d))) (Z - z • (1 : Mat (Fin d)))ᴴ).eval 0 =
      (Z - z • (1 : Mat (Fin d))).det := by simp [eval_pol]
  rw [kap_eq_pol, ← h0, log_eval_zero (h0 ▸ h),
    Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, add_sub_add_left_eq_sub,
    sub_nonneg]
  exact Multiset.sum_map_le_sum_map _ _ fun a _ => le_max_right _ _

theorem kap_eq_zero (Z : Mat (Fin d)) {z : ℂ}
    (h : ∀ x : Fin d → ℂ, x ≠ 0 → star x ⬝ᵥ (Z - z • (1 : Mat (Fin d))) *ᵥ x ≠ 0) :
    kap Z z = 0 := by
  rw [kap_eq_pol]
  generalize Z - z • (1 : Mat (Fin d)) = M at h
  have hd : M.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact h x hx (by rw [h1, dotProduct_zero])
  have h0 : (pol M Mᴴ).eval 0 = M.det := by simp [eval_pol]
  rw [← h0, log_eval_zero (h0 ▸ hd),
    Polynomial.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots, add_sub_add_left_eq_sub,
    sub_eq_zero]
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  have h2 : (M + r • Mᴴ).det = 0 := by
    rw [← eval_pol]
    exact Polynomial.isRoot_of_mem_roots hr
  obtain ⟨x, hx, h3⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h2
  have h4 : star x ⬝ᵥ Mᴴ *ᵥ x = star (star x ⬝ᵥ M *ᵥ x) := by
    rw [← star_dotProduct, star_mulVec, dotProduct_mulVec]
  have h5 : star x ⬝ᵥ M *ᵥ x + r * star (star x ⬝ᵥ M *ᵥ x) = 0 := by
    rw [← h4, ← smul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← dotProduct_add, ← add_mulVec,
      h3, dotProduct_zero]
  have h6 : ‖r‖ = 1 := by
    have h7 : ‖star x ⬝ᵥ M *ᵥ x‖ = ‖r‖ * ‖star x ⬝ᵥ M *ᵥ x‖ := by
      have h9 := congrArg norm (eq_neg_of_add_eq_zero_left h5)
      rwa [norm_neg, norm_mul, norm_star] at h9
    have h8 : ‖star x ⬝ᵥ M *ᵥ x‖ ≠ 0 := norm_ne_zero_iff.2 (h x hx)
    exact mul_right_cancel₀ h8 (by rw [← h7, one_mul])
  rw [h6]
  simp [Real.posLog]

/-- Circle averages over the unit circle do not change under rotation. -/
theorem circleAverage_rot (f : ℂ → ℝ) {c : ℂ} (hc : ‖c‖ = 1) :
    Real.circleAverage (fun u => f (c * u)) 0 1 = Real.circleAverage f 0 1 := by
  rw [Real.circleAverage_eq_integral_add (f := f) c.arg, Real.circleAverage_def]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1 : c = Complex.exp (c.arg * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I c
    rw [hc] at this
    simpa using this.symm
  have h2 : c * circleMap 0 1 θ = circleMap 0 1 (θ + c.arg) := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
    nth_rw 1 [h1]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [h2]

theorem kap_smul (Z : Mat (Fin d)) {w : ℂ} (hw : w ≠ 0) {z : ℂ}
    (h : (Z - z • (1 : Mat (Fin d))).det ≠ 0) : kap (w • Z) (w * z) = kap Z z := by
  have hM : w • Z - (w * z) • (1 : Mat (Fin d)) = w • (Z - z • (1 : Mat (Fin d))) := by
    rw [smul_sub, smul_smul]
  rw [kap_eq_pol, kap_eq_pol, hM]
  generalize Z - z • (1 : Mat (Fin d)) = M at h
  have hs : star w ≠ 0 := star_ne_zero.2 hw
  set c : ℂ := star w / w with hcdef
  have hc : ‖c‖ = 1 := by
    rw [hcdef, norm_div, norm_star, div_self (norm_ne_zero_iff.2 hw)]
  have hwd : w ^ d ≠ 0 := pow_ne_zero _ hw
  set q : Polynomial ℂ := (pol M Mᴴ).comp (Polynomial.C c * Polynomial.X) with hq
  have hqe : ∀ u, q.eval u = (pol M Mᴴ).eval (c * u) := by
    intro u
    simp [hq]
  have hq0 : q ≠ 0 := by
    intro h0
    have h1 := hqe 0
    rw [h0] at h1
    simp [eval_pol] at h1
    exact h h1.symm
  have hp : pol (w • M) (w • M)ᴴ = Polynomial.C (w ^ d) * q := by
    refine Polynomial.funext fun u => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, hqe, eval_pol, eval_pol, conjTranspose_smul]
    have h1 : w • M + u • star w • Mᴴ = w • (M + (c * u) • Mᴴ) := by
      rw [smul_add, smul_smul, smul_smul]
      congr 2
      rw [hcdef]
      field_simp
    rw [h1, det_smul, Fintype.card_fin]
  have hL : q.logMahlerMeasure = (pol M Mᴴ).logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_def, Polynomial.logMahlerMeasure_def]
    simp only [hqe]
    exact circleAverage_rot (fun u => Real.log ‖(pol M Mᴴ).eval u‖) hc
  rw [hp, Polynomial.logMahlerMeasure_C_mul hwd hq0, hL, det_smul, Fintype.card_fin, norm_mul,
    Real.log_mul (norm_ne_zero_iff.2 hwd) (norm_ne_zero_iff.2 h)]
  ring

theorem measurable_kap (Z : Mat (Fin d)) : Measurable (kap Z) := by
  have h1 : Continuous fun p : ℂ × ℝ => ((Z - p.1 • (1 : Mat (Fin d))) +
      circleMap 0 1 p.2 • (Z - p.1 • (1 : Mat (Fin d)))ᴴ).det := by
    have h2 : Continuous fun p : ℂ × ℝ => Z - p.1 • (1 : Mat (Fin d)) :=
      continuous_const.sub (continuous_fst.smul continuous_const)
    have h3 : Continuous fun p : ℂ × ℝ => circleMap 0 1 p.2 :=
      (continuous_circleMap 0 1).comp continuous_snd
    exact (h2.add (h3.smul h2.matrix_conjTranspose)).matrix_det
  have h4 : StronglyMeasurable fun p : ℂ × ℝ => Real.log ‖((Z - p.1 • (1 : Mat (Fin d))) +
      circleMap 0 1 p.2 • (Z - p.1 • (1 : Mat (Fin d)))ᴴ).det‖ :=
    (Real.measurable_log.comp h1.norm.measurable).stronglyMeasurable
  have h5 := (h4.integral_prod_right' (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).measurable
  have h6 : Continuous fun z : ℂ => (Z - z • (1 : Mat (Fin d))).det :=
    (continuous_const.sub (continuous_id.smul continuous_const)).matrix_det
  have h7 : Measurable fun z : ℂ => Real.log ‖(Z - z • (1 : Mat (Fin d))).det‖ :=
    Real.measurable_log.comp h6.norm.measurable
  have h8 : kap Z = fun z => (2 * Real.pi)⁻¹ * (∫ θ in Ioc 0 (2 * Real.pi),
      Real.log ‖((Z - z • (1 : Mat (Fin d))) +
        circleMap 0 1 θ • (Z - z • (1 : Mat (Fin d)))ᴴ).det‖) -
      Real.log ‖(Z - z • (1 : Mat (Fin d))).det‖ := by
    funext z
    unfold kap
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity), smul_eq_mul]
  rw [h8]
  exact (h5.const_mul _).sub h7

theorem integral_cau_one : ∫ y : ℝ, cau 1 y = 1 := by
  have h := circleAverage_eq fun _ => 1
  rw [Real.circleAverage_const] at h
  simpa using h.symm

theorem integrable_cau_one : Integrable (cau 1) :=
  Integrable.of_integral_ne_zero (by rw [integral_cau_one]; exact one_ne_zero)

/-- A nonzero polynomial has almost no real roots. -/
theorem ae_eval_ne {p : Polynomial ℂ} (hp : p ≠ 0) : ∀ᵐ y : ℝ, p.eval (y : ℂ) ≠ 0 := by
  have h1 : {x : ℂ | p.eval x = 0}.Finite := by
    refine (p.roots.toFinset.finite_toSet).subset fun x hx => ?_
    simpa [hp] using hx
  have h2 : {y : ℝ | p.eval (y : ℂ) = 0}.Finite :=
    h1.preimage Complex.ofReal_injective.injOn
  rw [ae_iff]
  simpa using h2.measure_zero volume

theorem integrable_log_eval {p : Polynomial ℂ} (hp : p ≠ 0) :
    Integrable fun y : ℝ => Real.log ‖p.eval (y : ℂ)‖ * cau 1 y := by
  have key : ∀ s : Multiset ℂ, Integrable fun y : ℝ =>
      Real.log ‖((s.map fun r => Polynomial.X - Polynomial.C r).prod).eval (y : ℂ)‖ * cau 1 y := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      refine ((integrable_log_cau one_pos r).add ih).congr ?_
      have hs : (s.map fun r => Polynomial.X - Polynomial.C r).prod ≠ 0 :=
        (Polynomial.monic_multiset_prod_of_monic _ _ fun r _ =>
          Polynomial.monic_X_sub_C r).ne_zero
      filter_upwards [ae_eval_ne hs, ae_eval_ne (Polynomial.X_sub_C_ne_zero r)] with y h1 h2
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
      rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, norm_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Real.log_mul (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 h1), Pi.add_apply]
      ring
  have hs : (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod ≠ 0 :=
    (Polynomial.monic_multiset_prod_of_monic _ _ fun r _ => Polynomial.monic_X_sub_C r).ne_zero
  refine ((integrable_cau_one.const_mul (Real.log ‖p.leadingCoeff‖)).add (key p.roots)).congr ?_
  filter_upwards [ae_eval_ne hs] with y h1
  have h2 : p.eval (y : ℂ) = p.leadingCoeff *
      ((p.roots.map fun r => Polynomial.X - Polynomial.C r).prod).eval (y : ℂ) := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    rw [Polynomial.eval_mul, Polynomial.eval_C]
  have h3 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  rw [h2, norm_mul, Real.log_mul (norm_ne_zero_iff.2 h3) (norm_ne_zero_iff.2 h1), Pi.add_apply]
  ring

theorem pol_ne_zero {P Q : Mat (Fin d)} (h : (P + Complex.I • Q).det ≠ 0) : pol P Q ≠ 0 := by
  intro h0
  rw [← eval_pol, h0] at h
  simp at h

theorem integrable_line {P Q : Mat (Fin d)} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : (P + Complex.I • Q).det ≠ 0) :
    Integrable fun y : ℝ => Real.log ‖(P + (y : ℂ) • Q).det‖ * cau 1 y := by
  have _ := hP
  have _ := hQ
  have h1 := integrable_log_eval (pol_ne_zero h)
  simpa only [eval_pol] using h1

theorem kap_line {P Q : Mat (Fin d)} (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (h : (P + Complex.I • Q).det ≠ 0) {Z : Mat (Fin d)} {z : ℂ}
    (hZ : Z - z • (1 : Mat (Fin d)) = P + Complex.I • Q) :
    kap Z z = (∫ y : ℝ, Real.log ‖(P + (y : ℂ) • Q).det‖ * cau 1 y) -
      Real.log ‖(P + Complex.I • Q).det‖ := by
  unfold kap
  rw [hZ, circleAverage_eq]
  congr 1
  have hI := integrable_log_cau one_pos (-Complex.I)
  have hJ : ∫ a : ℝ, Real.log ‖(a : ℂ) - -Complex.I‖ * cau 1 a = Real.log 2 := by
    rw [integral_log_cau one_pos]
    have : ((-Complex.I).re ^ 2 + (|(-Complex.I).im| + 1) ^ 2 : ℝ) = 2 ^ 2 := by
      simp
      norm_num
    rw [this, Real.log_pow]
    push_cast
    ring
  have hK : ∀ᵐ y : ℝ, Real.log ‖(P + Complex.I • Q + ((1 + y * Complex.I) / (1 - y * Complex.I)) •
      (P + Complex.I • Q)ᴴ).det‖ * cau 1 y =
      d * (Real.log 2 * cau 1 y - Real.log ‖(y : ℂ) - -Complex.I‖ * cau 1 y) +
        Real.log ‖(P + (y : ℂ) • Q).det‖ * cau 1 y := by
    filter_upwards [ae_eval_ne (pol_ne_zero h)] with y hy
    rw [eval_pol] at hy
    have h1 : (1 - y * Complex.I : ℂ) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have h2 : (P + Complex.I • Q)ᴴ = P - Complex.I • Q := by
      rw [conjTranspose_add, conjTranspose_smul, hP.eq, hQ.eq, sub_eq_add_neg, ← neg_smul]
      simp
    have h3 : P + Complex.I • Q + ((1 + y * Complex.I) / (1 - y * Complex.I)) •
        (P + Complex.I • Q)ᴴ = (2 / (1 - y * Complex.I)) • (P + (y : ℂ) • Q) := by
      rw [h2]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]
      linear_combination (-2 * y * Q i j) * Complex.I_sq
    have h4 : ‖(1 - y * Complex.I : ℂ)‖ = ‖(y : ℂ) - -Complex.I‖ := by
      have : (y : ℂ) - -Complex.I = Complex.I * (1 - y * Complex.I) := by
        linear_combination (y : ℂ) * Complex.I_sq
      rw [this, norm_mul, Complex.norm_I, one_mul]
    have h5 : (2 / (1 - y * Complex.I) : ℂ) ≠ 0 := div_ne_zero two_ne_zero h1
    rw [h3, det_smul, Fintype.card_fin, norm_mul, norm_pow,
      Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.2 h5)) (norm_ne_zero_iff.2 hy), Real.log_pow,
      norm_div, Real.log_div (by simp) (norm_ne_zero_iff.2 h1), h4, Complex.norm_ofNat]
    ring
  have hD : Integrable fun y : ℝ =>
      (d : ℝ) * (Real.log 2 * cau 1 y - Real.log ‖(y : ℂ) - -Complex.I‖ * cau 1 y) :=
    ((integrable_cau_one.const_mul _).sub hI).const_mul _
  rw [integral_congr_ae hK, integral_add hD
    (integrable_line hP hQ h), integral_const_mul, integral_sub (integrable_cau_one.const_mul _) hI,
    integral_const_mul, hJ, integral_cau_one]
  ring

theorem norm_det_eq_roots (Z : Mat (Fin d)) (z : ℂ) :
    ‖(Z - z • (1 : Mat (Fin d))).det‖ = (Z.charpoly.roots.map fun r => ‖z - r‖).prod := by
  have h1 : ‖(Z - z • (1 : Mat (Fin d))).det‖ = ‖Z.charpoly.eval z‖ := by
    have h2 : Z - z • (1 : Mat (Fin d)) = -(Matrix.scalar (Fin d) z - Z) := by
      rw [neg_sub, smul_one_eq_diagonal]
      rfl
    rw [eval_charpoly, h2, det_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [h1, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (charpoly_monic Z), ← coe_nnNorm,
    ← nnNormHom_apply, map_multiset_prod, Multiset.map_map, NNReal.coe_multiset_prod,
    Multiset.map_map]
  rfl

end M14
