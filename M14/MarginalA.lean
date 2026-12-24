module

public import M14.KapCau

/-! # Marginal, part A: the eigenvalue term as the width goes to infinity -/

open Matrix MeasureTheory Set Filter Topology

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- `log (1 + x ^ 2) / 2`. -/
def mgG (x : ℝ) : ℝ := Real.log (1 + x ^ 2) / 2

theorem mgG_nonneg (x : ℝ) : 0 ≤ mgG x :=
  div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg x])) (by norm_num)

theorem mgG_continuous : Continuous mgG :=
  (Continuous.log (by fun_prop) fun x => by positivity).div_const 2

theorem mgG_le_add (x y : ℝ) : mgG x ≤ mgG y + |x - y| := by
  have ht := abs_nonneg (x - y)
  have hy := abs_nonneg y
  have h1 : |x| ≤ |y| + |x - y| := by
    have := abs_add_le y (x - y)
    rwa [add_sub_cancel] at this
  have h2 : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg x) h1 2
  have h3 : 1 + x ^ 2 ≤ (1 + y ^ 2) * (1 + |x - y|) ^ 2 := by
    have h4 : 2 * |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    have h5 := mul_le_mul_of_nonneg_right h4 ht
    have h6 : 0 ≤ y ^ 2 * |x - y| ^ 2 := by positivity
    nlinarith [sq_abs y]
  have h4 : Real.log (1 + x ^ 2) ≤ Real.log (1 + y ^ 2) + 2 * Real.log (1 + |x - y|) := by
    have h5 := Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h5
    exact_mod_cast h5
  have h5 : Real.log (1 + |x - y|) ≤ |x - y| := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + |x - y| by positivity)
    linarith
  unfold mgG
  linarith

theorem mgG_lip (x y : ℝ) : |mgG x - mgG y| ≤ |x - y| := by
  have h1 := mgG_le_add x y
  have h2 := mgG_le_add y x
  rw [abs_sub_comm y x] at h2
  rw [abs_le]
  constructor <;> linarith

theorem mgG_split {z p q : ℝ} (h : |z| ≤ p + q) :
    mgG z ≤ 2 * p ^ 2 + Real.log (1 + (2 * q) ^ 2) / 2 := by
  have h2 : z ^ 2 ≤ (p + q) ^ 2 := by
    rw [← sq_abs z]
    exact pow_le_pow_left₀ (abs_nonneg z) h 2
  have h3 : 1 + z ^ 2 ≤ (1 + (2 * p) ^ 2) * (1 + (2 * q) ^ 2) := by
    have h6 : 0 ≤ p ^ 2 * q ^ 2 := by positivity
    nlinarith [sq_nonneg (p - q), sq_nonneg p, sq_nonneg q]
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity) (by positivity)] at h4
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + (2 * p) ^ 2 by positivity)
  unfold mgG
  linarith

theorem mg_form (A S : Mat (Fin d)) (y : ℝ) (x : Fin d → ℂ) :
    (star x ⬝ᵥ pencil A S 1 y *ᵥ x).re =
      (star x ⬝ᵥ A *ᵥ x).re + y * (star x ⬝ᵥ S *ᵥ x).re := by
  unfold pencil
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp

theorem mg_form' (S : Mat (Fin d)) (y : ℝ) (x : Fin d → ℂ) :
    (star x ⬝ᵥ ((y : ℂ) • S) *ᵥ x).re = y * (star x ⬝ᵥ S *ᵥ x).re := by
  rw [smul_mulVec, dotProduct_smul]
  simp

theorem mg_norm_nonneg (x : Fin d → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  have h : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
    simp [dotProduct, Complex.sq_norm, Complex.normSq_apply]
  rw [h]
  positivity

theorem mg_eig_abs {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {c c' : ℝ}
    (h1 : FormIn A (-c) c) (h2 : FormIn S (-c') c') (y : ℝ) (i : Fin d) :
    |(pencil_herm hA hS 1 y).eigenvalues i| ≤ c + c' * |y| := by
  have h : FormIn (pencil A S 1 y) (-(c + c' * |y|)) (c + c' * |y|) := by
    intro x
    rw [mg_form]
    have h3 := h1 x
    have h4 := h2 x
    have h5 : |y * (star x ⬝ᵥ S *ᵥ x).re| ≤ |y| * (c' * (star x ⬝ᵥ x).re) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg y)
      rw [abs_le]
      constructor <;> linarith [h4.1, h4.2]
    have h6 := abs_le.1 h5
    constructor <;> nlinarith [h3.1, h3.2, h6.1, h6.2]
  exact abs_le.2 (FormIn.eigenvalues_mem _ h i)

theorem mg_eig_diff {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {c : ℝ}
    (h1 : FormIn A (-c) c) (y : ℝ) (hy : ((y : ℂ) • S).IsHermitian) (i : Fin d) :
    |(pencil_herm hA hS 1 y).eigenvalues i - hy.eigenvalues i| ≤ c := by
  have h2 : (pencil_herm hA hS 1 y).eigenvalues i ≤ hy.eigenvalues i + c := by
    refine weyl _ _ (fun x => ?_) i
    rw [mg_form, mg_form']
    linarith [(h1 x).2]
  have h3 : hy.eigenvalues i ≤ (pencil_herm hA hS 1 y).eigenvalues i + c := by
    refine weyl _ _ (fun x => ?_) i
    rw [mg_form, mg_form']
    linarith [(h1 x).1]
  rw [abs_le]
  constructor <;> linarith

/-- The rescaled integrand of the eigenvalue term. -/
def mgF {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) (η v : ℝ) : ℝ :=
  (∑ i, mgG ((pencil_herm hA hS 1 (η * v)).eigenvalues i / η)) * (η ^ 2 / (η ^ 2 * v ^ 2 + 1))

/-- The dominating function. -/
def mgD (d : ℕ) (c c' v : ℝ) : ℝ :=
  d * (2 * c ^ 2 * (1 + v ^ 2)⁻¹ + Real.log (1 + (v * (2 * c')) ^ 2) / (2 * v ^ 2))

theorem mgD_integrable (d : ℕ) (c c' : ℝ) : Integrable (mgD d c c') :=
  ((integrable_inv_one_add_sq.const_mul (2 * c ^ 2)).add (integrable_log_sq (2 * c'))).const_mul _

theorem mgF_continuous {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) (η : ℝ) :
    Continuous (mgF hA hS η) := by
  unfold mgF
  refine Continuous.mul (continuous_finsetSum _ fun i _ => ?_) ?_
  · exact mgG_continuous.comp (((continuous_eigenvalues' hA hS 1 i).comp
      (continuous_const.mul continuous_id)).div_const η)
  · exact continuous_const.div (by fun_prop) fun v => by positivity

theorem mgF_bound {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {c c' : ℝ}
    (h1 : FormIn A (-c) c) (h2 : FormIn S (-c') c') {η v : ℝ} (hη : 1 ≤ η) (hv : v ≠ 0) :
    ‖mgF hA hS η v‖ ≤ mgD d c c' v := by
  have h0 : 0 < η := by linarith
  have hv2 : 0 < v ^ 2 := by positivity
  have hw : 0 ≤ η ^ 2 / (η ^ 2 * v ^ 2 + 1) := by positivity
  have hs : 0 ≤ ∑ i, mgG ((pencil_herm hA hS 1 (η * v)).eigenvalues i / η) :=
    Finset.sum_nonneg fun i _ => mgG_nonneg _
  unfold mgF mgD
  rw [Real.norm_of_nonneg (mul_nonneg hs hw), Finset.sum_mul]
  have key : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      mgG ((pencil_herm hA hS 1 (η * v)).eigenvalues i / η) * (η ^ 2 / (η ^ 2 * v ^ 2 + 1)) ≤
        2 * c ^ 2 * (1 + v ^ 2)⁻¹ + Real.log (1 + (v * (2 * c')) ^ 2) / (2 * v ^ 2) := by
    intro i _
    have h3 : |(pencil_herm hA hS 1 (η * v)).eigenvalues i / η| ≤ c / η + c' * |v| := by
      rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
      refine (mg_eig_abs hA hS h1 h2 (η * v) i).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_pos h0]
      field_simp
    have h4 := mgG_split h3
    have h5 : (2 * (c' * |v|)) ^ 2 = (v * (2 * c')) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
      ring
    rw [h5] at h4
    have hl : 0 ≤ Real.log (1 + (v * (2 * c')) ^ 2) :=
      Real.log_nonneg (by nlinarith [sq_nonneg (v * (2 * c'))])
    refine (mul_le_mul_of_nonneg_right h4 hw).trans ?_
    rw [add_mul]
    refine add_le_add ?_ ?_
    · have h6 : 2 * (c / η) ^ 2 * (η ^ 2 / (η ^ 2 * v ^ 2 + 1)) =
          2 * c ^ 2 * (η ^ 2 * v ^ 2 + 1)⁻¹ := by
        field_simp
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine inv_anti₀ (by positivity) ?_
      nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hη : 1 ≤ η ^ 2) hv2.le]
    · have h6 : η ^ 2 / (η ^ 2 * v ^ 2 + 1) ≤ 1 / v ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) hv2]
        linarith
      calc _ ≤ Real.log (1 + (v * (2 * c')) ^ 2) / 2 * (1 / v ^ 2) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
        _ = _ := by field_simp
  refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mg_ae_ne : ∀ᵐ v : ℝ, v ≠ 0 := by
  rw [ae_iff]
  simp

theorem mgF_integrable {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {η : ℝ}
    (hη : 1 ≤ η) : Integrable (mgF hA hS η) := by
  obtain ⟨c, -, h1⟩ := exists_formIn A
  obtain ⟨c', -, h2⟩ := exists_formIn S
  refine (mgD_integrable d c c').mono' (mgF_continuous hA hS η).aestronglyMeasurable ?_
  filter_upwards [mg_ae_ne] with v hv
  exact mgF_bound hA hS h1 h2 hη hv

theorem mgF_tendsto {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) {v : ℝ}
    (hv : v ≠ 0) : Tendsto (fun η => mgF hA hS η v) atTop
      (𝓝 (∑ i, Real.log (1 + (v * hS.eigenvalues i) ^ 2) / (2 * v ^ 2))) := by
  obtain ⟨c, -, h1⟩ := exists_formIn A
  have hlim : (∑ i, Real.log (1 + (v * hS.eigenvalues i) ^ 2) / (2 * v ^ 2)) =
      (∑ i, mgG (v * hS.eigenvalues i)) * (1 / v ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold mgG
    field_simp
  rw [hlim]
  have hinv : Tendsto (fun η : ℝ => η⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  refine Tendsto.mul ?_ ?_
  · have h3 : Tendsto (fun η : ℝ => (d : ℝ) * c * η⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul ((d : ℝ) * c)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3
    filter_upwards [eventually_gt_atTop 0] with η hη
    have hy : (((η * v : ℝ) : ℂ) • S).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_smul, hS.eq]
      simp
    have h4 := sum_eigenvalues_smul hS (η * v) hy fun x => mgG (x / η)
    have h5 : ∑ i, mgG (v * hS.eigenvalues i) = ∑ i, mgG (hy.eigenvalues i / η) := by
      rw [h4]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      field_simp
    rw [h5, Real.dist_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h6 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        |mgG ((pencil_herm hA hS 1 (η * v)).eigenvalues i / η) - mgG (hy.eigenvalues i / η)| ≤
          c * η⁻¹ := by
      intro i _
      refine (mgG_lip _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hη, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mg_eig_diff hA hS h1 _ hy i) (by positivity)
    refine (Finset.sum_le_sum h6).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have h3 : Tendsto (fun η : ℝ => 1 / (v ^ 2 + η⁻¹ ^ 2)) atTop (𝓝 (1 / v ^ 2)) := by
      have h4 : Tendsto (fun η : ℝ => v ^ 2 + η⁻¹ ^ 2) atTop (𝓝 (v ^ 2)) := by
        simpa using (hinv.pow 2).const_add (v ^ 2)
      exact tendsto_const_nhds.div h4 (by positivity)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with η hη
    field_simp

/-- The limit of the eigenvalue term. -/
theorem mgF_integral_tendsto {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) :
    Tendsto (fun η => ∫ v, mgF hA hS η v) atTop (𝓝 (Real.pi * ∑ i, |hS.eigenvalues i|)) := by
  obtain ⟨c, -, h1⟩ := exists_formIn A
  obtain ⟨c', -, h2⟩ := exists_formIn S
  have h3 : Real.pi * ∑ i, |hS.eigenvalues i| =
      ∫ v : ℝ, ∑ i, Real.log (1 + (v * hS.eigenvalues i) ^ 2) / (2 * v ^ 2) := by
    rw [integral_finsetSum _ fun i _ => integrable_log_sq _, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (integral_log_sq _).symm
  rw [h3]
  refine tendsto_integral_filter_of_dominated_convergence (mgD d c c')
    (Eventually.of_forall fun η => (mgF_continuous hA hS η).aestronglyMeasurable) ?_
    (mgD_integrable d c c') ?_
  · filter_upwards [eventually_ge_atTop 1] with η hη
    filter_upwards [mg_ae_ne] with v hv
    exact mgF_bound hA hS h1 h2 hη hv
  · filter_upwards [mg_ae_ne] with v hv
    exact mgF_tendsto hA hS hv

end M14
