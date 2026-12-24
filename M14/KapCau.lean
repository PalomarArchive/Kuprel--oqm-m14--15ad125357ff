module

public import M14.Spec
public import M14.Kappa

/-! # The Cauchy average of the Jensen defect along a horizontal line -/

open Matrix MeasureTheory Set

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem sub_herm {B : Mat (Fin d)} (hB : B.IsHermitian) (b : ℝ) :
    (B - (b : ℂ) • (1 : Mat (Fin d))).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_sub, conjTranspose_smul, hB.eq]
  simp

theorem kc_cau_nonneg {η : ℝ} (hη : 0 < η) (y : ℝ) : 0 ≤ cau η y := by
  unfold cau
  positivity

theorem kc_measurable_cau (η : ℝ) : Measurable (cau η) := by
  unfold cau
  fun_prop

theorem kc_integrable_cau_one : Integrable (cau 1) := by
  have h := integrable_inv_one_add_sq.const_mul (Real.pi⁻¹)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  have h1 : (1 + y ^ 2 : ℝ) ≠ 0 := by positivity
  have h2 : (y ^ 2 + 1 ^ 2 : ℝ) ≠ 0 := by positivity
  have h3 := Real.pi_ne_zero
  simp only [cau]
  field_simp
  ring

theorem kc_norm (l a : ℝ) : ‖(a : ℂ) - (l : ℂ)‖ = |l - a| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

theorem kc_integrable_real {η : ℝ} (hη : 0 < η) (l : ℝ) :
    Integrable fun a : ℝ => Real.log |l - a| * cau η a := by
  simpa only [kc_norm] using integrable_log_cau hη (l : ℂ)

theorem kc_integral_real {η : ℝ} (hη : 0 < η) (l : ℝ) :
    ∫ a : ℝ, Real.log |l - a| * cau η a = Real.log (l ^ 2 + η ^ 2) / 2 := by
  have h := integral_log_cau hη (l : ℂ)
  simp only [kc_norm] at h
  simpa using h

/-- The kernel `log |l y - a|` is integrable for the product of two Cauchy laws. -/
theorem kc_integrable_prod {η : ℝ} (hη : 0 < η) {l : ℝ → ℝ} (hl : Continuous l) {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hb : ∀ y, |l y| ≤ c + c' * |y|) :
    Integrable (fun p : ℝ × ℝ => Real.log |l p.2 - p.1| * cau η p.1 * cau 1 p.2)
      (volume.prod volume) := by
  have hm : Measurable fun p : ℝ × ℝ => Real.log |l p.2 - p.1| * cau η p.1 * cau 1 p.2 := by
    have h1 : Measurable fun p : ℝ × ℝ => |l p.2 - p.1| := by
      have : Continuous fun p : ℝ × ℝ => |l p.2 - p.1| := by fun_prop
      exact this.measurable
    exact ((Real.measurable_log.comp h1).mul ((kc_measurable_cau η).comp measurable_fst)).mul
      ((kc_measurable_cau 1).comp measurable_snd)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y => (kc_integrable_real hη (l y)).mul_const (cau 1 y),
    ?_⟩
  obtain ⟨C, hC, hCb⟩ := integral_abs_log_cau_le hη
  have hdom : Integrable fun y : ℝ =>
      C * (1 + Real.sqrt c) * cau 1 y + C * Real.sqrt c' * (Real.sqrt |y| * cau 1 y) :=
    (kc_integrable_cau_one.const_mul _).add ((integrable_sqrt_cau one_pos).const_mul _)
  refine hdom.mono' hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have hq := kc_cau_nonneg one_pos y
  have e : ∫ a : ℝ, ‖Real.log |l y - a| * cau η a * cau 1 y‖ =
      (∫ a : ℝ, |Real.log (|l y - a|)| * cau η a) * cau 1 y := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq, abs_of_nonneg (kc_cau_nonneg hη a)]
  have hs : Real.sqrt |l y| ≤ Real.sqrt c + Real.sqrt c' * Real.sqrt |y| := by
    rw [← Real.sqrt_mul hc']
    refine (Real.sqrt_le_sqrt (hb y)).trans ?_
    have h1 := Real.sq_sqrt hc
    have h2 : Real.sqrt (c' * |y|) ^ 2 = c' * |y| := Real.sq_sqrt (by positivity)
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg (Real.sqrt_nonneg c) (Real.sqrt_nonneg (c' * |y|))]
  change ‖∫ a : ℝ, ‖Real.log |l y - a| * cau η a * cau 1 y‖‖ ≤ _
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e]
  calc _ ≤ C * (1 + Real.sqrt |l y|) * cau 1 y := mul_le_mul_of_nonneg_right (hCb _) hq
    _ ≤ C * (1 + (Real.sqrt c + Real.sqrt c' * Real.sqrt |y|)) * cau 1 y := by gcongr
    _ = _ := by ring

/-- The eigenvalues of `A + y S` grow at most linearly in `y`. -/
theorem kc_bound {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian) :
    ∃ c c' : ℝ, 0 ≤ c ∧ 0 ≤ c' ∧
      ∀ i y, |(pencil_herm hA hS 1 y).eigenvalues i| ≤ c + c' * |y| := by
  obtain ⟨c, hc, h1⟩ := exists_formIn A
  obtain ⟨c', hc', h2⟩ := exists_formIn S
  refine ⟨c, c', hc.le, hc'.le, fun i y => abs_le.2 ?_⟩
  have h : FormIn (pencil A S 1 y) (-(c + c' * |y|)) (c + c' * |y|) := by
    intro x
    obtain ⟨p1, p2⟩ := h1 x
    obtain ⟨q1, q2⟩ := h2 x
    have e : (star x ⬝ᵥ pencil A S 1 y *ᵥ x).re =
        (star x ⬝ᵥ A *ᵥ x).re + y * (star x ⬝ᵥ S *ᵥ x).re := by
      unfold pencil
      rw [add_mulVec, dotProduct_add, smul_mulVec, smul_mulVec, dotProduct_smul,
        dotProduct_smul]
      simp
    have hq : |y * (star x ⬝ᵥ S *ᵥ x).re| ≤ |y| * (c' * (star x ⬝ᵥ x).re) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, q2⟩) (abs_nonneg y)
    obtain ⟨r1, r2⟩ := abs_le.1 hq
    rw [e]
    constructor <;> nlinarith
  exact FormIn.eigenvalues_mem _ h i

/-- The Cauchy average of a finite sum of logarithms along the line of height `b`. -/
theorem kc_roots {η : ℝ} (hη : 0 < η) (b : ℝ) (m : Multiset ℂ) :
    (Integrable fun a : ℝ =>
      (m.map fun r => Real.log ‖(a + b * Complex.I : ℂ) - r‖).sum * cau η a) ∧
    ∫ a : ℝ, (m.map fun r => Real.log ‖(a + b * Complex.I : ℂ) - r‖).sum * cau η a =
      (m.map fun z => Real.log (z.re ^ 2 + (|z.im - b| + η) ^ 2) / 2).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : ∀ a : ℝ, (a + b * Complex.I : ℂ) - r = a - (r - b * Complex.I) := fun a => by ring
    have g1 := integrable_log_cau hη (r - b * Complex.I)
    have g2 := integral_log_cau hη (r - b * Complex.I)
    simp only [← e] at g1 g2
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    refine ⟨g1.add h1, ?_⟩
    rw [integral_add g1 h1, h2, g2]
    simp

theorem kc_log_prod (m : Multiset ℂ) (z : ℂ) (h : ∀ r ∈ m, z ≠ r) :
    (m.map fun r => ‖z - r‖).prod ≠ 0 ∧
    Real.log (m.map fun r => ‖z - r‖).prod = (m.map fun r => Real.log ‖z - r‖).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    obtain ⟨h1, h2⟩ := ih fun s hs => h s (Multiset.mem_cons_of_mem hs)
    have h3 : ‖z - r‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (h r (Multiset.mem_cons_self r m)))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    exact ⟨mul_ne_zero h3 h1, by rw [Real.log_mul h3 h1, h2]⟩

theorem kc_ae_ne (m : Multiset ℂ) (b : ℝ) :
    ∀ᵐ a : ℝ, ∀ r ∈ m, (a + b * Complex.I : ℂ) ≠ r := by
  have hf : ((fun z : ℂ => z.re) '' (m.toFinset : Set ℂ)).Finite :=
    m.toFinset.finite_toSet.image _
  filter_upwards [hf.countable.ae_notMem volume] with a ha r hr h
  exact ha ⟨r, by simpa using hr, by rw [← h]; simp⟩

/-- For almost every `a` the Jensen defect is a sum over the eigenvalues, integrated over the line,
minus a sum over the roots. -/
theorem kc_ae {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ) (η : ℝ) :
    ∀ᵐ a : ℝ, (∫ y : ℝ, ∑ i, Real.log |(pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i - a| *
        cau η a * cau 1 y) -
      ((A + Complex.I • B).charpoly.roots.map fun r =>
        Real.log ‖(a + b * Complex.I : ℂ) - r‖).sum * cau η a =
      kap (A + Complex.I • B) (a + b * Complex.I) * cau η a := by
  have hae : ∀ᵐ a : ℝ, ∀ᵐ y : ℝ, ∀ i,
      (pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i ≠ a := by
    rw [Measure.ae_ae_comm]
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [ae_all_iff]
      intro i
      filter_upwards [Measure.ae_ne volume
        ((pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i)] with a ha h
      exact ha h.symm
    · simp only [ofPred_forall]
      refine MeasurableSet.iInter fun i => ?_
      have hc := continuous_eigenvalues' hA (sub_herm hB b) 1 i
      exact (isOpen_ne_fun (hc.comp continuous_snd) continuous_fst).measurableSet
  filter_upwards [hae, kc_ae_ne (A + Complex.I • B).charpoly.roots b] with a h1 h2
  obtain ⟨g1, g2⟩ := kc_log_prod _ _ h2
  rw [← norm_det_eq_roots] at g1 g2
  have hZ : A + Complex.I • B - (a + b * Complex.I : ℂ) • (1 : Mat (Fin d)) =
      (A - (a : ℂ) • 1) + Complex.I • (B - (b : ℂ) • 1) := by module
  have hdet : ((A - (a : ℂ) • (1 : Mat (Fin d))) + Complex.I • (B - (b : ℂ) • 1)).det ≠ 0 := by
    rw [← hZ]
    exact norm_ne_zero_iff.1 g1
  rw [kap_line (sub_herm hA a) (sub_herm hB b) hdet hZ, ← hZ, g2, sub_mul, ← integral_mul_const]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h1] with y hy
  have hp : (A - (a : ℂ) • (1 : Mat (Fin d))) + (y : ℂ) • (B - (b : ℂ) • 1) =
      pencil A (B - (b : ℂ) • 1) 1 y - (a : ℂ) • 1 := by
    unfold pencil
    rw [Complex.ofReal_one]
    module
  rw [hp, norm_det_sub (pencil_herm hA (sub_herm hB b) 1 y), Real.log_prod
    (fun i _ => abs_ne_zero.2 (sub_ne_zero.2 (hy i))), Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem kc_integrable_sum {A S : Mat (Fin d)} (hA : A.IsHermitian) (hS : S.IsHermitian)
    {η : ℝ} (hη : 0 < η) :
    Integrable (fun p : ℝ × ℝ => ∑ i, Real.log |(pencil_herm hA hS 1 p.2).eigenvalues i - p.1| *
        cau η p.1 * cau 1 p.2) (volume.prod volume) := by
  obtain ⟨c, c', hc, hc', h⟩ := kc_bound hA hS
  exact integrable_finsetSum _ fun i _ =>
    kc_integrable_prod hη (continuous_eigenvalues' hA hS 1 i) hc hc' (h i)

theorem integrable_kap_cau {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    Integrable fun a : ℝ => kap (A + Complex.I • B) (a + b * Complex.I) * cau η a :=
  ((kc_integrable_sum hA (sub_herm hB b) hη).integral_prod_left.sub
    (kc_roots hη b _).1).congr (kc_ae hA hB b η)

theorem integral_kap_cau {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian) (b : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∫ a : ℝ, kap (A + Complex.I • B) (a + b * Complex.I) * cau η a =
      (∫ y : ℝ, (∑ i, Real.log ((pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i ^ 2 + η ^ 2) / 2)
        * cau 1 y) -
      ((A + Complex.I • B).charpoly.roots.map fun z =>
        Real.log (z.re ^ 2 + (|z.im - b| + η) ^ 2) / 2).sum := by
  have hF := kc_integrable_sum hA (sub_herm hB b) hη
  rw [← integral_congr_ae (kc_ae hA hB b η),
    integral_sub hF.integral_prod_left (kc_roots hη b _).1, (kc_roots hη b _).2]
  congr 1
  rw [integral_integral_swap (f := fun a y => ∑ i,
    Real.log |(pencil_herm hA (sub_herm hB b) 1 y).eigenvalues i - a| * cau η a * cau 1 y) hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_finsetSum _ fun i _ => (kc_integrable_real hη _).mul_const _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const, kc_integral_real hη]

end M14
