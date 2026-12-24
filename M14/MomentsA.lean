module

public import M14.Beta
public import M14.Spec

/-! # The moments of the lower piece: bounds and the integral over the cut -/

open Matrix MeasureTheory Set Filter Topology

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

theorem cut_anti (m : ℕ) {v w : ℝ} (hv : 0 < v) (h : v ≤ w) : cut m w ≤ cut m v := by
  unfold cut
  apply Real.rpow_le_rpow_of_nonpos hv h
  have : 0 ≤ 1 / (m : ℝ) := by positivity
  linarith

theorem continuousAt_cut (m : ℕ) {v : ℝ} (hv : 0 < v) : ContinuousAt (cut m) v :=
  Real.continuousAt_rpow_const _ _ (Or.inl hv.ne')

theorem measurable_lLow (p : ℝ) (m : ℕ) :
    Measurable fun z : ℝ × (ℝ × ℝ) => lLow p (cut m z.1) z.2 := by
  unfold lLow lap cut
  refine Measurable.ite (measurableSet_lt ?_ ?_) ?_ ?_ <;> fun_prop

/-- The Laplacian of the lower piece is bounded on the box, uniformly in the cut. -/
theorem lLow_bound {p lo r : ℝ} (hp : 0 ≤ p) (hlo : 0 < lo) (hr : 0 < r) {x : ℝ × ℝ}
    (h1 : lo ≤ x.1) (h2 : lo ≤ x.2) : ‖lLow p r x‖ ≤ (|p * (p - 1)| + p + 1) / lo ^ 2 := by
  have h1' : 0 < x.1 := hlo.trans_le h1
  have h2' : 0 < x.2 := hlo.trans_le h2
  have hC : 0 ≤ (|p * (p - 1)| + p + 1) / lo ^ 2 := by positivity
  unfold lLow
  split_ifs with h
  · have hw0 : 0 ≤ x.1 ^ p * x.2 / r := by positivity
    have hw1 : x.1 ^ p * x.2 / r ≤ 1 := (div_le_one hr).2 h.le
    have e : p * (p - 1) * x.1 ^ (p - 2) * x.2 / r =
        p * (p - 1) * ((x.1 ^ p * x.2 / r) * (1 / x.1 ^ 2)) := by
      have : x.1 ^ (p - 2) = x.1 ^ p / x.1 ^ 2 := by
        rw [Real.rpow_sub h1', Real.rpow_two]
      rw [this]
      ring
    have i1 : 1 / x.1 ^ 2 ≤ 1 / lo ^ 2 := by gcongr
    have i2 : 1 / x.2 ^ 2 ≤ 1 / lo ^ 2 := by gcongr
    have i3 : |p * (p - 1) * ((x.1 ^ p * x.2 / r) * (1 / x.1 ^ 2))| ≤
        |p * (p - 1)| * (1 * (1 / lo ^ 2)) := by
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (x.1 ^ p * x.2 / r) * (1 / x.1 ^ 2) by positivity)]
      gcongr
    have i4 : |p / x.1 ^ 2| ≤ p * (1 / lo ^ 2) := by
      rw [abs_of_nonneg (by positivity), div_eq_mul_one_div]
      gcongr
    have i5 : |1 / x.2 ^ 2| ≤ 1 / lo ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact i2
    unfold lap
    rw [e, Real.norm_eq_abs]
    calc _ ≤ |p * (p - 1)| * (1 * (1 / lo ^ 2)) + p * (1 / lo ^ 2) + 1 / lo ^ 2 :=
          (abs_add_three _ _ _).trans (by gcongr)
      _ = _ := by ring
  · simpa using hC

/-- The Laplacian part is integrable in the cut and the point together. -/
theorem Planar.integrable_lLow_prod {A B : Mat (Fin d)} (P : Planar A B) {p : ℝ} (hp : 0 ≤ p)
    (m k : ℕ) (V : ℝ) :
    Integrable (Function.uncurry fun (v : ℝ) (x : ℝ × ℝ) => v ^ (k - 1) * lLow p (cut m v) x)
      ((volume.restrict (Ioo 0 V)).prod P.mu) := by
  have := P.fin
  have hm : Measurable
      (Function.uncurry fun (v : ℝ) (x : ℝ × ℝ) => v ^ (k - 1) * lLow p (cut m v) x) :=
    (measurable_fst.pow_const _).mul (measurable_lLow p m)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (V ^ (k - 1) * ((|p * (p - 1)| + p + 1) / P.lo ^ 2)) ?_
  have a1 : ∀ᵐ z ∂((volume.restrict (Ioo 0 V)).prod P.mu), z.1 ∈ Ioo 0 V :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
  have a2 : ∀ᵐ z ∂((volume.restrict (Ioo 0 V)).prod P.mu),
      z.2 ∈ Icc P.lo P.hi ×ˢ Icc P.lo P.hi := Measure.quasiMeasurePreserving_snd.ae P.supp
  filter_upwards [a1, a2] with z h1 h2
  have h3 := lLow_bound hp P.lo_pos (cut_pos m h1.1) h2.1.1 h2.2.1
  have h4 : ‖z.1 ^ (k - 1)‖ ≤ V ^ (k - 1) := by
    rw [Real.norm_of_nonneg (pow_nonneg h1.1.le _)]
    exact pow_le_pow_left₀ h1.1.le h1.2.le _
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul h4 h3 (norm_nonneg _) ((norm_nonneg _).trans h4)

theorem right_cont_gLow (p : ℝ) (m : ℕ) {v : ℝ} (hv : 0 < v) {x : ℝ × ℝ} (h1 : 0 < x.1)
    (h2 : 0 < x.2) : ContinuousWithinAt (fun w => gLow p (cut m w) x) (Ici v) v := by
  have hc := continuousAt_cut m hv
  have hr := cut_pos m hv
  by_cases h : x.1 ^ p * x.2 < cut m v
  · have hx : 0 < x.1 ^ p * x.2 := mul_pos (Real.rpow_pos_of_pos h1 _) h2
    have hq : ContinuousAt (fun w => x.1 ^ p * x.2 / cut m w) v :=
      continuousAt_const.div hc hr.ne'
    have : ContinuousAt (fun w => psi (x.1 ^ p * x.2 / cut m w)) v := by
      unfold psi
      exact (hq.sub continuousAt_const).sub (hq.log (div_pos hx hr).ne')
    refine ContinuousAt.continuousWithinAt (this.congr ?_)
    filter_upwards [hc.eventually (lt_mem_nhds h)] with w hw
    simp [gLow, hw]
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun w hw => ?_) ?_
    · have := (cut_anti m hv hw).trans (not_lt.1 h)
      simp [gLow, not_lt.2 this]
    · simp [gLow, h]

theorem right_cont_lLow (p : ℝ) (m : ℕ) {v : ℝ} (hv : 0 < v) (x : ℝ × ℝ) :
    ContinuousWithinAt (fun w => lLow p (cut m w) x) (Ici v) v := by
  have hc := continuousAt_cut m hv
  have hr := cut_pos m hv
  by_cases h : x.1 ^ p * x.2 < cut m v
  · have : ContinuousAt (fun w => lap p (cut m w) x) v := by
      unfold lap
      exact ((continuousAt_const.div hc hr.ne').add continuousAt_const).add continuousAt_const
    refine ContinuousAt.continuousWithinAt (this.congr ?_)
    filter_upwards [hc.eventually (lt_mem_nhds h)] with w hw
    simp [lLow, hw]
  · refine (continuousWithinAt_const (b := (0 : ℝ))).congr (fun w hw => ?_) ?_
    · have := (cut_anti m hv hw).trans (not_lt.1 h)
      simp [lLow, not_lt.2 this]
    · simp [lLow, h]

end M14
