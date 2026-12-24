module

public import M14.Defs

/-! # A probability measure with the Raney moments -/

open MeasureTheory Set

@[expose] public noncomputable section
namespace M14

/-- The Beta function shifts by one factor. -/
lemma raney_beta_succ {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ProbabilityTheory.beta (c + 1) b = ProbabilityTheory.beta c b * (c / (c + b)) := by
  have hcb : 0 < c + b := add_pos hc hb
  have hG : Real.Gamma (c + b) ≠ 0 := (Real.Gamma_pos_of_pos hcb).ne'
  unfold ProbabilityTheory.beta
  rw [show c + 1 + b = (c + b) + 1 by ring, Real.Gamma_add_one hc.ne',
    Real.Gamma_add_one hcb.ne']
  field_simp

/-- The ratio of Beta functions as a finite product. -/
lemma raney_beta_add {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (k : ℕ) :
    ProbabilityTheory.beta (c + k) b = ProbabilityTheory.beta c b *
      ∏ l ∈ Finset.range k, (c + l) / (c + b + l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hck : 0 < c + k := by positivity
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, raney_beta_succ hck hb, ih,
      show c + k + b = c + b + k by ring]
    ring

lemma raney_betaPDFReal_nonneg {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (x : ℝ) :
    0 ≤ ProbabilityTheory.betaPDFReal c b x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (ProbabilityTheory.betaPDFReal_pos h.1 h.2 hc hb).le
  · simp [ProbabilityTheory.betaPDFReal, h]

lemma raney_integral_betaPDFReal {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    ∫ x, ProbabilityTheory.betaPDFReal c b x = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (raney_betaPDFReal_nonneg hc hb))
    (ProbabilityTheory.measurable_betaPDFReal c b).aestronglyMeasurable]
  have h := ProbabilityTheory.lintegral_betaPDF_eq_one hc hb
  unfold ProbabilityTheory.betaPDF at h
  rw [h, ENNReal.toReal_one]

/-- A law on `[0,1]` whose moments are ratios of rising factorials. -/
lemma raney_factor {c e : ℝ} (hc : 0 < c) (hce : c ≤ e) : ∃ ν : Measure ℝ,
    IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, x ∈ Icc (0 : ℝ) 1) ∧
    ∀ k : ℕ, ∫ x, x ^ k ∂ν = ∏ l ∈ Finset.range k, (c + l) / (e + l) := by
  rcases hce.eq_or_lt with rfl | hlt
  · refine ⟨Measure.dirac 1, inferInstance, ?_, fun k => ?_⟩
    · rw [ae_dirac_iff (p := fun x => x ∈ Icc (0 : ℝ) 1) measurableSet_Icc]
      simp
    · rw [integral_dirac, one_pow]
      symm
      refine Finset.prod_eq_one fun l _ => div_self ?_
      positivity
  · have hb : 0 < e - c := sub_pos.2 hlt
    have hmeas : Measurable (ProbabilityTheory.betaPDF c (e - c)) :=
      (ProbabilityTheory.measurable_betaPDFReal _ _).ennreal_ofReal
    refine ⟨ProbabilityTheory.betaMeasure c (e - c),
      ProbabilityTheory.isProbabilityMeasureBeta hc hb, ?_, fun k => ?_⟩
    · unfold ProbabilityTheory.betaMeasure
      rw [ae_withDensity_iff hmeas]
      refine Filter.Eventually.of_forall fun x hx => ⟨?_, ?_⟩
      · by_contra h
        exact hx (ProbabilityTheory.betaPDF_eq_zero_of_nonpos (not_le.1 h).le)
      · by_contra h
        exact hx (ProbabilityTheory.betaPDF_eq_zero_of_one_le (not_le.1 h).le)
    · have hB : 0 < ProbabilityTheory.beta c (e - c) := ProbabilityTheory.beta_pos hc hb
      have hck : 0 < c + k := by positivity
      have hBk : 0 < ProbabilityTheory.beta (c + k) (e - c) := ProbabilityTheory.beta_pos hck hb
      have hpt : ∀ x : ℝ, (ProbabilityTheory.betaPDF c (e - c) x).toReal • x ^ k =
          (ProbabilityTheory.beta (c + k) (e - c) / ProbabilityTheory.beta c (e - c)) *
            ProbabilityTheory.betaPDFReal (c + k) (e - c) x := by
        intro x
        unfold ProbabilityTheory.betaPDF
        rw [ENNReal.toReal_ofReal (raney_betaPDFReal_nonneg hc hb x), smul_eq_mul]
        by_cases h : 0 < x ∧ x < 1
        · rw [ProbabilityTheory.betaPDFReal, ProbabilityTheory.betaPDFReal, ite_eq_left h,
            ite_eq_left h, show c + k - 1 = (c - 1) + k by ring, Real.rpow_add h.1,
            Real.rpow_natCast]
          field_simp
        · simp [ProbabilityTheory.betaPDFReal, h]
      unfold ProbabilityTheory.betaMeasure
      rw [integral_withDensity_eq_integral_toReal_smul hmeas
        (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      simp_rw [hpt]
      rw [integral_const_mul, raney_integral_betaPDFReal hck hb, mul_one,
        raney_beta_add hc hb k, mul_div_cancel_left₀ _ hB.ne']
      simp only [add_sub_cancel]

/-- The blocks of consecutive integers multiply to a factorial. -/
lemma raney_block {n : ℕ} (hn : 1 ≤ n) (s k : ℕ) :
    (∏ i : Fin n, ∏ l ∈ Finset.range k, (((i : ℕ) + 1 + s : ℝ) / n + l)) *
      (n : ℝ) ^ (n * k) * (s.factorial : ℝ) = ((n * k + s).factorial : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (∏ i : Fin n, (((i : ℕ) + 1 + s : ℝ) / n + k)) * (n : ℝ) ^ n =
        ((n * k + s + 1).ascFactorial n : ℝ) := by
      rw [Nat.ascFactorial_eq_prod_range, ← Fin.prod_univ_eq_prod_range]
      have h2 : (n : ℝ) ^ n = ∏ _i : Fin n, (n : ℝ) := by simp
      rw [h2, ← Finset.prod_mul_distrib, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      push_cast
      field_simp
      ring
    have h3 : ((n * (k + 1) + s).factorial : ℝ) =
        ((n * k + s).factorial : ℝ) * ((n * k + s + 1).ascFactorial n : ℝ) := by
      rw [← Nat.cast_mul, Nat.factorial_mul_ascFactorial]
      congr 2
      ring
    rw [h3, ← ih, ← h1]
    simp_rw [Finset.prod_range_succ]
    rw [Finset.prod_mul_distrib, mul_add, mul_one, pow_add]
    ring

/-- At most `n u` of the numbers `(i+1+s)/n` are at most `u`. -/
lemma raney_count {n : ℕ} (hn : 1 ≤ n) (s : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ((∑ i : Fin n, if ((i : ℕ) + 1 + s : ℝ) / n ≤ u then 1 else 0 : ℕ) : ℝ) ≤ n * u := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hnu : 0 ≤ (n : ℝ) * u := by positivity
  rw [← Finset.card_filter]
  refine le_trans (Nat.cast_le.2 ?_) (Nat.floor_le hnu)
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter
      fun i : Fin n => ((i : ℕ) + 1 + s : ℝ) / n ≤ u) (t := Finset.range ⌊(n : ℝ) * u⌋₊)
      (fun i => (i : ℕ)) ?_ (Fin.val_injective.injOn)
  · simpa using h
  · intro i hi
    have hi' : ((i : ℕ) + 1 + s : ℝ) / n ≤ u := by simpa using hi
    rw [div_le_iff₀ hn0] at hi'
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have : (i : ℕ) + 1 ≤ ⌊(n : ℝ) * u⌋₊ := by
      apply Nat.le_floor
      push_cast
      linarith
    simpa using this

/-- The unsorted list of the denominators. -/
def raneyList (n m : ℕ) : Fin (n + m) → ℝ :=
  Fin.append (fun i : Fin n => ((i : ℕ) + 1 + (0 : ℕ) : ℝ) / n)
    (fun i : Fin m => ((i : ℕ) + 1 + (1 : ℕ) : ℝ) / m)

lemma raneyList_nonneg (n m : ℕ) (i : Fin (n + m)) : 0 ≤ raneyList n m i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [raneyList, Fin.append_left]; positivity
  · rw [raneyList, Fin.append_right]; positivity

/-- The sorted list dominates the numbers `(j+1)/(n+m)`. -/
lemma raney_sorted_ge {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (j : Fin (n + m)) :
    ((j : ℕ) + 1 + (0 : ℕ) : ℝ) / (n + m : ℕ) ≤
      (raneyList n m ∘ Tuple.sort (raneyList n m)) j := by
  by_contra hlt
  rw [not_le] at hlt
  set u := (raneyList n m ∘ Tuple.sort (raneyList n m)) j with hu
  have hu0 : 0 ≤ u := raneyList_nonneg n m _
  have hN : (0 : ℝ) < (n + m : ℕ) := by positivity
  have h1 := (Tuple.lt_card_le_iff_apply_le_of_monotone (j := j) (a := u)
    (Tuple.monotone_sort (raneyList n m))).2 le_rfl
  rw [Finset.card_filter] at h1
  simp only [Function.comp_apply] at h1
  rw [Equiv.sum_comp (Tuple.sort (raneyList n m)) (fun i => if raneyList n m i ≤ u then 1 else 0),
    Fin.sum_univ_add] at h1
  simp only [raneyList, Fin.append_left, Fin.append_right] at h1
  have h2 := raney_count hn 0 hu0
  have h3 := raney_count hm 1 hu0
  have h4 := (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt h1)
  rw [lt_div_iff₀ hN] at hlt
  rw [Nat.cast_succ, Nat.cast_add] at h4
  push_cast at hlt h2 h3 h4
  linarith

/-- The arithmetic of the final moment. -/
lemma raney_final {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (k : ℕ) {A B C : ℝ}
    (hA : A * (n : ℝ) ^ (n * k) * (Nat.factorial 0 : ℝ) = ((n * k + 0).factorial : ℝ))
    (hB : B * (m : ℝ) ^ (m * k) * (Nat.factorial 1 : ℝ) = ((m * k + 1).factorial : ℝ))
    (hC : C * ((n + m : ℕ) : ℝ) ^ ((n + m) * k) * (Nat.factorial 0 : ℝ) =
      (((n + m) * k + 0).factorial : ℝ)) :
    (((n + m : ℕ) : ℝ) ^ (n + m) / ((n : ℝ) ^ n * (m : ℝ) ^ m)) ^ k * (C / (A * B)) =
      (((n + m) * k).choose (n * k) : ℝ) / (m * k + 1) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hch : (((n + m) * k).choose (n * k) : ℝ) * ((n * k).factorial : ℝ) *
      ((m * k).factorial : ℝ) = (((n + m) * k).factorial : ℝ) := by
    rw [add_mul, Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (n * k) (m * k)
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, add_zero] at hA hB hC
  rw [Nat.factorial_succ, Nat.cast_mul] at hB
  push_cast at hB
  rw [← hC, ← hA] at hch
  have hF : ((m * k).factorial : ℝ) ≠ 0 := by positivity
  have hF' : ((n * k).factorial : ℝ) ≠ 0 := by positivity
  have hmk : (m * k + 1 : ℝ) ≠ 0 := by positivity
  have hA0 : A ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hA
    exact hF' hA.symm
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hB
    exact mul_ne_zero hmk hF hB.symm
  rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_mul_div_comm,
    div_eq_div_iff (by positivity) hmk]
  have e1 : ((n + m : ℕ) : ℝ) ^ ((n + m) * k) * C * (m * k + 1) =
      (((n + m) * k).choose (n * k) : ℝ) * (A * (n : ℝ) ^ (n * k)) *
        ((m * k + 1) * ((m * k).factorial : ℝ)) := by
    rw [mul_comm _ C, ← hch]; ring
  rw [e1, ← hB]
  ring

theorem exists_raney {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : ∃ ρ : Measure ℝ,
    IsProbabilityMeasure ρ ∧ (∃ Y : ℝ, 0 ≤ Y ∧ ∀ᵐ y ∂ρ, y ∈ Icc 0 Y) ∧
    ∀ k : ℕ, ∫ y, y ^ k ∂ρ = (((n + m) * k).choose (n * k) : ℝ) / (m * k + 1) := by
  have hN : 1 ≤ n + m := by omega
  have hc : ∀ j : Fin (n + m), 0 < ((j : ℕ) + 1 + (0 : ℕ) : ℝ) / (n + m : ℕ) := by
    intro j
    positivity
  choose ν hν hν1 hνk using fun j => raney_factor (hc j) (raney_sorted_ge hn hm j)
  set Y : ℝ := ((n + m : ℕ) : ℝ) ^ (n + m) / ((n : ℝ) ^ n * (m : ℝ) ^ m) with hY
  have hY0 : 0 ≤ Y := by positivity
  have hmeas : Measurable (fun x : Fin (n + m) → ℝ => Y * ∏ j, x j) := by fun_prop
  refine ⟨(Measure.pi ν).map (fun x => Y * ∏ j, x j),
    inferInstance, ⟨Y, hY0, ?_⟩, fun k => ?_⟩
  · rw [ae_map_iff (p := fun y => y ∈ Icc 0 Y) hmeas.aemeasurable measurableSet_Icc]
    have hall : ∀ᵐ x ∂(Measure.pi ν), ∀ j, x j ∈ Icc (0 : ℝ) 1 := by
      rw [ae_all_iff]
      intro j
      exact (measurePreserving_eval ν j).quasiMeasurePreserving.ae (hν1 j)
    filter_upwards [hall] with x hx
    have h0 : 0 ≤ ∏ j, x j := Finset.prod_nonneg fun j _ => (hx j).1
    have h1 : ∏ j, x j ≤ 1 := Finset.prod_le_one₀ (fun j _ => (hx j).1) fun j _ => (hx j).2
    exact ⟨mul_nonneg hY0 h0, mul_le_of_le_one_right hY0 h1⟩
  · rw [integral_map hmeas.aemeasurable (by fun_prop)]
    simp_rw [mul_pow, ← Finset.prod_pow]
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun _ (x : ℝ) => x ^ k)]
    simp_rw [hνk, Finset.prod_div_distrib, Function.comp_apply]
    rw [Equiv.prod_comp (Tuple.sort (raneyList n m))
      (fun i => ∏ l ∈ Finset.range k, (raneyList n m i + l)), Fin.prod_univ_add (M := ℝ)
      (fun i => ∏ l ∈ Finset.range k, (raneyList n m i + l))]
    simp only [raneyList, Fin.append_left, Fin.append_right]
    exact raney_final hn hm k (raney_block hn 0 k) (raney_block hm 1 k) (raney_block hN 0 k)

end M14
