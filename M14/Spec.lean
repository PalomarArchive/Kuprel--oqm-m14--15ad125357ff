module

public import M14.Struct

/-! # Eigenvalues of Hermitian matrices: Weyl's inequality, continuity, sums over the spectrum -/

open Matrix Set Filter Topology
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The spectral theorem as a plain matrix product. -/
theorem spec_conj {H : Mat (Fin d)} (hH : H.IsHermitian) :
    H = (hH.eigenvectorUnitary : Mat (Fin d)) *
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *
      star (hH.eigenvectorUnitary : Mat (Fin d)) := by
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

theorem spec_mul_star {H : Mat (Fin d)} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Mat (Fin d)) * star (hH.eigenvectorUnitary : Mat (Fin d)) = 1 :=
  Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2

theorem spec_star_mul {H : Mat (Fin d)} (hH : H.IsHermitian) :
    star (hH.eigenvectorUnitary : Mat (Fin d)) * (hH.eigenvectorUnitary : Mat (Fin d)) = 1 :=
  Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2

/-- The coordinates of `x` in the eigenbasis of `H`. -/
def coord {H : Mat (Fin d)} (hH : H.IsHermitian) (x : Fin d → ℂ) : Fin d → ℂ :=
  star (hH.eigenvectorUnitary : Mat (Fin d)) *ᵥ x

theorem re_star_dot (x : Fin d → ℂ) : (star x ⬝ᵥ x).re = ∑ i, ‖x i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem star_coord_dot {H : Mat (Fin d)} (hH : H.IsHermitian) (x y : Fin d → ℂ) :
    star (coord hH x) ⬝ᵥ y = star x ⬝ᵥ ((hH.eigenvectorUnitary : Mat (Fin d)) *ᵥ y) := by
  unfold coord
  rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose, dotProduct_mulVec]

/-- The square norm in the eigenbasis. -/
theorem norm_coord {H : Mat (Fin d)} (hH : H.IsHermitian) (x : Fin d → ℂ) :
    (star x ⬝ᵥ x).re = ∑ i, ‖coord hH x i‖ ^ 2 := by
  rw [← re_star_dot, star_coord_dot]
  unfold coord
  rw [mulVec_mulVec, spec_mul_star hH, one_mulVec]

/-- The quadratic form in the eigenbasis. -/
theorem form_coord {H : Mat (Fin d)} (hH : H.IsHermitian) (x : Fin d → ℂ) :
    (star x ⬝ᵥ H *ᵥ x).re = ∑ i, hH.eigenvalues i * ‖coord hH x i‖ ^ 2 := by
  have h1 : star x ⬝ᵥ H *ᵥ x = star (coord hH x) ⬝ᵥ
      (diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) *ᵥ coord hH x) := by
    rw [star_coord_dot]
    conv_lhs => rw [spec_conj hH]
    unfold coord
    rw [mulVec_mulVec, mulVec_mulVec]
  rw [h1]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- A nonzero vector: off `i`, its `H`-coordinates vanish on `p`, its `K`-coordinates off `p`. -/
theorem exists_test {H K : Mat (Fin d)} (hH : H.IsHermitian) (hK : K.IsHermitian)
    (p : Fin d → Prop) (i : Fin d) : ∃ x : Fin d → ℂ, x ≠ 0 ∧
      (∀ j, j ≠ i → p j → coord hH x j = 0) ∧ (∀ j, j ≠ i → ¬ p j → coord hK x j = 0) := by
  classical
  let M : Matrix {j // j ≠ i} (Fin d) ℂ := fun j l =>
    if p j then star (hH.eigenvectorUnitary : Mat (Fin d)) j l
    else star (hK.eigenvectorUnitary : Mat (Fin d)) j l
  have hlt : Module.finrank ℂ ({j // j ≠ i} → ℂ) < Module.finrank ℂ (Fin d → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    exact Fintype.card_subtype_lt (x := i) (by simp)
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hlt)
  have hx' : M *ᵥ x = 0 := by simpa using hx
  refine ⟨x, hx0, fun j hj hp => ?_, fun j hj hp => ?_⟩
  · have h := congrFun hx' ⟨j, hj⟩
    simpa [M, mulVec, dotProduct, hp, coord] using h
  · have h := congrFun hx' ⟨j, hj⟩
    simpa [M, mulVec, dotProduct, hp, coord] using h

theorem weyl {H K : Mat (Fin d)} (hH : H.IsHermitian) (hK : K.IsHermitian) {ε : ℝ}
    (h : ∀ x : Fin d → ℂ, (star x ⬝ᵥ H *ᵥ x).re ≤ (star x ⬝ᵥ K *ᵥ x).re + ε * (star x ⬝ᵥ x).re)
    (i : Fin d) : hH.eigenvalues i ≤ hK.eigenvalues i + ε := by
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d := Fintype.equivOfCardEq (Fintype.card_fin _)
  have eH : ∀ a b, e.symm a ≤ e.symm b → hH.eigenvalues b ≤ hH.eigenvalues a :=
    fun a b hab => hH.eigenvalues₀_antitone hab
  have eK : ∀ a b, e.symm a ≤ e.symm b → hK.eigenvalues b ≤ hK.eigenvalues a :=
    fun a b hab => hK.eigenvalues₀_antitone hab
  obtain ⟨x, hx0, h1, h2⟩ := exists_test hH hK (fun j => e.symm i < e.symm j) i
  have hn : 0 < (star x ⬝ᵥ x).re := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
    rw [re_star_dot]
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨j, Finset.mem_univ j, by have := norm_pos_iff.2 hj; positivity⟩
  have hl : hH.eigenvalues i * (star x ⬝ᵥ x).re ≤ (star x ⬝ᵥ H *ᵥ x).re := by
    rw [form_coord hH, norm_coord hH, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : e.symm i < e.symm j
    · rw [h1 j (fun hji => by rw [hji] at hj; exact lt_irrefl _ hj) hj]
      simp
    · exact mul_le_mul_of_nonneg_right (eH _ _ (not_lt.1 hj)) (by positivity)
  have hu : (star x ⬝ᵥ K *ᵥ x).re ≤ hK.eigenvalues i * (star x ⬝ᵥ x).re := by
    rw [form_coord hK, norm_coord hK, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : e.symm i ≤ e.symm j
    · exact mul_le_mul_of_nonneg_right (eK _ _ hj) (by positivity)
    · rw [h2 j (fun hji => hj (by rw [hji])) (fun hlt => hj hlt.le)]
      simp
  refine le_of_mul_le_mul_right ?_ hn
  have := h x
  rw [add_mul]
  linarith

theorem FormIn.eigenvalues_mem {H : Mat (Fin d)} (hH : H.IsHermitian) {lo hi : ℝ}
    (h : FormIn H lo hi) (i : Fin d) : hH.eigenvalues i ∈ Icc lo hi := by
  have hc : coord hH ⇑(hH.eigenvectorBasis i) = Pi.single i 1 :=
    hH.star_eigenvectorUnitary_mulVec i
  have h1 := h ⇑(hH.eigenvectorBasis i)
  rw [form_coord hH, norm_coord hH, hc] at h1
  have e1 : ∑ j, ‖(Pi.single i 1 : Fin d → ℂ) j‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  have e2 : ∑ j, hH.eigenvalues j * ‖(Pi.single i 1 : Fin d → ℂ) j‖ ^ 2 = hH.eigenvalues i := by
    rw [Finset.sum_eq_single i] <;> simp +contextual
  rw [e1, e2, mul_one, mul_one] at h1
  exact h1

theorem exists_formIn (H : Mat (Fin d)) : ∃ c : ℝ, 0 < c ∧ FormIn H (-c) c := by
  refine ⟨∑ i, ∑ j, ‖H i j‖ + 1, by positivity, fun x => ?_⟩
  have hn : 0 ≤ (star x ⬝ᵥ x).re := by rw [re_star_dot]; positivity
  have hx : ∀ i, ‖x i‖ ^ 2 ≤ (star x ⬝ᵥ x).re := fun i => by
    rw [re_star_dot]
    exact Finset.single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have hb : |(star x ⬝ᵥ H *ᵥ x).re| ≤ (∑ i, ∑ j, ‖H i j‖) * (star x ⬝ᵥ x).re := by
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have h0 : ‖x i‖ * ‖x j‖ ≤ (star x ⬝ᵥ x).re := by
      nlinarith [hx i, hx j, sq_nonneg (‖x i‖ - ‖x j‖)]
    have h1 : ‖star x i * (H i j * x j)‖ = ‖H i j‖ * (‖x i‖ * ‖x j‖) := by
      rw [norm_mul, norm_mul, Pi.star_apply, norm_star]
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
  have h2 := abs_le.1 hb
  constructor <;> linarith [h2.1, h2.2]

theorem PosDef.exists_formIn {H : Mat (Fin d)} (hH : H.PosDef) :
    ∃ lo hi : ℝ, 0 < lo ∧ lo ≤ hi ∧ FormIn H lo hi := by
  rcases isEmpty_or_nonempty (Fin d) with he | he
  · exact ⟨1, 1, one_pos, le_rfl, fun x => by simp [dotProduct]⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min hH.1.eigenvalues
    obtain ⟨j, hj⟩ := Finite.exists_max hH.1.eigenvalues
    refine ⟨_, _, hH.eigenvalues_pos i, hi j, fun x => ?_⟩
    rw [form_coord hH.1, norm_coord hH.1, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hi k) (by positivity),
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hj k) (by positivity)⟩

theorem form_pencil (A B : Mat (Fin d)) (s t : ℝ) (x : Fin d → ℂ) :
    (star x ⬝ᵥ pencil A B s t *ᵥ x).re =
      s * (star x ⬝ᵥ A *ᵥ x).re + t * (star x ⬝ᵥ B *ᵥ x).re := by
  unfold pencil
  rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul]
  simp

theorem mul_le_abs_bound {a c n u v : ℝ} (h1 : -c * n ≤ a) (h2 : a ≤ c * n) :
    (u - v) * a ≤ c * |u - v| * n := by
  have h : |a| ≤ c * n := abs_le.2 ⟨by linarith, h2⟩
  calc (u - v) * a ≤ |(u - v) * a| := le_abs_self _
    _ = |u - v| * |a| := abs_mul _ _
    _ ≤ |u - v| * (c * n) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = c * |u - v| * n := by ring

theorem continuous_eigenvalues {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) (i : Fin d) : Continuous fun s : ℝ => (pencil_herm hA hB s t).eigenvalues i := by
  obtain ⟨c, hc, hf⟩ := exists_formIn A
  refine (LipschitzWith.of_le_add_mul' c fun u v => ?_).continuous
  refine weyl _ _ (fun x => ?_) i
  have h := mul_le_abs_bound (u := u) (v := v) (hf x).1 (hf x).2
  rw [form_pencil, form_pencil, Real.dist_eq]
  linarith

theorem continuous_eigenvalues' {A B : Mat (Fin d)} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : ℝ) (i : Fin d) : Continuous fun t : ℝ => (pencil_herm hA hB s t).eigenvalues i := by
  obtain ⟨c, hc, hf⟩ := exists_formIn B
  refine (LipschitzWith.of_le_add_mul' c fun u v => ?_).continuous
  refine weyl _ _ (fun x => ?_) i
  have h := mul_le_abs_bound (u := u) (v := v) (hf x).1 (hf x).2
  rw [form_pencil, form_pencil, Real.dist_eq]
  linarith

/-- If `K = U diag(g) U*` then the eigenvalues of `K` are the numbers `g i`, as a multiset. -/
theorem sum_eigenvalues_of_conj {K U : Mat (Fin d)} (hK : K.IsHermitian) (hU : star U * U = 1)
    (g : Fin d → ℝ) (h : K = U * diagonal (fun i => ((g i : ℝ) : ℂ)) * star U) (f : ℝ → ℝ) :
    ∑ i, f (hK.eigenvalues i) = ∑ i, f (g i) := by
  have hp : K.charpoly = ∏ i, (Polynomial.X - Polynomial.C ((g i : ℝ) : ℂ)) := by
    rw [h, charpoly_mul_comm, ← mul_assoc, hU, one_mul, charpoly_diagonal]
  have hr : K.charpoly.roots = Multiset.map (fun i => ((g i : ℝ) : ℂ)) Finset.univ.val := by
    rw [hp, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  rw [hK.roots_charpoly_eq_eigenvalues] at hr
  have h2 := congrArg (fun m => (Multiset.map (fun z : ℂ => f z.re) m).sum) hr
  simp only [Multiset.map_map, Function.comp_def] at h2
  exact h2

theorem sub_conj {H : Mat (Fin d)} (hH : H.IsHermitian) (c : ℝ) :
    H - (c : ℂ) • (1 : Mat (Fin d)) = (hH.eigenvectorUnitary : Mat (Fin d)) *
      diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ)) *
      star (hH.eigenvectorUnitary : Mat (Fin d)) := by
  have h1 : diagonal (fun i => ((hH.eigenvalues i - c : ℝ) : ℂ)) =
      diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) - (c : ℂ) • (1 : Mat (Fin d)) := by
    rw [smul_one_eq_diagonal, diagonal_sub]
    simp
  rw [h1, mul_sub, sub_mul, ← spec_conj hH, mul_smul_comm, mul_one, smul_mul_assoc,
    spec_mul_star hH]

theorem sum_eigenvalues_smul {H : Mat (Fin d)} (hH : H.IsHermitian) (c : ℝ)
    (hc : ((c : ℂ) • H).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hc.eigenvalues i) = ∑ i, f (c * hH.eigenvalues i) := by
  refine sum_eigenvalues_of_conj hc (spec_star_mul hH) _ ?_ f
  have h1 : diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) =
      (c : ℂ) • diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) := by
    rw [← diagonal_smul]
    congr 1
    ext i
    simp
  rw [h1, mul_smul_comm, smul_mul_assoc, ← spec_conj hH]

theorem sum_eigenvalues_sub {H : Mat (Fin d)} (hH : H.IsHermitian) (c : ℝ)
    (hc : (H - (c : ℂ) • (1 : Mat (Fin d))).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hc.eigenvalues i) = ∑ i, f (hH.eigenvalues i - c) :=
  sum_eigenvalues_of_conj hc (spec_star_mul hH) _
    (sub_conj hH c) f

theorem conj_pow_eq {U D : Mat (Fin d)} (hU : star U * U = 1) (N : ℕ) (hV : U * star U = 1) :
    (U * D * star U) ^ N = U * D ^ N * star U := by
  induction N with
  | zero => simp [hV]
  | succ N ih =>
    calc (U * D * star U) ^ (N + 1) = U * D ^ N * (star U * U) * D * star U := by
          rw [pow_succ, ih]; simp only [mul_assoc]
      _ = U * D ^ (N + 1) * star U := by rw [hU, mul_one, pow_succ]; simp only [mul_assoc]

theorem sum_eigenvalues_pow {H : Mat (Fin d)} (hH : H.IsHermitian) (N : ℕ) :
    ∑ i, hH.eigenvalues i ^ N = (H ^ N).trace.re := by
  rw [← sum_eigenvalues_of_conj (hH.pow N) (spec_star_mul hH)
    (fun i => hH.eigenvalues i ^ N) ?_ (fun y => y), (hH.pow N).trace_eq_sum_eigenvalues]
  · simp
  · conv_lhs => rw [spec_conj hH]
    rw [conj_pow_eq (spec_star_mul hH) N (spec_mul_star hH), diagonal_pow]
    congr 3
    ext i
    simp

theorem sum_log_eigenvalues {H : Mat (Fin d)} (hH : H.PosDef) (hH' : H.IsHermitian) :
    ∑ i, Real.log (hH'.eigenvalues i) = Real.log H.det.re := by
  have h1 : H.det.re = ∏ i, hH'.eigenvalues i := by
    rw [hH'.det_eq_prod_eigenvalues]
    norm_cast
  rw [h1, Real.log_prod fun i _ => (hH.eigenvalues_pos i).ne']

theorem norm_det_sub {H : Mat (Fin d)} (hH : H.IsHermitian) (a : ℝ) :
    ‖(H - (a : ℂ) • (1 : Mat (Fin d))).det‖ = ∏ i, |hH.eigenvalues i - a| := by
  rw [sub_conj hH a, det_mul, det_mul, mul_right_comm, ← det_mul, spec_mul_star hH,
    det_one, one_mul, det_diagonal, norm_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs]

end M14
