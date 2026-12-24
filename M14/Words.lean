module

public import M14.Struct

/-!
# Sums of words

`ws A B n k` is the sum of all words of length `n` with `k` letters `A`, the others `B`. Splitting
by the last letter gives a two-term recursion; every statement below follows from it by induction.
-/

open Matrix
open scoped ComplexOrder

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

namespace WAux

open Finset

variable {R : Type*} [Ring R]

/-- The sum of the words of length `n` with `k` letters `A`. -/
def ws (A B : R) (n k : ℕ) : R :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k,
    (List.ofFn fun i => if i ∈ S then A else B).prod

theorem prod_append_singleton (l : List R) (x : R) : (l ++ [x]).prod = l.prod * x := by
  induction l with
  | nil => rw [List.nil_append, List.prod_cons, List.prod_nil, mul_one, one_mul]
  | cons y l ih => rw [List.cons_append, List.prod_cons, List.prod_cons, ih, mul_assoc]

/-- Split a word by its last letter. -/
theorem word_succ (A B : R) {N : ℕ} (S : Finset (Fin (N + 1))) :
    (List.ofFn fun i => if i ∈ S then A else B).prod =
      (List.ofFn fun i : Fin N => if i.castSucc ∈ S then A else B).prod *
        (if Fin.last N ∈ S then A else B) := by
  rw [List.ofFn_succ_last, prod_append_singleton]

theorem castSucc_mem_map {N : ℕ} (T : Finset (Fin N)) (i : Fin N) :
    i.castSucc ∈ T.map Fin.castSuccEmb ↔ i ∈ T :=
  Finset.mem_map' (a := i) Fin.castSuccEmb

theorem last_notMem_map {N : ℕ} (T : Finset (Fin N)) : Fin.last N ∉ T.map Fin.castSuccEmb := by
  rw [Finset.mem_map]
  rintro ⟨i, -, hi⟩
  exact Fin.castSucc_ne_last i hi

theorem castSucc_mem_insert_map {N : ℕ} (T : Finset (Fin N)) (i : Fin N) :
    i.castSucc ∈ insert (Fin.last N) (T.map Fin.castSuccEmb) ↔ i ∈ T := by
  rw [Finset.mem_insert, castSucc_mem_map]
  exact or_iff_right (Fin.castSucc_ne_last i)

theorem word_map (A B : R) {N : ℕ} (T : Finset (Fin N)) :
    (List.ofFn fun i : Fin (N + 1) => if i ∈ T.map Fin.castSuccEmb then A else B).prod =
      (List.ofFn fun i : Fin N => if i ∈ T then A else B).prod * B := by
  rw [word_succ, ite_eq_right (last_notMem_map T)]
  simp only [castSucc_mem_map]

theorem word_insert_map (A B : R) {N : ℕ} (T : Finset (Fin N)) :
    (List.ofFn fun i : Fin (N + 1) =>
        if i ∈ insert (Fin.last N) (T.map Fin.castSuccEmb) then A else B).prod =
      (List.ofFn fun i : Fin N => if i ∈ T then A else B).prod * A := by
  rw [word_succ, ite_eq_left (Finset.mem_insert_self (Fin.last N) (T.map Fin.castSuccEmb))]
  simp only [castSucc_mem_insert_map]

/-- Split the sum of words by the last letter. -/
theorem ws_succ (A B : R) (N k : ℕ) :
    ws A B (N + 1) (k + 1) = ws A B N k * A + ws A B N (k + 1) * B := by
  have hx : Fin.last N ∉ (univ : Finset (Fin N)).map Fin.castSuccEmb := last_notMem_map univ
  have hP : (univ : Finset (Fin (N + 1))).powersetCard (k + 1) =
      ((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard (k + 1) ∪
        (((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard k).image
          (insert (Fin.last N)) := by
    rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert]
    exact Finset.powersetCard_succ_insert hx k
  have hdisj : Disjoint (((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard (k + 1))
      ((((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard k).image
        (insert (Fin.last N))) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨U, -, rfl⟩ := Finset.mem_image.mp hS'
    exact hx ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self (Fin.last N) U))
  have hinj : Set.InjOn (insert (Fin.last N) : Finset (Fin (N + 1)) → Finset (Fin (N + 1)))
      (((univ : Finset (Fin N)).map Fin.castSuccEmb).powersetCard k) := by
    intro U hU V hV hUV
    have hxU : Fin.last N ∉ U := fun h =>
      hx ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU)).1 h)
    have hxV : Fin.last N ∉ V := fun h =>
      hx ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hV)).1 h)
    rw [← Finset.erase_insert hxU, hUV, Finset.erase_insert hxV]
  unfold ws
  rw [hP, Finset.sum_union hdisj, Finset.sum_image hinj, Finset.powersetCard_map,
    Finset.powersetCard_map, Finset.sum_map, Finset.sum_map, Finset.sum_mul, Finset.sum_mul,
    add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun T _ => word_insert_map A B T
  · exact Finset.sum_congr rfl fun T _ => word_map A B T

theorem map_word {S : Type*} [Ring S] (f : R →+* S) (A B : R) {n : ℕ} (T : Finset (Fin n)) :
    f (List.ofFn fun i => if i ∈ T then A else B).prod =
      (List.ofFn fun i => if i ∈ T then f A else f B).prod := by
  rw [map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i => apply_ite f (i ∈ T) A B))

theorem map_ws {S : Type*} [Ring S] (f : R →+* S) (A B : R) (n k : ℕ) :
    f (ws A B n k) = ws (f A) (f B) n k := by
  unfold ws
  rw [map_sum]
  exact Finset.sum_congr rfl fun T _ => map_word f A B T

theorem ws_zero (A B : R) (n : ℕ) : ws A B n 0 = B ^ n := by
  unfold ws
  rw [Finset.powersetCard_zero, Finset.sum_singleton]
  simp

theorem ws_self (A B : R) (n : ℕ) : ws A B n n = A ^ n := by
  have h : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    have h0 := Finset.powersetCard_self (univ : Finset (Fin n))
    rwa [Finset.card_fin] at h0
  unfold ws
  rw [h, Finset.sum_singleton]
  simp

theorem ws_gt (A B : R) (n : ℕ) : ws A B n (n + 1) = 0 := by
  unfold ws
  rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]

/-- The noncommutative binomial formula. -/
theorem add_pow_ws (A B : R) (N : ℕ) : (A + B) ^ N = ∑ k ∈ range (N + 1), ws A B N k := by
  induction N with
  | zero => simp [ws_zero]
  | succ N ih =>
    have h1 : ∑ k ∈ range (N + 1), ws A B N (k + 1) + ws A B N 0 =
        ∑ k ∈ range (N + 1), ws A B N k := by
      rw [← Finset.sum_range_succ', Finset.sum_range_succ, ws_gt, add_zero]
    rw [Finset.sum_range_succ' _ (N + 1)]
    simp only [ws_succ]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ws_zero, pow_succ B,
      ← ws_zero A B N, add_assoc, ← add_mul, h1, ← mul_add, ← ih, pow_succ]

theorem ws_smul {K : Type*} [Field K] [Algebra K R] (A B : R) (s t : K) (N : ℕ) :
    ∀ k j : ℕ, k + j = N → ws (s • A) (t • B) N k = (s ^ k * t ^ j) • ws A B N k := by
  induction N with
  | zero =>
    intro k j h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ j = 0 := by omega
    simp [ws_zero]
  | succ N ih =>
    intro k j h
    rcases k with _ | k
    · obtain rfl : j = N + 1 := by omega
      rw [ws_zero, ws_zero, smul_pow, pow_zero, one_mul]
    rcases j with _ | j
    · obtain rfl : k = N := by omega
      rw [ws_self, ws_self, smul_pow, pow_zero, mul_one]
    · rw [ws_succ, ws_succ, ih k (j + 1) (by omega), ih (k + 1) j (by omega), smul_add]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 2 <;> ring

/-- Exchange the two letters. -/
theorem ws_comm (A B : R) (N : ℕ) : ∀ k j : ℕ, k + j = N → ws A B N k = ws B A N j := by
  induction N with
  | zero =>
    intro k j h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ j = 0 := by omega
    simp [ws_zero]
  | succ N ih =>
    intro k j h
    rcases k with _ | k
    · obtain rfl : j = N + 1 := by omega
      rw [ws_zero, ws_self]
    rcases j with _ | j
    · obtain rfl : k = N := by omega
      rw [ws_zero, ws_self]
    · rw [ws_succ, ws_succ, ih k (j + 1) (by omega), ih (k + 1) j (by omega), add_comm]

/-- The words with one letter `B`, under the trace. -/
theorem trace_ws_one (A B : Mat (Fin d)) (n : ℕ) : ∀ j : ℕ,
    (ws A B (n + 1) n * A ^ j).trace = ((n : ℂ) + 1) * (A ^ (n + j) * B).trace := by
  induction n with
  | zero =>
    intro j
    rw [ws_zero, zero_add, pow_one, Matrix.trace_mul_comm]
    simp
  | succ n ih =>
    intro j
    have h : (A ^ (n + 1) * B * A ^ j).trace = (A ^ (n + 1 + j) * B).trace := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, ← pow_add, add_comm j]
    rw [ws_succ, ws_self, add_mul, Matrix.trace_add, h, mul_assoc, ← pow_succ', ih (j + 1),
      show n + (j + 1) = n + 1 + j by omega]
    push_cast
    ring

end WAux

open WAux

theorem wordMean_eq_ws (n m : ℕ) (A B : Mat (Fin d)) :
    wordMean n m A B = (ws A B (n + m) n).trace.re / ((n + m).choose n : ℝ) := by
  unfold wordMean ws
  rw [Matrix.trace_sum, Complex.re_sum]

theorem trace_pencil_pow (A B : Mat (Fin d)) (N : ℕ) (s t : ℝ) :
    ((pencil A B s t) ^ N).trace.re = ∑ n ∈ Finset.range (N + 1),
      (N.choose n : ℝ) * s ^ n * t ^ (N - n) * wordMean n (N - n) A B := by
  unfold pencil
  rw [add_pow_ws, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hc : (N.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  rw [ws_smul A B (s : ℂ) (t : ℂ) N k (N - k) (by omega), wordMean_eq_ws,
    show k + (N - k) = N by omega, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  field_simp

theorem wordMean_comm (n m : ℕ) (A B : Mat (Fin d)) : wordMean n m A B = wordMean m n B A := by
  rw [wordMean_eq_ws, wordMean_eq_ws, ws_comm A B (n + m) n m rfl, add_comm m n,
    Nat.choose_symm_add]

theorem wordMean_conj (n m : ℕ) (A B : Mat (Fin d)) {U : Mat (Fin d)}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    wordMean n m (U * A * Uᴴ) (U * B * Uᴴ) = wordMean n m A B := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let f : Mat (Fin d) →+* Mat (Fin d) :=
    { toFun := fun X => U * X * Uᴴ
      map_one' := by rw [mul_one, h2]
      map_zero' := by rw [mul_zero, zero_mul]
      map_add' := fun X Y => by rw [mul_add, add_mul]
      map_mul' := fun X Y => by
        calc U * (X * Y) * Uᴴ = U * X * 1 * Y * Uᴴ := by simp only [mul_one, mul_assoc]
          _ = U * X * Uᴴ * (U * Y * Uᴴ) := by rw [← h1]; simp only [mul_assoc] }
  have h : ws (U * A * Uᴴ) (U * B * Uᴴ) (n + m) n = U * ws A B (n + m) n * Uᴴ :=
    (map_ws f A B (n + m) n).symm
  rw [wordMean_eq_ws, wordMean_eq_ws, h, Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul]

theorem wordMean_zero_left (m : ℕ) (A B : Mat (Fin d)) :
    wordMean 0 m A B = (B ^ m).trace.re := by
  rw [wordMean_eq_ws, ws_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, div_one]

theorem wordMean_zero_right (n : ℕ) (A B : Mat (Fin d)) :
    wordMean n 0 A B = (A ^ n).trace.re := by
  rw [wordMean_comm, wordMean_zero_left]

theorem wordMean_one (n : ℕ) (A B : Mat (Fin d)) :
    wordMean n 1 A B = (A ^ n * B).trace.re := by
  have h := trace_ws_one A B n 0
  rw [pow_zero, mul_one, add_zero] at h
  have hr : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [wordMean_eq_ws, h, hr, Complex.re_ofReal_mul, Nat.choose_succ_self_right]
  push_cast
  field_simp

end M14
