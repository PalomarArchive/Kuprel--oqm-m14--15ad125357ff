module

public import M14.Defs
public import M14.TrotterA
public import M14.TrotterB

/-! # Araki–Lieb–Thirring doubling and the Lie–Trotter formula -/

open Matrix

@[expose] public noncomputable section
namespace M14

variable {d : ℕ}

/-- The Trotter trace with `k` steps. -/
def trotTr (H J : Mat (Fin d)) (k : ℕ) : ℝ :=
  ((NormedSpace.exp ((1 / k : ℂ) • H) * NormedSpace.exp ((1 / k : ℂ) • J)) ^ k).trace.re

theorem exp_half_mul_self (H : Mat (Fin d)) (k : ℕ) :
    NormedSpace.exp ((1 / (2 * k : ℕ) : ℂ) • H) * NormedSpace.exp ((1 / (2 * k : ℕ) : ℂ) • H) =
      NormedSpace.exp ((1 / k : ℂ) • H) := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
  congr 2
  push_cast
  rw [one_div, one_div, mul_inv]
  ring

theorem isHermitian_exp_smul {H : Mat (Fin d)} (hH : H.IsHermitian) (k : ℕ) :
    (NormedSpace.exp ((1 / k : ℂ) • H)).IsHermitian := by
  refine Matrix.IsHermitian.exp ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hH.eq]
  congr 1
  simp

/-- Doubling the number of steps lowers the Trotter trace. -/
theorem trotTr_double {H J : Mat (Fin d)} (hH : H.IsHermitian) (hJ : J.IsHermitian) (k : ℕ) :
    trotTr H J (2 * k) ≤ trotTr H J k := by
  have h := doubling (isHermitian_exp_smul hH (2 * k)) (isHermitian_exp_smul hJ (2 * k)) k
  rw [exp_half_mul_self, exp_half_mul_self] at h
  exact h

theorem trotTr_two_pow {H J : Mat (Fin d)} (hH : H.IsHermitian) (hJ : J.IsHermitian) (m j : ℕ) :
    trotTr H J (2 ^ j * m) ≤ trotTr H J m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2 ^ (j + 1) * m = 2 * (2 ^ j * m) := by ring
    rw [e]
    exact (trotTr_double hH hJ _).trans ih

theorem trotter_le {H J : Mat (Fin d)} (hH : H.IsHermitian) (hJ : J.IsHermitian) {m : ℕ}
    (hm : 1 ≤ m) : (NormedSpace.exp (H + J)).trace.re ≤
      ((NormedSpace.exp ((1 / m : ℂ) • H) * NormedSpace.exp ((1 / m : ℂ) • J)) ^ m).trace.re := by
  have hlim : Filter.Tendsto (fun j : ℕ => 2 ^ j * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun j => (Nat.lt_two_pow_self (n := j)).le.trans
      (Nat.le_mul_of_pos_right _ hm)) Filter.tendsto_id
  exact le_of_tendsto' ((trotter_trace_tendsto H J).comp hlim) fun j => trotTr_two_pow hH hJ m j

end M14
