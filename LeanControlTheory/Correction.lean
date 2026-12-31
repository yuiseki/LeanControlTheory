/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanControlTheory.Phase

/-!
# The estimate jumps: what to do with the integral

`reset_jump`: a correction `d` of the estimate moves the output by `-k d`; `reset_bumpless`: adding `k d` to
the integral hides it.

* `spread_iff`: spread over `n` steps the jump per step is within `J` exactly for `n ≥ |k d| / J`.
* `overshoot_of_same_integral`: **an integral that is left alone and has to end where it was makes the
  error change its sign.**
* `bumpless_balance`: **one that hides the jump has to be worked off**: the error adds up to
  `k d / g`.
* `bumpless_sum`, `bumpless_unbounded`: corrections that keep coming in one direction drive it beyond
  every limit.
* `bumpless_clipped`: at a limit of the integral only the part that fits is hidden.
-/

namespace ControlTheory

open Finset

theorem spread_iff {k d J : ℝ} (hJ : 0 < J) {n : ℕ} (hn : 0 < n) :
    |k * (d / n)| ≤ J ↔ |k * d| / J ≤ n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_div_assoc, abs_div, abs_of_pos h, div_le_iff₀ h, div_le_iff₀ hJ, mul_comm J]

/-- The integral after `n` steps with the errors `e` and the gain `g` per step. -/
theorem integral_eq {I e : ℕ → ℝ} {g : ℝ} (h : ∀ i, I (i + 1) = I i + g * e i) (n : ℕ) :
    I n = I 0 + g * ∑ i ∈ range n, e i := by
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih, sum_range_succ]; ring

/-- **The integral was right before the correction and is left alone.** The error it shows afterwards
has to be made up for by one of the other sign: the vehicle goes too far. -/
theorem overshoot_of_same_integral {I e : ℕ → ℝ} {g : ℝ} (hg : 0 < g)
    (h : ∀ i, I (i + 1) = I i + g * e i) {n : ℕ} (hn : 0 < n) (hI : I n = I 0) (h0 : 0 < e 0) :
    ∃ i < n, e i < 0 := by
  by_contra hc
  push Not at hc
  have h1 := integral_eq h n
  have h2 : 0 < ∑ i ∈ range n, e i :=
    sum_pos' (fun i hi => hc i (mem_range.mp hi)) ⟨0, mem_range.mpr hn, h0⟩
  have := mul_pos hg h2
  linarith

/-- **The integral hides the correction** and starts at `J + k d` where `J` is right. Until it is right again
the errors add up to `-k d / g`. -/
theorem bumpless_balance {I e : ℕ → ℝ} {g k d J : ℝ} (hg : g ≠ 0)
    (h : ∀ i, I (i + 1) = I i + g * e i) (h0 : I 0 = J + k * d) {n : ℕ} (hI : I n = J) :
    ∑ i ∈ range n, e i = -(k * d) / g := by
  have h1 := integral_eq h n
  rw [eq_div_iff hg]
  linarith

theorem bumpless_sum {I d : ℕ → ℝ} {k : ℝ} (h : ∀ i, I (i + 1) = I i + k * d i) (n : ℕ) :
    I n - I 0 = k * ∑ i ∈ range n, d i := by
  rw [integral_eq h]; ring

/-- **Corrections in one direction**, as after an odometry that drifts: hidden one by one they fill the
integral beyond every limit, though each is small. -/
theorem bumpless_unbounded {I d : ℕ → ℝ} {k δ : ℝ} (hk : 0 < k) (hδ : 0 < δ) (hd : ∀ i, δ ≤ d i)
    (h : ∀ i, I (i + 1) = I i + k * d i) (L : ℝ) : ∃ n, L < I n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((L - I 0) / (k * δ))
  rw [div_lt_iff₀ (by positivity)] at hn
  refine ⟨n, ?_⟩
  have h1 : n * δ ≤ ∑ i ∈ range n, d i := by
    have := card_nsmul_le_sum (range n) d δ fun i _ => hd i
    simpa using this
  have h2 := bumpless_sum h n
  have h3 := mul_le_mul_of_nonneg_left h1 hk.le
  linarith

/-- **With a limit `L`** the output moves by what does not fit. -/
theorem bumpless_clipped (k r x d I L : ℝ) :
    (k * (r - (x + d)) + cut L (I + k * d)) - (k * (r - x) + I) = cut L (I + k * d) - (I + k * d) := by
  ring

/-- It is hidden whole exactly if it fits. -/
theorem bumpless_clipped_eq_zero_iff {L : ℝ} (hL : 0 ≤ L) (s : ℝ) : cut L s - s = 0 ↔ |s| ≤ L :=
  ⟨fun h => by rw [← sub_eq_zero.mp h]; exact cut_mem hL s, fun h => by rw [cut_eq_self h, sub_self]⟩

end ControlTheory
