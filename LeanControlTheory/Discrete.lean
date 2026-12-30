/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Controllers that run in steps

* `trapezoid_exact`: the trapezoid rule is exact for an error that changes linearly.
* `fixed_step_error`, `fixed_step_ratio`: **an integral that adds `h e` per call, while the calls are `dt i`
  apart**: how wrong it is; at a constant distance `dt` it is `h / dt` times the right one.
* `pid_integral_mem`, `pid_out_mem`, `pid_held`: a conditional integral stays within its limits and does
  not grow while the output is at its limit.
* `clamped_unwind`: **an integral that is only clamped takes `L / (h e)` steps to come down again.**
* `held_input_error`: what a held or lost input costs.
* `stop_safe_iff`: with errors `ep`, `ev` of the estimate, stopping before `c` is certain exactly if the
  largest position and velocity do; `stop_point_const`: braking does not move the point of the stop.
* `reset_jump`, `reset_bumpless`: a correction of the estimate moves the output at once, unless the
  integral is moved against it.
-/

namespace ControlTheory

open Finset

/-! ## Integrals in steps -/

theorem trapezoid_exact (p q t d : ℝ) :
    ∫ s in t..t + d, (p + q * s) = ((p + q * t) + (p + q * (t + d))) * (d / 2) := by
  have h := intervalIntegral.integral_add (μ := MeasureTheory.volume) (a := t) (b := t + d)
    (f := fun _ : ℝ => p) (g := fun s => q * s) (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- **The step that is assumed is not the one that passed.** -/
theorem fixed_step_error {n : ℕ} {h E : ℝ} {dt e : Fin n → ℝ} (he : ∀ i, |e i| ≤ E) :
    |∑ i, h * e i - ∑ i, dt i * e i| ≤ (∑ i, |h - dt i|) * E := by
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

theorem fixed_step_ratio {n : ℕ} {h dt : ℝ} (hdt : dt ≠ 0) (e : Fin n → ℝ) :
    ∑ i, h * e i = h / dt * ∑ i, dt * e i := by
  rw [mul_sum]; exact sum_congr rfl fun i _ => by field_simp

/-! ## Limits of the integral -/

/-- Cut to `[-L, L]`. -/
noncomputable def cut (L x : ℝ) : ℝ := max (-L) (min x L)

theorem cut_mem {L : ℝ} (hL : 0 ≤ L) (x : ℝ) : |cut L x| ≤ L :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem cut_eq_self {L x : ℝ} (h : |x| ≤ L) : cut L x = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [cut, min_eq_left h2, max_eq_right h1]

open Classical in
/-- The integral of a PID controller: `d` is what this step would add, `o` the other two terms. If the
output would be beyond the limit and the error `e` pushes further, it is held. -/
noncomputable def pidIntegral (L o I d e : ℝ) : ℝ :=
  cut L (if (L < o + (I + d) ∧ 0 < e) ∨ (o + (I + d) < -L ∧ e < 0) then I else I + d)

theorem pid_integral_mem {L : ℝ} (hL : 0 ≤ L) (o I d e : ℝ) : |pidIntegral L o I d e| ≤ L :=
  cut_mem hL _

theorem pid_out_mem {L : ℝ} (hL : 0 ≤ L) (o I d e : ℝ) : |cut L (o + pidIntegral L o I d e)| ≤ L :=
  cut_mem hL _

/-- **Held at the limit.** -/
theorem pid_held {L o I d e : ℝ} (hI : |I| ≤ L) (h : L < o + (I + d)) (he : 0 < e) :
    pidIntegral L o I d e = I := by
  rw [pidIntegral, ite_eq_left (Or.inl ⟨h, he⟩), cut_eq_self hI]

/-- **Only clamped**: it goes to its limit whether the output can follow or not, and from there, with
the error `-e`, is still at `L - m h e` or above after `m` steps. -/
theorem clamped_unwind {L h e : ℝ} (hh : 0 ≤ h) (he : 0 ≤ e) (m : ℕ) :
    L - m * (h * e) ≤ (fun s => cut L (s + h * -e))^[m] L := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    set s := (fun s => cut L (s + h * -e))^[m] L with hs
    have h1 : 0 ≤ h * e := mul_nonneg hh he
    have h3 : 0 ≤ (m : ℝ) * (h * e) := by positivity
    refine le_max_of_le_right (le_min ?_ ?_)
    · push_cast; linarith
    · push_cast; linarith

/-! ## Inputs that are held or lost -/

/-- **What a wrong acceleration costs**, `A` at most for the time `t`: position and velocity. -/
theorem held_input_error {e e' e'' : ℝ → ℝ} {A : ℝ} (h : ∀ t, HasDerivAt e (e' t) t)
    (h' : ∀ t, HasDerivAt e' (e'' t) t) (hA : ∀ t, |e'' t| ≤ A) (h0 : e 0 = 0) (h0' : e' 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) : |e' t| ≤ A * t ∧ |e t| ≤ A * t ^ 2 / 2 := by
  have hv : ∀ s ∈ Set.Icc 0 t, |e' s| ≤ A * s := fun s hs => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := e') (a := 0) (b := t)
      (fun x _ => (h' x).hasDerivWithinAt) (fun x _ => hA x) s hs
    simpa [h0'] using this
  have hB : ∀ x : ℝ, HasDerivAt (fun x => A * x ^ 2 / 2) (A * x) x := fun x =>
    (((hasDerivAt_pow 2 x).const_mul A).div_const 2).congr_deriv (by simp; ring)
  refine ⟨hv t (Set.right_mem_Icc.mpr ht), ?_⟩
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := e) (a := 0) (b := t)
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => (h x).hasDerivWithinAt)
    (B := fun x => A * x ^ 2 / 2) (by simp [h0])
    (fun x _ => (hB x).continuousAt.continuousWithinAt) (fun x _ => (hB x).hasDerivWithinAt)
    (fun x hx => hv x ⟨hx.1, hx.2.le⟩) (Set.right_mem_Icc.mpr ht)
  simpa using this

/-! ## Stopping -/

/-- Where a vehicle at `p` with the velocity `v` comes to rest, braking with `a` after the time `τ`. -/
noncomputable def stopPoint (a τ p v : ℝ) : ℝ := p + v * τ + v ^ 2 / (2 * a)

/-- **Certain to stop before `c`**, for every state within the errors of the estimate `(p, v)`. -/
theorem stop_safe_iff {a τ p v ep ev c : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (hp : 0 ≤ ep) (he : 0 ≤ ev)
    (hv : 0 ≤ v) :
    (∀ p' v', |p' - p| ≤ ep → |v' - v| ≤ ev → 0 ≤ v' → stopPoint a τ p' v' ≤ c) ↔
      stopPoint a τ (p + ep) (v + ev) ≤ c := by
  constructor
  · intro h
    exact h _ _ (by simp [abs_of_nonneg hp]) (by simp [abs_of_nonneg he]) (by positivity)
  · intro h p' v' h1 h2 h3
    refine le_trans ?_ h
    have k1 := (abs_le.mp h1).2
    have k2 : v' ≤ v + ev := by linarith [(abs_le.mp h2).2]
    have k3 : v' * τ ≤ (v + ev) * τ := mul_le_mul_of_nonneg_right k2 hτ
    have k4 : v' ^ 2 / (2 * a) ≤ (v + ev) ^ 2 / (2 * a) := by gcongr
    unfold stopPoint
    linarith

/-- **While it brakes with `a`, the point of the stop stays**: what is safe stays safe without any
further observation. -/
theorem stop_point_const {a : ℝ} (ha : a ≠ 0) {p v : ℝ → ℝ} (h : ∀ t, HasDerivAt p (v t) t)
    (h' : ∀ t, HasDerivAt v (-a) t) (t : ℝ) : stopPoint a 0 (p t) (v t) = stopPoint a 0 (p 0) (v 0) := by
  have hd : ∀ t, HasDerivAt (fun t => stopPoint a 0 (p t) (v t)) 0 t := fun t => by
    simp only [stopPoint, mul_zero, add_zero]
    exact ((h t).fun_add (((h' t).fun_pow 2).div_const (2 * a))).congr_deriv (by
      simp; field_simp; ring)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0

/-! ## Corrections of the estimate -/

/-- The estimate jumps by `d`, the integral `I` stays: so does the output, by `-k d`. -/
theorem reset_jump (k r x d I : ℝ) : (k * (r - (x + d)) + I) - (k * (r - x) + I) = -(k * d) := by
  ring

/-- Without a jump if the integral takes it up. -/
theorem reset_bumpless (k r x d I : ℝ) : k * (r - (x + d)) + (I + k * d) = k * (r - x) + I := by
  ring

end ControlTheory
