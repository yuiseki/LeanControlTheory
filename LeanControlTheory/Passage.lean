/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Through a slot after a kick

One axis, `y'' = u` with `-a₁ ≤ u ≤ a₂`. At time `0` the vehicle is at `y₀` and is kicked to the
velocity `Δ`; until the reaction time `τ` it does nothing. From `T` to `T + δ` it passes a slot and
has to keep `|y| ≤ c`.

* `peak`: the height `y₀ + Δ τ + Δ² / (2 a₁)` at which full braking stops, at the time `peakTime`.
* `passable_always_iff`: **whatever the time `T`, the slot can be passed iff the peak is inside.**
  `kick_limit_iff` solves this for the kick: `Δ ≤ a₁ (√(τ² + 2 (c - y₀) / a₁) - τ)`.
  `passable_always_iff_two_sided` is the statement for kicks to either side.
* `passable_before_peak_iff`, `passable_after_peak_iff`: **if the peak is outside, the times at
  which the slot can be passed**, as conditions that are necessary and sufficient.
* `passable_symm`: kicks to the other side: exchange `a₁` and `a₂`.
* `margin_iff`, `error_growth`: how much smaller the slot has to be taken if the position is only
  known up to an error.

The velocity is required to change at rates between `-a₁` and `a₂`; this covers every measurable
acceleration within the limits.
-/

namespace ControlTheory

open Set

/-! ## Functions that start at zero -/

/-- `f` from `0` on, and `0` before. -/
noncomputable def glue (f : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ 0 then 0 else f t

theorem glue_of_nonpos (f : ℝ → ℝ) {t : ℝ} (h : t ≤ 0) : glue f t = 0 := ite_eq_left h

theorem glue_of_nonneg {f : ℝ → ℝ} (h0 : f 0 = 0) {t : ℝ} (h : 0 ≤ t) : glue f t = f t := by
  rcases h.eq_or_lt with rfl | h
  · rw [glue_of_nonpos f le_rfl, h0]
  · exact ite_eq_right (not_le.mpr h)

theorem hasDerivAt_glue {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (h0' : f' 0 = 0) (t : ℝ) : HasDerivAt (glue f) (glue f' t) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [glue_of_nonpos f' h.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun s hs => glue_of_nonpos f hs.le)
  · rw [glue_of_nonpos f' le_rfl, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivWithinAt_const _ _ (0 : ℝ)).congr (fun s hs => glue_of_nonpos f hs)
        (glue_of_nonpos f le_rfl)
    · exact (h0' ▸ (hf 0).hasDerivWithinAt).congr (fun s hs => glue_of_nonneg h0 hs)
        (glue_of_nonneg h0 le_rfl)
  · rw [glue_of_nonneg h0' h.le]
    exact (hf t).congr_of_eventuallyEq
      ((eventually_gt_nhds h).mono fun s hs => glue_of_nonneg h0 hs.le)

/-- `max t 0`. -/
noncomputable def ramp : ℝ → ℝ := glue fun t => t

/-- `(max t 0)² / 2`. -/
noncomputable def ramp₂ : ℝ → ℝ := glue fun t => t ^ 2 / 2

theorem ramp_nonpos {t : ℝ} (h : t ≤ 0) : ramp t = 0 := glue_of_nonpos _ h
theorem ramp_nonneg {t : ℝ} (h : 0 ≤ t) : ramp t = t := glue_of_nonneg rfl h
theorem ramp₂_nonpos {t : ℝ} (h : t ≤ 0) : ramp₂ t = 0 := glue_of_nonpos _ h
theorem ramp₂_nonneg {t : ℝ} (h : 0 ≤ t) : ramp₂ t = t ^ 2 / 2 := glue_of_nonneg (by simp) h

theorem hasDerivAt_ramp₂ (t : ℝ) : HasDerivAt ramp₂ (ramp t) t :=
  hasDerivAt_glue (fun t => ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by simp)) (by simp) rfl t

theorem hasDerivAt_ramp₂_sub (s t : ℝ) : HasDerivAt (fun t => ramp₂ (t - s)) (ramp (t - s)) t := by
  exact ((hasDerivAt_ramp₂ (t - s)).comp t ((hasDerivAt_id t).sub_const s)).congr_deriv
    (mul_one _)

/-- A ramp that starts later rises less; and none rises faster than time. -/
theorem ramp_increments {x y s t : ℝ} (hxy : x ≤ y) (hst : s ≤ t) :
    0 ≤ ramp (t - y) - ramp (s - y) ∧
      ramp (t - y) - ramp (s - y) ≤ ramp (t - x) - ramp (s - x) ∧
      ramp (t - x) - ramp (s - x) ≤ t - s := by
  have e : ∀ u, ramp u = max u 0 := fun u => by
    rcases le_total u 0 with h | h
    · rw [ramp_nonpos h, max_eq_right h]
    · rw [ramp_nonneg h, max_eq_left h]
  simp only [e, max_def]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The function with the smaller derivative grows less. -/
theorem sub_le_sub_of_deriv_le {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (g' t) t)
    (h : ∀ t, a ≤ t → t ≤ b → f' t ≤ g' t) : f b - f a ≤ g b - g a := by
  have hd : ∀ t, HasDerivAt (fun t => g t - f t) (g' t - f' t) t := fun t => (hg t).fun_sub (hf t)
  have := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [interior_Icc] at ht
      rw [(hd t).deriv, sub_nonneg]
      exact h t ht.1.le ht.2.le) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only at this
  linarith

/-! ## Flights -/

/-- A possible motion after the kick. -/
structure Flight (a₁ a₂ τ y₀ Δ : ℝ) (y v : ℝ → ℝ) : Prop where
  deriv : ∀ t, HasDerivAt y (v t) t
  start : y 0 = y₀
  coast : ∀ t, 0 ≤ t → t ≤ τ → v t = Δ
  lower : ∀ s t, τ ≤ s → s ≤ t → -(a₁ * (t - s)) ≤ v t - v s
  upper : ∀ s t, τ ≤ s → s ≤ t → v t - v s ≤ a₂ * (t - s)

/-- Some motion within the limits keeps to the slot from `T` to `T + δ`. -/
def Passable (a₁ a₂ τ y₀ Δ c T δ : ℝ) : Prop :=
  ∃ y v, Flight a₁ a₂ τ y₀ Δ y v ∧ ∀ t, T ≤ t → t ≤ T + δ → |y t| ≤ c

/-- **The other side**: up and down are exchanged. -/
theorem passable_symm {a₁ a₂ τ y₀ Δ c T δ : ℝ} :
    Passable a₁ a₂ τ y₀ Δ c T δ ↔ Passable a₂ a₁ τ (-y₀) (-Δ) c T δ := by
  have key : ∀ {a₁ a₂ y₀ Δ : ℝ}, Passable a₁ a₂ τ y₀ Δ c T δ →
      Passable a₂ a₁ τ (-y₀) (-Δ) c T δ := by
    rintro a₁ a₂ y₀ Δ ⟨y, v, h, hc⟩
    refine ⟨fun t => -y t, fun t => -v t, ⟨fun t => (h.deriv t).fun_neg, by rw [h.start],
      fun t h0 h1 => by rw [h.coast t h0 h1], fun s t hs hst => ?_, fun s t hs hst => ?_⟩,
      fun t h1 h2 => by rw [abs_neg]; exact hc t h1 h2⟩
    · linarith [h.upper s t hs hst]
    · linarith [h.lower s t hs hst]
  exact ⟨key, fun h => by simpa using key h⟩

/-- Full braking from the reaction on, never stopping. -/
noncomputable def brake (a₁ τ y₀ Δ t : ℝ) : ℝ := y₀ + Δ * t - a₁ * ramp₂ (t - τ)

/-- Where full braking has stopped the vehicle. -/
noncomputable def peak (a₁ τ y₀ Δ : ℝ) : ℝ := y₀ + Δ * τ + Δ ^ 2 / (2 * a₁)

/-- When full braking has stopped the vehicle. -/
noncomputable def peakTime (a₁ τ Δ : ℝ) : ℝ := τ + Δ / a₁

section Bounds
variable {a₁ a₂ τ y₀ Δ : ℝ} {y v : ℝ → ℝ}

theorem hasDerivAt_quadratic (p q r s t : ℝ) :
    HasDerivAt (fun t => p + q * t + r * (t - s) ^ 2 / 2) (q + r * (t - s)) t := by
  have h1 := ((hasDerivAt_id t).const_mul q).const_add p
  have h2 := ((((hasDerivAt_id t).sub_const s).fun_pow 2).const_mul r).div_const 2
  exact (h1.fun_add h2).congr_deriv (by simp; ring)

theorem Flight.pos_coast (h : Flight a₁ a₂ τ y₀ Δ y v) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ τ) :
    y t = y₀ + Δ * t := by
  have hd := fun t => hasDerivAt_quadratic 0 Δ 0 0 t
  have e1 := sub_le_sub_of_deriv_le h0 h.deriv hd fun s h2 h3 => by
    rw [h.coast s h2 (h3.trans h1)]; simp
  have e2 := sub_le_sub_of_deriv_le h0 hd h.deriv fun s h2 h3 => by
    rw [h.coast s h2 (h3.trans h1)]; simp
  rw [h.start] at e1 e2
  simp at e1 e2
  linarith

/-- No motion is below that of full braking. -/
theorem Flight.brake_le (h : Flight a₁ a₂ τ y₀ Δ y v) (hτ : 0 ≤ τ) {t : ℝ} (h0 : 0 ≤ t) :
    brake a₁ τ y₀ Δ t ≤ y t := by
  rcases le_total t τ with h1 | h1
  · rw [brake, ramp₂_nonpos (by linarith), h.pos_coast h0 h1]; linarith
  · rw [brake, ramp₂_nonneg (by linarith)]
    have e := sub_le_sub_of_deriv_le h1 (fun t => hasDerivAt_quadratic 0 Δ (-a₁) τ t) h.deriv
      fun s h2 h3 => by linarith [h.lower τ s le_rfl h2, h.coast τ hτ le_rfl]
    rw [h.pos_coast hτ le_rfl] at e
    simp only [sub_self] at e
    linarith

/-- The highest position later on, from the velocity now. -/
theorem Flight.le_after (h : Flight a₁ a₂ τ y₀ Δ y v) {s t : ℝ} (hs : τ ≤ s) (hst : s ≤ t) :
    y t ≤ y s + v s * (t - s) + a₂ * (t - s) ^ 2 / 2 := by
  have e := sub_le_sub_of_deriv_le hst h.deriv (fun t => hasDerivAt_quadratic 0 (v s) a₂ s t)
    fun x h2 h3 => by linarith [h.upper s x hs h2]
  simp only [sub_self] at e
  linarith

/-- The lowest position now, from the velocity now and the position before. -/
theorem Flight.ge_before (h : Flight a₁ a₂ τ y₀ Δ y v) {s t : ℝ} (hs : τ ≤ s) (hst : s ≤ t) :
    y s + v t * (t - s) - a₂ * (t - s) ^ 2 / 2 ≤ y t := by
  have e := sub_le_sub_of_deriv_le hst (fun x => hasDerivAt_quadratic 0 (v t) a₂ t x) h.deriv
    fun x h2 h3 => by linarith [h.upper x t (hs.trans h2) h3]
  simp only [sub_self] at e
  linarith

/-- Full braking is at the peak at the time of the peak. -/
theorem brake_peakTime (ha : 0 < a₁) (hΔ : 0 ≤ Δ) :
    brake a₁ τ y₀ Δ (peakTime a₁ τ Δ) = peak a₁ τ y₀ Δ := by
  rw [brake, peakTime, peak, add_sub_cancel_left, ramp₂_nonneg (by positivity)]
  field_simp
  ring

end Bounds

/-! ## The manoeuvre: stop, wait, descend, stop -/

/-- Brake from `τ` to `t₁`; from `s₀` accelerate downwards, from `s₁` brake again, until `s₂`. -/
noncomputable def path (a₁ a₂ τ y₀ Δ t₁ s₀ s₁ s₂ t : ℝ) : ℝ :=
  y₀ + Δ * t - a₁ * (ramp₂ (t - τ) - ramp₂ (t - t₁)) - a₁ * (ramp₂ (t - s₀) - ramp₂ (t - s₁)) +
    a₂ * (ramp₂ (t - s₁) - ramp₂ (t - s₂))

/-- The velocity of `path`. -/
noncomputable def pathVel (a₁ a₂ τ Δ t₁ s₀ s₁ s₂ t : ℝ) : ℝ :=
  Δ - a₁ * (ramp (t - τ) - ramp (t - t₁)) - a₁ * (ramp (t - s₀) - ramp (t - s₁)) +
    a₂ * (ramp (t - s₁) - ramp (t - s₂))

theorem path_flight {a₁ a₂ τ y₀ Δ t₁ s₀ s₁ s₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hτ : 0 ≤ τ)
    (h1 : τ ≤ t₁) (h2 : t₁ ≤ s₀) (h3 : s₀ ≤ s₁) (h4 : s₁ ≤ s₂) :
    Flight a₁ a₂ τ y₀ Δ (path a₁ a₂ τ y₀ Δ t₁ s₀ s₁ s₂) (pathVel a₁ a₂ τ Δ t₁ s₀ s₁ s₂) := by
  have hr : ∀ s t, s ≤ t →
      -(a₁ * (t - s)) ≤ pathVel a₁ a₂ τ Δ t₁ s₀ s₁ s₂ t - pathVel a₁ a₂ τ Δ t₁ s₀ s₁ s₂ s ∧
      pathVel a₁ a₂ τ Δ t₁ s₀ s₁ s₂ t - pathVel a₁ a₂ τ Δ t₁ s₀ s₁ s₂ s ≤ a₂ * (t - s) := by
    intro s t hst
    obtain ⟨-, b1, b2⟩ := ramp_increments h1 hst
    obtain ⟨-, b3, -⟩ := ramp_increments h2 hst
    obtain ⟨-, b4, -⟩ := ramp_increments h3 hst
    obtain ⟨b6, b5, -⟩ := ramp_increments h4 hst
    set A := (ramp (t - τ) - ramp (s - τ)) - (ramp (t - t₁) - ramp (s - t₁)) +
      ((ramp (t - s₀) - ramp (s - s₀)) - (ramp (t - s₁) - ramp (s - s₁))) with hA
    set B := (ramp (t - s₁) - ramp (s - s₁)) - (ramp (t - s₂) - ramp (s - s₂)) with hB
    have e : pathVel a₁ a₂ τ Δ t₁ s₀ s₁ s₂ t - pathVel a₁ a₂ τ Δ t₁ s₀ s₁ s₂ s =
        a₂ * B - a₁ * A := by
      rw [hA, hB, pathVel, pathVel]; ring
    have A0 : 0 ≤ A := by linarith
    have B0 : 0 ≤ B := by linarith
    have AB : A + B ≤ t - s := by linarith
    rw [e]
    constructor
    · nlinarith [mul_nonneg ha₂ B0, mul_le_mul_of_nonneg_left (show A ≤ t - s by linarith) ha₁]
    · nlinarith [mul_nonneg ha₁ A0, mul_le_mul_of_nonneg_left (show B ≤ t - s by linarith) ha₂]
  refine ⟨fun t => ?_, ?_, fun t _ h => ?_, fun s t _ => fun h => (hr s t h).1,
    fun s t _ => fun h => (hr s t h).2⟩
  · have d := hasDerivAt_ramp₂_sub
    have hl : HasDerivAt (fun t => y₀ + Δ * t) Δ t := by
      simpa using ((hasDerivAt_id t).const_mul Δ).const_add y₀
    exact ((hl.fun_sub (((d τ t).fun_sub (d t₁ t)).const_mul a₁)).fun_sub
      (((d s₀ t).fun_sub (d s₁ t)).const_mul a₁)).fun_add
      (((d s₁ t).fun_sub (d s₂ t)).const_mul a₂)
  · simp only [path]
    rw [ramp₂_nonpos (by linarith), ramp₂_nonpos (by linarith), ramp₂_nonpos (by linarith),
      ramp₂_nonpos (by linarith), ramp₂_nonpos (by linarith)]
    ring
  · simp only [pathVel]
    rw [ramp_nonpos (by linarith), ramp_nonpos (by linarith), ramp_nonpos (by linarith),
      ramp_nonpos (by linarith), ramp_nonpos (by linarith)]
    ring

/-- Brake and stay at the peak. -/
noncomputable def stopPath (a₁ τ y₀ Δ : ℝ) : ℝ → ℝ :=
  path a₁ 0 τ y₀ Δ (peakTime a₁ τ Δ) (peakTime a₁ τ Δ) (peakTime a₁ τ Δ) (peakTime a₁ τ Δ)

section Stop
variable {a₁ a₂ τ y₀ Δ : ℝ}

theorem stopPath_eq (t : ℝ) : stopPath a₁ τ y₀ Δ t =
    y₀ + Δ * t - a₁ * (ramp₂ (t - τ) - ramp₂ (t - peakTime a₁ τ Δ)) := by
  simp [stopPath, path]

theorem tau_le_peakTime (ha : 0 < a₁) (hΔ : 0 ≤ Δ) : τ ≤ peakTime a₁ τ Δ := by
  rw [peakTime]; have : 0 ≤ Δ / a₁ := by positivity
  linarith

theorem stop_flight (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ) :
    Flight a₁ a₂ τ y₀ Δ (stopPath a₁ τ y₀ Δ)
      (fun t => Δ - a₁ * (ramp (t - τ) - ramp (t - peakTime a₁ τ Δ))) := by
  have h := path_flight (y₀ := y₀) (Δ := Δ) ha₁.le ha₂ hτ (tau_le_peakTime (τ := τ) ha₁ hΔ)
    le_rfl le_rfl le_rfl
  have e1 : path a₁ a₂ τ y₀ Δ (peakTime a₁ τ Δ) (peakTime a₁ τ Δ) (peakTime a₁ τ Δ)
      (peakTime a₁ τ Δ) = stopPath a₁ τ y₀ Δ := by ext t; simp [stopPath, path]
  have e2 : pathVel a₁ a₂ τ Δ (peakTime a₁ τ Δ) (peakTime a₁ τ Δ) (peakTime a₁ τ Δ)
      (peakTime a₁ τ Δ) = fun t => Δ - a₁ * (ramp (t - τ) - ramp (t - peakTime a₁ τ Δ)) := by
    ext t; simp [pathVel]
  rwa [e1, e2] at h

/-- Braking to a stop never moves back. -/
theorem stopPath_mono (ha₁ : 0 < a₁) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ) :
    Monotone (stopPath a₁ τ y₀ Δ) := by
  have hf := stop_flight (y₀ := y₀) ha₁ le_rfl hτ hΔ
  refine monotone_of_deriv_nonneg (fun t => (hf.deriv t).differentiableAt) fun t => ?_
  rw [(hf.deriv t).deriv]
  have h1 : ramp (t - τ) - ramp (t - peakTime a₁ τ Δ) ≤ Δ / a₁ := by
    have h2 : 0 ≤ Δ / a₁ := by positivity
    rw [peakTime]
    rcases le_total (t - τ) 0 with h | h
    · rw [ramp_nonpos h, ramp_nonpos (by linarith)]; linarith
    · rw [ramp_nonneg h]
      rcases le_total (t - (τ + Δ / a₁)) 0 with h' | h'
      · rw [ramp_nonpos h']; linarith
      · rw [ramp_nonneg h']; linarith
  have := mul_le_mul_of_nonneg_left h1 ha₁.le
  rw [mul_div_cancel₀ _ ha₁.ne'] at this
  linarith

theorem stopPath_zero (ha₁ : 0 < a₁) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ) : stopPath a₁ τ y₀ Δ 0 = y₀ :=
  (stop_flight (y₀ := y₀) ha₁ le_rfl hτ hΔ).start

theorem stopPath_after (ha₁ : 0 < a₁) (hΔ : 0 ≤ Δ) {t : ℝ} (ht : peakTime a₁ τ Δ ≤ t) :
    stopPath a₁ τ y₀ Δ t = peak a₁ τ y₀ Δ := by
  have h := tau_le_peakTime (τ := τ) ha₁ hΔ
  rw [stopPath_eq, ramp₂_nonneg (by linarith), ramp₂_nonneg (by linarith), peak, peakTime]
  field_simp
  ring

theorem stopPath_before {t : ℝ} (ht : t ≤ peakTime a₁ τ Δ) :
    stopPath a₁ τ y₀ Δ t = brake a₁ τ y₀ Δ t := by
  rw [stopPath_eq, ramp₂_nonpos (sub_nonpos.mpr ht), brake, sub_zero]

theorem stopPath_le_peak (ha₁ : 0 < a₁) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ) (t : ℝ) :
    stopPath a₁ τ y₀ Δ t ≤ peak a₁ τ y₀ Δ := by
  rw [← stopPath_after ha₁ hΔ (le_max_right t _)]
  exact stopPath_mono ha₁ hτ hΔ (le_max_left _ _)

end Stop

/-! ## Every time of arrival -/

section Main
variable {a₁ a₂ τ y₀ Δ c T δ : ℝ}

/-- If the peak is in the slot, it can be passed at any time. -/
theorem passable_of_peak_le (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ)
    (hy : -c ≤ y₀) (hp : peak a₁ τ y₀ Δ ≤ c) (hT : 0 ≤ T) : Passable a₁ a₂ τ y₀ Δ c T δ := by
  refine ⟨_, _, stop_flight ha₁ ha₂ hτ hΔ, fun t h1 _ => abs_le.mpr ⟨?_, ?_⟩⟩
  · have := stopPath_mono (y₀ := y₀) ha₁ hτ hΔ (hT.trans h1)
    rw [stopPath_zero ha₁ hτ hΔ] at this
    linarith
  · exact (stopPath_le_peak ha₁ hτ hΔ t).trans hp

/-- **Passable at every time iff the peak is in the slot.** The time of the peak is the worst. -/
theorem passable_always_iff (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ) (hδ : 0 ≤ δ)
    (hy : -c ≤ y₀) : (∀ T, 0 ≤ T → Passable a₁ a₂ τ y₀ Δ c T δ) ↔ peak a₁ τ y₀ Δ ≤ c := by
  refine ⟨fun h => ?_, fun h T hT => passable_of_peak_le ha₁ ha₂ hτ hΔ hy h hT⟩
  have h0 : 0 ≤ peakTime a₁ τ Δ := hτ.trans (tau_le_peakTime ha₁ hΔ)
  obtain ⟨y, v, hf, hc⟩ := h _ h0
  rw [← brake_peakTime ha₁ hΔ]
  exact (hf.brake_le hτ h0).trans (abs_le.mp (hc _ le_rfl (by linarith))).2

/-- **The largest kick** after which the peak is in the slot. -/
theorem kick_limit_iff (ha₁ : 0 < a₁) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ) (hy : y₀ ≤ c) :
    peak a₁ τ y₀ Δ ≤ c ↔ Δ ≤ a₁ * (√(τ ^ 2 + 2 * (c - y₀) / a₁) - τ) := by
  have h0 : 0 ≤ τ ^ 2 + 2 * (c - y₀) / a₁ := by
    have : 0 ≤ c - y₀ := by linarith
    positivity
  have h1 : 0 ≤ Δ / a₁ + τ := by positivity
  have e1 : Δ ≤ a₁ * (√(τ ^ 2 + 2 * (c - y₀) / a₁) - τ) ↔
      Δ / a₁ + τ ≤ √(τ ^ 2 + 2 * (c - y₀) / a₁) := by
    rw [← le_sub_iff_add_le, div_le_iff₀' ha₁]
  have e2 : peak a₁ τ y₀ Δ - c =
      a₁ / 2 * ((Δ / a₁ + τ) ^ 2 - (τ ^ 2 + 2 * (c - y₀) / a₁)) := by
    rw [peak]; field_simp; ring
  rw [e1, Real.le_sqrt h1 h0, ← sub_nonpos, e2, ← sub_nonpos (b := τ ^ 2 + _)]
  constructor
  · intro h; exact nonpos_of_mul_nonpos_right h (by positivity)
  · intro h; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h

/-- **Kicks to either side.** The limit for a kick up comes from the acceleration downwards and the
other way round. -/
theorem passable_always_iff_two_sided (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 ≤ τ) (hδ : 0 ≤ δ)
    (hy : |y₀| ≤ c) : (∀ T, 0 ≤ T → Passable a₁ a₂ τ y₀ Δ c T δ) ↔
      -(a₂ * (√(τ ^ 2 + 2 * (c + y₀) / a₂) - τ)) ≤ Δ ∧
        Δ ≤ a₁ * (√(τ ^ 2 + 2 * (c - y₀) / a₁) - τ) := by
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have pos : ∀ {a x : ℝ}, 0 < a → 0 ≤ x → 0 ≤ a * (√(τ ^ 2 + 2 * x / a) - τ) := fun ha hx =>
    mul_nonneg ha.le (sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by
      have := div_nonneg (mul_nonneg zero_le_two hx) ha.le
      linarith)))
  have p1 := pos ha₁ (show 0 ≤ c - y₀ by linarith)
  have p2 := pos ha₂ (show 0 ≤ c + y₀ by linarith)
  rcases le_total 0 Δ with hΔ | hΔ
  · rw [passable_always_iff ha₁ ha₂.le hτ hΔ hδ h1, kick_limit_iff ha₁ hτ hΔ h2]
    exact ⟨fun h => ⟨by linarith, h⟩, fun h => h.2⟩
  · have e : (∀ T, 0 ≤ T → Passable a₁ a₂ τ y₀ Δ c T δ) ↔
        ∀ T, 0 ≤ T → Passable a₂ a₁ τ (-y₀) (-Δ) c T δ :=
      forall₂_congr fun _ _ => passable_symm
    rw [e, passable_always_iff ha₂ ha₁.le hτ (by linarith) hδ (by linarith),
      kick_limit_iff ha₂ hτ (by linarith) (by linarith), sub_neg_eq_add]
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩

/-! ## A given time of arrival -/

/-- **Arriving before the peak**, which is outside: the vehicle has to be through before it gets
too high. -/
theorem passable_before_peak_iff (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ)
    (hδ : 0 ≤ δ) (hy : -c ≤ y₀) (hp : c < peak a₁ τ y₀ Δ) (hT : 0 ≤ T)
    (hT' : T ≤ peakTime a₁ τ Δ) :
    Passable a₁ a₂ τ y₀ Δ c T δ ↔
      T + δ ≤ peakTime a₁ τ Δ ∧ brake a₁ τ y₀ Δ (T + δ) ≤ c := by
  constructor
  · rintro ⟨y, v, hf, hc⟩
    refine ⟨?_, (hf.brake_le hτ (by linarith)).trans (abs_le.mp (hc _ (by linarith) le_rfl)).2⟩
    by_contra h
    have h1 := (abs_le.mp (hc _ hT' (not_le.mp h).le)).2
    have h2 := hf.brake_le hτ (hT.trans hT')
    rw [brake_peakTime ha₁ hΔ] at h2
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨_, _, stop_flight ha₁ ha₂ hτ hΔ, fun t h3 h4 => abs_le.mpr ⟨?_, ?_⟩⟩
    · have := stopPath_mono (y₀ := y₀) ha₁ hτ hΔ (hT.trans h3)
      rw [stopPath_zero ha₁ hτ hΔ] at this
      linarith
    · rw [← stopPath_before h1] at h2
      exact (stopPath_mono ha₁ hτ hΔ h4).trans h2

/-- The time in the slot that counts: `δ`, but no longer than it takes to stop. -/
noncomputable def slotTime (a₂ c δ : ℝ) : ℝ := min δ (2 * √(c / a₂))

/-- **The largest downward speed at the upper edge** with which the vehicle does not leave the slot
through the lower edge within `δ`. -/
noncomputable def entrySpeed (a₂ c δ : ℝ) : ℝ :=
  2 * c / slotTime a₂ c δ + a₂ * slotTime a₂ c δ / 2

theorem entrySpeed_spec (ha₂ : 0 < a₂) (hc : 0 < c) (hδ : 0 < δ) :
    0 < slotTime a₂ c δ ∧ slotTime a₂ c δ ≤ δ ∧ 0 < entrySpeed a₂ c δ ∧
      entrySpeed a₂ c δ * slotTime a₂ c δ - a₂ * slotTime a₂ c δ ^ 2 / 2 = 2 * c ∧
      ∀ t, 0 ≤ t → t ≤ δ → entrySpeed a₂ c δ * t - a₂ * t ^ 2 / 2 ≤ 2 * c := by
  have hq : 0 < √(c / a₂) := Real.sqrt_pos.mpr (by positivity)
  have hq2 : a₂ * √(c / a₂) ^ 2 = c := by
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have h0 : 0 < slotTime a₂ c δ := lt_min hδ (by positivity)
  have hle : slotTime a₂ c δ ≤ 2 * √(c / a₂) := min_le_right _ _
  have h4 : a₂ * slotTime a₂ c δ ^ 2 ≤ 4 * c := by
    calc _ ≤ a₂ * (2 * √(c / a₂)) ^ 2 := by gcongr
      _ = 4 * (a₂ * √(c / a₂) ^ 2) := by ring
      _ = _ := by rw [hq2]
  refine ⟨h0, min_le_left _ _, by rw [entrySpeed]; positivity, ?_, fun t ht htδ => ?_⟩
  · rw [entrySpeed]; field_simp; ring
  · have e : 2 * c - (entrySpeed a₂ c δ * t - a₂ * t ^ 2 / 2) =
        (slotTime a₂ c δ - t) * (2 * c / slotTime a₂ c δ - a₂ * t / 2) := by
      rw [entrySpeed]; field_simp; ring
    rw [← sub_nonneg, e]
    have h5 : a₂ * slotTime a₂ c δ / 2 ≤ 2 * c / slotTime a₂ c δ := by
      rw [le_div_iff₀ h0]; nlinarith
    rcases le_total t (slotTime a₂ c δ) with h | h
    · refine mul_nonneg (by linarith) ?_
      have := mul_le_mul_of_nonneg_left h ha₂.le
      linarith
    · rcases min_choice δ (2 * √(c / a₂)) with h' | h'
      · have : t = slotTime a₂ c δ := le_antisymm (htδ.trans_eq h'.symm) h
        rw [← this]; simp
      · refine mul_nonneg_of_nonpos_of_nonpos (by linarith) ?_
        have h6 : slotTime a₂ c δ = 2 * √(c / a₂) := h'
        have h7 : 2 * c / slotTime a₂ c δ = a₂ * slotTime a₂ c δ / 2 := by
          rw [div_eq_iff h0.ne', h6]; nlinarith
        have := mul_le_mul_of_nonneg_left h ha₂.le
        linarith

/-- How far below the peak the vehicle can be a time `q` after it, at a speed of at most `W`. -/
noncomputable def descent (a₁ a₂ W q : ℝ) : ℝ :=
  a₁ * q ^ 2 / 2 - max (a₁ * q - W) 0 ^ 2 / (2 * (a₁ + a₂))

/-- **Arriving after the peak**, which is outside: the vehicle has to come back into the slot, but
not so fast that it leaves it on the other side. -/
theorem passable_after_peak_iff (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ)
    (hc : 0 < c) (hδ : 0 < δ) (hp : c < peak a₁ τ y₀ Δ) (hT : peakTime a₁ τ Δ ≤ T) :
    Passable a₁ a₂ τ y₀ Δ c T δ ↔
      peak a₁ τ y₀ Δ - c ≤ descent a₁ a₂ (entrySpeed a₂ c δ) (T - peakTime a₁ τ Δ) := by
  obtain ⟨s0, s1, W0, s2, s3⟩ := entrySpeed_spec ha₂ hc hδ
  set W := entrySpeed a₂ c δ
  set σ := slotTime a₂ c δ
  set P := peak a₁ τ y₀ Δ with hP
  have htp := tau_le_peakTime (τ := τ) ha₁ hΔ
  set tp := peakTime a₁ τ Δ with htp'
  have ha : 0 < a₁ + a₂ := by linarith
  -- the time of the second braking for a descent of duration `q`
  have hr : ∀ q, 0 ≤ q → ∃ r, 0 ≤ r ∧ r ≤ q ∧ 0 ≤ a₁ * q - (a₁ + a₂) * r ∧
      a₁ * q - (a₁ + a₂) * r ≤ W ∧
      descent a₁ a₂ W q = a₁ * q ^ 2 / 2 - (a₁ + a₂) * r ^ 2 / 2 ∧
      descent a₁ a₂ W q = a₁ * (q - r) ^ 2 / 2 + min W (a₁ * q) * r + a₂ * r ^ 2 / 2 := by
    intro q hq
    have haq : 0 ≤ a₁ * q := by positivity
    rcases le_total (a₁ * q - W) 0 with h | h
    · refine ⟨0, le_rfl, hq, by linarith, by linarith, ?_, ?_⟩ <;>
        simp [descent, max_eq_right h]
    · have e : (a₁ + a₂) * ((a₁ * q - W) / (a₁ + a₂)) = a₁ * q - W := by field_simp
      refine ⟨(a₁ * q - W) / (a₁ + a₂), by positivity, ?_, by rw [e]; linarith,
        by rw [e]; linarith, ?_, ?_⟩
      · rw [div_le_iff₀ ha]; nlinarith [mul_nonneg ha₂.le hq]
      · rw [descent, max_eq_left h]; field_simp
      · rw [descent, max_eq_left h, min_eq_left (by linarith)]; field_simp; ring
  constructor
  · rintro ⟨y, v, hf, hin⟩
    have hq : 0 ≤ T - tp := by linarith
    obtain ⟨r, r0, rq, -, -, -, e⟩ := hr _ hq
    have hyT := (abs_le.mp (hin T le_rfl (by linarith))).2
    have hyσ := (abs_le.mp (hin (T + σ) (by linarith) (by linarith))).1
    have hv : -W ≤ v T := by
      have h1 := hf.le_after (s := T) (t := T + σ) (by linarith) (by linarith)
      rw [add_sub_cancel_left] at h1
      have h2 : -W * σ ≤ v T * σ := by linarith
      exact le_of_mul_le_mul_right h2 s0
    have h1 := hf.ge_before (s := T - r) (t := T) (by linarith) (by linarith)
    have h2 := hf.brake_le hτ (t := T - r) (by linarith)
    have h3 : brake a₁ τ y₀ Δ (T - r) = P - a₁ * (T - tp - r) ^ 2 / 2 := by
      rw [brake, ramp₂_nonneg (by linarith), hP, peak, htp', peakTime]
      field_simp; ring
    rw [h3] at h2
    rw [sub_sub_cancel] at h1
    have h4 := mul_le_mul_of_nonneg_right hv r0
    rcases le_total W (a₁ * (T - tp)) with h | h
    · rw [min_eq_left h] at e
      linarith
    · have hz : descent a₁ a₂ W (T - tp) = a₁ * (T - tp) ^ 2 / 2 := by
        rw [descent, max_eq_right (by linarith)]; ring
      have h5 := hf.brake_le hτ (t := T) (by linarith)
      have h6 : brake a₁ τ y₀ Δ T = P - a₁ * (T - tp) ^ 2 / 2 := by
        rw [brake, ramp₂_nonneg (by linarith), hP, peak, htp', peakTime]
        field_simp; ring
      rw [hz]; linarith
  · intro h
    have hcont : Continuous (descent a₁ a₂ W) := by unfold descent; fun_prop
    have hz : descent a₁ a₂ W 0 = 0 := by
      rw [descent, mul_zero, zero_sub, max_eq_right (by linarith)]; ring
    obtain ⟨q, ⟨q0, q1⟩, hq⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ T - tp by linarith)
      hcont.continuousOn ⟨hz.trans_le (by linarith : (0 : ℝ) ≤ P - c), h⟩
    obtain ⟨r, r0, rq, w0, wW, e, -⟩ := hr q q0
    rw [hq] at e
    set w := a₁ * q - (a₁ + a₂) * r with hw
    have we : 0 ≤ w / a₂ := by positivity
    refine ⟨_, _, path_flight (s₀ := T - q) (s₁ := T - r) (s₂ := T + w / a₂) ha₁.le ha₂.le hτ
      htp (by linarith) (by linarith) (by linarith), fun t h1 h2 => ?_⟩
    obtain ⟨x, rfl⟩ : ∃ x, t = T + x := ⟨t - T, by ring⟩
    have x0 : 0 ≤ x := by linarith
    have xδ : x ≤ δ := by linarith
    have hstop : y₀ + Δ * (T + x) - a₁ * (ramp₂ (T + x - τ) - ramp₂ (T + x - tp)) = P := by
      rw [htp', ← stopPath_eq, stopPath_after ha₁ hΔ (by linarith)]
    have hval : path a₁ a₂ τ y₀ Δ tp (T - q) (T - r) (T + w / a₂) (T + x) =
        c - w * x + a₂ * x ^ 2 / 2 - a₂ * ramp₂ (x - w / a₂) := by
      rw [path, hstop, show T + x - (T + w / a₂) = x - w / a₂ by ring,
        ramp₂_nonneg (show 0 ≤ T + x - (T - q) by linarith),
        ramp₂_nonneg (show 0 ≤ T + x - (T - r) by linarith), hw]
      linear_combination e
    rw [hval]
    have hww : a₂ * (w / a₂) = w := by field_simp
    set z := w / a₂
    rcases le_total x z with hx | hx
    · rw [ramp₂_nonpos (by linarith)]
      have b1 := s3 x x0 xδ
      have b2 := mul_le_mul_of_nonneg_right wW x0
      have b3 : a₂ * x * x ≤ w * x := by
        rw [← hww]; gcongr
      have b4 : 0 ≤ w * x := by positivity
      exact abs_le.mpr ⟨by linarith, by nlinarith⟩
    · rw [ramp₂_nonneg (by linarith)]
      have b1 := s3 z we (hx.trans xδ)
      have b2 := mul_le_mul_of_nonneg_right wW we
      have b3 : c - w * x + a₂ * x ^ 2 / 2 - a₂ * ((x - z) ^ 2 / 2) = c - a₂ * z ^ 2 / 2 := by
        rw [← hww]; ring
      have b4 : w * z = a₂ * z ^ 2 := by rw [← hww]; ring
      have b5 : 0 ≤ a₂ * z ^ 2 := by positivity
      rw [b3]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

end Main

/-! ## Errors of the estimate -/

/-- **The margin for an estimate** with an error of at most `e` is exactly `e`. -/
theorem margin_iff {c e x : ℝ} (he : 0 ≤ e) :
    (∀ y, |y - x| ≤ e → |y| ≤ c) ↔ |x| ≤ c - e := by
  constructor
  · intro h
    have h1 := abs_le.mp (h (x + e) (by rw [add_sub_cancel_left, abs_of_nonneg he]))
    have h2 := abs_le.mp (h (x - e) (by rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg he]))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h y hy
    obtain ⟨h1, h2⟩ := abs_le.mp h
    obtain ⟨h3, h4⟩ := abs_le.mp hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Without new observations** the error grows with that of the kick: the same accelerations,
applied to a start that is wrong by `y₀' - y₀` and `Δ' - Δ`. -/
theorem error_growth {y v y' v' : ℝ → ℝ} (h : ∀ t, HasDerivAt y (v t) t)
    (h' : ∀ t, HasDerivAt y' (v' t) t) {d : ℝ} (hv : ∀ t, v' t - v t = d) {t : ℝ} (ht : 0 ≤ t) :
    |y' t - y t| ≤ |y' 0 - y 0| + |d| * t := by
  have hd : ∀ t, HasDerivAt (fun t => y' t - y t - d * t) 0 t := fun t =>
    (((h' t).fun_sub (h t)).fun_sub ((hasDerivAt_id t).const_mul d)).congr_deriv (by simp [hv])
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
  simp only [mul_zero, sub_zero] at e
  calc |y' t - y t| = |(y' 0 - y 0) + d * t| := by rw [← e]; ring_nf
    _ ≤ _ := (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg ht])

end ControlTheory
