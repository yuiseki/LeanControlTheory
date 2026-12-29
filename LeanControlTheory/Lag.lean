/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanControlTheory.Passage

/-!
# The same with an acceleration that lags

The acceleration `b` follows its order `u` with the time constant `θ`: `θ b' = u - b`,
`-a₁ ≤ u ≤ a₂`, and `b = 0` until the reaction.

**`y + θ y'` obeys the equation without a lag**: its velocity is `w = y' + θ b`, and `w' = u`. This
is how the lag enters `LagFlight`, and why it acts like a longer reaction time:

* `lag_passable_of_peak_le`: if `y₀ + Δ (τ + θ) + Δ² / (2 a₁) ≤ c`, the slot can be passed at every
  time: **a lag `θ` costs no more than a reaction that is later by `θ`.**
* `lag_peak_le_of_passable`: conversely this quantity must be at most `c + a₁ θ² / 2`. The two
  conditions are `a₁ θ² / 2` apart; between them nothing is claimed.
-/

namespace ControlTheory

open Set

/-- A possible motion with the lag `θ`; `w = v + θ v'`. -/
structure LagFlight (a₁ a₂ θ τ y₀ Δ : ℝ) (y v w : ℝ → ℝ) : Prop where
  deriv : ∀ t, HasDerivAt y (v t) t
  deriv' : ∀ t, HasDerivAt (fun t => y t + θ * v t) (w t) t
  start : y 0 = y₀
  coast : ∀ t, 0 ≤ t → t ≤ τ → v t = Δ
  rest : w τ = Δ
  lower : ∀ s t, τ ≤ s → s ≤ t → -(a₁ * (t - s)) ≤ w t - w s
  upper : ∀ s t, τ ≤ s → s ≤ t → w t - w s ≤ a₂ * (t - s)

/-- Some motion with the lag keeps to the slot. -/
def LagPassable (a₁ a₂ θ τ y₀ Δ c T δ : ℝ) : Prop :=
  ∃ y v w, LagFlight a₁ a₂ θ τ y₀ Δ y v w ∧ ∀ t, T ≤ t → t ≤ T + δ → |y t| ≤ c

/-- The acceleration really follows `u = w'` with the time constant `θ`. -/
theorem LagFlight.lag {a₁ a₂ θ τ y₀ Δ : ℝ} {y v w : ℝ → ℝ} (hθ : θ ≠ 0)
    (h : LagFlight a₁ a₂ θ τ y₀ Δ y v w) (t : ℝ) : HasDerivAt v ((w t - v t) / θ) t := by
  refine (((h.deriv' t).fun_sub (h.deriv t)).div_const θ).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  field_simp
  ring

/-- The answer to a constant order: position, velocity, acceleration. -/
noncomputable def lag₀ (θ t : ℝ) : ℝ := t ^ 2 / 2 - θ * t + θ ^ 2 * (1 - Real.exp (-(t / θ)))
@[inherit_doc lag₀] noncomputable def lag₁ (θ t : ℝ) : ℝ := t - θ * (1 - Real.exp (-(t / θ)))
@[inherit_doc lag₀] noncomputable def lag₂ (θ t : ℝ) : ℝ := 1 - Real.exp (-(t / θ))

section
variable {a₁ a₂ θ τ y₀ Δ c T δ : ℝ}

theorem hasDerivAt_lag₂ (θ t : ℝ) : HasDerivAt (lag₂ θ) (Real.exp (-(t / θ)) / θ) t := by
  have h := (((hasDerivAt_id t).div_const θ).fun_neg.exp).const_sub 1
  exact h.congr_deriv (by simp; ring)

theorem hasDerivAt_lag₁ (hθ : θ ≠ 0) (t : ℝ) : HasDerivAt (lag₁ θ) (lag₂ θ t) t := by
  refine ((hasDerivAt_id t).fun_sub ((hasDerivAt_lag₂ θ t).const_mul θ)).congr_deriv ?_
  rw [lag₂]; field_simp

theorem hasDerivAt_lag₀ (θ t : ℝ) : HasDerivAt (lag₀ θ) (lag₁ θ t) t := by
  refine ((((hasDerivAt_pow 2 t).div_const 2).fun_sub ((hasDerivAt_id t).const_mul θ)).fun_add
    ((hasDerivAt_lag₂ θ t).const_mul (θ ^ 2))).congr_deriv ?_
  rw [lag₁]; field_simp; simp; ring

theorem glue_lag (θ t : ℝ) : glue (lag₀ θ) t + θ * glue (lag₁ θ) t = ramp₂ t := by
  rcases le_total t 0 with h | h
  · simp [glue_of_nonpos _ h, ramp₂_nonpos h]
  · rw [glue_of_nonneg (by simp [lag₀]) h, glue_of_nonneg (by simp [lag₁]) h, ramp₂_nonneg h,
      lag₀, lag₁]
    ring

theorem glue_lag₂_mem (hθ : 0 < θ) (t : ℝ) : 0 ≤ glue (lag₂ θ) t ∧ glue (lag₂ θ) t ≤ 1 := by
  rcases le_total t 0 with h | h
  · simp [glue_of_nonpos _ h]
  · rw [glue_of_nonneg (by simp [lag₂]) h, lag₂]
    have h1 := Real.exp_pos (-(t / θ))
    have h2 : Real.exp (-(t / θ)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 ≤ t / θ := by positivity
      linarith)
    constructor <;> linarith

/-- **A sufficient condition for every time of arrival**: the lag counts as reaction time. The order
is full braking for the time `Δ / a₁`, and nothing afterwards: the vehicle comes to rest without
swinging back. -/
theorem lag_passable_of_peak_le (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (hΔ : 0 ≤ Δ) (hy : -c ≤ y₀) (hp : peak a₁ (τ + θ) y₀ Δ ≤ c) (hT : 0 ≤ T) :
    LagPassable a₁ a₂ θ τ y₀ Δ c T δ := by
  set tp := peakTime a₁ τ Δ with htp
  have hτp : τ ≤ tp := tau_le_peakTime ha₁ hΔ
  have hf := stop_flight (y₀ := y₀) ha₁ ha₂ hτ hΔ
  have d₀ : ∀ s t, HasDerivAt (fun t => glue (lag₀ θ) (t - s)) (glue (lag₁ θ) (t - s)) t :=
    fun s t => by
      exact ((hasDerivAt_glue (hasDerivAt_lag₀ θ) (by simp [lag₀]) (by simp [lag₁])
        (t - s)).comp t ((hasDerivAt_id t).sub_const s)).congr_deriv (mul_one _)
  have d₁ : ∀ t, HasDerivAt (glue (lag₁ θ)) (glue (lag₂ θ) t) t :=
    hasDerivAt_glue (hasDerivAt_lag₁ hθ.ne') (by simp [lag₁]) (by simp [lag₂])
  set y : ℝ → ℝ := fun t => y₀ + Δ * t - a₁ * (glue (lag₀ θ) (t - τ) - glue (lag₀ θ) (t - tp))
  set v : ℝ → ℝ := fun t => Δ - a₁ * (glue (lag₁ θ) (t - τ) - glue (lag₁ θ) (t - tp))
  have hyv : ∀ t, HasDerivAt y (v t) t := fun t => by
    have hl : HasDerivAt (fun t => y₀ + Δ * t) Δ t := by
      simpa using ((hasDerivAt_id t).const_mul Δ).const_add y₀
    exact hl.fun_sub (((d₀ τ t).fun_sub (d₀ tp t)).const_mul a₁)
  have hx : ∀ t, y t + θ * v t = stopPath a₁ τ y₀ Δ t + θ * Δ := fun t => by
    rw [stopPath_eq, ← glue_lag θ (t - τ), ← glue_lag θ (t - peakTime a₁ τ Δ)]
    simp only [y, v]
    ring
  have hv : ∀ t, 0 ≤ v t := fun t => by
    have h := sub_le_sub_of_deriv_le (show t - tp ≤ t - τ by linarith) d₁ (fun s => hasDerivAt_id s)
      fun s _ _ => (glue_lag₂_mem hθ s).2
    have h1 : glue (lag₁ θ) (t - τ) - glue (lag₁ θ) (t - tp) ≤ Δ / a₁ := by
      rw [htp, peakTime] at h ⊢
      simp only [id] at h
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 ha₁.le
    rw [mul_div_cancel₀ _ ha₁.ne'] at h2
    simp only [v]
    linarith
  have hmono : Monotone y := monotone_of_deriv_nonneg (fun t => (hyv t).differentiableAt)
    fun t => by rw [(hyv t).deriv]; exact hv t
  have hy0 : y 0 = y₀ := by
    simp only [y]
    rw [glue_of_nonpos _ (by linarith), glue_of_nonpos _ (by linarith)]; ring
  refine ⟨y, v, _, ⟨hyv, fun t => ?_, hy0, fun t _ h => ?_, hf.coast τ hτ le_rfl, hf.lower,
    hf.upper⟩, fun t h1 _ => abs_le.mpr ⟨?_, ?_⟩⟩
  · simp only [hx]
    exact (hf.deriv t).add_const _
  · simp only [v]
    rw [glue_of_nonpos _ (by linarith), glue_of_nonpos _ (by linarith)]; ring
  · have := hmono (hT.trans h1)
    linarith
  · have h2 := stopPath_le_peak (y₀ := y₀) ha₁ hτ hΔ t
    have h3 : peak a₁ (τ + θ) y₀ Δ = peak a₁ τ y₀ Δ + θ * Δ := by rw [peak, peak]; ring
    have h4 := hx t
    have h5 := mul_nonneg hθ.le (hv t)
    linarith

/-- No motion with the lag is below that of full braking. -/
theorem LagFlight.brake_le {y v w : ℝ → ℝ} (h : LagFlight a₁ a₂ θ τ y₀ Δ y v w) (hθ : 0 < θ)
    (hτ : 0 ≤ τ) {t : ℝ} (ht : τ ≤ t) : y₀ + Δ * t - a₁ * lag₀ θ (t - τ) ≤ y t := by
  have hyτ : y τ = y₀ + Δ * τ := by
    have hd := fun t => hasDerivAt_quadratic 0 Δ 0 0 t
    have e1 := sub_le_sub_of_deriv_le hτ h.deriv hd fun s h2 h3 => by
      rw [h.coast s h2 h3]; simp
    have e2 := sub_le_sub_of_deriv_le hτ hd h.deriv fun s h2 h3 => by
      rw [h.coast s h2 h3]; simp
    rw [h.start] at e1 e2
    simp at e1 e2
    linarith
  -- `y + θ v` obeys the bound without a lag
  have hx : ∀ t, τ ≤ t →
      y₀ + Δ * t + θ * Δ - a₁ * (t - τ) ^ 2 / 2 ≤ y t + θ * v t := fun t ht => by
    have e := sub_le_sub_of_deriv_le ht (fun t => hasDerivAt_quadratic 0 Δ (-a₁) τ t) h.deriv'
      fun s h2 h3 => by linarith [h.lower τ s le_rfl h2, h.rest]
    rw [hyτ, h.coast τ hτ le_rfl] at e
    simp only [sub_self] at e
    linarith
  set z : ℝ → ℝ := fun t => y₀ + Δ * t - a₁ * lag₀ θ (t - τ)
  have hz : ∀ t, HasDerivAt z (Δ - a₁ * lag₁ θ (t - τ)) t := fun t => by
    have hl : HasDerivAt (fun t => y₀ + Δ * t) Δ t := by
      simpa using ((hasDerivAt_id t).const_mul Δ).const_add y₀
    have h2 : HasDerivAt (fun t => lag₀ θ (t - τ)) (lag₁ θ (t - τ)) t := by
      exact ((hasDerivAt_lag₀ θ (t - τ)).comp t
        ((hasDerivAt_id t).sub_const τ)).congr_deriv (mul_one _)
    exact hl.fun_sub (h2.const_mul a₁)
  have hg : ∀ t, HasDerivAt (fun t => Real.exp (t / θ) * (y t - z t))
      (Real.exp (t / θ) / θ * ((y t + θ * v t) - (z t + θ * (Δ - a₁ * lag₁ θ (t - τ))))) t :=
    fun t => by
      have he : HasDerivAt (fun t => Real.exp (t / θ)) (Real.exp (t / θ) * (1 / θ)) t :=
        ((hasDerivAt_id t).div_const θ).exp
      refine (he.fun_mul ((h.deriv t).fun_sub (hz t))).congr_deriv ?_
      field_simp
      ring
  have e := sub_le_sub_of_deriv_le ht (fun t => hasDerivAt_const t (0 : ℝ)) hg fun s h2 _ => by
    refine mul_nonneg (by positivity) ?_
    have h3 : z s + θ * (Δ - a₁ * lag₁ θ (s - τ)) =
        y₀ + Δ * s + θ * Δ - a₁ * (s - τ) ^ 2 / 2 := by
      simp only [z, lag₀, lag₁]; ring
    rw [h3]
    linarith [hx s h2]
  have hzτ : z τ = y τ := by rw [hyτ]; simp [z, lag₀]
  rw [hzτ, sub_self, sub_self, mul_zero, sub_zero] at e
  have := nonneg_of_mul_nonneg_right e (Real.exp_pos _)
  linarith

/-- **A necessary condition**, `a₁ θ² / 2` away from the sufficient one. -/
theorem lag_peak_le_of_passable (ha₁ : 0 < a₁) (hθ : 0 < θ) (hτ : 0 ≤ τ) (hΔ : 0 ≤ Δ)
    (hδ : 0 ≤ δ) (h : ∀ T, 0 ≤ T → LagPassable a₁ a₂ θ τ y₀ Δ c T δ) :
    peak a₁ (τ + θ) y₀ Δ ≤ c + a₁ * θ ^ 2 / 2 := by
  have h0 : 0 ≤ Δ / a₁ := by positivity
  obtain ⟨y, v, w, hf, hc⟩ := h (τ + (Δ / a₁ + θ)) (by positivity)
  have h1 := hf.brake_le hθ hτ (t := τ + (Δ / a₁ + θ)) (by linarith)
  have h2 := (abs_le.mp (hc _ le_rfl (by linarith))).2
  rw [add_sub_cancel_left] at h1
  have h3 : y₀ + Δ * (τ + (Δ / a₁ + θ)) - a₁ * lag₀ θ (Δ / a₁ + θ) =
      peak a₁ (τ + θ) y₀ Δ - a₁ * θ ^ 2 / 2 +
        a₁ * θ ^ 2 * Real.exp (-((Δ / a₁ + θ) / θ)) := by
    rw [lag₀, peak]
    generalize Real.exp (-((Δ / a₁ + θ) / θ)) = E
    field_simp
    ring
  have h4 : 0 ≤ a₁ * θ ^ 2 * Real.exp (-((Δ / a₁ + θ) / θ)) := by positivity
  linarith

end

end ControlTheory
