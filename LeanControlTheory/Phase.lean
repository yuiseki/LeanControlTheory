/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanControlTheory.Discrete

/-!
# Going on with an uncertain estimate

The controller does not know the state, only a set `E k` that contains it: a ball around the estimate,
with a radius that covers noise, delay and corrections. When may it go on to the next phase, or go on
at all?

* `supervised_safe`: **go on only if every state of `E k` stays where braking is still possible, and
  brake otherwise: then the vehicle is safe for ever.** Nothing else is asked of the estimate: it may jump,
  be late, or be correlated, as long as `E k` contains the truth.
* `permission_necessary`: a weaker test lets a state of `E k` through that cannot be saved.
* `coast_error_le`: how the radius grows while there is no observation, or an old one.
* `phase_certain_iff`, `no_chatter`, `chatter`: thresholds: a margin of the error to enter, and **twice
  the error between entering and leaving**, exactly.
* `go_on_iff`, `never_passes`: the vehicle that must not pass `c`, with errors of position and velocity.
-/

namespace ControlTheory

/-! ## The rule -/

section Rule

variable {X U : Type*}

open Classical in
/-- One step: with the input `u` if this leads from every state of `E` into `B`, else the reserve `g`. -/
noncomputable def supervised (B : Set X) (f : X → U → X) (g : X → X) (E : Set X) (u : U) (x : X) : X :=
  if ∀ z ∈ E, f z u ∈ B then f x u else g x

/-- **Safe for ever.** `B` holds the states from which the reserve `g` (braking) keeps the vehicle in
`B`. No matter what inputs are asked for. -/
theorem supervised_safe {B : Set X} {f : X → U → X} {g : X → X} (hg : ∀ x ∈ B, g x ∈ B)
    {E : ℕ → Set X} {u : ℕ → U} {x : ℕ → X} (h0 : x 0 ∈ B) (hE : ∀ k, x k ∈ E k)
    (hx : ∀ k, x (k + 1) = supervised B f g (E k) (u k) (x k)) (k : ℕ) : x k ∈ B := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [hx, supervised]
    split_ifs with h
    · exact h _ (hE k)
    · exact hg _ ih

/-- **No weaker test will do**: if it lets `u` pass although the test fails, a state that the estimate
does not exclude leaves `B`. -/
theorem permission_necessary {B : Set X} {f : X → U → X} {E : Set X} {u : U}
    (h : ¬∀ z ∈ E, f z u ∈ B) : ∃ z ∈ E, f z u ∉ B := by
  push Not at h; exact h

end Rule

/-! ## How the error grows without observations -/

/-- **An old observation**: known within `ε` at the time `0`, predicted with a model `f` that is wrong by
at most `w` per step and stretches distances by at most `L`. After `n` steps the ball of this radius contains
the truth. -/
theorem coast_error_le {X : Type*} [PseudoMetricSpace X] {f : ℕ → X → X} {x y : ℕ → X} {L w ε : ℝ}
    (hL : 0 ≤ L) (hf : ∀ k a b, dist (f k a) (f k b) ≤ L * dist a b)
    (hx : ∀ k, dist (x (k + 1)) (f k (x k)) ≤ w) (hy : ∀ k, y (k + 1) = f k (y k))
    (h0 : dist (x 0) (y 0) ≤ ε) (n : ℕ) :
    dist (x n) (y n) ≤ L ^ n * ε + w * ∑ i ∈ Finset.range n, L ^ i := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have h1 := dist_triangle (x (n + 1)) (f n (x n)) (y (n + 1))
    have h2 := hf n (x n) (y n)
    have h3 := mul_le_mul_of_nonneg_left ih hL
    have h4 := hx n
    rw [← hy] at h2
    rw [Finset.sum_range_succ' (fun i => L ^ i), pow_zero]
    simp only [pow_succ']
    rw [← Finset.mul_sum]
    linarith

/-! ## Thresholds -/

/-- **Certain to be below `c`.** -/
theorem phase_certain_iff {y ε c : ℝ} (hε : 0 ≤ ε) :
    (∀ x, |y - x| ≤ ε → x ≤ c) ↔ y + ε ≤ c := by
  constructor
  · exact fun h => h _ (by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hε])
  · intro h x hx
    linarith [(abs_le.mp hx).1]

open Classical in
/-- The phase after the estimate `y`: entered at `l` or below, left above `h`, kept in between. -/
noncomputable def phase (l h : ℝ) (m : Bool) (y : ℝ) : Bool :=
  if y ≤ l then true else if h < y then false else m

/-- The phases for a sequence of estimates. -/
noncomputable def phases (l h : ℝ) (m : Bool) (y : ℕ → ℝ) : ℕ → Bool
  | 0 => m
  | k + 1 => phase l h (phases l h m y k) (y k)

/-- **No going back and forth**: while the true value rests, estimates within `ε` change the phase at most
once, if entering and leaving are `2 ε` apart. -/
theorem no_chatter {l h ε x : ℝ} {y : ℕ → ℝ} (hd : 2 * ε ≤ h - l) (hy : ∀ k, |y k - x| ≤ ε)
    (m : Bool) {i : ℕ} (hi : phases l h m y (i + 1) ≠ phases l h m y i) :
    ∀ j ≥ i + 1, phases l h m y j = phases l h m y (i + 1) := by
  have b := fun k => abs_le.mp (hy k)
  have hi' : phase l h (phases l h m y i) (y i) ≠ phases l h m y i := hi
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    change phase l h (phases l h m y j) (y j) = _
    rw [ih]
    change phase l h (phase l h (phases l h m y i) (y i)) (y j) =
      phase l h (phases l h m y i) (y i)
    unfold phase at hi' ⊢
    by_cases h1 : y i ≤ l
    · have h2 : ¬h < y j := by linarith [(b i).1, (b j).2]
      simp [h1, h2]
    · by_cases h2 : h < y i
      · have h3 : ¬y j ≤ l := by linarith [(b i).2, (b j).1]
        simp [h1, h2, h3]
      · simp [h1, h2] at hi'

/-- **With less it can go on for ever**, though nothing moves. -/
theorem chatter {l h ε : ℝ} (hlh : l ≤ h) (hd : h - l < 2 * ε) : ∃ x, ∃ y : ℕ → ℝ,
    (∀ k, |y k - x| ≤ ε) ∧ ∀ m k, phases l h m y (k + 1) = decide (k % 2 = 0) := by
  refine ⟨l + ε, fun k => if k % 2 = 0 then l else l + 2 * ε, fun k => ?_, fun m k => ?_⟩
  · have : 0 ≤ ε := by linarith
    dsimp only
    split_ifs
    · rw [sub_add_cancel_left, abs_neg, abs_of_nonneg this]
    · rw [show l + 2 * ε - (l + ε) = ε by ring, abs_of_nonneg this]
  · change phase l h _ _ = _
    unfold phase
    by_cases hk : k % 2 = 0
    · simp [hk]
    · have h1 : ¬l + 2 * ε ≤ l := by linarith
      have h2 : h < l + 2 * ε := by linarith
      simp [hk, h1, h2]

/-! ## A vehicle that must not pass `c` -/

/-- Position and velocity after the time `τ` with the acceleration `u`. -/
noncomputable def goStep (τ : ℝ) (x : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (x.1 + x.2 * τ + u * τ ^ 2 / 2, x.2 + u * τ)

open Classical in
/-- And after braking with `a`, until it stands. -/
noncomputable def brakeStep (a τ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  if a * τ ≤ x.2 then goStep τ x (-a) else (x.1 + x.2 ^ 2 / (2 * a), 0)

/-- Not going backwards, and able to stop before `c`. -/
def canStop (a c : ℝ) : Set (ℝ × ℝ) := {x | 0 ≤ x.2 ∧ stopPoint a 0 x.1 x.2 ≤ c}

theorem brakeStep_mem {a c τ : ℝ} (ha : 0 < a) {x : ℝ × ℝ} (hx : x ∈ canStop a c) :
    brakeStep a τ x ∈ canStop a c := by
  obtain ⟨h1, h2⟩ := hx
  unfold brakeStep
  split_ifs with h
  · refine ⟨by simp only [goStep]; linarith, ?_⟩
    have e : stopPoint a 0 (goStep τ x (-a)).1 (goStep τ x (-a)).2 = stopPoint a 0 x.1 x.2 := by
      simp only [stopPoint, goStep]; field_simp; ring
    rw [e]; exact h2
  · refine ⟨le_rfl, ?_⟩
    simp only [stopPoint] at h2 ⊢
    linarith [show (0 : ℝ) ^ 2 / (2 * a) = 0 by simp]

/-- **When the vehicle may go on for another step** with the acceleration `u ≥ 0`, known within `ep` and
`ev`: exactly if the farthest and fastest state may. -/
theorem go_on_iff {a c τ p v ep ev u : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (hp : 0 ≤ ep) (he : 0 ≤ ev)
    (hv : 0 ≤ v) (hu : 0 ≤ u) :
    (∀ z ∈ {z : ℝ × ℝ | |z.1 - p| ≤ ep ∧ |z.2 - v| ≤ ev ∧ 0 ≤ z.2}, goStep τ z u ∈ canStop a c) ↔
      stopPoint a 0 (goStep τ (p + ep, v + ev) u).1 (goStep τ (p + ep, v + ev) u).2 ≤ c := by
  constructor
  · intro h
    exact (h (p + ep, v + ev) ⟨by simp [abs_of_nonneg hp], by simp [abs_of_nonneg he],
      add_nonneg hv he⟩).2
  · rintro h ⟨p', v'⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    have k1 := (abs_le.mp h1).2
    have k2 : v' ≤ v + ev := by linarith [(abs_le.mp h2).2]
    have k3 : v' * τ ≤ (v + ev) * τ := mul_le_mul_of_nonneg_right k2 hτ
    have k5 : 0 ≤ u * τ := mul_nonneg hu hτ
    have k4 : (v' + u * τ) ^ 2 / (2 * a) ≤ (v + ev + u * τ) ^ 2 / (2 * a) := by gcongr
    refine ⟨by simp only [goStep]; linarith, le_trans ?_ h⟩
    simp only [stopPoint, goStep]
    linarith

/-- **It never passes `c`**, whatever accelerations are asked for and however the estimate behaves, as long as
its sets `E k` contain the truth. -/
theorem never_passes {a c τ : ℝ} (ha : 0 < a) {E : ℕ → Set (ℝ × ℝ)} {u : ℕ → ℝ} {x : ℕ → ℝ × ℝ}
    (h0 : x 0 ∈ canStop a c) (hE : ∀ k, x k ∈ E k)
    (hx : ∀ k, x (k + 1) = supervised (canStop a c) (goStep τ) (brakeStep a τ) (E k) (u k) (x k)) (k : ℕ) :
    (x k).1 ≤ c := by
  have h := (supervised_safe (fun _ hx => brakeStep_mem ha hx) h0 hE hx k).2
  have : 0 ≤ (x k).2 ^ 2 / (2 * a) := by positivity
  simp only [stopPoint] at h
  linarith

end ControlTheory
