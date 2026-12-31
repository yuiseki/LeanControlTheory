# LeanControlTheory

Control theory in Lean 4 and Mathlib. All results are known mathematics or
elementary consequences of it. The first part is about what a vehicle with
limited acceleration can still reach.

## Through a slot after a kick

One axis, `y'' = u` with `-a₁ ≤ u ≤ a₂`. At time `0` the vehicle is at `y₀` and
is kicked to the velocity `Δ`. It reacts after `τ`. From `T` to `T + δ` it has to
keep `|y| ≤ c`. The table is for a kick upwards, `Δ ≥ 0`, and `y₀ ≥ -c`; for the
other direction exchange `a₁` and `a₂` (`passable_symm`).

Let `P = y₀ + Δ τ + Δ² / (2 a₁)` be the height at which full braking stops, and
`t = τ + Δ / a₁` the time at which it does.

| Case | Passable if and only if | Name |
|---|---|---|
| for every `T` | `P ≤ c`, that is `Δ ≤ a₁ (√(τ² + 2 (c - y₀) / a₁) - τ)` | `passable_always_iff`, `kick_limit_iff` |
| `P > c`, `T ≤ t` | `T + δ ≤ t` and full braking is still below `c` at `T + δ` | `passable_before_peak_iff` |
| `P > c`, `T ≥ t` | `P - c ≤ a₁ q² / 2 - max(a₁ q - W, 0)² / (2 (a₁ + a₂))` with `q = T - t` | `passable_after_peak_iff` |

`W = 2 c / s + a₂ s / 2` with `s = min(δ, 2 √(c / a₂))` is the largest speed at
which the vehicle can enter through the upper edge without leaving through the
lower one (`entrySpeed_spec`).

- `margin_iff`: if the position is known up to `e`, a slot smaller by `e` is
  enough, and nothing less is. `error_growth`: without new observations an error
  `d` of the velocity adds `d t`.
- `Lag.lean`: the acceleration follows its order with the time constant `θ`.
  With `P' = P + Δ θ`, `P' ≤ c` is sufficient for every `T`
  (`lag_passable_of_peak_le`) and `P' ≤ c + a₁ θ² / 2` is necessary
  (`lag_peak_le_of_passable`): a lag acts like a reaction that is later by `θ`.

## Controllers in steps

`Discrete.lean`: integrals that assume a fixed step (`fixed_step_error`, `fixed_step_ratio`), limits and anti-windup (`pid_integral_mem`,
`pid_held`, `clamped_unwind`), held inputs (`held_input_error`), stopping with an uncertain estimate (`stop_safe_iff`, `stop_point_const`),
corrections of the estimate and the integral (`reset_jump`, `reset_bumpless`).

## Going on with an uncertain estimate

`Phase.lean`: the controller knows only a set that contains the state. If it goes on only when every state of the set stays where
braking is still possible, and brakes otherwise, the vehicle is safe for ever, however the estimate jumps or is delayed
(`supervised_safe`, `never_passes`); no weaker test will do (`permission_necessary`). How the set grows without observations
(`coast_error_le`), and thresholds: entering and leaving a phase must be twice the error apart, exactly (`no_chatter`, `chatter`).

`Correction.lean`: the integral after a jump of the estimate: left alone it can force an overshoot (`overshoot_of_same_integral`), moved to
hide the jump it has to be worked off (`bumpless_balance`), and corrections in one direction fill it without bound
(`bumpless_unbounded`).

## What is not claimed

- That the set of possible states contains the truth is an assumption. A bound for noise that holds only
  with some probability gives safety only with that probability.
- The conditions say that some admissible motion exists. They do not say that a
  given controller finds it.
- `y₀`, `Δ` and `T` are known to the motion. Other axes are left out, also where
  they share the same limited thrust.
- With the lag, nothing is claimed between the two conditions, nor for a given
  `T`.

## Build

```
lake exe cache get
lake build
scripts/audit.sh
```

`lake build` also checks that no theorem uses axioms beyond the usual three of
Lean; the script looks for unfinished proofs in the source.
