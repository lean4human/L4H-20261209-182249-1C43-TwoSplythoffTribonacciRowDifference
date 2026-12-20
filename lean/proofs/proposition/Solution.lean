import Target
import Bridge
import Occurrences

open TwoSplythoff

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  have hle := (coordinates.A_lt_B n).le
  refine ⟨coordinates.A n, coordinates.B n, start n, third n,
    coordinates.A_pos n, hle,
    (losing_iff_of_sorted (coordinates.positions n) hle).mpr (Or.inr ⟨n,rfl⟩),
    TwoSplythoff.earlier_card n, occurrence_zero n, occurrence_two n, ?_⟩
  exact third_eq n
