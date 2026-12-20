import Target
import Bridge
import Occurrences

namespace TwoSplythoff

private theorem earlier_eq (n : ℕ) :
    splythoffTwoEarlierSmallPiles (coordinates.A n) =
      coordinates.A '' (↑(Finset.range n) : Set ℕ) := by
  ext x
  change (0 < x ∧ x < coordinates.A n ∧ ∃ b, x ≤ b ∧ splythoffTwoLosing (x,b)) ↔
    x ∈ coordinates.A '' (↑(Finset.range n) : Set ℕ)
  constructor
  · rintro ⟨hx,hxn,b,hxb,hl⟩
    have hp := (losing_iff_of_sorted (x,b) hxb).mp hl
    rcases hp with he | ⟨m,hm⟩
    · exact (Nat.ne_of_gt hx (congrArg Prod.fst he)).elim
    · have hA : coordinates.A m = x := congrArg Prod.fst hm
      have hmn : m < n := coordinates.A_strict.lt_iff_lt.mp (hA ▸ hxn)
      exact ⟨m, by simpa using hmn, hA⟩
  · rintro ⟨m,hm,rfl⟩
    have hmn : m < n := by simpa using hm
    have hle := (coordinates.A_lt_B m).le
    exact ⟨coordinates.A_pos m, coordinates.A_strict hmn, coordinates.B m, hle,
      (losing_iff_of_sorted (coordinates.positions m) hle).mpr (Or.inr ⟨m,rfl⟩)⟩

private theorem earlier_card (n : ℕ) :
    (splythoffTwoEarlierSmallPiles (coordinates.A n)).ncard = n := by
  rw [earlier_eq, Set.ncard_image_of_injective _ coordinates.A_strict.injective]
  simp

end TwoSplythoff

open TwoSplythoff

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  have hle := (coordinates.A_lt_B n).le
  refine ⟨coordinates.A n, coordinates.B n, start n, third n,
    coordinates.A_pos n, hle,
    (losing_iff_of_sorted (coordinates.positions n) hle).mpr (Or.inr ⟨n,rfl⟩),
    TwoSplythoff.earlier_card n, occurrence_zero n, occurrence_two n, ?_⟩
  exact third_eq n
