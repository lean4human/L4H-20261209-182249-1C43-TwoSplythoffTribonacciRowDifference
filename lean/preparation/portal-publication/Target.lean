import Mathlib

def splythoffTwoMove (p q : ℕ × ℕ) : Prop :=
  (q.1 < p.1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 < p.2) ∨
  ∃ r s : ℕ,
    0 < r ∧ 0 < s ∧ r ≤ p.1 ∧ s ≤ p.2 ∧
    r ≤ s + 1 ∧ s ≤ r + 1 ∧
    ((q.1 = p.1 - r ∧ q.2 = p.2 - s) ∨
      ((r = p.1 ∨ s = p.2) ∧ 0 < q.1 ∧ 0 < q.2 ∧
        q.1 + q.2 = (p.1 - r) + (p.2 - s)))

def splythoffTwoLosingWithin : ℕ → ℕ × ℕ → Prop
  | 0, _ => True
  | fuel + 1, p =>
    ∀ q : ℕ × ℕ, splythoffTwoMove p q → ¬ splythoffTwoLosingWithin fuel q

def splythoffTwoLosing (p : ℕ × ℕ) : Prop :=
  splythoffTwoLosingWithin (p.1 + p.2) p

def splythoffTwoEarlierSmallPiles (a : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m < a ∧ ∃ b : ℕ, m ≤ b ∧ splythoffTwoLosing (m, b)}

def splythoffTribonacciImage : ℕ → List ℕ
  | 0 => [0, 1]
  | 1 => [0, 2]
  | _ => [0]

def splythoffTribonacciPrefix : ℕ → List ℕ
  | 0 => [0]
  | depth + 1 => (splythoffTribonacciPrefix depth).flatMap splythoffTribonacciImage

def splythoffTribonacciOccurrence (letter rank position : ℕ) : Prop :=
  ∃ depth : ℕ,
    let word := splythoffTribonacciPrefix depth
    word[position]? = some letter ∧ (word.take position).count letter = rank

def wishpool_target_prop : Prop :=
  ∀ rank : ℕ, ∃ a b x z : ℕ,
    0 < a ∧ a ≤ b ∧ splythoffTwoLosing (a, b) ∧
    (splythoffTwoEarlierSmallPiles a).ncard = rank ∧
    splythoffTribonacciOccurrence 0 rank x ∧
    splythoffTribonacciOccurrence 2 rank z ∧
    z = x + b
