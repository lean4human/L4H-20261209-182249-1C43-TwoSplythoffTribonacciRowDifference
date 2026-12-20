import Target

def twoSplythoffSorted (x y : ℕ) : ℕ × ℕ :=
  (min x y, max x y)

def twoSplythoffMove (p q : ℕ × ℕ) : Prop :=
  (∃ u v : ℕ, q = twoSplythoffSorted u v ∧
    ((u < p.1 ∧ v = p.2) ∨ (u = p.1 ∧ v < p.2))) ∨
  (∃ x y : ℕ, 0 < x ∧ x ≤ p.1 ∧ 0 < y ∧ y ≤ p.2 ∧
    max x y - min x y < 2 ∧
    (q = twoSplythoffSorted (p.1 - x) (p.2 - y) ∨
      ((x = p.1 ∨ y = p.2) ∧ 0 < q.1 ∧ q.1 ≤ q.2 ∧
        q.1 + q.2 = (p.1 - x) + (p.2 - y))))

def twoSplythoffIsListed (positions : ℕ → ℕ × ℕ) (p : ℕ × ℕ) : Prop :=
  p = (0, 0) ∨ ∃ n : ℕ, positions n = p

def twoSplythoffLosingTable (positions : ℕ → ℕ × ℕ) : Prop :=
  (∀ n : ℕ, (positions n).1 ≤ (positions n).2 ∧ positions n ≠ (0, 0)) ∧
  StrictMono (fun n => (positions n).1) ∧
  (∀ p : ℕ × ℕ, p.1 ≤ p.2 →
    (twoSplythoffIsListed positions p ↔
      ¬ ∃ q : ℕ × ℕ, twoSplythoffMove p q ∧ twoSplythoffIsListed positions q))
