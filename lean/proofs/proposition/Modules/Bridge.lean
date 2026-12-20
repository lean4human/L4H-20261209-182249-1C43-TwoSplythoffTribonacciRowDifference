import Coordinates

namespace TwoSplythoff

private def sort (p : ℕ × ℕ) : ℕ × ℕ := twoSplythoffSorted p.1 p.2

private theorem sort_cases (p : ℕ × ℕ) : sort p = p ∨ sort p = p.swap := by
  obtain ⟨a,b⟩ := p
  rcases le_total a b with h | h
  · left
    simp [sort, twoSplythoffSorted, min_eq_left h, max_eq_right h]
  · right
    simp [sort, twoSplythoffSorted, min_eq_right h, max_eq_left h]

private theorem sort_le (p : ℕ × ℕ) : (sort p).1 ≤ (sort p).2 :=
  (min_le_left _ _).trans (le_max_left _ _)

private theorem sort_eq {p : ℕ × ℕ} (h : p.1 ≤ p.2) : sort p = p :=
  Prod.ext (min_eq_left h) (max_eq_right h)

private theorem sum_sort (p : ℕ × ℕ) : (sort p).1 + (sort p).2 = p.1 + p.2 := by
  rcases sort_cases p with h | h <;> simp [h, Nat.add_comm]

private theorem split_pos (p : ℕ × ℕ) (hx : 0 < p.1) (hy : 0 < p.2) :
    0 < (sort p).1 := by
  rcases sort_cases p with h | h
  · simpa [h]
  · simpa [h]

private theorem move_swap {p q : ℕ × ℕ} :
    splythoffTwoMove p q → splythoffTwoMove p.swap q.swap := by
  rintro (h | h | ⟨r,s,hr,hs,hrp,hsp,hrs,hsr,h⟩)
  · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
  · exact Or.inl ⟨h.2,h.1⟩
  · refine Or.inr (Or.inr ⟨s,r,hs,hr,hsp,hrp,hsr,hrs,?_⟩)
    rcases h with h | h
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr ⟨h.1.symm,h.2.2.1,h.2.1,by simpa [Nat.add_comm] using h.2.2.2⟩

private theorem move_decreases {p q : ℕ × ℕ} (h : splythoffTwoMove p q) :
    q.1 + q.2 < p.1 + p.2 := by
  rcases h with ⟨hl,he⟩ | ⟨he,hl⟩ | ⟨r,s,hr,hs,hrp,hsp,_,_,h | h⟩
  · omega
  · omega
  · obtain ⟨h1,h2⟩ := h
    omega
  · obtain ⟨_,_,_,hsum⟩ := h
    omega

private theorem sorted_move_iff {p q : ℕ × ℕ} :
    twoSplythoffMove p q ↔ ∃ t, splythoffTwoMove p t ∧ sort t = q := by
  constructor
  · rintro (⟨u,v,rfl,h⟩ | ⟨x,y,hxp,hxl,hyp,hyl,hd,h⟩)
    · exact ⟨(u,v),h.elim Or.inl (fun hh => Or.inr (Or.inl hh)),rfl⟩
    · have hab : x ≤ y + 1 ∧ y ≤ x + 1 := by
        rw [Nat.max_def, Nat.min_def] at hd
        split at hd <;> omega
      rcases h with rfl | ⟨he,hq,hql,hsum⟩
      · exact ⟨(p.1-x,p.2-y), Or.inr (Or.inr ⟨x,y,hxp,hyp,hxl,hyl,hab.1,hab.2,
          Or.inl ⟨rfl,rfl⟩⟩),rfl⟩
      · exact ⟨q, Or.inr (Or.inr ⟨x,y,hxp,hyp,hxl,hyl,hab.1,hab.2,
          Or.inr ⟨he,hq,hq.trans_le hql,hsum⟩⟩),sort_eq hql⟩
  · rintro ⟨t,h,rfl⟩
    rcases h with h | h | ⟨r,s,hr,hs,hrp,hsp,hrs,hsr,h⟩
    · exact Or.inl ⟨t.1,t.2,rfl,Or.inl h⟩
    · exact Or.inl ⟨t.1,t.2,rfl,Or.inr h⟩
    · have hd : max r s - min r s < 2 := by
        rw [Nat.max_def, Nat.min_def]
        split <;> omega
      refine Or.inr ⟨r,s,hr,hrp,hs,hsp,hd,?_⟩
      rcases h with ⟨h1,h2⟩ | ⟨he,h1,h2,hsum⟩
      · left
        simp [sort,h1,h2]
      · exact Or.inr ⟨he,split_pos t h1 h2,sort_le t,(sum_sort t).trans hsum⟩

private def listed (p : ℕ × ℕ) : Prop :=
  twoSplythoffIsListed coordinates.positions (sort p)

private theorem listed_iff (p : ℕ × ℕ) :
    listed p ↔ ¬∃ q, splythoffTwoMove p q ∧ listed q := by
  have eqMoves :
      (∃ q, splythoffTwoMove p q ∧ listed q) ↔
        (∃ q, twoSplythoffMove (sort p) q ∧ twoSplythoffIsListed coordinates.positions q) := by
    rcases sort_cases p with h | h
    · rw [h]
      constructor
      · rintro ⟨q,hq,hl⟩
        exact ⟨sort q, sorted_move_iff.mpr ⟨q,hq,rfl⟩,hl⟩
      · rintro ⟨q,hq,hl⟩
        obtain ⟨t,ht,he⟩ := sorted_move_iff.mp hq
        exact ⟨t,ht,by simpa only [listed,he] using hl⟩
    · rw [h]
      have hsort (q : ℕ × ℕ) : sort q.swap = sort q := by
        simp [sort, twoSplythoffSorted, min_comm, max_comm]
      constructor
      · rintro ⟨q,hq,hl⟩
        exact ⟨sort q, sorted_move_iff.mpr ⟨q.swap,move_swap hq,hsort q⟩,hl⟩
      · rintro ⟨q,hq,hl⟩
        obtain ⟨t,ht,he⟩ := sorted_move_iff.mp hq
        have hs := move_swap ht
        simp only [Prod.swap_swap] at hs
        exact ⟨t.swap,hs,by simpa only [listed,hsort,he] using hl⟩
  exact (coordinates.losingTable.2.2 (sort p) (sort_le p)).trans (not_congr eqMoves.symm)

private theorem fuel_iff (fuel : ℕ) :
    ∀ p : ℕ × ℕ, p.1 + p.2 ≤ fuel → (splythoffTwoLosingWithin fuel p ↔ listed p) := by
  induction fuel with
  | zero =>
      intro p hp
      have hn (q : ℕ × ℕ) : ¬ splythoffTwoMove p q := fun h => by
        have hm := move_decreases h
        omega
      exact ⟨fun _ => (listed_iff p).mpr fun ⟨q,hq,_⟩ => hn q hq, fun _ => True.intro⟩
  | succ fuel ih =>
      intro p hp
      rw [splythoffTwoLosingWithin, listed_iff]
      constructor
      · rintro h ⟨q,hq,hl⟩
        have hm := move_decreases hq
        exact h q hq ((ih q (by omega)).mpr hl)
      · intro h q hq hl
        have hm := move_decreases hq
        exact h ⟨q,hq,(ih q (by omega)).mp hl⟩

theorem losing_iff_of_sorted (p : ℕ × ℕ) (hp : p.1 ≤ p.2) :
    splythoffTwoLosing p ↔ twoSplythoffIsListed coordinates.positions p := by
  simpa only [splythoffTwoLosing,listed,sort_eq hp] using fuel_iff _ p le_rfl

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

theorem earlier_card (n : ℕ) :
    (splythoffTwoEarlierSmallPiles (coordinates.A n)).ncard = n := by
  rw [earlier_eq, Set.ncard_image_of_injective _ coordinates.A_strict.injective]
  simp

end TwoSplythoff
