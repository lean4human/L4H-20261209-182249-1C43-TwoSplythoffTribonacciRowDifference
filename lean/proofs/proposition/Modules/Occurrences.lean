import Word

namespace TwoSplythoff

private theorem word_two_iff (x : ℕ) :
    word x = 2 ↔ ∃ n, x = start (start (start n) + 1) + 1 := by
  constructor
  · intro hx
    obtain ⟨k, hlo, hhi⟩ := start_block x
    have hstep := start_delta k
    rcases le_iff_eq_or_lt.mp hlo with he | he
    · rw [← he, word_start] at hx
      exact (by decide : (0 : Fin 3) ≠ 2) hx |>.elim
    · have hne : word k ≠ 2 := by
        intro h
        simp only [h, ↓reduceIte] at hstep
        omega
      have hx' : x = start k + 1 := by split at hstep <;> omega
      rcases letters (word k) with hw | hw | hw
      · rw [hx', word_second_zero hw] at hx
        exact (by decide : (1 : Fin 3) ≠ 2) hx |>.elim
      · obtain ⟨n, hn⟩ := (word_one_iff k).mp hw
        exact ⟨n, by rw [hx', hn]⟩
      · exact (hne hw).elim
  · rintro ⟨n, rfl⟩
    exact word_second_one ((word_one_iff _).mpr ⟨n, rfl⟩)

private theorem count_const_between (a : Fin 3) {m n : ℕ} (h : m ≤ n)
    (hgap : ∀ k, m ≤ k → k < n → word k ≠ a) : count a n = count a m := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    rw [count_succ, ite_eq_right (hgap n hmn (Nat.lt_succ_self _)), Nat.add_zero]
    exact ih (fun k hmk hkn => hgap k hmk (by omega))

private theorem count_rank (a : Fin 3) (e : ℕ → ℕ)
    (he : StrictMono e) (hw : ∀ x, word x = a ↔ ∃ n, x = e n) (n : ℕ) :
    count a (e n) = n := by
  induction n with
  | zero =>
    have hr := count_const_between a (Nat.zero_le (e 0)) (fun k _ hk hwk => by
      obtain ⟨j, hj⟩ := (hw k).mp hwk
      rw [hj] at hk
      exact (not_lt_of_ge (he.monotone (Nat.zero_le j))) hk)
    exact hr
  | succ n ih =>
    have hg (k : ℕ) (hlo : e n + 1 ≤ k) (hhi : k < e (n + 1)) :
        word k ≠ a := by
      intro hka
      obtain ⟨j, hje⟩ := (hw k).mp hka
      rw [hje] at hlo hhi
      have hj : j < n + 1 := he.lt_iff_lt.mp hhi
      have hle := he.monotone (show j ≤ n by omega)
      omega
    rw [count_const_between a (show e n + 1 ≤ e (n + 1) from he (Nat.lt_succ_self n)) hg,
      count_succ, ite_eq_left ((hw _).mpr ⟨n, rfl⟩), ih]

def third (n : ℕ) : ℕ := start (start (start n) + 1) + 1

private theorem occurrences_zero (n : ℕ) :
    word (start n) = 0 ∧ count 0 (start n) = n :=
  ⟨word_start n, start_count_zero n⟩

private theorem occurrences_two (n : ℕ) :
    word (third n) = 2 ∧ count 2 (third n) = n := by
  have hs : StrictMono third := fun i j h =>
    Nat.add_lt_add_right (start_strict (Nat.add_lt_add_right (start_strict (start_strict h)) 1)) 1
  exact ⟨(word_two_iff _).mpr ⟨n, rfl⟩, count_rank 2 third hs word_two_iff n⟩

private theorem prefix_eq (n : ℕ) :
    splythoffTribonacciPrefix n = (iterate n).map Fin.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [splythoffTribonacciPrefix, iterate, ih]
    simp only [expand, List.flatMap_map, List.map_flatMap]
    apply congrArg (fun f => (iterate n).flatMap f)
    funext a
    rcases letters a with rfl | rfl | rfl <;> rfl

private theorem list_count_values (xs : List (Fin 3)) (a : Fin 3) :
    (xs.map Fin.val).count a.val = xs.count a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : x = a
    · subst x
      simp
    · have hv : x.val ≠ a.val := fun hv => h (Fin.ext hv)
      simp only [beq_iff_eq, h, hv, ite_false, Nat.add_zero]

private theorem count_snapshot (a : Fin 3) (n : ℕ) :
    ((List.range n).map word).count a = count a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, count_succ]
    by_cases h : word n = a <;> simp [h]

private theorem occurrence {a : Fin 3} {n x : ℕ} (hw : word x = a)
    (hc : count a x = n) : splythoffTribonacciOccurrence a.val n x := by
  refine ⟨x, ?_⟩
  dsimp only
  have hlen : x < (iterate x).length := length_iterate x
  rw [prefix_eq]
  constructor
  · rw [List.getElem?_map, getElem?_pos (iterate x) x hlen]
    exact congrArg (fun z : Fin 3 => some z.val) hw
  · rw [← List.map_take, list_count_values, take_snapshot le_rfl, count_snapshot, hc]

theorem occurrence_zero (n : ℕ) : splythoffTribonacciOccurrence 0 n (start n) :=
  occurrence (occurrences_zero n).1 (occurrences_zero n).2

theorem occurrence_two (n : ℕ) : splythoffTribonacciOccurrence 2 n (third n) :=
  occurrence (occurrences_two n).1 (occurrences_two n).2

private theorem count_one_start (n : ℕ) : count 1 (start n) = count 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start_succ, count_succ 0 n]
    rcases letters (word n) with h | h | h <;> rw [h]
    · rw [sub_len_zero]
      change count 1 (start n + 1 + 1) = _
      rw [count_succ, count_succ, word_start, word_second_zero h, ih]
      norm_num
    · rw [sub_len_one]
      change count 1 (start n + 1 + 1) = _
      rw [count_succ, count_succ, word_start, word_second_one h, ih]
      norm_num
    · rw [sub_len_two, count_succ, word_start, ih]
      norm_num

private theorem count_two_start (n : ℕ) : count 2 (start n) = count 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [start_succ, count_succ 1 n]
    rcases letters (word n) with h | h | h <;> rw [h]
    · rw [sub_len_zero]
      change count 2 (start n + 1 + 1) = _
      rw [count_succ, count_succ, word_start, word_second_zero h, ih]
      norm_num
    · rw [sub_len_one]
      change count 2 (start n + 1 + 1) = _
      rw [count_succ, count_succ, word_start, word_second_one h, ih]
      norm_num
    · rw [sub_len_two, count_succ, word_start, ih]
      norm_num

private theorem start_plus_count_two (n : ℕ) : start n + count 2 n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start_delta, count_succ]; split <;> omega

private theorem total_count (n : ℕ) : count 0 n + count 1 n + count 2 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count_succ 0 n, count_succ 1 n, count_succ 2 n]
    rcases letters (word n) with h | h | h <;> rw [h] <;> norm_num <;> omega

theorem third_eq (n : ℕ) : third n = start n + (3 + n + start (start n)) := by
  have hi := start_plus_count_two (start (start n))
  rw [count_two_start, count_one_start] at hi
  have hj := start_plus_count_two (start n)
  rw [count_two_start] at hj
  have hk := start_plus_count_two n
  have ht := total_count n
  unfold third
  rw [start_succ, word_start, sub_len_zero]
  omega

end TwoSplythoff
