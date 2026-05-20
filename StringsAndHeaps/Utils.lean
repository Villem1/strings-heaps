def IsInjective {A B} (f : A → B) := ∀ {a a' : A}, f a = f a' → a = a'

def IsSurjective {A B} (f : A → B) := ∀ b : B, ∃ a : A, f a = b

def IsBijective {A B} (f : A → B) := IsInjective f ∧ IsSurjective f

theorem contrapose (h : P → Q) : ¬ Q → ¬ P := λ nq p => nq (h p)

theorem fin_is_lt {i m n : Nat} (is_lt : i < m + n) (not_is_lt : ¬ i < m) : i - m < n := by
  have h₁ : m ≤ i := Nat.not_lt.mp not_is_lt
  have h₂ : i < m + n := is_lt
  rw [Nat.add_comm] at h₂
  have h₃ : i - m < n := Nat.sub_lt_right_of_lt_add h₁ h₂
  exact h₃

theorem finRange_incr (n : Nat) : (List.finRange n).Pairwise (· < ·) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    simp only [List.finRange_succ]
    simp
    apply List.pairwise_map.mpr
    simp
    exact ih

theorem pos_succ (i : Fin (.succ n)) (i_pos : i > 0) : ∃ i', i = Fin.succ i' := by
  simp at i_pos
  have i_ne_ze := Fin.pos_iff_ne_zero.mp i_pos
  have i_is_succ := Fin.eq_succ_of_ne_zero i_ne_ze
  simp[i_is_succ]

theorem list_get_nodup_not_eq_lt (s : List P) (i j : Fin (s.length)) (lt : i < j)
(nodup : s.Nodup) : s.get i ≠ s.get j := by
  match s with
  | [] =>
          cases i
          contradiction
  | a::s' =>

              intro eq
              simp at nodup
              have ⟨not_in, tail_nodup⟩ := nodup
              if i_is_zero : i.val = 0 then
                have j_pos : j.val > 0 := by
                  have lt_nat := Fin.lt_def.mp lt
                  rw[i_is_zero] at lt_nat
                  simp[lt_nat]
                simp[i_is_zero] at eq
                have ⟨j', j_is_succ⟩ := pos_succ j j_pos
                simp[j_is_succ] at eq
                simp[eq] at not_in

              else
                rw[←ne_eq] at i_is_zero
                have i_pos : i.val > 0 :=  Nat.pos_iff_ne_zero.mpr i_is_zero
                have ⟨i', i_is_succ⟩ := pos_succ i i_pos
                have lt_nat : i.val < j.val := Fin.lt_iff_val_lt_val.mp lt
                have j_pos := Nat.lt_trans i_pos lt_nat
                have ⟨j', j_is_succ⟩ := pos_succ j j_pos
                rw[i_is_succ, j_is_succ] at lt
                have succ_le := Fin.succ_lt_succ_iff.mp lt
                have ih := list_get_nodup_not_eq_lt s' i' j' succ_le tail_nodup
                simp[i_is_succ, j_is_succ] at eq
                contradiction

theorem list_get_nodup_not_eq (s : List P) (i j : Fin (s.length)) (n_eq : i ≠ j) (nodup : s.Nodup) : s.get i ≠ s.get j := by
  if i_lt_j : i < j then
    exact list_get_nodup_not_eq_lt s i j i_lt_j nodup
  else
    if j_lt_i : j < i then
      have not_eq := list_get_nodup_not_eq_lt s j i j_lt_i nodup
      intro eq
      apply not_eq
      rw[eq]
    else
      have trich := Nat.lt_trichotomy i j
      cases trich with
      | inl i_lt_j' => contradiction
      | inr trich' =>
        cases trich' with
        | inl eq =>  have fin_eq : i = j := Fin.eq_of_val_eq eq
                     exact (n_eq fin_eq).elim
        | inr j_lt_i' => contradiction
