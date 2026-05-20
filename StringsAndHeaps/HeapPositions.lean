import StringsAndHeaps.Heap
import StringsAndHeaps.Utils

def shiftUp {n}
            (mins : List (Fin n))
            (i  : Fin (n - mins.length))
            : Fin n :=
  match mins with
  | []      => i
  | m :: mins' =>
    if i.val < m then
      ⟨i.val, by simp; omega⟩
    else
    shiftUp mins' ⟨i.val + 1, by simp; omega⟩

theorem le_shiftUp {n}
                   (ms : List (Fin n))
                   (i  : Fin (n - ms.length))
                   : i.val ≤ shiftUp ms i := by
  match ms with
  | [] => exact Nat.le_refl i.val

  | m :: ms =>
      rw [shiftUp]
      if h : i.val < m then
        simp [h]
      else
        simp [h]

        have i_lt : i.val < n - ms.length - 1 := i.isLt
        rw [Nat.lt_sub_iff_add_lt] at i_lt

        have ih := le_shiftUp ms ⟨i + 1, i_lt⟩
        exact Nat.le_trans (Nat.le_succ i) ih

theorem shiftUp_mono (ms : List (Fin n)) (i j: Fin (n - ms.length)) (i_le_j : i ≤ j)
  : shiftUp ms i ≤ shiftUp ms j := by
  match ms with
  | [] =>
    simp[shiftUp]
    exact i_le_j
  | m::ms' =>
    simp[shiftUp]
    if h_i : i.val < m then
      simp[h_i]
      if h_j : j.val < m then
        simp[h_j]
        omega
      else
        simp[h_j]
        have j_lt := j.isLt
        simp only[List.length_cons] at j_lt
        have le_shiftUp_i := le_shiftUp ms' ⟨j + 1, by omega⟩
        simp at le_shiftUp_i
        have i_le_j_add_one : i ≤ j.val + 1 := by omega
        exact Nat.le_trans i_le_j_add_one le_shiftUp_i
    else
      simp[h_i]
      if h_j : j.val < m then
        --contradiction
        omega
      else
        simp[h_j]
        have i_lt := i.isLt
        have j_lt := j.isLt
        simp only[List.length_cons] at i_lt j_lt
        have add_one_le := Nat.add_one_le_add_one_iff.mpr i_le_j
        have ih := shiftUp_mono ms' ⟨i + 1, by omega⟩ ⟨j + 1, by omega⟩ add_one_le
        exact ih


theorem IsInjective_shiftUp (ms : List (Fin n))
  : IsInjective (shiftUp ms) := by
      rw[IsInjective]
      intro a b shiftUp_eq
      match ms with
      | [] =>
        rw[shiftUp, shiftUp] at shiftUp_eq
        exact shiftUp_eq
      | m::ms' =>
        rw [shiftUp, shiftUp] at shiftUp_eq
        if ha : a.val < m then
          simp[ha] at shiftUp_eq
          if hb : b.val < m then
            simp[hb] at shiftUp_eq
            apply Fin.eq_of_val_eq
            exact shiftUp_eq
          else
            simp[hb] at shiftUp_eq
            have a_lt_b : a < b := by omega
            have b_lt := b.isLt
            have cons_length : (m::ms').length = ms'.length + 1 := List.length_cons
            have add_one_lt' : ↑b + 1 < n - ms'.length := by omega
            have b_le_shiftUp := le_shiftUp ms' ⟨b, by omega⟩
            have shiftUp_mono_b := shiftUp_mono ms' ⟨b, by omega⟩ ⟨b + 1, by omega⟩ (by simp)
            have trans := Nat.le_trans b_le_shiftUp shiftUp_mono_b
            rw[←shiftUp_eq] at trans
            simp at trans
            have not_a_lt_b : ¬ a < b := by omega
            contradiction
        else
          simp[ha] at shiftUp_eq
          if hb : b.val < m then
            simp[hb] at shiftUp_eq
            have b_lt_a : b < a := by omega
            have a_lt := a.isLt
            have cons_length : (m::ms').length = ms'.length + 1 := List.length_cons
            have add_one_lt' : ↑a + 1 < n - ms'.length := by omega
            have a_le_shiftUp := le_shiftUp ms' ⟨a, by omega⟩
            have shiftUp_mono_a := shiftUp_mono ms' ⟨a, by omega⟩ ⟨a + 1, by omega⟩ (by simp)
            have trans := Nat.le_trans a_le_shiftUp shiftUp_mono_a
            rw[shiftUp_eq] at trans
            simp at trans
            have not_a_lt_b : ¬ b < a := by omega
            contradiction
          else
            simp[hb] at shiftUp_eq
            have ih := IsInjective_shiftUp ms' shiftUp_eq
            simp at ih
            exact Fin.eq_of_val_eq ih

theorem shiftUp_lt_head (m : Fin n) (ms : List (Fin n))
  (i  : Fin (n - ms.length)) (i_lt_m : i.val < m) (i_lt : i.val < n - (ms.length + 1))
  (inc : (m::ms).Pairwise (· < ·))
  : shiftUp (m::ms) ⟨i, i_lt⟩ = shiftUp ms i := by
  simp[shiftUp, i_lt_m]
  unfold shiftUp
  match ms with
  | [] => simp
  | m'::ms' =>
    simp
    intro m'_le_i
    have i_lt_m' : i.val < m' := by
      simp at inc
      omega
    have not_m_le_i  := Nat.not_le_of_lt i_lt_m'
    contradiction

theorem shiftUp_gt_head (m : Fin n) (ms : List (Fin n))
 (i : Fin (n - ms.length)) (i_gt_m : i.val > m)
 : shiftUp (m::ms) ⟨i - 1, by simp; omega⟩ = shiftUp ms i := by
  simp[shiftUp]
  have sub_one_not_lt : ¬ i.val - 1 < m := by omega
  simp[sub_one_not_lt]
  have ne_zero : ¬ i.val = 0 := by omega
  have elim_sub_add : i.val - 1 + 1 = i.val := Nat.sub_one_add_one ne_zero
  simp[elim_sub_add]

theorem shiftUp_eq_head {n} (d m : Fin n) (ms : List (Fin n))
  (i  : Fin (n - ms.length)) (i_eq_m : i.val = m) (inc : (∀ (a' : Fin n), a' ∈ ms → m < a'))
                                        (d_ne_m : d ≠ m)
                                        (shiftUp_eq : shiftUp ms i = d)
                                        : False := by
  match ms with
  | [] => simp[shiftUp] at shiftUp_eq
          rw[shiftUp_eq] at i_eq_m
          have d_eq_m := Fin.eq_of_val_eq i_eq_m
          contradiction
  | m'::ms'' =>
          simp[shiftUp, i_eq_m] at shiftUp_eq
          have m_lt_m' := inc m'
          simp at m_lt_m'
          have m_lt_m'_nat := Fin.lt_def.mp m_lt_m'
          simp[m_lt_m'_nat] at shiftUp_eq
          rw[shiftUp_eq] at d_ne_m
          contradiction


theorem incr_fin_list_bound {n} {m : Fin n} {ms : List (Fin n)}
                            (incr : (m :: ms).Pairwise (· < ·))
                            : m.val < n - ms.length := by
  match ms with
  | [] => simp
  | m' :: ms' =>
    have incr' := List.pairwise_cons.mp incr
    have ih := incr_fin_list_bound incr'.right
    simp
    simp at incr
    omega


 theorem shiftUp_almost_surj {n} {d : Fin n} {ms : List (Fin n)}
                            (inc : ms.Pairwise (· < ·))
                            (d_ni_ms : ¬ d ∈ ms)
                            : ∃ (d' : Fin (n - ms.length)),
                                shiftUp ms d' = d := by

  match ms with
  | [] => simp[shiftUp]
  | m::ms' =>
    have inc_copy := inc
    simp at d_ni_ms inc
    have ⟨d_ne_m, d_ni_ms'⟩ := d_ni_ms
    have ⟨m_lt_ms', inc'⟩ := inc
    have ⟨d'', ih⟩ := shiftUp_almost_surj inc' d_ni_ms'
    if h_d''_lt : d''.val < m then
      have m_bound := incr_fin_list_bound inc_copy
      have d_bound : d'' < n - (ms'.length + 1) := by omega
      exists ⟨d'', d_bound⟩
      have shiftUp_lt_head_d'' := shiftUp_lt_head m ms' d'' h_d''_lt d_bound inc_copy
      rw[ih] at shiftUp_lt_head_d''
      exact shiftUp_lt_head_d''
    else
      if h_d''_gt : d''.val > m then
        let d' : Fin (n - (ms'.length + 1)) := ⟨d'' - 1, by omega⟩
        exists d'
        unfold d'
        have shiftUp_gt_head_d'' := shiftUp_gt_head m ms' d'' h_d''_gt
        rw[ih] at shiftUp_gt_head_d''
        exact shiftUp_gt_head_d''
      else
        have h_d''_eq : d''.val = m := by omega
        have shiftUp_eq_head_d'' := shiftUp_eq_head d m ms' d'' h_d''_eq inc.left d_ne_m ih
        contradiction

theorem incr_bound {X} {i n : Nat} {m : X} {ms : List X}
                   (lt : i < n - (m :: ms).length)
                   : i + 1 < n - ms.length := by
  rw [List.length_cons, Nat.sub_add_eq] at lt
  rw [←Nat.lt_sub_iff_add_lt]
  assumption

theorem shiftUp_not_in_mins {n} {d : Fin n} {ms : List (Fin n)}
                                     (inc : ms.Pairwise (· < ·))
                                     (h : ∃ (d' : Fin (n - ms.length)), shiftUp ms d' = d)
                                     : ¬ d ∈ ms := by

  --intro d_mem
  match ms with
  | [] => simp
  | m::ms' =>
    have ⟨d', eq⟩ := h
    if h_d'_lt : d'.val < m then

      simp[shiftUp, h_d'_lt] at eq
      have nat_eq := Fin.val_eq_of_eq eq
      simp at nat_eq
      rw[nat_eq] at h_d'_lt
      have n_eq : d.val ≠ m := Nat.ne_of_lt h_d'_lt
      have n_eq_fin := Fin.ne_of_val_ne n_eq
      simp[n_eq_fin]
      simp at inc
      have lt_ms' := inc.left
      if h_d_mem : d ∈ ms' then
        have m_lt_d := lt_ms' d h_d_mem
        have asym := Nat.lt_asymm h_d'_lt
        contradiction
      else
        exact h_d_mem
    else
      simp[shiftUp, h_d'_lt] at eq
      simp at inc
      have inc' := inc.right
      have h_len := incr_bound d'.isLt
      have h' : ∃ (d' : Fin (n - ms'.length)), shiftUp ms' d' = d := by
        let d'_add_one : Fin (n - ms'.length) := ⟨d' + 1, h_len⟩
        exists d'_add_one
      have ih := shiftUp_not_in_mins inc' h'
      simp[ih]
      have le_shiftUp_d' := le_shiftUp ms' ⟨d' + 1, incr_bound d'.isLt⟩
      simp[eq] at le_shiftUp_d'
      if h_gt : d'.val > m then
        have succ_eq := Nat.succ_eq_add_one d'
        rw[←succ_eq] at le_shiftUp_d'
        have d'_lt_d : d'.val < d := Nat.lt_of_succ_le le_shiftUp_d'
        simp at h_gt
        have m_lt_d := Nat.lt_trans h_gt d'_lt_d
        have ne := Fin.ne_of_val_ne (Nat.ne_of_lt m_lt_d)
        simp at ne
        simp[Eq.comm] at ne
        exact ne
      else
        have trich := Nat.lt_trichotomy d' m
        simp[h_d'_lt, h_gt] at trich
        rw[trich] at le_shiftUp_d'
        have m_lt_d := Nat.add_one_le_iff.mp le_shiftUp_d'
        have asd := Nat.lt_iff_le_and_ne.mp m_lt_d
        have ne := asd.right
        simp at ne
        have ne_fin := Fin.ne_of_val_ne ne
        simp at ne_fin
        simp[Eq.comm] at ne_fin
        exact ne_fin

#print axioms shiftUp_not_in_mins
