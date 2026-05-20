import StringsAndHeaps.Utils

def Rel (A : Type) : Type := A → A → Bool

def IsReflexive {A} (r : Rel A) : Prop := ∀ {a : A}, r a a

def IsIrreflexive {A} (r : Rel A) : Prop := ∀ {a}, ¬ (r a a)

def IsTransitive {A} (r : Rel A) : Prop := ∀ {a b c : A}, r a b → r b c → r a c

def IsAntisym {A} (r : Rel A) : Prop := ∀ {a b : A}, r a b → r b a → a = b


def enum (m : Nat) : List (Fin m) := List.finRange m

def image {m n} (r : Fin m → Fin n → Bool) (i : Fin m) : List (Fin n) :=
  (List.finRange n).filter (r i)


def relSequence {m n}
                (r1 : Rel (Fin m))
                (r2 : Rel (Fin n))
                (glue : Fin m → Fin n → Bool)
                : Rel (Fin (m + n)) :=
  λ (i j : Fin (m + n)) =>
    if i_lt_m : i.val < m then
      if j_lt_m : j.val < m then
        r1 ⟨i.val, i_lt_m⟩ ⟨j.val, j_lt_m⟩
      else
        have i_fin_m : Fin m := ⟨i.val, i_lt_m⟩
        have j_fin_n : Fin n := ⟨j.val - m, fin_is_lt j.is_lt j_lt_m⟩
        (enum m).any (fun k =>
          (enum n).any (fun l =>
            r1 i_fin_m k && glue k l && r2 l j_fin_n
          )
        )
    else
      if j_lt_m : j.val < m then
        false
      else
        r2 ⟨i.val - m, fin_is_lt i.is_lt i_lt_m⟩ ⟨j.val - m, fin_is_lt j.is_lt j_lt_m⟩

theorem relSeq_is_reflexive {m n} :
    ∀ {r1 : Rel (Fin m)} {r2 : Rel (Fin n)} {glue : Fin m → Fin n → Bool},
      IsReflexive r1 → IsReflexive r2 →
      IsReflexive (relSequence r1 r2 glue) := by
        intro rel_m rel_n gl is_refl_r1 is_refl_r2
        rw[IsReflexive]
        intro fin_sum
        rw[relSequence]
        if fin_sum_lt_m : fin_sum < m then
          simp[fin_sum_lt_m]
          exact is_refl_r1
        else
          simp[fin_sum_lt_m]
          have m_le_fin_sum := Nat.not_lt.mp fin_sum_lt_m
          exact is_refl_r2

theorem relSeq_is_antisym {m n} :
    ∀ {r1 : Rel (Fin m)} {r2 : Rel (Fin n)} {glue : Fin m → Fin n → Bool},
      IsAntisym r1 → IsAntisym r2 →
      IsAntisym (relSequence r1 r2 glue) := by
        intro rel_m rel_n gl antisym_rel_m antisym_rel_n
        rw[IsAntisym]
        intro i j relSeq_ij relSeq_ji
        rw[relSequence] at relSeq_ij
        rw[relSequence] at relSeq_ji
        if i_lt_m : i.val < m then
          simp[i_lt_m] at relSeq_ij
          simp[i_lt_m] at relSeq_ji
          if j_lt_m : j.val < m then
            simp[j_lt_m] at relSeq_ij
            simp[j_lt_m] at relSeq_ji
            have eq := antisym_rel_m relSeq_ij relSeq_ji
            rw [Fin.mk.injEq] at eq
            have eq_fin := Fin.eq_of_val_eq eq
            exact eq_fin
          else
            simp[j_lt_m] at relSeq_ij
            simp[j_lt_m] at relSeq_ji
        else
          simp[i_lt_m] at relSeq_ij
          simp[i_lt_m] at relSeq_ji
          if j_lt_m : j.val < m then
            simp[j_lt_m] at relSeq_ij
          else
            simp[j_lt_m] at relSeq_ij
            simp[j_lt_m] at relSeq_ji
            have eq := antisym_rel_n relSeq_ij relSeq_ji
            rw [Fin.mk.injEq] at eq
            simp at i_lt_m
            simp at j_lt_m
            have add_sub_eq := Nat.eq_add_of_sub_eq i_lt_m eq
            have sub_add_cancel := Nat.sub_add_cancel j_lt_m
            rw[sub_add_cancel] at add_sub_eq
            have eq_fin := Fin.eq_of_val_eq add_sub_eq
            exact eq_fin


theorem relSeq_is_transitive {m n} :
    ∀ {r1 : Rel (Fin m)} {r2 : Rel (Fin n)} {glue : Fin m → Fin n → Bool},
      IsTransitive r1 → IsTransitive r2 →
      IsTransitive (relSequence r1 r2 glue) := by
        intro r1 r2 gl is_trans_r1 is_trans_r2
        rw[IsTransitive]
        intro i j k relSeq_ij relSeq_jk
        rw[IsTransitive] at is_trans_r1
        rw[IsTransitive] at is_trans_r2
        rw[relSequence] at relSeq_ij
        rw[relSequence] at relSeq_jk
        rw[relSequence]
        if i_lt_m : i.val < m then
          simp[i_lt_m] at relSeq_ij
          simp[i_lt_m]
          if j_lt_m : j.val < m then
            simp[j_lt_m] at relSeq_ij
            simp[j_lt_m] at relSeq_jk
            if k_lt_m : k.val < m then
              simp[k_lt_m] at relSeq_jk
              simp[k_lt_m]
              have relSeq_ik := is_trans_r1 relSeq_ij relSeq_jk
              exact relSeq_ik
            else
              simp[k_lt_m] at relSeq_jk
              simp[k_lt_m]
              have ⟨x,  x_in_m, x_1, x1_in, ⟨prop, prop2⟩, prop3⟩ := relSeq_jk
              exists x
              simp[x_in_m]
              exact ⟨x_1, x1_in, ⟨is_trans_r1 relSeq_ij prop, prop2⟩, prop3⟩
          else
            simp [j_lt_m] at relSeq_ij
            simp[j_lt_m] at relSeq_jk
            if k_lt_m : k.val < m then
              simp[k_lt_m] at relSeq_jk
            else
              simp[k_lt_m] at relSeq_jk
              simp[k_lt_m]
              have ⟨x,  x_in_m, x_1, x1_in, ⟨prop, prop2⟩, prop3⟩ := relSeq_ij
              exists x
              simp[x_in_m]
              exact ⟨x_1, x1_in, ⟨prop, prop2⟩, is_trans_r2 prop3 relSeq_jk⟩
        else
          simp[i_lt_m] at relSeq_ij
          simp[i_lt_m]
          if j_lt_m : j.val < m then
            simp[j_lt_m] at relSeq_ij
          else
            simp[j_lt_m] at relSeq_ij
            simp[j_lt_m] at relSeq_jk
            if k_lt_m : k.val < m then
              simp[k_lt_m] at relSeq_jk
            else
              simp[k_lt_m] at relSeq_jk
              simp[k_lt_m]
              have relSeq_ik := is_trans_r2 relSeq_ij relSeq_jk
              exact relSeq_ik
