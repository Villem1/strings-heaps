import StringsAndHeaps.Conflict

inductive TEq (cnfl : Conflict A) : List A → List A → Prop where
  | equal {s t : List A} : s = t → TEq cnfl s t
  | trans {s t u : List A} : TEq cnfl s t → TEq cnfl t u → TEq cnfl s u
  | swap  {x y : List A}
          : (u : List A) → (a b : A) → (v : List A)
            → x = u ++ a :: b :: v → not (cnfl.rel a b) → u ++ b :: a :: v = y
            → TEq cnfl x y

notation u " ~[" cnfl "]~ " v => TEq cnfl u v


instance : Trans (TEq c) (TEq c) (TEq c) where
  trans := TEq.trans




theorem teq_reflexive {c : Conflict A} {u} : u ~[c]~ u :=
 .equal rfl

theorem teq_sym {c : Conflict A} {u v} (p : u ~[c]~ v) : v ~[c]~ u := by
  induction p with
  |equal u => rw[u]
              exact .equal rfl
  |trans _ _ ih ih2 => exact .trans ih2 ih
  |swap s a b t u_eq nc_ab v_eq => rw[u_eq]
                                   rw[← v_eq]
                                   rw[c.is_sym] at nc_ab
                                   exact .swap s b a t rfl nc_ab rfl



theorem teq_trans {c : Conflict A} {u t v : List A}
                  (p : u ~[c]~ t) (q : t ~[c]~ v)
                  : u ~[c]~ v := by
  exact .trans p q

-------------------------------------------------------------------------------------

-- Ekvivalentsed sõnad peavad olema sama pikkusega.

theorem equiv_length {c : Conflict A} {u v} (p : u ~[c]~ v) : u.length = v.length := by
  induction p with
  |equal u => rw[u]
  |trans u v ih ih2 => rw[ih, ih2]
  |swap u a b v ih ih2 ih3 => rw[ih, ← ih3]
                              simp



theorem equiv_w_prefix {c : Conflict A} {u v : List A}
                       (x : List A) (p : u ~[c]~ v)
                       : (x ++ u) ~[c]~ (x ++ v) := by

  induction p with
  |equal eq => rw[eq]
               exact .equal rfl
  |trans _ _ ih ih2 => exact .trans ih ih2

  |swap s a b t u_eq nc_ab v_eq => rw[u_eq, ← v_eq]
                                   apply TEq.swap (x++s) a b t
                                   . rw[List.append_assoc]
                                   . assumption
                                   . rw[List.append_assoc]


theorem equiv_w_suffix {c : Conflict A} {u v : List A}
                       (p : u ~[c]~ v) (x : List A)
                       : (u ++ x) ~[c]~ (v ++ x) := by
  induction p with
  |equal u => rw[u]
              exact .equal rfl
  |trans _ _ ih ih2 => exact .trans ih ih2
  |swap s a b t u_eq nc_ab v_eq =>
    rw[u_eq, ← v_eq]
    apply TEq.swap s a b (t++x)
    . simp
    . exact nc_ab
    . simp


theorem teq_congr {c : Conflict A}{x₁ x₂ y₁ y₂ : List A}
                  (p : x₁ ~[c]~ x₂)
                  (q : y₁ ~[c]~ y₂)
                  : (x₁ ++ y₁) ~[c]~ (x₂ ++ y₂) :=
 .trans (equiv_w_suffix p y₁) (equiv_w_prefix x₂ q)



theorem teq_reverse {c : Conflict A}{u v : List A} (p : u ~[c]~ v)
                    : u.reverse ~[c]~ v.reverse := by
  induction p with
  | equal eq => rw[eq]
                exact .equal rfl
  | trans _ _ h1 h2 => exact .trans h1 h2
  | swap s a b t u_eq nc v_eq =>
      apply TEq.swap t.reverse b a s.reverse
      . rw[u_eq]
        simp
      . rw [c.is_sym]
        exact nc
      . rw[←v_eq]
        simp
