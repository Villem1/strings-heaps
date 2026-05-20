import StringsAndHeaps.Rel

structure PartialOrder(A :Type) where
  rel     : Rel A
  rfl     : IsReflexive rel
  antisym : IsAntisym rel
  trns    : IsTransitive rel


structure STO (A : Type) where
  rel   : Rel A
  irr   : IsIrreflexive rel
  trns  : IsTransitive rel
  trich : ∀ {a b}, a = b ∨ rel a b ∨ rel b a


theorem STO.asym (o : STO A) : ∀ {a b}, o.rel a b → ¬ (o.rel b a) := by
  intro a b p
  intro rel_ba
  have trans := o.trns p rel_ba
  apply o.irr trans

theorem STO.not_cyclic (o : STO A) (rel_ab : o.rel a b) (rel_bc : o.rel b c) : ¬ (o.rel c a) := by
  intro rel_ca
  have trans := o.trns rel_ab rel_bc
  have asym := STO.asym o trans
  contradiction

theorem STO.rel_ab_not_rel_cb_not_rel_ca
  (o : STO A) (rel_ab : o.rel a b) (nrel_cb : ¬ (o.rel c b)) : ¬ (o.rel c a) := by
  intro rel_ca
  have trans := o.trns rel_ca rel_ab
  contradiction

instance STO.decEq (o : STO A): DecidableEq A := by
  unfold DecidableEq
  intro a b
  if h1 : o.rel a b then
    apply isFalse
    intro h
    rw[h] at h1
    have p := o.irr h1
    exact p
  else
    if h2 : o.rel b a then
      apply isFalse
      intro h
      rw[h] at h2
      have p := o.irr h2
      exact p
    else
      apply isTrue
      have p : a = b ∨ o.rel a b ∨ o.rel b a := o.trich
      apply Or.elim p
      . intro h; assumption
      . intro h
        rw[Bool.not_eq_true] at h1
        rw[Bool.not_eq_true] at h2
        rw[h1,h2] at h
        contradiction

/-
Kahe osalise järjestuse (m ja n elemendiga) jadakompositsioon (korrutis).

`glue` on relatsioon Fin m ja Fin n peal ning ütleb, millised Fin m elemendid
tuleks järjestada enne Fin n.

Kõigepealt konstrueerime seose r ja siis näitame, et on osaline järjestus.
-/


def poSequence {m n}
               (p1 : PartialOrder (Fin m))
               (p2 : PartialOrder (Fin n))
               (glue : Fin m → Fin n → Bool)
               : PartialOrder (Fin (m + n)) :=
  let r : Rel (Fin (m + n)):= relSequence p1.rel p2.rel glue

  PartialOrder.mk r
                  (relSeq_is_reflexive p1.rfl p2.rfl)
                  (relSeq_is_antisym p1.antisym p2.antisym)
                  (by apply relSeq_is_transitive
                      exact p1.trns
                      exact p2.trns)
