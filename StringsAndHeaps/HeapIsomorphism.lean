import StringsAndHeaps.Heap
import StringsAndHeaps.HeapNorm

def AreInverse {A B} (f : A → B) (f': B → A) :=
  (∀ a : A, f' (f a)  = a) ∧
  ∀ b : B, f  (f' b) = b


def AreIsomorphic (lh : LabeledHeap n A c)  (lh' : LabeledHeap n' A c) : Prop :=
    ∃ (f : Fin n → Fin n'),
      lh.epsilon =  lh'.epsilon ∘ f ∧
      (∀ (a b : Fin n), lh.po.rel a b ↔ lh'.po.rel (f a) (f b)) ∧
      ∃ (f' : Fin n' → Fin n), AreInverse f f'


theorem iso_reflexive (lh : LabeledHeap n A c)
  : AreIsomorphic lh lh:= by
    rw[AreIsomorphic]
    exists id
    and_intros
    . simp
    . simp
    . exists id
      simp[AreInverse]

theorem comp_inv (f : Fin n → Fin n') (f' : Fin n' → Fin n)
      (eps : Fin n' → A) (inv : ∀ (a : Fin n'), f (f' a) = a)
    : eps = (eps ∘ f) ∘ f' := by
  funext x
  have inv_x := inv x
  simp[Function.comp]
  rw[inv_x]


theorem iso_sym (iso : AreIsomorphic lh lh')
      : AreIsomorphic lh' lh := by

  rw[AreIsomorphic] at *
  have ⟨f, ⟨eps_eq, ⟨po_rel_eq, ⟨f', inv⟩⟩⟩⟩ := iso
  rw[AreInverse] at inv
  exists f'
  and_intros
  . rw[eps_eq]
    exact comp_inv f f' lh'.epsilon inv.right
  . intro a b
    have po_rel_eq_f' := po_rel_eq (f' a) (f' b)
    have inv_a := inv.right a
    have inv_b := inv.right b
    rw[inv_a, inv_b] at po_rel_eq_f'
    rw[iff_comm]
    exact po_rel_eq_f'
  . exists f
    and_intros
    . intro a
      exact inv.right a
    . intro b
      exact inv.left b

theorem iso_trans (iso : AreIsomorphic lh lh') (iso2 : AreIsomorphic lh' lh'')
    : AreIsomorphic lh lh'' := by
  rw[AreIsomorphic] at *
  have ⟨f, ⟨eps_eq, ⟨po_rel_eq, ⟨f', inv⟩⟩⟩⟩ := iso
  have ⟨f2, ⟨eps_eq2, ⟨po_rel_eq2, ⟨f'2, inv2⟩⟩⟩⟩ := iso2
  let f3 := f2 ∘ f
  exists f3
  and_intros
  . rw[eps_eq, eps_eq2]
    simp[f3]
    rfl
  . intro a b
    have po_rel_eq_ab := po_rel_eq a b
    rw[iff_comm] at po_rel_eq_ab
    have po_re_eq2_ab := po_rel_eq2 (f a) (f b)
    simp[po_re_eq2_ab, iff_comm] at po_rel_eq_ab
    simp[f3]
    exact po_rel_eq_ab
  . let f'3 := f' ∘ f'2
    exists f'3
    simp[AreInverse]
    and_intros
    . intro a
      simp[f'3, f3]
      have inv2_a := inv2.left (f a)
      rw[inv2_a]
      have inv_a := inv.left a
      rw[inv_a]
    . intro b
      simp[f'3, f3]
      have inv_b := inv.right (f'2 b)
      rw[inv_b]
      have inv2_b := inv2.right b
      rw[inv2_b]
