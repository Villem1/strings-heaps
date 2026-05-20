import StringsAndHeaps.Order
import StringsAndHeaps.Conflict


inductive Step {A} (c : Conflict A) (o : STO A) : List A → Prop where
  | snglOk : (a : A) → Step c o [a]
  | extendOk : Step c o (b::as) → noConflict c a (b :: as) → o.rel a b
               →  Step c o (a::b::as)


inductive NormForm (c : Conflict A) (o : STO A) : List (List A) → Prop where
  | empty  : NormForm c o []
  | extend : NormForm c o nf → Step c o s
             → List.all s (fun a => atHead nf (isConflict c a))
             → NormForm c o (s :: nf)
--

-- See, et `extend` tulemus on vähemalt ühesammuline (mitte kahe) tagab selle,
-- et sama konstruktoriga saame ka tühja normaalkuju uue sammuga laiendada,
-- sest selle tulemus on ühe sammuga normaalkuju, mitte kahe.


-- Sellest, et s on valiidne samm järelduvad järgmised:

def step_tail (s : Step c o (a :: b :: u)) : Step c o (b :: u) :=
  match s with
  | .extendOk s' _ _ => s'

def step_ord (s : Step c o (a :: b :: u)) : o.rel a b :=
  match s with
  | .extendOk _ _ ord => ord

def step_no_cnfl (s : Step c o (a :: u)) : noConflict c a u :=
  match s with
  | .snglOk b => rfl
  | .extendOk _ nc _ => nc

theorem normForm_tail (normForm : NormForm c o (s::nf)) : (Step c o s) ∧ (NormForm c o nf) := by
  match normForm with
  | .extend nf step _ =>
      apply And.intro
      . exact step
      . exact nf

theorem not_in_head_in_tail (h : a ∈ a' :: s) (hne : a ≠ a') : a ∈ s :=
  by
    simp at h
    cases h with
    | inl heq => contradiction
    | inr hin => exact hin

theorem step_cnfl_impl_eq (a : A) (b : A) (s : List A) (step : Step c o s) (a_in_s : a ∈ s) (b_in_s : b ∈ s) (c_rel : c.rel a b) :  a = b := by
  match s with
  | [] =>  contradiction
  | a'::s' => have no_cnfl := step_no_cnfl step
              match s' with
              | [] => simp at a_in_s
                      simp at b_in_s
                      rw[a_in_s, b_in_s]
              | a''::s'' =>
                            rw[noConflict] at no_cnfl
                            if a_eq : a = a' then
                              if b_eq : b = a' then
                                rw[a_eq]
                                rw[b_eq]
                              else
                                rw [a_eq] at c_rel
                                have b_in_tail := not_in_head_in_tail b_in_s b_eq
                                have not_c_rel := List.all_eq_true.mp no_cnfl b b_in_tail
                                simp at not_c_rel
                                rw[c_rel] at not_c_rel
                                contradiction
                            else
                              if b_eq : b = a' then
                                rw[c.is_sym] at c_rel
                                rw [b_eq] at c_rel
                                have a_in_tail := not_in_head_in_tail a_in_s a_eq
                                have not_c_rel := List.all_eq_true.mp no_cnfl a a_in_tail
                                rw[c_rel] at not_c_rel
                                contradiction
                              else
                                have tail := step_tail step
                                have a_in_tail := not_in_head_in_tail a_in_s a_eq
                                have b_in_tail := not_in_head_in_tail b_in_s b_eq
                                have step_cnfl_impl_eq_tail := step_cnfl_impl_eq a b (a''::s'') tail a_in_tail b_in_tail c_rel
                                exact step_cnfl_impl_eq_tail



theorem step_nodup (s : List A) (step : Step c o s) : s.Nodup := by
  match s, step with
  | [a], Step.snglOk _ =>
      simp [List.Nodup]
  | (a::b::as), Step.extendOk st no_cnfl rel =>
     have ih := step_nodup (b :: as) st
     have not_contains := noConflict_not_contains no_cnfl
     rw [noConflict] at no_cnfl
     simp[not_contains, ih]
