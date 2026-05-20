import StringsAndHeaps.Rel

structure Conflict (A : Type) where
  rel : Rel A
  is_refl : ∀ {a}, rel a a
  is_sym  : ∀ {a b}, rel a b = rel b a


-----------------------------------------------------------------------------------------

def isConflict (c : Conflict A) (a : A) (xs : List A) : Bool :=
  List.any xs (fun x => c.rel a x)

def noConflict  (c : Conflict A) (a : A) (xs : List A) : Bool :=
  List.all xs (fun x => !c.rel a x)


-- true, kui list on tühi või predikaat p kehtib listi esimesel elemendil.
--
-- Näiteks saab öelda, et normaalkuju esimeses sammus peab olema element,
-- mis on `a`-ga konfliktis või `nf` peab olema tühi normaalkuju.
--
-- Näiteks
--
--   atHead nf (fun s => isConflict c a s)
--
-- on true, kui
-- * nf on []
-- * nf on kujul s :: nf' ning isConflict c a s
--
def atHead (xs : List X) (p : X → Bool) : Bool :=
  match xs with
  | []     => true
  | x :: _ => p x



theorem not_cnfl_not_eq (c : Conflict A) (a : A) (b : A) : ¬c.rel a b -> a ≠ b := by
  intro h
  intro eq
  rw [eq] at h
  simp at h
  have q : c.rel b b := c.is_refl
  rw[h] at q
  contradiction



-- Mõned abiteoreemid noConflict kohta.

theorem not_isConflict_noConflict {c : Conflict A}{a : A}{xs : List A}
                                  (p : isConflict c a xs = false)
                                  : noConflict c a xs := by
  match xs with
  | [] => rfl
  | x :: xs => simp only [noConflict, List.all, Bool.and_eq_true]
               simp only [isConflict, List.any] at p
               rw [Bool.or_eq_false_iff] at p
               have ⟨p1, p2⟩ := p
               apply And.intro
               . simp; assumption
               . have ih := not_isConflict_noConflict p2
                 exact ih

theorem noConflict_not_isConflict {c : Conflict A}{a : A}{xs : List A}
                                  (p : noConflict c a xs)
                                  : isConflict c a xs = false := by
  match xs with
  | [] => rfl
  | x :: xs => rw [noConflict, List.all, Bool.and_eq_true] at p
               rw [isConflict, List.any, Bool.or_eq_false_iff]
               have ⟨p1, p2⟩ := p
               simp at p1
               exact ⟨p1, noConflict_not_isConflict p2⟩



theorem noConflict_tail (p : noConflict c a (x :: xs)) : noConflict c a xs := by
  rw [noConflict, List.all, Bool.and_eq_true] at p
  have ⟨_, p2⟩ := p
  exact p2

theorem noConflict_head (p : noConflict c a (x :: xs)) : ! c.rel a x := by
  rw [noConflict, List.all, Bool.and_eq_true] at p
  have ⟨p1, p2⟩ := p
  rw [Bool.not_eq_true'] at p1
  rw [p1]
  rfl

theorem noConflict_ht (nc : ! c.rel a x) (p : noConflict c a xs) : noConflict c a (x :: xs) := by
  rw [noConflict, List.all]
  apply Bool.and_eq_true_iff.mpr
  apply And.intro (by simp at *; assumption) p

theorem noConflict_rev (p : noConflict c a xs) :  noConflict c a xs.reverse := by
  match xs with
  | [] => simp
          exact p
  | x::xs' =>
              unfold noConflict at p
              unfold noConflict
              rw[List.all_reverse]
              exact p

theorem noConflict_not_contains (p : noConflict c a xs) : a ∉ xs := by
  match xs with
  | [] => simp
  | x::xs' =>
              have p_tail := noConflict_tail p
              rw[noConflict, List.all, Bool.and_eq_true] at p
              simp
              have ⟨p1, p2⟩ := p
              apply And.intro
              . intro eq
                have rel_self : c.rel a a := c.is_refl
                rw[eq] at p1
                rw[eq] at rel_self
                simp at p1
                rw[rel_self] at p1
                contradiction
              . have tail_not_contains := noConflict_not_contains p_tail
                exact tail_not_contains
