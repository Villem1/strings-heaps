import StringsAndHeaps.TraceNorm
import StringsAndHeaps.NormalForm
----

-- Kui miski (pred) kehtib a ja as peal, siis kehtib see ka (insertStep as a) peal
-- (kuna ainsad elemendid sammus on as elemendid ning a ise).
theorem insertStep_all {o : STO A}{a : A} {as : List A}{pred : A → Bool}
                       (p : pred a) (q : List.all as pred) : List.all (insertStep o as a) pred := by
  match as with
  | [] => rw [insertStep, List.all, List.all, Bool.and_true]
          assumption

  | a' :: as => match ord : o.rel a a' with
                | true => rw [insertStep, ord]
                          simp only [ite_true]
                          rw [List.all, Bool.and_eq_true]
                          rw[p,q]
                          trivial

                | false => rw [insertStep, ord]
                           simp only [Bool.false_eq_true, ite_false]
                           rw [List.all, Bool.and_eq_true]
                           rw [List.all_cons, Bool.and_eq_true] at q
                           have ⟨q1, q2⟩ := q
                           have ih : List.all (insertStep o as a) pred := insertStep_all p q2
                           rw[ih]
                           simp
                           exact q1

-- Kui b ei ole konfliktis as-ga ega ka a-ga, siis ei ole b konfliktis ka
-- `insertStep o as a`-ga.
theorem insertStep_conflict {o : STO A} (p : noConflict c b as) (q : ! c.rel b a)
                            : noConflict c b (insertStep o as a) := by
  rw [noConflict]
  apply insertStep_all
  . exact q
  . exact p

theorem insertStep_conflict_list (c : Conflict A) (o : STO A)
    (s : List A) (a : A) (as : List A)
    (nc_as : List.Pairwise (fun x y => (!c.rel x y) = true) (a :: as))
    (nc_as_s : ((a :: as).all fun x => noConflict c x s) = true)
    : (as.all fun x => noConflict c x (insertStep o s a)) := by
  match as with
  | [] =>
    simp
  | a'::as' =>
    have nc_as' : List.Pairwise (fun x y => (!c.rel x y) = true) (a :: as') := by
      simp at nc_as
      simp[nc_as]
      exact nc_as.left.right
    have nc_as_s' : ((a :: as').all fun x => noConflict c x s) = true := by
      simp at nc_as_s
      simp[nc_as_s]
      exact nc_as_s.right.right
    have ih := insertStep_conflict_list c o s a as' nc_as' nc_as_s'
    simp [List.all_cons, ih]
    have no_confl : noConflict c a' s = true := by
      simp at nc_as_s
      exact nc_as_s.right.left
    have no_crel_a_a' : (!c.rel a' a) = true := by
      simp at nc_as
      have crel_false := nc_as.left.left
      rw[c.is_sym] at crel_false
      simp
      exact crel_false
    exact insertStep_conflict no_confl no_crel_a_a'


-- Kui x on sammu s mingi elemendiga konfliktis, siis konflikt säilib ka pärast
-- elemendi lisamist sammu s.
theorem insertStep_preserves_cnfl {A : Type}{c : Conflict A}{o : STO A}{x : A}{s : List A}
                                  (a : A)(p : isConflict c x s)
                                  : isConflict c x (insertStep o s a) := by
  match s with
  | [] => rw [isConflict, List.any] at p --
          contradiction
  | a' :: s' => rw [insertStep]
                if ord : o.rel a a' then
                  simp [ord]
                  rw [isConflict, List.any_cons, Bool.or_eq_true]
                  rw [isConflict] at p
                  apply Or.inr p
                else
                  simp [ord]
                  rw [isConflict, List.any_cons, Bool.or_eq_true]
                  rw [isConflict, List.any_cons, Bool.or_eq_true] at p
                  cases p with
                  | inl h => exact Or.inl h
                  | inr h => exact Or.inr (insertStep_preserves_cnfl a h)

theorem insertStep_preserves_atHead (o : STO A) (ah_a : atHead xs (isConflict c a)) (ah_s : s.all fun x => atHead xs (isConflict c x))
  : (insertStep o s a).all fun x => atHead xs (isConflict c x) := by
    match s with
    | [] =>
      simp[insertStep]
      exact ah_a
    | a'::s' =>
      rw[insertStep]
      if ord : o.rel a a' then
        simp[ord, ah_a, ah_s]
      else
        simp[ord]
        simp at ah_s
        have ah_s' : s'.all fun x => atHead xs (isConflict c x) := by
          simp
          exact ah_s.right
        simp[ah_s]
        have ih := insertStep_preserves_atHead o ah_a ah_s'
        simp at ih
        exact ih



-- insertNf säilitab konflikti.
theorem insert_preserves_cnfl {A : Type}{c : Conflict A}{o : STO A}{x : A}{nf : List (List A)}
                              (a : A)(ic_x : atHead nf (isConflict c x))(nc_a : ¬ atHead nf (isConflict c a))
                              : atHead (insertNf c o nf a) (isConflict c x) := by
  match nf with
  | [] => rw [atHead] at nc_a
          contradiction
  | s :: nf => simp [atHead] at ic_x nc_a
               rw [insertNf]
               if h : atHead nf (isConflict c a) then
                 simp [nc_a, h]
                 rw [atHead]
                 apply insertStep_preserves_cnfl
                 exact ic_x
               else
                 simp [nc_a, h]
                 rw [atHead]
                 exact ic_x



-- Kui x on insertStep tulemuses, siis x oli algses sammus või on just lisatud element.
theorem insertStep_elem (p : x ∈ insertStep o as a) : x ∈ as ∨ x = a := by
  match as with
  | [] => simp [insertStep] at p
          simp[p]

  | a' :: as => if ord : o.rel a a' then
                  simp [insertStep, ord] at p; simp
                  cases p with
                  | inl h => simp[h]
                  | inr h => simp[h]
                else
                  simp [insertStep, ord] at p; simp
                  cases p with
                  | inl h => simp[h]
                  | inr h =>
                             have ih : x ∈ as ∨ x = a := insertStep_elem h
                             rw[or_assoc]
                             simp[ih]



-- Sammu mittekonfliktse elemendi lisamine annab sammu.
theorem insertStep_is_ok {c : Conflict A} {o : STO A} {u : List A}
                         (a : A) (s : Step c o u) (nc : noConflict c a u)
                         : Step c o (insertStep o u a) := by
  match u with
  | [] => contradiction

  | [a'] => rw [insertStep]
            match ord : o.rel a a' with
            | true => simp
                      exact .extendOk s nc ord
            | false => simp [noConflict] at nc
                       have ord' := @STO.trich A o a' a
                       have neq  : a ≠ a' := not_cnfl_not_eq c a a' (by simp; assumption)
                       simp [Ne.symm neq, ord] at ord'
                       simp [insertStep]
                       have s' : Step c o [a] := Step.snglOk a
                       apply Step.extendOk s'
                       . rw[noConflict]
                         simp[nc]
                         rw[c.is_sym]
                         exact nc
                       . exact ord'

  | a' :: b' :: as =>
      have ih : Step c o (insertStep o (b' :: as) a) :=
        insertStep_is_ok a (step_tail s) (noConflict_tail nc)
      match ha : o.rel a a', hb : o.rel a b' with
      | true, _ =>
                   rw [insertStep, ha]
                   exact .extendOk s nc ha

      | false, true =>
                       rw [insertStep, ha]
                       simp
                       rw [insertStep, hb] at ih
                       simp at ih
                       rw [insertStep, hb]
                       simp

                       have nc_a_a' := noConflict_head nc
                       --nc_a_a' bool -> prop?
                       simp at nc_a_a'
                       have neq : a ≠ a' := not_cnfl_not_eq c a a' (by simp; exact nc_a_a')
                       have ord := @STO.trich A o a a'
                       simp [ha, neq] at ord

                       have nc_head := noConflict_head nc
                       rw [c.is_sym] at nc_head

                       have nc_a'_b'as := step_no_cnfl s

                       have nc_a' : noConflict c a' (a :: b' :: as) :=
                         noConflict_ht nc_head nc_a'_b'as

                       exact .extendOk ih nc_a' ord

      | false, false =>
                        rw [insertStep, ha]
                        simp
                        rw [insertStep, hb] at ih
                        simp at ih
                        rw [insertStep, hb]
                        have nc_s := step_no_cnfl s
                        have nc_a_a' := noConflict_head nc
                        rw [c.is_sym] at nc_a_a'

                        have nc_a'_as_a : noConflict c a' (insertStep o as a) :=
                          insertStep_conflict (noConflict_tail nc_s) nc_a_a'

                        have nc_a' : noConflict c a' (b' :: insertStep o as a) :=
                          noConflict_ht (noConflict_head nc_s) nc_a'_as_a

                        have a'_b_ord := step_ord s
                        exact .extendOk ih nc_a' a'_b_ord


theorem insertStep_mem (o : STO A) (xs : List A) (x : A) : x ∈ insertStep o xs x := by
  match xs with
  | [] => simp[insertStep]
  | x'::xs' =>
    simp[insertStep]
    if h_o_rel : o.rel x x' then
      simp[h_o_rel]
    else
      simp[h_o_rel]
      have ih := insertStep_mem o xs' x
      exact Or.inr ih

theorem mem_insertStep_mem (o : STO A) (a x : A) (xs : List A) (x_mem : x ∈ xs) : x ∈ insertStep o xs a := by
  match xs with
  | [] =>
    simp at x_mem
  | x'::xs' =>
    simp at x_mem
    cases x_mem with
    | inl eq =>
      simp[insertStep]
      if h_o_rel : o.rel a x' then
        simp[h_o_rel, eq]
      else
        simp[h_o_rel]
        exact Or.inl eq
    | inr mem_tail =>
      simp[insertStep]
      if h_o_rel : o.rel a x' then
        simp[h_o_rel, mem_tail]
      else
        simp[h_o_rel]
        have ih := mem_insertStep_mem o a x xs' mem_tail
        exact Or.inr ih





theorem insert_is_norm_form (c : Conflict A) (o : STO A) (nf : List (List A)) (a : A)
                            : NormForm c o nf → NormForm c o (insertNf c o nf a) := by
  intro h
  match nf with
  | [] => rw [insertNf] -- pole tingimata vajalik
          apply NormForm.extend h
          . exact .snglOk a
          . rfl

  | s1 :: ss =>
      unfold insertNf
      if ic : isConflict c a s1 then
        simp [ic]
        apply NormForm.extend
        . exact h
        . exact .snglOk a
        simp
        rw[atHead]
        exact ic
      else
        simp [ic]
        if ic' : atHead ss (fun s2 => isConflict c a s2) then
          simp [ic']
          match h with
          | .extend pnf ps1 s1s2 =>
              apply NormForm.extend pnf
              . simp at ic
                exact insertStep_is_ok a ps1 (not_isConflict_noConflict ic)

              . simp; simp at s1s2
                intro x mem
                have x_in := insertStep_elem mem

                cases x_in with
                | inl x_s1 => have c_ss_x := s1s2 x x_s1
                              exact c_ss_x
                | inr x_a  => -- ic'
                              simp[x_a, ic']
        else
          simp [ic']
          match h with
          | .extend pnf ps1 s1s2 =>
              have ih : NormForm c o (insertNf c o ss a) := insert_is_norm_form c o ss a pnf

              apply NormForm.extend ih ps1
              . simp; simp at s1s2

                intro x mem

                have q1  :   atHead ss (isConflict c x) := s1s2 x mem

                apply insert_preserves_cnfl a
                . exact q1
                . exact ic'





theorem norm'_is_norm_form (c : Conflict A) (o : STO A) (nf : List (List A)) (u : List A)
                           : NormForm c o nf -> NormForm c o (norm' c o nf u) := by
  intro h
  match u with
  | [] => rw[norm']
          exact h
  | a'::as => rw[norm']
              have p := insert_is_norm_form c o nf a' h
              have q := norm'_is_norm_form c o (insertNf c o nf a') as p
              exact q



theorem norm_is_norm_form (c : Conflict A) (o : STO A) (u : List A) : NormForm c o (norm c o u) := by
  rw [norm]
  have nf := norm'_is_norm_form c o [] u .empty
  exact nf

#print axioms norm_is_norm_form

-- Kui a ja b pole omavahel konfliktis ja kumbki pole konfliktis ühegi sammu s elemendiga,
-- siis pole b konfliktis sammuga s ka pärast seda, kui sinna on lisatud a.
theorem insStep_pres_no_cnfl (c : Conflict A) (o : STO A) (nc : ¬c.rel a b)
(nc_as : ¬isConflict c a s) (nc_bs : ¬isConflict c b s) : ¬isConflict c b (insertStep o s a) := by
  match s with
  | [] => rw[insertStep, isConflict]
          simp
          rw[c.is_sym]
          simp[nc]
  | d::ds  =>  rw[insertStep]
               if rel : o.rel a d then
                simp[rel]
                apply noConflict_not_isConflict
                apply noConflict_ht
                rw[c.is_sym]
                simp[nc]
                apply not_isConflict_noConflict
                simp[nc_bs]
               else
                simp[rel]
                simp at nc_as
                simp at nc_bs
                have nc_a_tail_nc := noConflict_tail (not_isConflict_noConflict nc_as)
                have nc_b_tail_nc := noConflict_tail (not_isConflict_noConflict nc_bs)
                have nc_a_tail_ic := noConflict_not_isConflict nc_a_tail_nc
                have nc_b_tail_ic := noConflict_not_isConflict nc_b_tail_nc
                rw[←Bool.not_eq_true] at nc_a_tail_ic
                rw[←Bool.not_eq_true] at nc_b_tail_ic
                have ih : ¬isConflict c b (insertStep o ds a) := insStep_pres_no_cnfl c o nc nc_a_tail_ic nc_b_tail_ic
                simp at ih
                have ih_nc := not_isConflict_noConflict ih
                have nc_bs_nc := not_isConflict_noConflict nc_bs
                have nc_b_head := noConflict_head nc_bs_nc
                have nc_ht : noConflict c b (d :: insertStep o ds a) := noConflict_ht nc_b_head ih_nc
                have nc_ht_ic := noConflict_not_isConflict nc_ht
                exact nc_ht_ic



theorem insertStep_sngl_comm (o : STO A) : insertStep o [a] b = insertStep o [b] a := by
  rw[insertStep, insertStep, insertStep, insertStep]
  if rel : o.rel b a then
    simp[rel]
    have asym := STO.asym o rel
    simp[asym]
  else
    simp[rel]
    have trich := @STO.trich A o a b
    simp[rel] at trich
    if rel2 : o.rel a b then
      rw[rel2]
      simp
    else
      simp[rel2] at trich
      rw[trich]
      simp

theorem insertStep_comm {a b} (c : Conflict A) (o : STO A) (s : List A) :
insertStep o (insertStep o s a) b = insertStep o (insertStep o s b) a := by
  match s with
  | [] => rw[insertStep, insertStep]
          exact insertStep_sngl_comm o
  | d::ds =>
              rw[insertStep, insertStep]
              if rel_ad : o.rel a d then
                simp[rel_ad]
                if rel_bd : o.rel b d then
                  simp[rel_bd]
                  rw[insertStep]
                  if rel_ba : o.rel b a then
                    simp[rel_ba]
                    rw[insertStep]
                    have nrel_ab := STO.asym o rel_ba
                    simp[nrel_ab]
                    rw[insertStep]
                    simp[rel_ad]
                  else
                    simp[rel_ba]
                    rw[insertStep]
                    simp[rel_bd]
                    rw[insertStep]
                    have trich := @STO.trich A o a b
                    simp[rel_ba] at trich
                    cases trich with
                    | inl eq =>
                      simp[eq]
                      intro rel
                      simp[insertStep]
                      intro n_rel_bd
                      rw[rel_bd] at n_rel_bd
                      contradiction
                    | inr rel =>
                      simp[rel]
                else
                  simp[rel_bd]
                  rw[insertStep]
                  have not_rel_ba := STO.rel_ab_not_rel_cb_not_rel_ca o rel_ad rel_bd
                  simp[not_rel_ba]
                  rw[insertStep, insertStep]
                  simp[rel_bd, rel_ad]
              else
                simp[rel_ad]
                rw[insertStep]
                if rel_bd : o.rel b d then
                  simp[rel_bd]
                  rw[insertStep]
                  have not_rel_ab := STO.rel_ab_not_rel_cb_not_rel_ca o rel_bd rel_ad
                  simp[not_rel_ab]
                  rw[insertStep]
                  simp[rel_ad]
                else
                  simp[rel_bd]
                  rw[insertStep]
                  simp[rel_ad]
                  have ih := @insertStep_comm A a b c o ds
                  exact ih

theorem ins_new_step (o : STO A) (ic_x : atHead nf (isConflict c x)) : insertNf c o nf x = [x]::nf := by
  match nf with
  | [] => rw[insertNf]
  | s::nf' => rw[atHead] at ic_x
              rw[insertNf]
              simp[ic_x]

theorem ins_new_step' (ic_a : isConflict c a s) : insertNf c o (s::nf) a = [a]::s::nf := by
  rw[ins_new_step]
  rw[atHead]
  exact ic_a

theorem ins_head (o : STO A)  (nc_as : ¬isConflict c a s) (ah : atHead nf (isConflict c a))
: insertNf c o (s::nf) a = (insertStep o s a)::nf := by
  match nf with
  | [] =>   rw[insertNf]
            simp[nc_as]
            simp[ah]
  | s'::nf'' =>
                rw[insertNf]
                simp[nc_as]
                simp[ah]

theorem ins_tail(o : STO A) (nc_as : ¬isConflict c a s) (ah : ¬atHead nf (isConflict c a))
: insertNf c o (s::nf) a = s::insertNf c o nf a := by
  match nf with
  | [] => rw[insertNf, insertNf]
          simp[nc_as]
          simp[ah]
          rw[insertNf]
  | s'::nf'' => rw[insertNf]
                simp[nc_as]
                simp[ah]

theorem ins_pres_not_atHead  (n_ah_b : ¬atHead nf (isConflict c b)) (nc : ¬c.rel a b)
: ¬atHead (insertNf c o nf a) (isConflict c b) := by
  match nf with
  | [] => rw[insertNf]
          rw[atHead]
          rw[isConflict]
          simp[nc]
          rw[←Bool.not_eq_true]
          rw[c.is_sym]
          exact nc
  | s::nf' =>
              simp[atHead] at n_ah_b
              rw[atHead.eq_def]
              rw[insertNf]
              if ah_snf : atHead (s::nf') (isConflict c a) then
                simp[atHead] at ah_snf
                simp[ah_snf]
                simp[isConflict]
                rw[←Bool.not_eq_true]
                rw[c.is_sym]
                exact nc
              else
                simp[atHead] at ah_snf
                simp[ah_snf]
                if ah : atHead nf' (isConflict c a) then
                  simp[ah]
                  rw[←Bool.not_eq_true] at ah_snf
                  rw[←Bool.not_eq_true] at n_ah_b
                  have pres_no_cnfl := insStep_pres_no_cnfl c o nc ah_snf n_ah_b
                  rw[←Bool.not_eq_true]
                  exact pres_no_cnfl
                else
                  simp[ah]
                  exact n_ah_b

theorem insertNf_comm (c : Conflict A) (o : STO A) (nf : List (List A) ) (nc : ¬c.rel a b) :
  insertNf c o (insertNf c o nf a) b = insertNf c o (insertNf c o nf b) a := by
    match nf with
    | [] => rw[insertNf, insertNf, insertNf]
            rw[isConflict]
            simp[nc]
            rw[c.is_sym]
            simp[nc, atHead]
            rw[insertNf]
            simp[atHead]
            rw[isConflict]
            simp[nc]
            exact insertStep_sngl_comm o
    | s::nf' =>
        match ic_a : isConflict c a s, ic_b : isConflict c b s with
        | false, false =>
            match ah_a : atHead nf' (isConflict c a), ah_b : atHead nf' (isConflict c b) with
            | false, false =>
                rw[←Bool.not_eq_true] at ic_a
                rw[←Bool.not_eq_true] at ic_b
                rw[←Bool.not_eq_true] at ah_a
                rw[←Bool.not_eq_true] at ah_b
                rw [ins_tail o ic_a ah_a]
                rw [ins_tail o ic_b (ins_pres_not_atHead ah_b nc)]
                rw [ins_tail o ic_b ah_b]
                rw [ins_tail o ic_a (ins_pres_not_atHead ah_a
                                        (by rw[c.is_sym] at nc; exact nc))]
                have ih := insertNf_comm c o nf' nc
                rw[ih]
            | false, true =>
                rw [ins_head o (by simp; exact ic_b) ah_b]
                rw[←Bool.not_eq_true] at ic_a
                rw[←Bool.not_eq_true] at ic_b
                rw[c.is_sym] at nc
                rw [ins_tail o
                    (insStep_pres_no_cnfl c o nc ic_b ic_a)
                    (by simp; assumption)]
                rw[←Bool.not_eq_true] at ah_a
                rw [ins_tail o ic_a ah_a]
                rw [ins_head o ic_b (insert_preserves_cnfl a ah_b ah_a)]
            | true, false =>
                rw[←Bool.not_eq_true] at ic_b
                rw [ins_head o (by simp; exact ic_a) ah_a]
                rw[←Bool.not_eq_true] at ic_a
                rw [ins_tail o
                    (insStep_pres_no_cnfl c o nc ic_a ic_b)
                    (by simp; assumption)]
                rw[←Bool.not_eq_true] at ah_b
                rw [ins_tail o ic_b ah_b]
                rw [ins_head o ic_a (insert_preserves_cnfl b ah_a ah_b)]
            | true, true =>
                rw [ins_head o (by simp; exact ic_a) ah_a]
                rw[←Bool.not_eq_true] at ic_a
                rw[←Bool.not_eq_true] at ic_b
                have lem1 : insertNf c o (s :: nf') b = insertStep o s b :: nf' :=
                  ins_head o ic_b ah_b
                rw [lem1]
                rw [ins_head o (insStep_pres_no_cnfl c o nc ic_a ic_b) ah_b]
                rw [ins_head o (insStep_pres_no_cnfl c o (by rw[c.is_sym] at nc; exact nc) ic_b ic_a) ah_a]
                rw[insertStep_comm c o s]

        | false, true =>
                          have nc_ab : ¬isConflict c a [b]:= by
                            rw[isConflict]
                            simp
                            rw[Bool.not_eq_true] at nc
                            exact nc
                          rw[←Bool.not_eq_true] at ic_a

                          rw[ins_new_step' ic_b]
                          rw[ins_tail o nc_ab (by rw[atHead]; simp[ic_a])]

                          if ah_nf : atHead nf' (isConflict c a) then

                              have ins_head1 := ins_head o ic_a ah_nf
                              have pres_cnfl : isConflict c b (insertStep o s a) := insertStep_preserves_cnfl a ic_b

                              rw[ins_head1]
                              rw[ins_new_step' pres_cnfl]
                          else
                              rw[ins_tail o ic_a ah_nf]
                              rw[ins_new_step']
                              exact ic_b
        | true, false =>
                          have nc_ba : ¬isConflict c b [a]:= by
                            rw[isConflict]
                            simp
                            rw[Bool.not_eq_true] at nc
                            rw[c.is_sym] at nc
                            exact nc

                          rw[←Bool.not_eq_true] at ic_b

                          rw[ins_new_step' ic_a]
                          rw[ins_tail o nc_ba (by rw[atHead]; simp[ic_b])]
                          if ah_nf : atHead nf' (isConflict c b) then
                              have ins_head1 := ins_head o ic_b ah_nf
                              have pres_cnfl : isConflict c a (insertStep o s b) := insertStep_preserves_cnfl b ic_a
                              rw[ins_head1]
                              rw[ins_new_step' pres_cnfl]
                          else
                            rw[ins_tail o ic_b ah_nf]
                            rw[ins_new_step']
                            exact ic_a
        | true, true => rw[ins_new_step' ic_a, ins_new_step' ic_b]
                        rw[ins_head o (by simp[isConflict];rw[c.is_sym] at nc; simp[nc])
                                     (by rw[atHead]; exact ic_b)]
                        rw[ins_head o (by simp[isConflict]; simp[nc])
                                     (by rw[atHead]; exact ic_a)]
                        rw[insertStep_sngl_comm o]


--asendada definitsioonides sym -> comm
theorem norm_comm (c : Conflict A) (o : STO A) (nf : List (List A))
  : ¬c.rel a b -> norm' c o nf [a,b] = norm' c o nf [b,a] := by
  intro nc
  rw[norm',norm', norm', norm', norm', norm']
  exact insertNf_comm c o nf nc
