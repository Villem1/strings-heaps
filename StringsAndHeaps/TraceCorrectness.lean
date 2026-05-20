import StringsAndHeaps.TraceNorm
import StringsAndHeaps.NormalForm
import StringsAndHeaps.TraceNormProperties
import StringsAndHeaps.TraceEquivalence

theorem emb_step : emb (s :: nf) = emb nf ++ s.reverse := by
  unfold emb
  rw [List.flatten]
  rw [←List.reverse_append]
  rfl

theorem teq_insertStep (o : STO A)(s : List A)(a : A)
        : noConflict c a s -> (insertStep o s a) ~[c]~ (a :: s) := by
  intro nc
  match s with
  | [] => rw[insertStep]
          exact .equal rfl
  | a'::as => rw[insertStep]
              if irel : o.rel a a' then
                simp[irel]
                exact .equal rfl
              else
                simp[irel]
                have nc_tail := noConflict_tail nc
                have p : (insertStep o as a) ~[c]~ (a :: as) := teq_insertStep o as a nc_tail
                have q := equiv_w_prefix [a'] p
                have nc_head :=  noConflict_head nc
                rw [c.is_sym] at nc_head
                have r :=  TEq.swap [] a' a as rfl nc_head rfl
                exact .trans q r


theorem teq_nc_concat (s : List A) (a : A)
    : noConflict c a s -> ([a] ++ s) ~[c]~ s ++ [a] := by
  intro nc
  match s with
  | [] => simp
          exact .equal rfl
  | a'::s' =>
      have ih := teq_nc_concat s' a (noConflict_tail nc)
      have nc_head :=  noConflict_head nc
      have swap := TEq.swap [] a a' s' rfl  nc_head rfl
      apply TEq.trans swap
      apply equiv_w_prefix [a']
      exact ih

theorem emb_concat_eq_insertNf (c : Conflict A) (o : STO A)
                               (nf : List (List A))(a : A)
                               : (emb (insertNf c o nf a)) ~[c]~ (emb nf ++ [a]) := by
  match nf with
  | [] => rw[insertNf]
          rw[emb, emb]
          exact .equal rfl
  | s :: nf' =>
      unfold insertNf
      if ic : isConflict c a s then
        simp [ic]
        -- Siin emb_step annab ehk arusaadavama tulemuse, kui lihtsalt simp [emb]
        simp [emb_step]
        exact .equal rfl
      else
        if ic' : atHead nf' (isConflict c a) then
          simp [ic, ic']
          rw [Bool.not_eq_true] at ic
          have nc := not_isConflict_noConflict ic
          calc emb (insertStep o s a :: nf')
          _ ~[c]~ emb nf' ++ (insertStep o s a).reverse := by apply TEq.equal emb_step
          _ ~[c]~ emb nf' ++ (a :: s).reverse := by apply equiv_w_prefix (emb nf')
                                                    apply teq_reverse
                                                    -- Kasuta `teq_reverse` ja`teq_insertStep` lemmat
                                                    exact teq_insertStep o s a nc
          _ ~[c]~ emb nf' ++ (s.reverse ++ [a]) := equiv_w_prefix (emb nf') (TEq.equal (by simp))
          _ ~[c]~ emb (s :: nf') ++ [a] := by apply TEq.equal
                                              rw [←List.append_assoc]
                                              rw [emb_step]
        else
          simp [ic, ic']

          simp at ic
          have nc := not_isConflict_noConflict ic
          have nc_rev  := noConflict_rev nc
          have ih := emb_concat_eq_insertNf c o nf' a

          calc emb (s :: insertNf c o nf' a)
            _ ~[c]~ emb (insertNf c o nf' a) ++ s.reverse := by apply TEq.equal emb_step
            _ ~[c]~ emb nf' ++ [a] ++ s.reverse   := equiv_w_suffix ih s.reverse
            _ ~[c]~ emb nf' ++ ([a] ++ s.reverse) := by apply TEq.equal
                                                        apply List.append_assoc
            _ ~[c]~ emb nf' ++ (s.reverse ++ [a]) := equiv_w_prefix (emb nf') (teq_nc_concat s.reverse a nc_rev)
            _ ~[c]~ emb (s :: nf') ++ [a] := by apply TEq.equal
                                                rw[←List.append_assoc]
                                                rw[emb_step]

theorem emb_norm'_teq (c : Conflict A) (o : STO A) (nf : List (List A))
  : ∀ u : List A, ((emb nf)++u) ~[c]~ emb (norm' c o nf u) := by
  intro u
  match u with
  | [] => rw[norm', emb]
          rw[List.append_nil]
          exact TEq.equal rfl
  | a::as =>
              have ih := emb_norm'_teq c o (insertNf c o nf a) as
              rw[norm']
              have p := emb_concat_eq_insertNf c o nf a
              have q := teq_sym  p
              have q_suf := equiv_w_suffix q as
              have r := TEq.trans q_suf ih
              simp at r
              exact r

-- Iga sõna `u` jaoks leidub ekvivalentne normaalkuju.
theorem emb_norm_teq (c : Conflict A) (o : STO A) : ∀ u : List A, u ~[c]~ emb (norm c o u) := by
  intro u
  rw[norm]
  exact (emb_norm'_teq c o [] u)



-- Nüüd tahame öelda, et konfliktiseose põhjal defineeritud normaalkujud
-- ja normaliseerimisalgoritm on "ühel arvamusel" konfliktiseose põhjal
-- defineeritud ekvivalentsiseosega.
--
-- Mõtleme, et sõnad on viis, kuidas midagi kirja panna ning normaalkujud
-- on nende sõnade tähendus. Mitmel sõnal võib olla sama tähendus.
--
-- Kui A ja B ei ole konfliktis, siis AAB ja BAA on erinevad viisid, kuidas
-- sama asja kirja panna. Kui mõtleme normaalkujudest kui sõnade tähendusest,
-- siis AAB ja BAA tähendavad sama asja lihtsalt seetõttu, et neil on sama
-- normaalkuju: [A,B][A]

-- Meil on vaja öelda kahte asja:
-- 1) kõik vajalik on ekvivalentsiseoses olemas (midagi ei ole puudu)
-- 2) kõik, mis on ekvivalentsiseoses, on vajalik (ei ole midagi ülearust)


-- Omadust (1) võib nimetada täielikkuseks: ekvivalentsiseos sõnadel on
-- täielik sõnade tähenduse (ehk normaalkujude) suhtes.
-- Teisisõnu, kui kahel sõnal on sama tähendus (ehk sama normaalkuju),
-- siis ekvivalentsiseos peab need kaks sõna siduma.
--
-- Täielikkus selles mõttes, kõik sõnapaarid, mis peavad olema
-- ekvivalentsed, seda ka on.
--
theorem soundness (p : norm c o u = norm c o v) : u ~[c]~ v := by
  calc u
    _ ~[c]~ emb (norm c o u) :=  by apply emb_norm_teq
    _ ~[c]~ emb (norm c o v) :=  by rw[p]
                                    exact .equal rfl
    _ ~[c]~ v                :=  by apply teq_sym
                                    apply emb_norm_teq
--
#print axioms soundness
-- Ainult täielikkusest ei piisa, kuna see oleks rahuldatud ka
-- seose puhul, kus kõik sõnad on ekvivalentsed: `∀ u v, u ~[c]~ v`.
--
-- Omadus (2) ütleb, et ekvivalentsiseoses ei ole midagi ülearust.
-- (Võib ka mõelda, et ekvivalentsiseos ei "valeta".)
--
-- Seda omadust võib nimetada korrektsuseks. Ekvivalentsiseos on
-- korrektne sõnade tähenduse suhtes: kui kaks sõna on seoses, siis on
-- neil sama tähendus (normaalkuju).
--
-- Korrektsusest üksi ka ei piisa, kuna see tingimus oleks täidetud
-- näiteks ka juhul, kus `u ~[c]~ v  ↔  u = v` ehk iga sõna on
-- ekvivalentne ainult iseendaga.
--

theorem concat_eq_norm (c : Conflict A) (o : STO A) (nf : List (List A)) (u: List A) (v : List A)
  : norm' c o nf (u ++ v) = norm' c o (norm' c o nf u) v := by
  match u with
  | [] => rw[norm', List.nil_append]
  | a::as =>
              have ih := concat_eq_norm c o (insertNf c o nf a) as v
              rw[List.cons_append]
              rw[norm', ih, norm']

theorem completeness (o : STO A) (t : u ~[c]~ v) : norm c o u = norm c o v := by
  induction t with
  | equal p => rw[p]
  | trans p q hp hq => rw[hp,hq]
  | swap s a b t u_eq nc v_eq =>
      rw[u_eq, ←v_eq]
      rw[norm, norm]
      calc norm' c o [] (s ++ a :: b :: t)
      _ = norm' c o (norm' c o [] s) (a::b::t) := concat_eq_norm c o [] s (a::b::t)
      _ = norm' c o (norm' c o  (norm' c o [] s) [a,b]) t := concat_eq_norm c o (norm' c o [] s) (a::[b]) t
      _ = norm' c o (norm' c o  (norm' c o [] s) [b,a]) t := by
                                                             simp at nc
                                                             rw[norm_comm c o (norm' c o [] s) (by simp ; exact nc) ]
      _ = norm' c o (norm' c o [] s) (b::a::t) := by
                                                  rw[← concat_eq_norm]
                                                  simp
      _ = norm' c o [] (s ++ b :: a :: t) :=  by rw[← concat_eq_norm]

#print axioms soundness

def equivalent {c : Conflict A}{o : STO A} (u v : List A) : Decidable (u ~[c]~ v) := by
  -- Tahame kontrollida, kas u ja v normaalkujud on võrdsed, mis on tüüpi List (List A).
  --
  -- Kui on teada, kuidas tüübi `A` elementide võrdsust otsustada, siis Lean tuletab
  -- sellest viisi, kuidas `List A` elementide võrdsust otsustada.
  --
  -- Selleks, et informeerida Leani, kuidas `A` elementide võrdsust otsustada,
  -- toome `STO A` struktuurist tuleneva võrdsuse otsustaja siin (vihjena) skoopi.
  let inst : DecidableEq A := o.decEq
  if p : norm c o u = norm c o v then
    have q := soundness p
    apply isTrue
    exact q
  else
    apply isFalse
    intro h
    have q := completeness o h
    contradiction

#print axioms equivalent

theorem stability_step {A c o} {s : List A} {nf : List (List A)}
                       (isNf : NormForm c o (s :: nf))
                       : norm' c o nf s.reverse = s :: nf := by
  cases isNf with
  | extend isNf isSt ah =>
      match isSt with
      | .snglOk a => simp at ah
                     simp [norm']
                     rw [ins_new_step o ah]

      | .extendOk isSt nc o_ab =>
          rw [List.reverse_cons]
          rw [concat_eq_norm]

          rw [List.all_cons, Bool.and_eq_true] at ah
          have ⟨ah_a, ah'⟩ := ah
          have ih := stability_step (.extend isNf isSt ah')
          rw [ih]

          rw [norm', norm']
          have nic := noConflict_not_isConflict nc
          rw [Bool.eq_false_iff] at nic
          rw [ins_head o nic ah_a]

          simp [insertStep, o_ab]

theorem stability {A c o} {nf : List (List A)} (isNf : NormForm c o nf)
                  : nf = norm c o (emb nf)  := by
  match isNf with
  | .empty =>
      simp [emb, norm, norm']

  | .extend (nf := nf') (s := s) isNf' isSt ah =>
      have ih := stability isNf'
      calc s :: nf'
        _= norm' c o nf' s.reverse                      := Eq.symm (stability_step (.extend isNf' isSt ah))
        _= norm' c o (norm c o (emb nf')) s.reverse     := by rw [←stability isNf']
        _= norm' c o (norm' c o [] (emb nf')) s.reverse := rfl
        _= norm' c o [] (emb nf' ++ s.reverse)          := Eq.symm (concat_eq_norm c o [] (emb nf') s.reverse)
        _= norm' c o [] (emb (s :: nf'))                := by rw [emb_step]
        _= norm c o (emb (s :: nf'))                    := rfl


theorem nf_uniqueness {A c o} {nf nf' : List (List A)}
                      {isNf : NormForm c o nf} {isNf' : NormForm c o nf'}
                      (eqv : emb nf ~[c]~ emb nf')
                      : nf = nf' := by
  calc nf
    _= norm c o (emb nf)  := stability isNf
    _= norm c o (emb nf') := completeness o eqv
    _= nf'                := Eq.symm (stability isNf')
