def allFin {n} (p : Fin n → Bool) : Bool :=
  match n with
  | .zero => true
  | .succ n => p 0 && allFin (λ (x : Fin n) => p x.succ)


-- eksistents, mis leiab `x : Fin n`, nii et `p x` või
-- vastab `none`, kui ükski `x : Fin n` ei rahulda predikaati `p`.
def existsFin' {n} (p : Fin n → Bool) : Option (Fin n) :=
  match n with
  | .zero => .none
  | .succ _ =>
      if p 0 then
        .some 0
      else
        Option.map Fin.succ
                   (existsFin' (λ x => p x.succ))

#eval existsFin' (λ (x : Fin 10) => x.val - 3 = 7)
#eval existsFin' (λ (x : Fin 10) => x.val - 3 = 6)


-- eksistents, mis arvutab `Bool`
def existsFin {n} (p : Fin n → Bool) : Bool :=
  Option.isSome (existsFin' p)




-- allFin korrektsus
theorem allFin_iff {n} {p : Fin n → Bool}
                   : allFin p ↔ ∀ (x : Fin n), p x := by
  match n with
  | .zero => simp [allFin]
  | .succ n =>
      have ih := @allFin_iff n (λ (x : Fin n) => p x.succ)
      simp [allFin, ih]

      apply Iff.intro
      . intro ⟨p_0, p_n⟩ x
        exact Fin.cases p_0 p_n x

      . intro p_x
        apply And.intro (p_x 0)
        intro x
        exact p_x x.succ


-- existsFin korrektsus
theorem existsFin_iff {n} {p : Fin n → Bool}
                      : existsFin p ↔ ∃ (x : Fin n), p x := by
  match n with
  | .zero => simp [existsFin, existsFin']
  | .succ n =>
      simp [existsFin, existsFin']

      if h : p 0 then
        simp [h]
        exists 0
      else
        have ih := @existsFin_iff n (λ x => p x.succ)
        simp [existsFin] at ih
        simp [h, ih]
        apply Iff.intro
        . intro ⟨x, q⟩
          exists x.succ
        . intro ⟨x, q⟩

          have ⟨x', eq⟩ : ∃ (x' : Fin n), x'.succ = x := by
            have nz : ¬ x = 0 := by
              intro eq
              rw [eq] at q
              contradiction

            exists (Fin.pred x nz)
            apply Fin.succ_pred

          exists x'
          rw [eq]
          exact q


theorem allFin_false_iff_existsFin {n} {p : Fin n → Bool}
                                   : allFin p = false ↔ existsFin (not ∘ p) := by
  match n with
  | .zero =>
      simp [allFin, existsFin, existsFin']
  | .succ n =>
      simp [allFin, existsFin, existsFin']

      if pz : p 0 then
        simp [pz]
        have ih := @allFin_false_iff_existsFin n (p ∘ Fin.succ)
        simp [existsFin] at ih
        exact ih
      else
        simp [pz]

#print axioms allFin_false_iff_existsFin


theorem fin_not_forall_iff_exists_not {n} {p : Fin n → Bool}
                                      : ¬ (∀ x, p x) ↔ ∃ x, (not ∘ p) x := by
  rw [←allFin_iff]
  rw [Bool.not_eq_true]
  rw [allFin_false_iff_existsFin]
  rw [existsFin_iff]

#print axioms fin_not_forall_iff_exists_not
