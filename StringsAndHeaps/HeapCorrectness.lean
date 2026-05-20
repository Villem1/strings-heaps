import StringsAndHeaps.Heap
import StringsAndHeaps.HeapNorm
import StringsAndHeaps.HeapIsomorphism

--theorem emb_norm_teq (c : Conflict A) (o : STO A) : ∀ u : List A, u ~[c]~ emb (norm c o u)

theorem heap_eq (o : STO A)
      : ∀ h : LabeledHeap n A c, AreIsomorphic h (normToHeap c o (heapToNorm_is_nf h)) := by
  intro lh
  let nth := normToHeap c o (heapToNorm_is_nf lh)
  --rw[normToHeap]
  rw[AreIsomorphic]

  sorry

-- theorem orderedMins_eq (o :STO A) (lh : LabeledHeap n A c) (lh' : LabeledHeap n' A c)
--         (iso : AreIsomorphic lh lh') (mins : List A) (mins' : List A)
--         (sub : mins ⊆ (minPcs n lh.po).map fun x => lh.epsilon x)
--         (sub' : mins' ⊆ (minPcs n' lh'.po).map fun x => lh'.epsilon x)
--         (s : List A)
--         : orderedMins o mins s = orderedMins o mins' s := by
--     have ⟨f, ⟨eps_eq, ⟨po_rel_eq, ⟨f', inv⟩⟩⟩⟩ := iso
--     match mins, mins' with
--     | [], [] => rfl
--     | [], m'::ms' => sorry
--     | m::ms, [] => sorry
--     | m::ms, m'::ms' =>
--         rw[orderedMins, orderedMins]
--         simp at sub sub'
--         have ih := orderedMins_eq o lh lh' iso ms ms' sub.right sub'.right (insertStep o s m)
--         have eq : insertStep o s m = insertStep o s m' := by
--             sorry
--         rw[←eq]
--         exact ih


theorem iso_eps_perm (lh : LabeledHeap n A c) (lh' : LabeledHeap n' A c)
        (iso : AreIsomorphic lh lh')
        : let eps := (minPcs n lh.po).map fun x => lh.epsilon x
          let eps' := (minPcs n' lh'.po).map fun x => lh'.epsilon x
          eps.Perm eps' := by

    intro eps eps'
    have ⟨f, ⟨eps_eq, ⟨po_rel_eq, ⟨f', inv⟩⟩⟩⟩ := iso
    rw[AreInverse] at inv

    let mins := minPcs n lh.po
    let mins' := minPcs n' lh'.po
    sorry

def reduce (f : Fin (m'.succ) → Fin (k'.succ)) (hinj : IsInjective f) : Fin m' → Fin k' := by
  intro i
  let y₀ := f 0
  let j := f (Fin.succ i)
  if h : j.val < y₀.val then
    exact ⟨j.val, by omega⟩
  else
    let h_ne : j ≠ y₀ := fun eq => by
      have : Fin.succ i = 0 := hinj eq
      exact Fin.succ_ne_zero i this
    exact ⟨j.val - 1, by omega⟩


theorem fin_inj_le {m k : Nat} (f : Fin m → Fin k)
    (hinj : Function.Injective f) : m ≤ k := by
  -- idea: count elements
  -- construct embedding into Fin k, hence size bound
  match k, m with
  | 0, 0 => exact Nat.zero_le 0
  | 0, m' + 1 =>
    exact Fin.elim0 (f 0)
  | k' + 1, 0 =>
    rw[←Nat.succ_eq_add_one]
    exact Nat.zero_le k'.succ
  | k' + 1, m' + 1 =>
    -- Recursively reduce by removing f(0) from codomain and 0 from domain
    let y₀ := f 0

    let f' : Fin m' → Fin k' := fun i =>

      let j := f (Fin.succ i)
      if h : j.val < y₀.val then
        ⟨j.val, by omega⟩
      else
        let h_ne : j ≠ y₀ := fun eq => by
          have : Fin.succ i = 0 := hinj eq
          exact Fin.succ_ne_zero i this
        ⟨j.val - 1, by omega⟩

    have hinj' : Function.Injective f' := fun a b hab => by
      simp[f'] at hab
      let ja := f (Fin.succ a)
      let jb := f (Fin.succ b)
      have key : ja = jb := by
        simp[ja, jb]
        have : f' a = f' b := hab
        sorry
      have eq_succ : Fin.succ a = Fin.succ b := hinj key
      --have succ_inj : a.succ = b.succ → a = b := Nat.succ_inj.mp eq_succ
      have eq_vals_succ : a.val.succ = b.val.succ := Fin.ext_iff.mp eq_succ
      have nat_eq := Nat.succ_inj.mp eq_vals_succ
      apply Fin.eq_of_val_eq
      exact nat_eq

    have asfsaf := fin_inj_le f' hinj'
    exact Nat.succ_le_succ (fin_inj_le f' hinj')

  #print axioms fin_inj_le


theorem fin_inj_impossible_of_larger  (h : k < m) (f : Fin m → Fin k)
    (hinj : Function.Injective f) : False := by
  match k, m with
  | 0, 0 => contradiction
  | 0, m' + 1 =>
    simp[Function.Injective] at hinj
    have x : Fin (m' + 1) := 0
    have y : Fin 0 := f x
    exact Fin.elim0 y
  | k' + 1, 0 => omega --contradiction
  | k' + 1, m' + 1 =>
    if h_m' : k' + 1 = m' then
      subst h_m'
      unfold Function.Injective at hinj

      sorry
    else
      simp[Function.Injective] at hinj
      have h' : k' + 1 < m' := by omega
      let f' : Fin (m') → Fin (k' + 1) := fun i =>
        if h : i.val < m' then
          f ⟨i.val, Nat.lt_trans h (Nat.lt_succ_self m')⟩
        else
          ⟨0, Nat.zero_lt_succ k'⟩
      have hinj' : Function.Injective f' := by
        intro a b f'_eq
        simp[f'] at f'_eq
        have hinj_ab := hinj f'_eq
        simp at hinj_ab
        have fin_eq := Fin.eq_of_val_eq hinj_ab
        exact fin_eq
      exact fin_inj_impossible_of_larger h' f' hinj'

#print axioms fin_inj_impossible_of_larger

theorem iso_size_eq (lh : LabeledHeap n A c) (lh' : LabeledHeap n' A c)
            (iso : AreIsomorphic lh lh')
            : n = n' := by
     rw[AreIsomorphic] at iso
     have ⟨f, ⟨eps_eq, ⟨po_rel_eq, ⟨f', inv⟩⟩⟩⟩ := iso
     rw[AreInverse] at inv
     have inj_f : Function.Injective f := fun a b hab => by
       rw [← inv.left a, ← inv.left b, hab]
     have inj_f' : Function.Injective f' := fun a b hab => by
       rw [← inv.right a, ← inv.right b, hab]
     match Nat.lt_trichotomy n n' with
     | Or.inl h_lt =>
         exfalso
         exact fin_inj_impossible_of_larger h_lt f' inj_f'
     | Or.inr (Or.inl h_eq) =>
         exact h_eq
     | Or.inr (Or.inr h_gt) =>
         exfalso
         exact fin_inj_impossible_of_larger h_gt f inj_f

#print axioms iso_size_eq


theorem orderedMins_perm_eq (c : Conflict A) (o : STO A) (s : List A)
                (p : mins.Perm mins')
                : orderedMins o mins s = orderedMins o mins' s := by
  revert s
  induction p with
  | nil => intro s; rfl
  | cons a p' ih =>
    intro s
    simp only [orderedMins]
    exact ih (insertStep o s a)
  | swap a b l =>
    intro s
    simp only [orderedMins]
    have swap_comm := @insertStep_comm A a b c o s
    rw [swap_comm]
  | trans p1 p2 ih1 ih2 =>
    intro s
    exact (ih1 s).trans (ih2 s)

#print axioms orderedMins_perm_eq

theorem minsToStep_perm_eq (c : Conflict A) (o : STO A) (p : mins.Perm mins') : minsToStep o mins = minsToStep o mins' := by
  rw [minsToStep, minsToStep]
  exact orderedMins_perm_eq c o [] p

theorem minsToStep_eq (o : STO A) (lh : LabeledHeap n A c) (lh' : LabeledHeap n' A c)
            (iso : AreIsomorphic lh lh')
            : let eps := (minPcs n lh.po).map fun x => lh.epsilon x
              let eps' := (minPcs n' lh'.po).map fun x => lh'.epsilon x
            minsToStep o eps = minsToStep o eps' := by
    intro eps eps'
    have perm := iso_eps_perm lh lh' iso
    have perm_eq := minsToStep_perm_eq c o perm
    simp[eps, eps']
    exact perm_eq


theorem iso_exclMins (lh : LabeledHeap n A c) (lh' : LabeledHeap n' A c) (iso : AreIsomorphic lh lh')
      : AreIsomorphic (labeledHeapExclMins lh) (labeledHeapExclMins lh') := by
  rw[AreIsomorphic] at *


  have ⟨f, ⟨eps_eq, ⟨po_rel_eq, ⟨f', inv⟩⟩⟩⟩ := iso
  simp[labeledHeapExclMins, poExclMins, relExclMins]
  let mins := minPcs n lh.po
  let mins' := minPcs n' lh'.po

  let f_exclMins : Fin (n - mins.length) → Fin (n' - mins'.length) := by
    intro i'
    let i := shiftUp mins i'
    let j := f i
    have j_ni_mins' : ¬ j ∈ mins' := sorry
    have mins'_incr := minPcs_incr lh'.po
    have surj := shiftUp_almost_surj mins'_incr j_ni_mins'
    --have ⟨j', shift_j⟩ := surj
    --Tactic `cases` failed with a nested error
    sorry
  exists f_exclMins
  sorry

theorem heap_soundness' (o : STO A) (lh : LabeledHeap n A c) (lh' : LabeledHeap n' A c)
    (iso : AreIsomorphic lh lh') (nf : List (List A))
    : heapToNorm' o lh nf = heapToNorm' o lh' nf := by
    have ⟨f, ⟨eps_eq, ⟨po_rel_eq, ⟨f', are_inverse⟩⟩⟩⟩ := iso
    have eq := iso_size_eq lh lh' iso
    if h_mins : (minPcs n lh.po) = [] then
        if h_mins' : (minPcs n' lh'.po) = [] then
            rw[heapToNorm']
            simp[h_mins]
            rw[heapToNorm']
            simp[h_mins']
        else
            simp[List.ne_nil_iff_exists_cons] at h_mins'
            have ⟨a,b,c⟩ := h_mins'
            have n_gt_zero : n' > 0 := Fin.pos a
            have h_len := (minPcs_len lh.po).mp
            simp[h_mins] at h_len
            rw[eq] at h_len
            rw[h_len] at n_gt_zero
            contradiction
    else
        if h_mins' : (minPcs n' lh'.po) = [] then
            simp[List.ne_nil_iff_exists_cons] at h_mins
            have ⟨a,b,c⟩ := h_mins
            have n_gt_zero : n > 0 := Fin.pos a
            have h_len := (minPcs_len lh'.po).mp
            simp[h_mins'] at h_len
            rw[eq, h_len] at n_gt_zero
            contradiction
        else
            let lhExclMins := labeledHeapExclMins lh
            have decr : n - (minPcs n lh.po).length < n := by
                simp[List.ne_nil_iff_exists_cons] at h_mins
                have ⟨a,b,c⟩ := h_mins
                simp[c]
                have n_gt_zero : n > 0 := Fin.pos a
                omega
            let lh'ExclMins := labeledHeapExclMins lh'
            let step := minsToStep o ((minPcs n lh.po).map fun x => lh.epsilon x)
            let step' := minsToStep o ((minPcs n' lh'.po).map fun x => lh'.epsilon x)
            have iso' := iso_exclMins lh lh' iso
            have ih := heap_soundness' o lhExclMins lh'ExclMins iso' (step::nf)
            simp[lhExclMins, lh'ExclMins, step] at ih
            have step_eq := minsToStep_eq o lh lh' iso
            rw[heapToNorm']
            simp[h_mins]
            --h is needed, because rw[heapToNorm'] directly on goal rewrites a wrong occurrence
            have h : heapToNorm' o lh' nf = heapToNorm' o (labeledHeapExclMins lh') (minsToStep o (List.map (fun x => lh'.epsilon x) (minPcs n' lh'.po)) :: nf) := by
                rw[heapToNorm']
                simp[h_mins']
            rw[h]
            rw[step_eq] at ih
            rw[step_eq]
            exact ih

#print axioms heap_soundness'

theorem heap_soundness (o : STO A) (lh : LabeledHeap n A c) (lh' : LabeledHeap n' A c)
    (iso : AreIsomorphic lh lh')
    : heapToNorm o lh = heapToNorm o lh' := by
    rw[heapToNorm, heapToNorm]
    exact heap_soundness' o lh lh' iso []

theorem heap_completeness (c : Conflict A) (o : STO A)
    (lh : LabeledHeap n A c) (lh' : LabeledHeap n' A c)
    (p : heapToNorm o lh = heapToNorm o lh') : AreIsomorphic lh lh' := by
    have heap_eq_lh := heap_eq o lh
    have heap_eq_lh' := heap_eq o lh'
    have is_nf := @heapToNorm_is_nf n A c o lh
    have is_nf' := @heapToNorm_is_nf n' A c o lh'
    --ei saa otse võrdust ümber kirjutada: motive is not type correct
    /-
    has type
    NormForm c o (heapToNorm o lh)
    but is expected to have type
    NormForm c o _a
    -/
    --have cong := congrArg (norm_to_heap c o)
    --rw[p] at heap_eq_lh
    have iso : AreIsomorphic (normToHeap c o (heapToNorm_is_nf lh)) (normToHeap c o (heapToNorm_is_nf lh')) := by

        sorry
    have trans := iso_trans heap_eq_lh iso
    have sym := iso_sym heap_eq_lh'
    exact iso_trans trans sym
