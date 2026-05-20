import StringsAndHeaps.Heap
import StringsAndHeaps.TraceNorm
import StringsAndHeaps.NormalForm
import StringsAndHeaps.TraceNormProperties
import StringsAndHeaps.HeapPositions
import StringsAndHeaps.FinQuantifiers
import StringsAndHeaps.Utils

def orderedMins (o : STO A) (mins : List A) (ordered : List A) : List A :=
  match mins with
  | [] => ordered
  | a::mins' => orderedMins o mins' (insertStep o ordered a)

def minsToStep (o : STO A) (mins : List A) : List A :=
  orderedMins o mins []

theorem orderedMins_mem_base (o : STO A) (mins : List A) (s : List A) : s ⊆ orderedMins o mins s := by
  intro x hx
  match mins with
  | [] => simp [orderedMins]; exact hx
  | a :: mins' =>
    simp [orderedMins]
    exact orderedMins_mem_base o mins' (insertStep o s a) (mem_insertStep_mem o a x s hx)

theorem orderedMins_mem_list (o : STO A) (mins : List A) (s : List A) : mins ⊆ orderedMins o mins s := by
  match mins with
  | [] => simp [orderedMins]
  | a :: mins' =>
    simp [orderedMins]
    apply And.intro
    .
      have insertStep_mem_a : a ∈ insertStep o s a := insertStep_mem o s a
      apply orderedMins_mem_base
      exact insertStep_mem_a
    .
      have ih := orderedMins_mem_list o mins' (insertStep o s a)
      exact ih

theorem subset_minsToStep (o : STO A) (mins : List A) : mins ⊆ minsToStep o mins := by
  rw [minsToStep]
  exact orderedMins_mem_list o mins []

theorem minsToStep_pres_confl (c : Conflict A) (o : STO A) (a : A) (mins : List A)
  : isConflict c a mins = true → isConflict c a (minsToStep o mins) := by
    intro confl
    simp[isConflict]
    simp[isConflict] at confl
    have ⟨x, hx⟩ := confl
    have mins_subset := subset_minsToStep o mins
    have minsToStep_mem : x ∈ minsToStep o mins := mins_subset hx.left
    exists x
    simp[minsToStep_mem, hx]


theorem orderedMins_pres_atHead (c : Conflict A) (o : STO A) (mins : List A) (s : List A) (xs : List (List A))
  (h_s : s.all fun a => atHead xs (isConflict c a))
  (h_mins : mins.all fun a => atHead xs (isConflict c a))
  : (orderedMins o mins s).all fun a => atHead xs (isConflict c a) := by
  match mins with
  | [] =>
    simp [orderedMins]
    simp at h_s
    exact h_s
  | min::mins' =>
    simp [orderedMins]
    simp [List.all_cons] at h_mins
    have h_insert : (insertStep o s min).all fun a => atHead xs (isConflict c a)
      := insertStep_preserves_atHead o h_mins.left h_s
    have ih := orderedMins_pres_atHead c o mins' (insertStep o s min) xs h_insert (by simp; exact h_mins.right)
    simp at ih
    exact ih


theorem minsToStep_pres_atHead (c : Conflict A) (o : STO A) (mins : List A) (xs : List (List A))
  (ah : mins.all fun a => atHead xs (isConflict c a))
  : (minsToStep o mins).all fun a => atHead xs (isConflict c a) := by
  rw [minsToStep]
  exact orderedMins_pres_atHead c o mins [] xs (by simp) ah


def relExclMins {n}
                (rel : Rel (Fin n))
                (ms : List (Fin n))
                : Rel (Fin (n - ms.length)) := λ a b =>
  rel (shiftUp ms a) (shiftUp ms b)


theorem relExclMins_refl {n} {rel : Rel (Fin n)} {ms : List (Fin n)}
                         (is_refl : IsReflexive rel)
                         : IsReflexive (relExclMins rel ms) := by
  intro a
  rw [relExclMins]
  apply is_refl

theorem relExclMins_antisym {n} {rel : Rel (Fin n)} {ms : List (Fin n)}
                            (is_antisym : IsAntisym rel)
                            : IsAntisym (relExclMins rel ms) := by

  intro a b
  intro rel_ab rel_ba
  rw[relExclMins] at rel_ab rel_ba
  rw[IsAntisym] at is_antisym
  have eq := is_antisym rel_ab rel_ba
  have shiftUp_inj : IsInjective (shiftUp ms) := IsInjective_shiftUp ms
  rw[IsInjective] at shiftUp_inj
  apply shiftUp_inj
  exact eq


theorem relExclMins_trans {n} {rel : Rel (Fin n)} {ms : List (Fin n)}
                          (is_trans : IsTransitive rel)
                          : IsTransitive (relExclMins rel ms) := by
  exact is_trans


def poExclMins (po : PartialOrder (Fin n)) (mins : List (Fin n)) : PartialOrder (Fin (n - mins.length)) :=
  PartialOrder.mk (relExclMins po.rel mins)
      (po.rfl)
      (relExclMins_antisym po.antisym)
      (relExclMins_trans (@po.trns))

def epsExclMins (eps : Fin n → A) (mins : List (Fin n))
  : Fin (n - mins.length) → A := by
    intro i'
    exact eps (shiftUp mins i')

theorem cnfl_impl_compExclMins(lh : LabeledHeap n A c) (mins : List (Fin n))
  : let po := poExclMins lh.po mins
  ∀ (i' j' : Fin (n - mins.length)),
  c.rel (epsExclMins lh.epsilon mins i') (epsExclMins lh.epsilon mins j') = true
  → po.rel i' j' = true ∨ po.rel j' i' = true := by
    intro po i' j' c_rel
    rw[epsExclMins] at c_rel
    let i := shiftUp mins i'
    let j := shiftUp mins j'
    have lh_po_rel_disj := lh.cnfl_impl_comp i j c_rel
    simp[po, poExclMins, relExclMins]
    if lh_po_rel_ij : lh.po.rel i j = true then
      rw[lh_po_rel_ij]
      exact Or.inl rfl
    else
      simp[lh_po_rel_ij] at lh_po_rel_disj
      rw[lh_po_rel_disj]
      exact Or.inr rfl

theorem cvr_impl_cnflExclMins(lh : LabeledHeap n A c)
  : let mins := minPcs n lh.po
    let po := poExclMins lh.po mins
    let eps := epsExclMins lh.epsilon mins
    ∀ (i' j' : Fin (n - mins.length)),
    po.rel i' j' = true →
    (∀ (d' : Fin (n - mins.length)), po.rel i' d' = true ∧ po.rel d' j' = true → d' = i' ∨ d' = j') →
    c.rel (eps i') (eps j') = true := by
  intro mins po eps i' j' po_rel cvr
  have incr := minPcs_incr lh.po
  simp[eps, epsExclMins]
  let i := shiftUp mins i'
  let j := shiftUp mins j'
  have lh_cvr := lh.covers_impl_cnfl i j
  simp[po, relExclMins, poExclMins] at po_rel
  simp[i, j, po_rel] at lh_cvr
  apply lh_cvr
  intro d lh_po_rel_d_i lh_po_rel_d_j
  simp[po, poExclMins, relExclMins] at cvr
  if h_d : d ∈ mins then
    simp[mins, minPcs, isMin] at h_d
    have h_d_all := allFin_iff.mp h_d
    have i'_disj := h_d_all (shiftUp mins i')
    simp[lh_po_rel_d_i] at i'_disj
    simp[i'_disj]
  else
    have ⟨d', h_d⟩ := shiftUp_almost_surj incr h_d
    have cvr_d' := cvr d'
    rw[h_d] at cvr_d'
    simp[lh_po_rel_d_i, lh_po_rel_d_j] at cvr_d'
    cases cvr_d' with
    | inl shiftDown_i' =>
      have shiftUp_eq : shiftUp mins d' = shiftUp mins i' := by rw[shiftDown_i']
      rw[h_d] at shiftUp_eq
      exact Or.inl shiftUp_eq
    | inr shiftDown_j' =>
      have shiftUp_eq : shiftUp mins d' = shiftUp mins j' := by rw[shiftDown_j']
      rw[h_d] at shiftUp_eq
      exact Or.inr shiftUp_eq

#check congrArg

-- lisada mins argumendiks
def labeledHeapExclMins (lh : LabeledHeap n A c)
    : let mins := minPcs n lh.po
      LabeledHeap (n - mins.length) A c := by
      intro mins
      let po  := poExclMins lh.po mins
      have lhExclMins : LabeledHeap (n - mins.length) A c := LabeledHeap.mk po
        (epsExclMins lh.epsilon mins)
        (cnfl_impl_compExclMins lh mins)
        (cvr_impl_cnflExclMins lh)
      exact lhExclMins

def heapToNorm' (o :STO A) (lh : LabeledHeap n A c) (nf : List (List A)) : List (List A) :=
  if h : (minPcs n lh.po) = [] then
    nf
  else
    have n_decr : n - (minPcs n lh.po).length < n :=  by
      simp[List.ne_nil_iff_exists_cons] at h
      have ⟨a,b,c⟩ := h
      simp[c]
      have n_gt_zero : n > 0 := Fin.pos a
      omega
    let step := minsToStep o ((minPcs n lh.po).map fun x => lh.epsilon x)
    let lh' := labeledHeapExclMins lh
    heapToNorm' o lh' (step::nf)

#print axioms heapToNorm'
#check Classical.not_forall

def heapToNorm (o :STO A) (lh : LabeledHeap n A c) : List (List A) :=
  heapToNorm' o lh []


theorem orderedMins_preserves_Step {s : List A} (c : Conflict A) (o : STO A) (mins : List A)  (step : Step c o s)
  (nc_mins : mins.Pairwise fun x y => !c.rel x y)
  (nc_mins_s : mins.all fun x => noConflict c x s) : Step c o (orderedMins o mins s) := by
  match mins with
  | [] =>
    rw[orderedMins]
    exact step
  | min::mins' =>
    have nc_mins' := insertStep_conflict_list c o s min mins' nc_mins nc_mins_s
    simp at nc_mins
    simp  [List.all_cons] at nc_mins_s
    have step' : Step c o (insertStep o s min) := insertStep_is_ok min step nc_mins_s.left
    have ih := orderedMins_preserves_Step c o mins' step' (by simp; exact nc_mins.right) nc_mins'
    rw[orderedMins]
    exact ih

theorem minsToStep_is_step (c : Conflict A) (o : STO A) (a : A) (uo : List A) (nc_uo : (a::uo).Pairwise fun x y => !c.rel x y)
    : Step c o (minsToStep o (a::uo)) := by
  rw[minsToStep, orderedMins, insertStep]
  simp at nc_uo
  have nc_uo_right := nc_uo.right
  have nc_uo' : (uo.all fun x => noConflict c x [a]) = true := by
    simp[noConflict]
    simp[c.is_sym]
    exact nc_uo.left
  exact orderedMins_preserves_Step c o uo (.snglOk a) (by simp; exact nc_uo.right) nc_uo'


def Connected (xs : List (List A)) (lh : LabeledHeap n A c)  :=
  ∀ x , isMin lh.po x → atHead xs (isConflict c (lh.epsilon x))

-- theorem min_or_in_lhExclMins (lh : LabeledHeap n A c) (x : Fin n) :
--   let mins := minPcs n lh.po
--   let lhExclMins := labeledHeapExclMins lh
--   x ∈ mins ∨

theorem mins_mins2_confl (lh : LabeledHeap n A c) :
  let mins := minPcs n lh.po
  let lh' := labeledHeapExclMins lh
  ∀ (x' : Fin (n - mins.length)),
    isMin lh'.po x' →
    isConflict c (lh'.epsilon x') (mins.map lh.epsilon) := by
    intro mins lh' x' x'_is_min'
    rw[isConflict]
    simp
    simp[lh', labeledHeapExclMins, epsExclMins]
    let x := shiftUp mins x'
    simp[isMin, lh', labeledHeapExclMins, poExclMins, relExclMins] at x'_is_min'
    have x'_is_min'_all := allFin_iff.mp x'_is_min'
    have incr := minPcs_incr lh.po
    have h_shift : shiftUp mins x' = x := by rfl
    have x_not_in_mins := shiftUp_not_in_mins incr ⟨x', h_shift⟩
    have isMin_mem_x := (minPcs_isMin_eq lh.po x).mp
    have c_isMin_mem_x := contrapose isMin_mem_x
    have not_x_is_min := c_isMin_mem_x x_not_in_mins
    simp [isMin] at not_x_is_min
    have ex := allFin_false_iff_existsFin.mp not_x_is_min
    have ⟨y, h_y⟩ := existsFin_iff.mp ex
    simp at h_y
    have ⟨po_rel_y_x, not_eq⟩ := h_y
    have y_in_mins : y ∈ mins := by
      if h_mem : y ∈ mins then
        exact h_mem
      else
        simp[mins, minPcs, isMin]
        apply allFin_iff.mpr
        have ⟨y', h_d⟩ := shiftUp_almost_surj incr h_mem
        have x'_is_min'_all_y' := x'_is_min'_all y'
        rw[←h_d, ←h_shift] at not_eq
        have y'_ne_x' : ¬ y' = x' := by
          intro h_eq
          apply not_eq
          apply congrArg
          exact h_eq
        simp[y'_ne_x'] at x'_is_min'_all_y'
        rw[h_d, h_shift] at x'_is_min'_all_y'
        rw[x'_is_min'_all_y'] at po_rel_y_x
        contradiction
    have asfaf := lh.covers_impl_cnfl
    have lh_cvr_y_x := lh.covers_impl_cnfl y x po_rel_y_x
    exists y
    simp[y_in_mins]
    rw[c.is_sym]
    apply lh_cvr_y_x
    intro d ⟨po_rel_y_d, po_rel_d_x⟩
    if h_d : d ∈ mins then
      simp[mins, minPcs, isMin] at h_d
      have h_d_all := allFin_iff.mp h_d
      have h_d_y := h_d_all y
      simp[po_rel_y_d] at h_d_y
      rw[Eq.comm]
      exact Or.inl h_d_y
    else
      have incr := minPcs_incr lh.po
      have ⟨d', h_d⟩ := shiftUp_almost_surj incr h_d
      have x'_is_min'_d' := x'_is_min'_all d'
      simp at x'_is_min'_d'
      rw[h_d] at x'_is_min'_d'
      simp[x, mins] at po_rel_d_x
      simp[po_rel_d_x] at x'_is_min'_d'
      have shiftUp_eq : shiftUp (minPcs n lh.po) d' = x := by rw[x'_is_min'_d']
      rw[h_d] at shiftUp_eq
      exact Or.inr shiftUp_eq

  #print axioms mins_mins2_confl

theorem mins_atHead (lh : LabeledHeap n A c) (con : Connected xs lh)
      : let mins := minPcs n lh.po
        (List.map (fun x => lh.epsilon x) mins).all fun a => atHead xs (isConflict c a) := by
    simp
    intro x mem_x
    simp[Connected] at con
    have con_x := con x
    apply con_x
    simp[minPcs] at mem_x
    exact mem_x

theorem minsToStep_atHead (o : STO A) (lh : LabeledHeap n A c) (con : Connected xs lh)
        : let mins := minPcs n lh.po
          ((minsToStep o (List.map (fun x => lh.epsilon x) mins)).all
              fun a => atHead xs (isConflict c a)) := by
    intro mins
    have  athead := mins_atHead lh con
    exact minsToStep_pres_atHead c o (List.map (fun x => lh.epsilon x) mins) xs athead


theorem minsToStep_connected (o : STO A) (lh : LabeledHeap n A c) (xs : List (List A))
      : let lh_excl_mins := labeledHeapExclMins lh
        Connected (minsToStep o (List.map lh.epsilon (minPcs n lh.po))  :: xs) lh_excl_mins := by
  rw[Connected]
  intro x isMin_x
  have mins_confl := mins_mins2_confl lh
  have mins_confl_x := mins_confl x isMin_x
  simp[atHead]
  have isConflict' :=  minsToStep_pres_confl c o ((labeledHeapExclMins lh).epsilon x) (List.map lh.epsilon (minPcs n lh.po)) mins_confl_x
  exact isConflict'

theorem heapToNorm'_is_nf {xs : List (List A)} (nf : NormForm c o xs) (lh : LabeledHeap n A c) (con : Connected xs lh)
  : NormForm c o (heapToNorm' o lh xs) := by
  rw[heapToNorm']
  let mins := minPcs n lh.po
  if h_len : mins = [] then
    simp[mins, h_len]
    exact nf
  else
    simp[mins, h_len]
    simp[List.ne_nil_iff_exists_cons] at h_len
    have ⟨minPc, minPcs', p⟩ :=  h_len
    simp[mins] at p
    have mins_nocnfl := minPcs_no_conflict lh
    rw[p, List.map_cons] at mins_nocnfl
    have step := minsToStep_is_step c o (lh.epsilon minPc) (List.map (fun x => lh.epsilon x) minPcs') mins_nocnfl
    have athead := minsToStep_atHead o lh con
    simp only[p] at athead
    have nf' := NormForm.extend nf step athead
    let lh_excl_mins := labeledHeapExclMins lh
    have decr : n - mins.length < n := by
      have n_pos := Fin.pos minPc
      simp[mins, p]
      omega
    have con' := minsToStep_connected o lh xs
    simp[p] at con'
    have ih := heapToNorm'_is_nf nf' lh_excl_mins con'
    simp[p]
    exact ih


theorem heapToNorm_is_nf {n A c o} : ∀ (h : LabeledHeap n A c), NormForm c o (heapToNorm o h) := by
  intro lh
  rw[heapToNorm]
  exact heapToNorm'_is_nf .empty lh (by simp[Connected, atHead])

#print axioms heapToNorm_is_nf


theorem get_step_no_cnfl (s : List A) (step : Step c o s)
(i j : Fin (s.length)) (n_eq : i ≠ j) : ¬c.rel (s.get i) (s.get j):= by
  have s_nodup := step_nodup s step
  if cnfl : c.rel (s.get i) (s.get j) then
    have get_mem_i := List.get_mem s i
    have get_mem_j := List.get_mem s j
    have cnfl_impl_eq := step_cnfl_impl_eq (s.get i) (s.get j) s step get_mem_i get_mem_j cnfl
    have not_eq := list_get_nodup_not_eq s i j n_eq s_nodup
    contradiction
  else
    exact cnfl


def normToHeap' (c : Conflict P) (o : STO P) (nf : List (List P))
 (lh : LabeledHeap m P c) (normForm : NormForm c o nf)  : LabeledHeap (m + nf.flatten.length) P c  := by
  match nf with
  | [] =>
          simp
          exact lh
  | s::nf' =>
                have ⟨step, tail_nf⟩ := normForm_tail normForm
                have s_to_heap := trivialHeap c s (get_step_no_cnfl  s step  )
                have lh' := prod s_to_heap lh
                have ih := normToHeap' c o nf' lh' tail_nf
                rw[List.flatten]
                simp at ih
                simp
                rw[←Nat.add_assoc]
                have eq := Nat.add_comm m s.length
                rw[eq]
                exact ih

def normToHeap (c : Conflict P) (o : STO P) {nf : List (List P)} (normForm : NormForm c o nf) : LabeledHeap nf.flatten.length P c := by
  have empty_heap := trivialHeap c  [] (by rw [NoConflict]; intro i; simp at i; exact i.elim0)
  have nth := normToHeap' c o nf empty_heap normForm
  rw[List.length, Nat.zero_add] at nth
  exact nth
