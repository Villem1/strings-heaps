import StringsAndHeaps.Order
import StringsAndHeaps.Conflict
import StringsAndHeaps.FinQuantifiers
import StringsAndHeaps.Utils



-- tõsta n argument pärast P ja c
structure LabeledHeap (n : Nat) (P : Type)
  (c : Conflict P)  where
  po : PartialOrder (Fin n)
  epsilon :  Fin n → P
  cnfl_impl_comp : ∀ a b : Fin n, c.rel (epsilon a) (epsilon b) → po.rel a b ∨ po.rel b a
  covers_impl_cnfl : ∀ a b: Fin n,
    po.rel a b →
    (∀ d : Fin n, (po.rel a d ∧ po.rel d b) → (d = a ∨ d = b)) →
    c.rel (epsilon a) (epsilon b)


def isMin (po : PartialOrder (Fin n)) (x : Fin n) : Bool :=
   allFin (λ (y : Fin n) => !po.rel y x || y = x)

def minPcs (n : Nat) (po : PartialOrder (Fin n)) : List (Fin n) :=
  have pcs := List.finRange n
  pcs.filter (fun x => isMin po x)

theorem minPcs_isMin_eq (po : PartialOrder (Fin n)) (x : Fin n) : isMin po x ↔ x ∈ minPcs n po := by
  apply Iff.intro
  . intro is_min
    simp[minPcs]
    exact is_min
  . simp[minPcs]

theorem po_has_min (n : Nat) (po : PartialOrder (Fin n)) (h : 0 < n)
      : ∃ x : Fin n, isMin po x := by
  match n with
  | 0 => contradiction
  | n' + 1 =>
    if h_n' : n' = 0 then
      exists 0
      simp[isMin]
      rw[allFin.eq_def]
      simp
      rw[allFin.eq_def]
      subst h_n'
      simp
    else
      let rel : Rel (Fin n') := λ a b => po.rel ⟨a, by omega⟩ ⟨b, by omega⟩
      let po' := PartialOrder.mk (rel)
        (po.rfl)
        (by simp[rel, IsAntisym]; sorry)
        (by sorry)
      have n'_pos : 0 < n' := by omega
      have ih := po_has_min n' po' n'_pos
      simp[isMin, po', rel] at *
      have ⟨x, is_min_x⟩ := ih
      exists ⟨x, by omega⟩
      sorry
#print axioms po_has_min

theorem minPcs_len (po : PartialOrder (Fin n)) : minPcs n po = [] ↔ n = 0 := by
  constructor
  · intro h
    match n with
    | 0 => rfl
    | n' + 1 =>
    rw[minPcs] at h
    simp at h
    have ⟨x, x_is_min⟩ := po_has_min (n' + 1) po (by omega)

    -- siin tuleb Classical.choice sisse, ükskõik mis lähenemist kasutada

    -- have allfin := (@allFin_iff (n' + 1) (fun x => isMin po x = false)).mpr
    -- simp at allfin
    -- have allfin_h := allfin h
    have h_x := h x
    rw[x_is_min] at h_x
    contradiction
  · intro h_n_zero
    subst h_n_zero
    simp [minPcs, List.finRange]

#print axioms minPcs_len

--alternatiivne lähenemine, proovida tõestada teistmoodi kui ülal, et klassikalisi aksioome ei tekiks
theorem minPcs_len' (po : PartialOrder (Fin n)) : minPcs n po = [] ↔ n = 0 := by
  apply Iff.intro
  . simp only [minPcs, isMin]
    intro empty
    match n with
    | 0 => rfl
    | n' + 1 =>
      sorry
  . intro n_eq_zero
    subst n_eq_zero
    simp[minPcs]

#print axioms minPcs_len'

theorem minPcs_incr (po : PartialOrder (Fin n)) :
  let min_pcs := minPcs n po
  min_pcs.Pairwise (· < ·) := by
    intro min_pcs
    simp[min_pcs, minPcs]
    have pairwise : List.Pairwise (fun x1 x2 => x1 < x2) (List.finRange n) := finRange_incr n
    apply List.Pairwise.filter
    exact pairwise

theorem succ_preserves_nodup {n} : ∀ (xs : List (Fin n)), xs.Nodup → (List.map Fin.succ xs).Nodup := by
    intro xs nd
    induction xs with
    | nil => exact List.nodup_nil
    | cons x xs' ih =>
      have nd_cons := List.nodup_cons.mp nd
      have nd_tail := nd_cons.right
      have succ_tail_nd := ih nd_tail
      rw[List.map]
      apply List.nodup_cons.mpr
      apply And.intro
      . simp
        exact nd_cons.left
      . exact succ_tail_nd


theorem finRange_nodup : (List.finRange n).Nodup := by
  induction n with
  | zero => simp
  | succ n' ih =>
    rw[List.finRange_succ]
    simp[Fin.succ_ne_zero]
    apply succ_preserves_nodup
    exact ih

theorem filter_nodup (xs : List A) (fltr :  A -> Bool) (nd : xs.Nodup) : (xs.filter fltr).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs' ih =>
      simp [List.filter_cons]
      if fltr_x : fltr x then
        simp [fltr_x]
        have nd_cons := List.nodup_cons.mp nd
        simp [nd_cons]
        exact ih nd.of_cons
      else
        simp [fltr_x]
        exact ih nd.of_cons

theorem minPcs_nodup (n: Nat) (po : PartialOrder (Fin n)) :
  let min_pcs := minPcs n po
  min_pcs.Nodup := by
    intro min_pcs
    simp[min_pcs, minPcs]
    have finrange_nd : (List.finRange n).Nodup := finRange_nodup
    have filter_nd := filter_nodup (List.finRange n) (fun x => isMin po x) finrange_nd
    exact filter_nd


theorem mins_no_conflict' {lh : LabeledHeap n A c}
(n_ab : a ≠ b) (m_b : isMin lh.po b) : lh.po.rel a b = false := by
  rw[isMin] at m_b
  have m_b_all := allFin_iff.mp m_b
  simp at m_b_all
  have m_b_all_a := m_b_all a
  simp[n_ab] at m_b_all_a
  exact m_b_all_a

theorem mins_no_conflict {n A c} {a b : Fin n} {lh : LabeledHeap n A c}
                         (n_ab : a ≠ b)
                         (m_a : isMin lh.po a)
                         (m_b : isMin lh.po b)
                         : !c.rel (lh.epsilon a) (lh.epsilon b) := by
  have q := contrapose (lh.cnfl_impl_comp a b)
  simp at q
  simp
  apply q
  . exact mins_no_conflict' n_ab m_b
  . simp at n_ab
    rw[Eq.comm] at n_ab
    exact mins_no_conflict' n_ab m_a


theorem minPcs_no_conflict {n A c} (lh : LabeledHeap n A c)
    : List.Pairwise (λ x y => !c.rel x y) (List.map lh.epsilon (minPcs n lh.po)) := by
  have nd := @finRange_nodup n
  rw [List.nodup_iff_pairwise_ne] at nd
  rw [List.pairwise_map]
  rw [minPcs]
  rw [List.pairwise_filter]
  apply List.Pairwise.imp mins_no_conflict nd


def trivialRel (n : Nat) : (Fin n) -> (Fin n) -> Bool := fun a b => a == b

theorem trivialRel_IsReflexive {n : Nat} : IsReflexive (trivialRel n) := by
  simp[IsReflexive, trivialRel]

theorem trivialRel_IsAntiSym {n : Nat} : IsAntisym (trivialRel n) := by
  simp[IsAntisym, trivialRel]

theorem trivialRel_IsTransitive {n : Nat} : IsTransitive (trivialRel n) := by
  simp[IsTransitive, trivialRel]

def trivialEps (s : List A) : Fin (s.length) -> A := fun i => s.get i

def NoConflict  (c : Conflict A) (s : List A) :=
  ∀(i j : Fin (s.length)), i ≠ j → ¬c.rel (s.get i) (s.get j)



def trivialPo {s : List A} : PartialOrder (Fin s.length) :=  PartialOrder.mk (trivialRel s.length)
    trivialRel_IsReflexive
    trivialRel_IsAntiSym
    trivialRel_IsTransitive


theorem trivial_cnfl_impl_comp (nc : NoConflict c s)
      : let po := trivialPo
        ∀ (a b : Fin s.length), c.rel (trivialEps s a) (trivialEps s b) = true →
        po.rel a b = true ∨ po.rel b a = true := by
    intro po a b c_rel;
    if h_eq : a = b then
      rw[h_eq]
      exact Or.inl po.rfl
    else
      --have no_cnfl := get_step_no_cnfl s step_or_empty fin1 fin2 h_eq
      have x := nc a b
      simp[h_eq] at x
      rw[trivialEps, trivialEps] at c_rel
      simp at c_rel
      rw[c_rel] at x
      contradiction

theorem trivial_covers_impl_cnfl (c : Conflict A) (s : List A)
      : let po := trivialPo
        ∀ (a b : Fin s.length),
        po.rel a b = true →
        (∀ (d : Fin s.length), trivialPo.rel a d = true ∧ trivialPo.rel d b = true → d = a ∨ d = b) →
        c.rel (trivialEps s a) (trivialEps s b) = true := by
  intro po a b po_rel hcover;
  simp[po, trivialPo, trivialRel] at po_rel
  rw[po_rel]
  apply c.is_refl

def trivialHeap (c : Conflict A) (s : List A) (nc : NoConflict c s) : LabeledHeap s.length A c :=
  LabeledHeap.mk trivialPo
  (trivialEps s)
  (trivial_cnfl_impl_comp nc)
  (trivial_covers_impl_cnfl c s)


def prod_eps {m P n} (eps_e : Fin m -> P) (eps_f : Fin n -> P) (i : Fin (m + n)) :  P :=
  if i_lt_m : i.val < m then
    eps_e ⟨i.val, i_lt_m⟩
  else
    have sub_lt_n := fin_is_lt i.isLt i_lt_m
    eps_f ⟨i.val - m, sub_lt_n⟩

theorem prod_cnfl_impl_comp(lh_e : LabeledHeap m P c ) (lh_f : LabeledHeap n P c)
  : ∀ (i j : Fin (m + n)),
    c.rel (prod_eps lh_e.epsilon lh_f.epsilon i) (prod_eps lh_e.epsilon lh_f.epsilon j) = true →
    (poSequence lh_e.po lh_f.po fun x y => c.rel (lh_e.epsilon x) (lh_f.epsilon y)).rel i j = true ∨
    (poSequence lh_e.po lh_f.po fun x y => c.rel (lh_e.epsilon x) (lh_f.epsilon y)).rel j i = true := by
      intro i j c_rel
      rw[prod_eps, prod_eps] at c_rel
      rw[poSequence]
      simp
      rw[relSequence, relSequence]
      if i_lt_m : i < m then
        simp[i_lt_m] at c_rel
        simp[i_lt_m]
        if j_lt_m : j < m then
          simp[j_lt_m] at c_rel
          simp[j_lt_m]
          have cnfl_impl_comp_e := lh_e.cnfl_impl_comp
          have po_rel_e := cnfl_impl_comp_e ⟨i, i_lt_m⟩ ⟨j, j_lt_m⟩ c_rel
          exact po_rel_e
        else
          simp[j_lt_m] at c_rel
          simp[j_lt_m]
          exists ⟨i, i_lt_m⟩
          rw[enum, enum, List.finRange, List.finRange]
          simp
          exists ⟨j - m, fin_is_lt j.isLt j_lt_m⟩
          simp[c_rel]
          apply And.intro
          apply lh_e.po.rfl
          apply lh_f.po.rfl
      else
        simp[i_lt_m] at c_rel
        simp[i_lt_m]
        if j_lt_m : j < m then
          simp[j_lt_m] at c_rel
          simp[j_lt_m]
          exists ⟨j, j_lt_m⟩
          rw[enum, enum, List.finRange, List.finRange]
          simp
          exists ⟨i - m, fin_is_lt i.isLt i_lt_m⟩
          rw[c.is_sym]
          simp[c_rel]
          apply And.intro
          apply lh_e.po.rfl
          apply lh_f.po.rfl
        else
          simp[j_lt_m] at c_rel
          simp[j_lt_m]
          have cnfl_impl_comp_f := lh_f.cnfl_impl_comp
          have is_lt_i := fin_is_lt i.isLt i_lt_m
          have is_lt_j := fin_is_lt j.isLt j_lt_m
          have po_rel_f := cnfl_impl_comp_f ⟨i - m, is_lt_i⟩ ⟨j - m, is_lt_j⟩ c_rel
          exact po_rel_f



theorem prod_covers_impl_cnfl {m P c n}
  (lh_e : LabeledHeap m P c)
  (lh_f : LabeledHeap n P c)
  : let eps := prod_eps lh_e.epsilon lh_f.epsilon
    let po  := poSequence lh_e.po lh_f.po (fun x y => c.rel (lh_e.epsilon x) (lh_f.epsilon y))
    ∀ (i j : Fin (m + n)),
      po.rel i j = true →
      (∀ (d : Fin (m + n)), po.rel i d = true ∧ po.rel d j = true → d = i ∨ d = j) →
      c.rel (eps i) (eps j) = true := by

        intro eps po
        intro i j po_rel_ij cvr
        if i_lt_m : i < m then
          if j_lt_m : j < m then
            simp[eps, prod_eps, i_lt_m, j_lt_m]
            simp [po, poSequence, relSequence, i_lt_m, j_lt_m] at po_rel_ij

            have e_cvr_impl_cnfl := lh_e.covers_impl_cnfl
            have e_cvr_impl_cnfl_i_j := e_cvr_impl_cnfl ⟨i, i_lt_m⟩ ⟨j, j_lt_m⟩ po_rel_ij
            apply e_cvr_impl_cnfl_i_j
            intro d po_rel_d
            have d_lt_m := d.is_lt
            have d_lt_m_n := Nat.lt_add_right n d_lt_m
            have cvr_d := cvr ⟨d, d_lt_m_n⟩
            simp[po, poSequence, relSequence, i_lt_m, j_lt_m, po_rel_d] at cvr_d
            cases cvr_d with
            | inl cvr_d_l =>  have cvr_d_l_nat := Fin.val_eq_of_eq cvr_d_l
                              simp at cvr_d_l_nat
                              have cvr_d_l_fin_m_n : d = ⟨↑i, i_lt_m⟩ := Fin.eq_of_val_eq cvr_d_l_nat
                              simp[cvr_d_l_fin_m_n]
            | inr cvr_d_r =>
                              have cvr_d_r_nat := Fin.val_eq_of_eq cvr_d_r
                              simp at cvr_d_r_nat
                              have cvr_d_l_fin_m_n : d = ⟨↑j, j_lt_m⟩ := Fin.eq_of_val_eq cvr_d_r_nat
                              simp[cvr_d_l_fin_m_n]

          else

            simp[eps, prod_eps, i_lt_m, j_lt_m]
            simp[po, poSequence, relSequence, i_lt_m, j_lt_m] at po_rel_ij
            simp[po, poSequence, relSequence, i_lt_m, j_lt_m] at cvr
            have ⟨k, k_enum, l, l_enum, ⟨po_rel_i, c_rel_kl⟩, po_rel_kl⟩ := po_rel_ij

            -- k = i ∨ k = j
            have cvr_k := cvr ⟨k, Nat.lt_add_right n k.is_lt⟩
            simp[k.is_lt, po_rel_i] at cvr_k
            have cvr_k_k := cvr_k k
            simp[k_enum] at cvr_k_k
            have cvr_k_k_l := cvr_k_k l
            simp[l_enum] at cvr_k_k_l
            have e_po_rel_k_k : lh_e.po.rel k k := lh_e.po.rfl
            simp[e_po_rel_k_k, c_rel_kl, po_rel_kl] at cvr_k_k_l

            -- l + m = i ∨ l + m = j
            have m_l_lt_m_n : m + ↑l < m + n := Nat.add_lt_add_iff_left.mpr l.is_lt
            rw[Nat.add_comm] at m_l_lt_m_n
            have cvr_l_m := cvr ⟨l + m, m_l_lt_m_n⟩
            have m_l_ge_m : ¬ l + m < m := Nat.not_lt_of_ge (Nat.le_add_left m ↑l)
            simp[m_l_ge_m] at cvr_l_m
            have cvr_l_m_k := cvr_l_m k
            simp[k_enum] at cvr_l_m_k
            have cvr_l_m_k_l := cvr_l_m_k l
            simp[l_enum, po_rel_i, c_rel_kl] at cvr_l_m_k_l
            have f_po_rel_l_l : lh_f.po.rel l l := lh_f.po.rfl
            simp[f_po_rel_l_l, po_rel_kl] at cvr_l_m_k_l

            cases cvr_k_k_l with
            | inl k_is_i =>
                cases cvr_l_m_k_l with
                | inl l_m_is_i =>
                    have l_m_is_i_nat := Fin.val_eq_of_eq l_m_is_i
                    rw[←l_m_is_i_nat] at i_lt_m
                    contradiction
                | inr l_m_is_j =>
                  have k_is_i_nat := Fin.val_eq_of_eq k_is_i
                  have k_is_i_fin : k = ⟨↑i, i_lt_m⟩ := Fin.eq_of_val_eq k_is_i_nat
                  have l_m_is_j_nat : ↑l + m = ↑j := Fin.val_eq_of_eq l_m_is_j
                  have l_is_j_sub_m_nat : ↑l = ↑j - m := by omega
                  have l_is_j_sub_m_fin : l = ⟨↑j - m, fin_is_lt j.isLt j_lt_m⟩ := Fin.eq_of_val_eq l_is_j_sub_m_nat
                  rw [k_is_i_fin, l_is_j_sub_m_fin] at c_rel_kl
                  exact c_rel_kl
            | inr k_is_j =>
                have k_is_j_nat := Fin.val_eq_of_eq k_is_j
                rw[←k_is_j_nat] at j_lt_m
                have k_lt_m : k < m := k.is_lt
                contradiction
        else
          if j_lt_m : j < m then
            simp[po, poSequence, relSequence, i_lt_m, j_lt_m] at po_rel_ij
          else
            simp[eps, prod_eps, i_lt_m, j_lt_m]
            simp [po, poSequence, relSequence, i_lt_m, j_lt_m] at po_rel_ij
            have i_sub_lt := fin_is_lt i.isLt i_lt_m
            have j_sub_lt := fin_is_lt j.isLt j_lt_m
            have f_cvr_impl_cnfl := lh_f.covers_impl_cnfl
            have f_cvr_impl_cnfl_i_j := f_cvr_impl_cnfl ⟨i - m, i_sub_lt⟩ ⟨j - m, j_sub_lt⟩ po_rel_ij
            apply f_cvr_impl_cnfl_i_j
            intro d po_rel_d
            have d_lt_n := d.is_lt
            have d_lt_m_n := Nat.lt_add_left m d_lt_n
            have m_d_lt_m_n : m + ↑d < m + n := Nat.add_lt_add_iff_left.mpr d_lt_n
            rw[Nat.add_comm] at m_d_lt_m_n
            have cvr_d_m := cvr ⟨d + m, m_d_lt_m_n⟩
            simp[po, poSequence, relSequence] at cvr_d_m
            simp[i_lt_m, j_lt_m] at cvr_d_m
            have d_ge_m : ¬d + m < m := Nat.not_lt_of_ge (Nat.le_add_left m ↑d)
            simp[d_ge_m] at cvr_d_m
            simp[po_rel_d] at cvr_d_m
            cases cvr_d_m with
            | inl cvr_d_m_l =>
                              have cvr_d_m_l_nat := Fin.val_eq_of_eq cvr_d_m_l
                              have cvr_d_m_l_nat' := Eq.comm.mp cvr_d_m_l_nat
                              simp at i_lt_m
                              have eq_comm := (Nat.sub_eq_iff_eq_add i_lt_m).mpr cvr_d_m_l_nat'
                              simp[eq_comm]
            | inr cvr_d_m_r =>
                              have cvr_d_m_r_nat := Fin.val_eq_of_eq cvr_d_m_r
                              have cvr_d_m_r_nat' := Eq.comm.mp cvr_d_m_r_nat
                              simp at j_lt_m
                              have eq_comm := (Nat.sub_eq_iff_eq_add j_lt_m).mpr cvr_d_m_r_nat'
                              simp[eq_comm]


def prod
(lh_e : LabeledHeap m P c ) (lh_f : LabeledHeap n P c)
  : LabeledHeap (m + n) P c :=
  LabeledHeap.mk
    (poSequence lh_e.po lh_f.po fun x y => c.rel (lh_e.epsilon x) (lh_f.epsilon y))
    (prod_eps lh_e.epsilon lh_f.epsilon)
    (prod_cnfl_impl_comp lh_e lh_f)
    (prod_covers_impl_cnfl lh_e lh_f)

def heapVertices {n : Nat} {P : Type} {c : Conflict P} [ToString P] (lh : LabeledHeap n P c) : List (Nat × String) :=
  (List.finRange n).map fun i => (i.val, toString (lh.epsilon i))

/-- Get all edges of the heap based on the partial order relation -/
def heapEdges {n : Nat} {P : Type} {c : Conflict P} (lh : LabeledHeap n P c) : List (Nat × Nat) :=
  let finList := List.finRange n
  finList.flatMap fun i =>
    finList.filterMap fun j =>
      if lh.po.rel i j then some (i.val, j.val) else none
