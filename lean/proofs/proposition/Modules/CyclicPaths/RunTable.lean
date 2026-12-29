import CyclicPaths.Blocks

structure PathBlocks.RunTable {n : Nat} {β : Type v}
    (kind : Fin n → β) (base : Nat) where
  count : Nat
  start : Fin (count + 1) → Nat
  typeAt : Fin count → β
  first : start 0 = base
  last : start (Fin.last count) = n
  bounds : ∀ i, base ≤ start i ∧ start i ≤ n
  width : ∀ i : Fin count,
    start i.castSucc < start i.succ ∧ start i.succ ≤ start i.castSucc + 3
  classify : ∀ (i : Fin count) (j : Fin n),
    start i.castSucc ≤ j.val → j.val < start i.succ → kind j = typeAt i
  distinct : ∀ i j, typeAt i = typeAt j → i = j

def PathBlocks.RunTable.empty {n : Nat} {β : Type v}
    (kind : Fin n → β) : PathBlocks.RunTable kind n where
  count := 0
  start := fun _ => n
  typeAt := Fin.elim0
  first := rfl
  last := rfl
  bounds := fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  width := Fin.elim0
  classify := fun i => Fin.elim0 i
  distinct := fun i => Fin.elim0 i

def PathBlocks.RunTable.prepend {n : Nat} {β : Type v}
    {kind : Fin n → β} {base next : Nat}
    (tail : PathBlocks.RunTable kind next) (kindHere : β)
    (increasing : base < next) (widthHere : next ≤ base + 3)
    (classifyHere : ∀ j : Fin n, base ≤ j.val → j.val < next → kind j = kindHere)
    (fresh : ∀ j : Fin n, next ≤ j.val → kind j ≠ kindHere) :
    PathBlocks.RunTable kind base := by
  have tail_ne (i : Fin tail.count) : tail.typeAt i ≠ kindHere := by
    intro same
    have lt := (tail.width i).1
    have ub := (tail.bounds i.succ).2
    let j : Fin n := ⟨tail.start i.castSucc, by omega⟩
    have h := tail.classify i j (Nat.le_refl _) lt
    exact fresh j (tail.bounds i.castSucc).1 (h.trans same)
  refine {
    count := tail.count + 1
    start := Fin.cases base tail.start
    typeAt := Fin.cases kindHere tail.typeAt
    first := ?_
    last := ?_
    bounds := ?_
    width := ?_
    classify := ?_
    distinct := ?_
  }
  · simp
  · rw [← Fin.succ_last]
    simpa only [Fin.cases_succ] using tail.last
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · have hn := (tail.bounds 0).2
      rw [tail.first] at hn
      simp only [Fin.cases_zero]
      exact ⟨Nat.le_refl _, by omega⟩
    · simp only [Fin.cases_succ]
      exact ⟨Nat.le_trans (Nat.le_of_lt increasing) (tail.bounds a).1, (tail.bounds a).2⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · change base < tail.start 0 ∧ tail.start 0 ≤ base + 3
      rw [tail.first]
      exact ⟨increasing, widthHere⟩
    · simpa only [Fin.castSucc_succ, Fin.cases_succ] using tail.width a
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · intro j lo hi
      change base ≤ j.val at lo
      change j.val < tail.start 0 at hi
      rw [tail.first] at hi
      change kind j = kindHere
      exact classifyHere j lo hi
    · simpa only [Fin.castSucc_succ, Fin.cases_succ] using tail.classify a
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _
        rfl
      · intro same
        simp only [Fin.cases_zero, Fin.cases_succ] at same
        exact False.elim (tail_ne b same.symm)
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro same
        simp only [Fin.cases_zero, Fin.cases_succ] at same
        exact False.elim (tail_ne a same)
      · intro same
        simp only [Fin.cases_succ] at same
        exact congrArg Fin.succ (tail.distinct a b same)

theorem PathBlocks.run_table_from {n : Nat} {β : Type v}
    (kind : Fin n → β)
    (gap : ∀ i j, kind i = kind j → j.val ≤ i.val + 2)
    (convex : ∀ i middle j, i.val ≤ middle.val → middle.val ≤ j.val →
      kind i = kind j → kind middle = kind i)
    (remaining : Nat) :
    ∀ base, n = base + remaining → Nonempty (PathBlocks.RunTable kind base) := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro base hbase
    by_cases last : base = n
    · subst base
      exact ⟨PathBlocks.RunTable.empty kind⟩
    · have baseLt : base < n := by omega
      let pivot : Fin n := ⟨base, baseLt⟩
      obtain ⟨left, right, hlo, hhi, hsize, interval⟩ :=
        PathBlocks.maximal_interval kind pivot gap convex
      let next := right.val + 1
      have nextLe : next ≤ n := by
        have := right.isLt
        omega
      have nextGt : base < next := by
        change base ≤ right.val at hhi
        omega
      have width : next ≤ base + 3 := by
        change left.val ≤ base at hlo
        omega
      have eqLen : n = next + (n - next) := by omega
      have ltLen : n - next < remaining := by omega
      obtain ⟨tail⟩ := ih (n - next) ltLen next eqLen
      refine ⟨tail.prepend (kind pivot) nextGt width ?_ ?_⟩
      · intro j hjbase hjnext
        change left.val ≤ base at hlo
        exact (interval j).mpr ⟨Nat.le_trans hlo hjbase, by omega⟩
      · intro j hjnext same
        have upper := ((interval j).mp same).2
        omega

theorem PathBlocks.run_table {n : Nat} {β : Type v}
    (kind : Fin n → β)
    (gap : ∀ i j, kind i = kind j → j.val ≤ i.val + 2)
    (convex : ∀ i middle j, i.val ≤ middle.val → middle.val ≤ j.val →
      kind i = kind j → kind middle = kind i) :
    Nonempty (PathBlocks.RunTable kind 0) :=
  PathBlocks.run_table_from kind gap convex n 0 (Nat.zero_add n).symm

theorem PathBlocks.RunTable.covers {n : Nat} {β : Type v}
    {kind : Fin n → β} {base : Nat} (table : PathBlocks.RunTable kind base)
    (j : Fin n) (lower : base ≤ j.val) :
    ∃ i : Fin table.count, table.start i.castSucc ≤ j.val ∧ j.val < table.start i.succ := by
  have beyond : ∃ k, j.val < table.start k :=
    ⟨Fin.last table.count, by rw [table.last]; exact j.isLt⟩
  obtain ⟨right, above, least⟩ := PathBlocks.minimum_index _ beyond
  have nonzero : right.val ≠ 0 := by
    intro valZero
    have eqZero : right = 0 := Fin.ext valZero
    rw [eqZero, table.first] at above
    omega
  have bound := right.isLt
  let i : Fin table.count := ⟨right.val - 1, by omega⟩
  have hiVal : i.val = right.val - 1 := rfl
  have eqRight : i.succ = right := Fin.ext (by change i.val + 1 = right.val; omega)
  refine ⟨i, Nat.le_of_not_gt ?_, eqRight ▸ above⟩
  intro early
  have before := least i.castSucc early
  change right.val ≤ i.val at before
  omega

theorem PathBlocks.RunTable.length_le_three_mul {n : Nat} {β : Type v}
    {kind : Fin n → β} {base : Nat} (table : PathBlocks.RunTable kind base) :
    n ≤ base + 3 * table.count := by
  have boundAt (i : Fin (table.count + 1)) : table.start i ≤ base + 3 * i.val := by
    induction i using Fin.induction with
    | zero => simp [table.first]
    | succ i ih =>
      have largest := (table.width i).2
      change table.start i.castSucc ≤ base + 3 * i.val at ih
      change table.start i.succ ≤ base + 3 * (i.val + 1)
      omega
  have atLast := boundAt (Fin.last table.count)
  simpa only [table.last, Fin.val_last] using atLast

theorem PathBlocks.RunTable.count_le_types {n q : Nat}
    {kind : Fin n → Fin q} {base : Nat} (table : PathBlocks.RunTable kind base) :
    table.count ≤ q := by
  let listed := (List.finRange table.count).map table.typeAt
  have unique : listed.Nodup :=
    List.Pairwise.map table.typeAt (fun i j diff same => diff (table.distinct i j same))
      (List.nodup_finRange table.count)
  have included : listed ⊆ List.finRange q := fun {_} _ => List.mem_finRange _
  simpa only [listed, List.length_map, List.length_finRange] using
    unique.length_le_of_subset included
