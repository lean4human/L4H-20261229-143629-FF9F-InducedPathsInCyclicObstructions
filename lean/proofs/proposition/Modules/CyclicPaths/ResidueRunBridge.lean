import CyclicPaths.ResidueCycle

namespace LongestInducedPath

variable {q n : Nat} {kind : Fin n → Fin q}

def runStart (table : PathBlocks.RunTable kind 0) (i : Nat) : Nat :=
  if hi : i ≤ table.count then table.start ⟨i, by omega⟩ else n

def runType (table : PathBlocks.RunTable kind 0) (i : Nat) : Nat :=
  if hi : i < table.count then (table.typeAt ⟨i, hi⟩).val else 0

def runLength (table : PathBlocks.RunTable kind 0) (i : Nat) : Nat :=
  runStart table (i + 1) - runStart table i

@[simp] theorem runStart_spec (table : PathBlocks.RunTable kind 0) {i : Nat} (hi : i ≤ table.count) :
    runStart table i = table.start ⟨i, by omega⟩ := by
  simp [runStart, hi]

@[simp] theorem runType_spec (table : PathBlocks.RunTable kind 0) {i : Nat} (hi : i < table.count) :
    runType table i = (table.typeAt ⟨i, hi⟩).val := by
  simp [runType, hi]

theorem runStart_bound (table : PathBlocks.RunTable kind 0) (i : Nat) :
    runStart table i ≤ n := by
  unfold runStart
  split
  · exact (table.bounds _).2
  · exact Nat.le_refl _

theorem run_start_next (table : PathBlocks.RunTable kind 0) {i : Nat} (hi : i < table.count) :
    runStart table i < runStart table (i + 1) ∧
      runStart table (i + 1) ≤ runStart table i + 3 :=
  by
    rw [runStart_spec table (by omega : i ≤ table.count),
      runStart_spec table (by omega : i + 1 ≤ table.count)]
    exact table.width ⟨i, hi⟩

theorem run_length_bounds (table : PathBlocks.RunTable kind 0) {i : Nat} (hi : i < table.count) :
    1 ≤ runLength table i ∧ runLength table i ≤ 3 := by
  have h := run_start_next table hi
  unfold runLength
  omega

theorem run_kind_at (table : PathBlocks.RunTable kind 0) {i : Nat} (hi : i < table.count)
    {j : Nat} (lo : runStart table i ≤ j) (up : j < runStart table (i + 1)) :
    ∃ hj : j < n, (kind ⟨j, hj⟩).val = runType table i := by
  have nBound := runStart_bound table (i + 1)
  have hj : j < n := by omega
  refine ⟨hj, ?_⟩
  rw [runStart_spec table (by omega : i ≤ table.count)] at lo
  rw [runStart_spec table (by omega : i + 1 ≤ table.count)] at up
  rw [runType_spec table hi]
  exact congrArg Fin.val (table.classify ⟨i, hi⟩ ⟨j, hj⟩ lo up)

def EdgeEndpoints (residue : Nat → Nat) (kind : Fin n → Fin q) : Prop :=
  ∀ j : Fin n,
    (residue j.val = (kind j).val ∧ residue (j.val + 1) = cyclicNext q (kind j).val) ∨
    (residue j.val = cyclicNext q (kind j).val ∧ residue (j.val + 1) = (kind j).val)

theorem run_endpoints_of_edge (table : PathBlocks.RunTable kind 0) (residue : Nat → Nat)
    (edges : EdgeEndpoints residue kind) {i : Nat} (hi : i < table.count)
    {j : Nat} (lo : runStart table i ≤ j) (up : j < runStart table (i + 1)) :
    (residue j = runType table i ∧ residue (j + 1) = cyclicNext q (runType table i)) ∨
    (residue j = cyclicNext q (runType table i) ∧ residue (j + 1) = runType table i) := by
  obtain ⟨hj, he⟩ := run_kind_at table hi lo up
  exact he ▸ edges ⟨j, hj⟩

theorem typeBounds (table : PathBlocks.RunTable kind 0) (i : Nat) (hi : i < table.count) :
    runType table i < q := by
  rw [runType_spec table hi]
  exact (table.typeAt _).isLt

theorem typeDistinct (table : PathBlocks.RunTable kind 0) (i j : Nat)
    (hi : i < table.count) (hj : j < table.count) (eq : runType table i = runType table j) :
    i = j := by
  rw [runType_spec table hi, runType_spec table hj] at eq
  exact congrArg Fin.val (table.distinct ⟨i, hi⟩ ⟨j, hj⟩ (Fin.ext eq))

theorem junction_shares (table : PathBlocks.RunTable kind 0) (residue : Nat → Nat)
    (edges : EdgeEndpoints residue kind) (i : Nat) (hi : i + 1 < table.count) :
    let j := runStart table (i + 1)
    (residue j = runType table i ∨ residue j = cyclicNext q (runType table i)) ∧
    (residue j = runType table (i + 1) ∨ residue j = cyclicNext q (runType table (i + 1))) := by
  dsimp
  have jlo := (run_start_next table (by omega : i < table.count)).1
  have jhi := (run_start_next table hi).1
  have hl := run_endpoints_of_edge table residue edges
    (by omega : i < table.count) (j := runStart table (i + 1) - 1) (by omega) (by omega)
  have hr := run_endpoints_of_edge table residue edges hi (Nat.le_refl _) jhi
  have he : runStart table (i + 1) - 1 + 1 = runStart table (i + 1) := by omega
  rw [he] at hl
  exact ⟨hl.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2),
    hr.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)⟩

theorem advance_endpoints (table : PathBlocks.RunTable kind 0) (residue : Nat → Nat)
    (edges : EdgeEndpoints residue kind) (hq : 3 ≤ q) (nEq : n = 3 * q - 3) :
    ∃ forward : Bool, ∃ base : Nat, base < q ∧
      ∀ i < table.count, (runType table i = turnCycle q forward base i ∧
        cyclicNext q (runType table i) = turnCycle q forward base (i + 1)) ∨
        (runType table i = turnCycle q forward base (i + 1) ∧
          cyclicNext q (runType table i) = turnCycle q forward base i) := by
  have countLe := table.count_le_types
  have capacity := table.length_le_three_mul
  have countAtLeast : 2 ≤ table.count := by omega
  obtain ⟨forward, hStep⟩ := uniform_direction q table.count (runType table) hq countAtLeast
    (typeBounds table) (typeDistinct table)
    (fun i hi => ⟨residue (runStart table (i + 1)), junction_shares table residue edges i hi⟩)
  have firstLt := typeBounds table 0 (by omega)
  cases forward with
  | true =>
    refine ⟨true, runType table 0, firstLt, ?_⟩
    intro i hi
    have pos := position_forward q table.count (runType table) hq countLe countAtLeast
      (typeBounds table) hStep i hi
    refine Or.inl ⟨pos, ?_⟩
    rw [turn_step q _ i true hq (by omega)]
    exact congrArg (cyclicNext q) pos
  | false =>
    refine ⟨false, cyclicNext q (runType table 0), Nat.mod_lt _ (by omega), ?_⟩
    intro i hi
    have pos := position_backward q table.count (runType table) hq countLe countAtLeast
      (typeBounds table) hStep i hi
    refine Or.inr ⟨pos, ?_⟩
    rw [pos, turn_step q _ i false hq (by omega)]
    exact nextPrev q _ hq (turn_bound q _ i false hq)


theorem shared_unique {a b c s : Nat} (different : a ≠ c)
    (left : s = a ∨ s = b) (right : s = b ∨ s = c) : s = b := by
  rcases left with la | lb
  · rcases right with rb | rc
    · exact rb
    · exact False.elim (different (la.symm.trans rc))
  · exact lb

theorem run_read_of_edge (table : PathBlocks.RunTable kind 0) (residue : Nat → Nat)
    (edges : EdgeEndpoints residue kind) {u : Nat → Nat}
    (types : ∀ i < table.count, (runType table i = u i ∧
        cyclicNext q (runType table i) = u (i + 1)) ∨
        (runType table i = u (i + 1) ∧ cyclicNext q (runType table i) = u i))
    {i : Nat} (hi : i < table.count)
    {j : Nat} (lo : runStart table i ≤ j) (up : j < runStart table (i + 1)) :
    (residue j = u i ∧ residue (j + 1) = u (i + 1)) ∨
      (residue j = u (i + 1) ∧ residue (j + 1) = u i) := by
  have he := run_endpoints_of_edge table residue edges hi lo up
  rcases types i hi with ⟨before, after⟩ | ⟨after, before⟩
  · rwa [after, before] at he
  · rw [before, after] at he
    exact he.symm

theorem read_junction (table : PathBlocks.RunTable kind 0) (residue : Nat → Nat)
    (edges : EdgeEndpoints residue kind) {u : Nat → Nat}
    (types : ∀ i < table.count, (runType table i = u i ∧
        cyclicNext q (runType table i) = u (i + 1)) ∨
        (runType table i = u (i + 1) ∧ cyclicNext q (runType table i) = u i))
    (different : ∀ i, i + 1 < table.count → u i ≠ u (i + 1 + 1))
    (i : Nat) (hi : i + 1 < table.count) :
    residue (runStart table (i + 1)) = u (i + 1) := by
  have jlo := (run_start_next table (by omega : i < table.count)).1
  have jhi := (run_start_next table hi).1
  have hl := run_read_of_edge table residue edges types
    (by omega : i < table.count) (j := runStart table (i + 1) - 1) (by omega) (by omega)
  have hr := run_read_of_edge table residue edges types hi (Nat.le_refl _) jhi
  have he : runStart table (i + 1) - 1 + 1 = runStart table (i + 1) := by omega
  rw [he] at hl
  exact shared_unique (different i hi) (hl.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
    (hr.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))

theorem alternating (residue : Nat → Nat) (a b start length : Nat) (hne : a ≠ b)
    (steps : ∀ d < length,
      (residue (start + d) = a ∧ residue (start + d + 1) = b) ∨
      (residue (start + d) = b ∧ residue (start + d + 1) = a))
    (initial : residue start = a) :
    ∀ d ≤ length, residue (start + d) = if d % 2 = 0 then a else b := by
  intro d hd
  induction d with
  | zero => simpa using initial
  | succ d ih =>
    have hd' : d < length := by omega
    have hprev := ih (by omega)
    have shift : start + (d + 1) = start + d + 1 := by omega
    rw [shift]
    by_cases even : d % 2 = 0
    · have odd : ¬ (d + 1) % 2 = 0 := by omega
      simp [even] at hprev
      simp only [odd, ite_false]
      rcases steps d hd' with correct | wrong
      · exact correct.2
      · exact False.elim (hne (hprev.symm.trans wrong.1))
    · have odd : (d + 1) % 2 = 0 := by omega
      simp [even] at hprev
      simp only [odd, ite_true]
      rcases steps d hd' with wrong | correct
      · exact False.elim (hne (wrong.1.symm.trans hprev))
      · exact correct.2

theorem run_alternation (table : PathBlocks.RunTable kind 0) (residue : Nat → Nat)
    (edges : EdgeEndpoints residue kind) {u : Nat → Nat}
    (types : ∀ i < table.count, (runType table i = u i ∧
        cyclicNext q (runType table i) = u (i + 1)) ∨
        (runType table i = u (i + 1) ∧ cyclicNext q (runType table i) = u i))
    {i : Nat} (hi : i < table.count) (hne : u i ≠ u (i + 1)) :
    (residue (runStart table i) = u i ∧
      ∀ d ≤ runLength table i,
        residue (runStart table i + d) = if d % 2 = 0 then u i else u (i + 1)) ∨
    (residue (runStart table i) = u (i + 1) ∧
      ∀ d ≤ runLength table i,
        residue (runStart table i + d) = if d % 2 = 0 then u (i + 1) else u i) := by
  have hstep := (run_start_next table hi).1
  have first := run_read_of_edge table residue edges types hi (Nat.le_refl _) hstep
  have hsteps : ∀ d < runLength table i,
      (residue (runStart table i + d) = u i ∧ residue (runStart table i + d + 1) = u (i + 1)) ∨
      (residue (runStart table i + d) = u (i + 1) ∧ residue (runStart table i + d + 1) = u i) := by
    intro d hd
    unfold runLength at hd
    exact run_read_of_edge table residue edges types hi (by omega) (by omega)
  rcases first with first | first
  · exact Or.inl ⟨first.1, alternating residue _ _ _ _ hne hsteps first.1⟩
  · exact Or.inr ⟨first.1, alternating residue _ _ _ _ hne.symm
      (fun d hd => (hsteps d hd).symm) first.1⟩

theorem samples_cover_of_run_table (table : PathBlocks.RunTable kind 0) (residue : Nat → Nat)
    (edges : EdgeEndpoints residue kind) (hq : 3 ≤ q) (nEq : n = 3 * q - 3) :
    ∀ s < q, ∃ i < q, residue (3 * i) = s := by
  obtain ⟨forward, base, hbase, types⟩ := advance_endpoints table residue edges hq nEq
  let u := turnCycle q forward base
  have countLe : table.count ≤ q := table.count_le_types
  have countLeast : 2 ≤ table.count := by have h := table.length_le_three_mul; omega
  have hne : ∀ i < table.count, u i ≠ u (i + 1) :=
    fun i hi => turn_one_distinct q base i forward hq (by omega)
  have junction : ∀ i, i + 1 < table.count → residue (runStart table (i + 1)) = u (i + 1) :=
    read_junction table residue edges types (fun i hi =>
      turn_two_distinct q base i forward hq (by omega))
  have endpoints (i : Nat) (hi : i < table.count) :
      runStart table i + runLength table i = runStart table (i + 1) := by
    unfold runLength
    have h := (run_start_next table hi).1
    omega
  have parity (i : Nat) (hi : i < table.count) :
      (residue (runStart table i) = u i ∧
        ∀ d ≤ runLength table i,
          residue (runStart table i + d) = if d % 2 = 0 then u i else u (i + 1)) ∨
      (residue (runStart table i) = u (i + 1) ∧
        ∀ d ≤ runLength table i,
          residue (runStart table i + d) = if d % 2 = 0 then u (i + 1) else u i) :=
    run_alternation table residue edges types hi (hne i hi)
  have rest (i : Nat) (hi : i < table.count) (hp : 0 < i) :
      ∀ d ≤ runLength table i,
        residue (runStart table i + d) = if d % 2 = 0 then u i else u (i + 1) := by
    have entry := junction (i - 1) (by omega)
    have eq : i - 1 + 1 = i := by omega
    rw [eq] at entry
    rcases parity i hi with correct | wrong
    · exact correct.2
    · exact False.elim (hne i hi (entry.symm.trans wrong.1))
  have insideOdd : ∀ i, 0 < i → i + 1 < table.count → runLength table i ≠ 2 := by
    intro i hp hn hTwo
    have inside := rest i (by omega) hp 2 (by omega)
    have e : runStart table i + 2 = runStart table (i + 1) := by
      have h := endpoints i (by omega)
      omega
    rw [e] at inside
    have last := junction i hn
    exact hne i (by omega) (inside.symm.trans last)
  have zero : runStart table 0 = 0 := by
    rw [runStart_spec table (Nat.zero_le _)]
    exact table.first
  let runs : RunLengths q := {
    count := table.count
    length := runLength table
    start := runStart table
    startZero := zero
    startSucc := fun i hi => (endpoints i hi).symm
    total := by
      rw [runStart_spec table (Nat.le_refl _)]
      exact table.last.trans nEq
    bounds := fun i hi => run_length_bounds table hi
    insideOdd := insideOdd
    countUpper := countLe
  }
  have firstParity : ∀ d ≤ runLength table 0,
      residue (runStart table 0 + d) =
        if runLength table 0 = 2 then
          (if d % 2 = 0 then u 1 else u 0)
        else (if d % 2 = 0 then u 0 else u 1) := by
    have hb := run_length_bounds table (show 0 < table.count by omega)
    have exitZero := junction 0 (by omega)
    have endZero := endpoints 0 (by omega)
    rcases parity 0 (by omega) with regular | swapped
    · have hLength : runLength table 0 ≠ 2 := by
        intro hTwo
        have h := regular.2 (runLength table 0) (Nat.le_refl _)
        rw [endZero, hTwo] at h
        exact hne 0 (by omega) (h.symm.trans exitZero)
      intro d hd
      simpa [hLength] using regular.2 d hd
    · have hLength : runLength table 0 = 2 := by
        by_cases hTwo : runLength table 0 = 2
        · exact hTwo
        · have hOdd : ¬ runLength table 0 % 2 = 0 := by omega
          have h := swapped.2 (runLength table 0) (Nat.le_refl _)
          rw [endZero] at h
          simp only [hOdd, ite_false] at h
          exact False.elim (hne 0 (by omega) (h.symm.trans exitZero))
      intro d hd
      simpa [hLength] using swapped.2 d hd
  have proof : RunResidues runs residue := {
    cycle := u
    firstEven := by
      intro ht
      change runLength table 0 = 2 at ht
      have h := firstParity 0 (Nat.zero_le _)
      simpa [zero, table.first, ht] using h
    firstOdd := by
      intro ht
      change runLength table 0 ≠ 2 at ht
      have h := firstParity 0 (Nat.zero_le _)
      simpa [zero, table.first, ht] using h
    oddOffset := by
      intro i hi d hd odd which
      have ne : ¬ d % 2 = 0 := by omega
      rcases which with pos | zeroLength
      · simpa [runs, ne] using rest i hi pos d hd
      · by_cases h0 : i = 0
        · subst i
          change runLength table 0 ≠ 2 at zeroLength
          simpa [runs, ne, zeroLength] using firstParity d hd
        · simpa [runs, ne] using rest i hi (by omega) d hd
    evenOffset := by
      intro i hi d hd even pos
      simpa [runs, even] using rest i hi pos d hd
    covers := turn_covers q base forward hq hbase
    returns := turn_return q base forward
  }
  exact proof.samples_cover runs residue hq

theorem every_third_covers (residue : Nat → Nat) (kind : Fin n → Fin q)
    (edges : EdgeEndpoints residue kind) (hq : 3 ≤ q) (nEq : n = 3 * q - 3)
    (gap : ∀ i j, kind i = kind j → j.val ≤ i.val + 2)
    (convex : ∀ i middle j, i.val ≤ middle.val → middle.val ≤ j.val →
      kind i = kind j → kind middle = kind i) :
    ∀ s < q, ∃ i < q, residue (3 * i) = s := by
  obtain ⟨table⟩ := PathBlocks.run_table kind gap convex
  exact samples_cover_of_run_table table residue edges hq nEq

end LongestInducedPath
