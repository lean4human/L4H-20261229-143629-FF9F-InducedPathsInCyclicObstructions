
def PathBlocks.sameEnds {α : Type u} (a b c d : α) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def PathBlocks.hasCrossEdge {n : Nat}
    (adj : Fin (n + 1) → Fin (n + 1) → Prop) (i j : Fin n) : Prop :=
  adj i.castSucc j.castSucc ∨ adj i.castSucc j.succ ∨
    adj i.succ j.castSucc ∨ adj i.succ j.succ

theorem PathBlocks.gap_le_two {n : Nat} {β : Type v}
    (kind : Fin n → β) (adj : Fin (n + 1) → Fin (n + 1) → Prop)
    (nonconsecutive : ∀ a b, a.val + 1 < b.val → ¬ adj a b)
    (sameTypeCross : ∀ i j, kind i = kind j → PathBlocks.hasCrossEdge adj i j)
    {i j : Fin n} (same : kind i = kind j) : j.val ≤ i.val + 2 := by
  apply Nat.le_of_not_gt
  intro hgap
  rcases sameTypeCross i j same with ha | hb | hc | hd
  · exact nonconsecutive i.castSucc j.castSucc (by simpa using (show i.val + 1 < j.val by omega)) ha
  · exact nonconsecutive i.castSucc j.succ (by simpa using (show i.val + 1 < j.val + 1 by omega)) hb
  · exact nonconsecutive i.succ j.castSucc (by simpa using hgap) hc
  · exact nonconsecutive i.succ j.succ (by change (i.val + 1) + 1 < j.val + 1; omega) hd

theorem PathBlocks.fill_gap_two {n : Nat} {α : Type u} {β : Type v}
    (word : Fin (n + 1) → α) (kind : Fin n → β)
    (distinctEnds : ∀ k : Fin n, word k.castSucc ≠ word k.succ)
    (type_iff_ends : ∀ a b, kind a = kind b ↔
      PathBlocks.sameEnds (word a.castSucc) (word a.succ) (word b.castSucc) (word b.succ))
    {i middle j : Fin n} (him : middle.val = i.val + 1)
    (hmj : j.val = middle.val + 1) (same : kind i = kind j) :
    kind middle = kind i := by
  have first_shared : middle.castSucc = i.succ := Fin.ext him
  have second_shared : middle.succ = j.castSucc := Fin.ext hmj.symm
  apply (type_iff_ends middle i).mpr
  rw [first_shared, second_shared]
  rcases (type_iff_ends i j).mp same with h | h
  · exact Or.inr ⟨rfl, h.1.symm⟩
  · exact False.elim (distinctEnds middle (by rw [first_shared, second_shared, h.2]))

theorem PathBlocks.type_convex {n : Nat} {α : Type u} {β : Type v}
    (word : Fin (n + 1) → α) (kind : Fin n → β)
    (distinctEnds : ∀ k : Fin n, word k.castSucc ≠ word k.succ)
    (type_iff_ends : ∀ a b, kind a = kind b ↔
      PathBlocks.sameEnds (word a.castSucc) (word a.succ) (word b.castSucc) (word b.succ))
    (gap : ∀ i j, kind i = kind j → j.val ≤ i.val + 2)
    {i middle j : Fin n} (him : i.val ≤ middle.val)
    (hmj : middle.val ≤ j.val) (same : kind i = kind j) :
    kind middle = kind i := by
  by_cases left : middle = i
  · rw [left]
  by_cases right : middle = j
  · rw [right, same]
  have leftVal : middle.val ≠ i.val := fun eq => left (Fin.ext eq)
  have rightVal : middle.val ≠ j.val := fun eq => right (Fin.ext eq)
  have hgap := gap i j same
  exact PathBlocks.fill_gap_two word kind distinctEnds type_iff_ends
    (by omega) (by omega) same

theorem PathBlocks.minimum_index {n : Nat} (p : Fin n → Prop)
    (witness : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → i.val ≤ j.val := by
  obtain ⟨w, hw⟩ := witness
  have inductionBound (b : Nat) :
      ∀ w : Fin n, w.val ≤ b → p w →
        ∃ i, p i ∧ ∀ j, p j → i.val ≤ j.val := by
    induction b with
    | zero =>
      intro w hbound hw
      refine ⟨w, hw, ?_⟩
      intro j _
      omega
    | succ b ih =>
      intro w hbound hw
      classical
      by_cases earlier : ∃ j : Fin n, p j ∧ j.val ≤ b
      · obtain ⟨j, hj, hb⟩ := earlier
        exact ih j hb hj
      · refine ⟨w, hw, ?_⟩
        intro j hj
        have noEarlier : ¬ j.val ≤ b := fun hb => earlier ⟨j, hj, hb⟩
        omega
  exact inductionBound w.val w (Nat.le_refl _) hw

theorem PathBlocks.maximum_index {n : Nat} (p : Fin n → Prop)
    (witness : ∃ i, p i) : ∃ i, p i ∧ ∀ j, p j → j.val ≤ i.val := by
  obtain ⟨i, hi, least⟩ :=
    PathBlocks.minimum_index (fun j => p j.rev) (by
      obtain ⟨w, hw⟩ := witness
      exact ⟨w.rev, by simpa using hw⟩)
  refine ⟨i.rev, hi, ?_⟩
  intro j hj
  have compar := least j.rev (by simpa using hj)
  simp only [Fin.val_rev] at compar ⊢
  have hi' := i.isLt
  have hj' := j.isLt
  omega

theorem PathBlocks.maximal_interval {n : Nat} {β : Type v}
    (kind : Fin n → β) (pivot : Fin n)
    (gap : ∀ i j, kind i = kind j → j.val ≤ i.val + 2)
    (convex : ∀ i middle j, i.val ≤ middle.val → middle.val ≤ j.val →
      kind i = kind j → kind middle = kind i) :
    ∃ left right : Fin n, left.val ≤ pivot.val ∧ pivot.val ≤ right.val ∧
      right.val ≤ left.val + 2 ∧
      ∀ k, kind k = kind pivot ↔ left.val ≤ k.val ∧ k.val ≤ right.val := by
  have witness : ∃ k, kind k = kind pivot := ⟨pivot, rfl⟩
  obtain ⟨left, hleft, least⟩ := PathBlocks.minimum_index _ witness
  obtain ⟨right, hright, greatest⟩ := PathBlocks.maximum_index _ witness
  refine ⟨left, right, least pivot rfl, greatest pivot rfl,
    gap left right (hleft.trans hright.symm), ?_⟩
  intro k
  constructor
  · intro hk
    exact ⟨least k hk, greatest k hk⟩
  · rintro ⟨hkleft, hkright⟩
    exact (convex left k right hkleft hkright (hleft.trans hright.symm)).trans hleft

theorem PathBlocks.interval_unique {n : Nat} {β : Type v}
    (kind : Fin n → β) (pivot : Fin n) {a b a' b' : Fin n}
    (hab : a.val ≤ b.val) (hab' : a'.val ≤ b'.val)
    (first : ∀ k, kind k = kind pivot ↔ a.val ≤ k.val ∧ k.val ≤ b.val)
    (second : ∀ k, kind k = kind pivot ↔ a'.val ≤ k.val ∧ k.val ≤ b'.val) :
    a = a' ∧ b = b' := by
  have h₁ := (second a).mp ((first a).mpr ⟨Nat.le_refl _, hab⟩)
  have h₂ := (first a').mp ((second a').mpr ⟨Nat.le_refl _, hab'⟩)
  have h₃ := (second b).mp ((first b).mpr ⟨hab, Nat.le_refl _⟩)
  have h₄ := (first b').mp ((second b').mpr ⟨hab', Nat.le_refl _⟩)
  exact ⟨Fin.ext (Nat.le_antisymm h₂.1 h₁.1),
    Fin.ext (Nat.le_antisymm h₃.2 h₄.2)⟩

theorem PathBlocks.cross_of_threshold {n : Nat} {β : Type v}
    (kind : Fin n → β) (label : Fin (n + 1) → Nat)
    (adj : Fin (n + 1) → Fin (n + 1) → Prop)
    (symmetric : ∀ u v, adj u v → adj v u)
    (src snk : Fin n → Fin (n + 1))
    (src_end : ∀ i, src i = i.castSucc ∨ src i = i.succ)
    (snk_end : ∀ i, snk i = i.castSucc ∨ snk i = i.succ)
    (edge : ∀ i, adj (src i) (snk i))
    (threshold : ∀ i j, kind i = kind j →
      (adj (src i) (snk j) ↔ label (snk j) ≤ label (src i) + 1))
    {i j : Fin n} (same : kind i = kind j) :
    PathBlocks.hasCrossEdge adj i j := by
  have adjacentI := (threshold i i rfl).mp (edge i)
  have adjacentJ := (threshold j j rfl).mp (edge j)
  by_cases cross : label (snk j) ≤ label (src i) + 1
  · have h := (threshold i j same).mpr cross
    rcases src_end i with hi | hi <;> rcases snk_end j with hj | hj <;>
      rw [hi, hj] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · have other : label (snk i) ≤ label (src j) + 1 := by omega
    have h := symmetric _ _ ((threshold j i same.symm).mpr other)
    rcases snk_end i with hi | hi <;> rcases src_end j with hj | hj <;>
      rw [hi, hj] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))

theorem PathBlocks.intervals_disjoint {n : Nat} {β : Type v}
    (kind : Fin n → β) {x y a b c d : Fin n}
    (hxy : kind x ≠ kind y) (hab : a.val ≤ b.val) (hcd : c.val ≤ d.val)
    (first : ∀ k, kind k = kind x ↔ a.val ≤ k.val ∧ k.val ≤ b.val)
    (second : ∀ k, kind k = kind y ↔ c.val ≤ k.val ∧ k.val ≤ d.val) :
    b.val < c.val ∨ d.val < a.val := by
  by_cases h : b.val < c.val
  · exact Or.inl h
  · right
    apply Nat.lt_of_not_ge
    intro edge
    by_cases ac : a.val ≤ c.val
    · have atFirst := (first c).mpr ⟨ac, by omega⟩
      have atSecond := (second c).mpr ⟨Nat.le_refl _, hcd⟩
      exact hxy (atFirst.symm.trans atSecond)
    · have atFirst := (first a).mpr ⟨Nat.le_refl _, hab⟩
      have atSecond := (second a).mpr ⟨by omega, edge⟩
      exact hxy (atFirst.symm.trans atSecond)
