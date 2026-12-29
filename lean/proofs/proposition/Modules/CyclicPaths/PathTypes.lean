import CyclicPaths.Geometry
import CyclicPaths.RunTable

def residueAfter (q a : Nat) : Nat := (a + 1) % q

theorem residueAfter_ne_twice {q a b : Nat} (hq : 3 ≤ q) (ha : a < q)
    (ab : b = residueAfter q a) : a ≠ residueAfter q b := by
  intro ba
  unfold residueAfter at ab ba
  rw [ab, Nat.mod_add_mod] at ba
  have equal : (a + 0) % q = (a + 2) % q := by
    simpa [Nat.mod_eq_of_lt ha] using ba
  have zero_two := circle_add_injective ha (by omega : 0 < q) (by omega : 2 < q) equal
  omega

def pathResidue {m q : Nat} (hq : 0 < q) (label : Fin (m + 1) → Nat)
    (i : Fin (m + 1)) : Fin q :=
  ⟨label i % q, Nat.mod_lt _ hq⟩

def pathResidueSucc {q : Nat} (s : Fin q) : Fin q :=
  ⟨residueAfter q s.val, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) s.isLt)⟩

theorem pathResidueSucc_not_two {q : Nat} (hq : 3 ≤ q) (a : Fin q) :
    a ≠ pathResidueSucc (pathResidueSucc a) := by
  intro eq
  exact (residueAfter_ne_twice hq a.isLt (show (pathResidueSucc a).val = residueAfter q a.val from rfl))
    (congrArg Fin.val eq)

theorem pathResidueSucc_not_fixed {q : Nat} (hq : 3 ≤ q) (a : Fin q) :
    pathResidueSucc a ≠ a := by
  intro eq
  exact mod_succ_distinct hq a.isLt (congrArg Fin.val eq)

def PathBlocks.edgeType {m q : Nat} (word : Fin (m + 1) → Fin q) (i : Fin m) : Fin q :=
  if word i.succ = pathResidueSucc (word i.castSucc) then word i.castSucc else word i.succ

theorem PathBlocks.edgeType_oriented {m q : Nat} (word : Fin (m + 1) → Fin q)
    (i : Fin m) (direction : word i.succ = pathResidueSucc (word i.castSucc) ∨
      word i.castSucc = pathResidueSucc (word i.succ)) :
    PathBlocks.sameEnds (word i.castSucc) (word i.succ) (PathBlocks.edgeType word i)
      (pathResidueSucc (PathBlocks.edgeType word i)) := by
  unfold PathBlocks.edgeType
  split
  · rename_i forward
    exact Or.inl ⟨rfl, forward⟩
  · rename_i forward
    exact Or.inr ⟨direction.resolve_left forward, rfl⟩

theorem PathBlocks.type_eq_iff_ends {m q : Nat} (hq : 3 ≤ q)
    (word : Fin (m + 1) → Fin q)
    (direction : ∀ i : Fin m, word i.succ = pathResidueSucc (word i.castSucc) ∨
      word i.castSucc = pathResidueSucc (word i.succ))
    (i j : Fin m) :
    PathBlocks.edgeType word i = PathBlocks.edgeType word j ↔
      PathBlocks.sameEnds (word i.castSucc) (word i.succ) (word j.castSucc) (word j.succ) := by
  have oi := PathBlocks.edgeType_oriented word i (direction i)
  have oj := PathBlocks.edgeType_oriented word j (direction j)
  have equalOrOther : ∀ a b : Fin q,
      PathBlocks.sameEnds a (pathResidueSucc a) b (pathResidueSucc b) → a = b := by
    intro a b equality
    rcases equality with ⟨same, _⟩ | ⟨reverse, next⟩
    · exact same
    · exact False.elim (pathResidueSucc_not_two hq a (next ▸ reverse))
  constructor
  · intro eql
    rcases oi with ⟨ia, ib⟩ | ⟨ia, ib⟩ <;>
      rcases oj with ⟨ja, jb⟩ | ⟨ja, jb⟩ <;>
      rw [ia, ib, ja, jb, eql]
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · intro ends
    rcases oi with ⟨ia, ib⟩ | ⟨ia, ib⟩ <;>
      rcases oj with ⟨ja, jb⟩ | ⟨ja, jb⟩ <;>
      rw [ia, ib, ja, jb] at ends
    · exact equalOrOther _ _ ends
    · rcases ends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact equalOrOther _ _ (Or.inr ⟨h₁, h₂⟩)
      · exact h₁
    · rcases ends with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact equalOrOther _ _ (Or.inr ⟨h₂, h₁⟩)
      · exact h₂
    · rcases ends with ⟨_, h₂⟩ | ⟨h₁, h₂⟩
      · exact h₂
      · exact equalOrOther _ _ (Or.inr ⟨h₂, h₁⟩)

def PathBlocks.orientedStart {m q : Nat} (word : Fin (m + 1) → Fin q)
    (i : Fin m) : Fin (m + 1) :=
  if word i.succ = pathResidueSucc (word i.castSucc) then i.castSucc else i.succ

def PathBlocks.orientedStop {m q : Nat} (word : Fin (m + 1) → Fin q)
    (i : Fin m) : Fin (m + 1) :=
  if word i.succ = pathResidueSucc (word i.castSucc) then i.succ else i.castSucc

theorem PathBlocks.oriented_edge {m q : Nat} (word : Fin (m + 1) → Fin q)
    (i : Fin m) :
    PathBlocks.sameEnds (PathBlocks.orientedStart word i) (PathBlocks.orientedStop word i)
      i.castSucc i.succ := by
  unfold PathBlocks.orientedStart PathBlocks.orientedStop
  split <;> simp_all [PathBlocks.sameEnds]

theorem PathBlocks.oriented_residues {m q : Nat}
    (word : Fin (m + 1) → Fin q)
    (i : Fin m) (direction : word i.succ = pathResidueSucc (word i.castSucc) ∨
      word i.castSucc = pathResidueSucc (word i.succ)) :
    word (PathBlocks.orientedStart word i) = PathBlocks.edgeType word i ∧
      word (PathBlocks.orientedStop word i) = pathResidueSucc (PathBlocks.edgeType word i) := by
  unfold PathBlocks.orientedStart PathBlocks.orientedStop PathBlocks.edgeType
  split <;> simp_all

theorem PathBlocks.normalized_run_table {m q p n : Nat} (hq : 3 ≤ q)
    (nSize : n + 2 = q * p) (label : Fin (m + 1) → Nat)
    (inside : ∀ i, label i + 1 < n)
    (adjacency : ∀ i j, circleNeighbor q p n (label i) (label j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    Nonempty (PathBlocks.RunTable (PathBlocks.edgeType (pathResidue (by omega : 0 < q) label)) 0) := by
  let word := pathResidue (by omega : 0 < q) label
  let kind := PathBlocks.edgeType word
  let near (i j : Fin (m + 1)) := circleNeighbor q p n (label i) (label j)
  have direction (i : Fin m) : word i.succ = pathResidueSucc (word i.castSucc) ∨
      word i.castSucc = pathResidueSucc (word i.succ) := by
    have edge := (adjacency i.castSucc i.succ).mpr (Or.inl rfl)
    have orientations := edge_residue_direction hq nSize (inside _) (inside _) edge
    rcases orientations with forward | reverse
    · exact Or.inl (Fin.eq_of_val_eq forward)
    · exact Or.inr (Fin.eq_of_val_eq reverse)
  have sameEnds := PathBlocks.type_eq_iff_ends hq word direction
  have distinctEnds (i : Fin m) : word i.castSucc ≠ word i.succ := by
    intro same
    rcases direction i with d | d
    · exact pathResidueSucc_not_fixed hq _ (d.symm.trans same.symm)
    · exact pathResidueSucc_not_fixed hq _ (d.symm.trans same)
  let src := PathBlocks.orientedStart word
  let snk := PathBlocks.orientedStop word
  have src_end (i : Fin m) : src i = i.castSucc ∨ src i = i.succ :=
    (PathBlocks.oriented_edge word i).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have snk_end (i : Fin m) : snk i = i.castSucc ∨ snk i = i.succ :=
    (PathBlocks.oriented_edge word i).elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)
  have edge (i : Fin m) : near (src i) (snk i) := by
    change near (PathBlocks.orientedStart word i) (PathBlocks.orientedStop word i)
    have d := PathBlocks.oriented_edge word i
    rcases d with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
      exact (adjacency _ _).mpr (Or.inl rfl)
    · rw [h₁, h₂]
      exact (adjacency _ _).mpr (Or.inr rfl)
  have threshold (i j : Fin m) (same : kind i = kind j) :
      near (src i) (snk j) ↔ label (snk j) ≤ label (src i) + 1 := by
    have srcRes := (PathBlocks.oriented_residues word i (direction i)).1
    have snkRes := (PathBlocks.oriented_residues word j (direction j)).2
    have eq : word (snk j) = pathResidueSucc (word (src i)) :=
      snkRes.trans (congrArg pathResidueSucc (same.symm.trans srcRes.symm))
    exact successor_threshold hq nSize (inside _) (inside _) (congrArg Fin.val eq)
  have cross : ∀ i j, kind i = kind j → PathBlocks.hasCrossEdge near i j := by
    intro i j eq
    apply PathBlocks.cross_of_threshold kind label near ?_ src snk src_end snk_end edge threshold eq
    intro u v hn
    exact circleNeighbor_symm nSize (by have := inside u; omega) (by have := inside v; omega) hn
  have gap (i j : Fin m) (same : kind i = kind j) : j.val ≤ i.val + 2 := by
    apply PathBlocks.gap_le_two kind near ?_ cross same
    intro a b far hab
    rcases (adjacency _ _).mp hab with h | h <;> omega
  apply PathBlocks.run_table kind gap
  intro i middle j hj hk eq
  exact PathBlocks.type_convex word kind distinctEnds sameEnds gap hj hk eq
