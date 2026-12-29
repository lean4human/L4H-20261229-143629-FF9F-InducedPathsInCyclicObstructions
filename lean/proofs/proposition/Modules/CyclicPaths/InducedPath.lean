import CyclicPaths.GeometryBridge
import CyclicPaths.PathTypes
import CyclicPaths.ResidueRunBridge

theorem no_long_induced_path (q p : Nat) (hq : 3 ≤ q) :
    ¬ obstructionPath q p (3 * q - 2) := by
  intro path
  obtain ⟨label, inside, adjacency⟩ := normalize_obstruction_path hq path
  have nSize : q * p - 2 + 2 = q * p := by
    have bounded := inside 0
    omega
  let m := 3 * q - 3
  let word := pathResidue (by omega : 0 < q) label
  let kind := PathBlocks.edgeType word
  let residue (i : Nat) : Nat := if hi : i < m + 1 then (word ⟨i, hi⟩).val else 0
  have atIndex (i : Fin (m + 1)) : residue i.val = (word i).val := by
    exact dite_eq_left i.isLt
  have endpoints : LongestInducedPath.EdgeEndpoints residue kind := by
    intro i
    have edge := (adjacency i.castSucc i.succ).mpr (Or.inl rfl)
    have orientations := edge_residue_direction hq nSize (inside _) (inside _) edge
    have direction : word i.succ = pathResidueSucc (word i.castSucc) ∨
        word i.castSucc = pathResidueSucc (word i.succ) := by
      rcases orientations with forward | reverse
      · exact Or.inl (Fin.eq_of_val_eq forward)
      · exact Or.inr (Fin.eq_of_val_eq reverse)
    have actual := PathBlocks.edgeType_oriented word i direction
    have left : residue i.val = (word i.castSucc).val := atIndex i.castSucc
    have right : residue (i.val + 1) = (word i.succ).val := atIndex i.succ
    rw [left, right]
    rcases actual with ⟨first, second⟩ | ⟨first, second⟩
    · exact Or.inl ⟨congrArg Fin.val first, congrArg Fin.val second⟩
    · exact Or.inr ⟨congrArg Fin.val first, congrArg Fin.val second⟩
  obtain ⟨table⟩ := PathBlocks.normalized_run_table hq nSize label inside adjacency
  have samples := LongestInducedPath.samples_cover_of_run_table table residue endpoints hq rfl
  have chooseSample : ∀ s : Fin q, ∃ i : Fin (m + 1),
      (∃ k, i.val = 3 * k) ∧ (word i).val = s.val := by
    intro s
    obtain ⟨k, hk, eq⟩ := samples s.val s.isLt
    let i : Fin (m + 1) := ⟨3 * k, by dsimp [m]; omega⟩
    exact ⟨i, ⟨k, rfl⟩, (atIndex i).symm.trans eq⟩
  let pick (s : Fin q) := Classical.choose (chooseSample s)
  have picked (s : Fin q) : (∃ k, (pick s).val = 3 * k) ∧ (word (pick s)).val = s.val :=
    Classical.choose_spec (chooseSample s)
  apply no_independent_residue_cover hq nSize (fun s => label (pick s))
  · intro s
    exact inside _
  · intro s
    exact (picked s).2
  · intro s t distinct edge
    have different : pick s ≠ pick t := by
      intro same
      apply distinct
      apply Fin.eq_of_val_eq
      rw [← (picked s).2, ← (picked t).2, same]
    obtain ⟨i, hi⟩ := (picked s).1
    obtain ⟨j, hj⟩ := (picked t).1
    rcases (adjacency _ _).mp edge with h | h <;> omega

theorem conjecture_6_7 : ∀ q p : Nat, 3 ≤ q → q % 2 = 1 → 1 ≤ p →
    ¬ obstructionPath q p (3 * q - 2) := by
  intro q p hq _ _
  exact no_long_induced_path q p hq
