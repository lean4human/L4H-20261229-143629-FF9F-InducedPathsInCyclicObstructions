import CyclicPaths.Geometry

def obstructionPath (q p m : Nat) : Prop :=
  ∃ point : Fin m → Fin (q * p - 2),
    (∀ i j, point i = point j → i = j) ∧
      ∀ i j,
        let d := max (point i).val (point j).val - min (point i).val (point j).val
        (0 < d ∧ (d = 1 ∨ d + 1 = q * p - 2 ∨ d % q = q - 1)) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val

theorem no_path_if_fewer_vertices {m n : Nat} (point : Fin m → Fin n)
    (inj : ∀ i j, point i = point j → i = j) : m ≤ n := by
  let listed := (List.finRange m).map point
  have unique : listed.Nodup :=
    List.Pairwise.map point (fun i j diff same => diff (inj i j same)) (List.nodup_finRange m)
  have included : listed ⊆ List.finRange n := fun {_} _ => List.mem_finRange _
  simpa only [listed, List.length_map, List.length_finRange] using unique.length_le_of_subset included

theorem normalize_obstruction_path {q p : Nat} (hq : 3 ≤ q)
    (path : obstructionPath q p (3 * q - 2)) :
    ∃ label : Fin ((3 * q - 3) + 1) → Nat,
      (∀ i, label i + 1 < q * p - 2) ∧
      (∀ i j, circleNeighbor q p (q * p - 2) (label i) (label j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  have hsize : 3 * q - 2 = (3 * q - 3) + 1 := by omega
  rw [hsize] at path
  obtain ⟨point, inj, adjacency⟩ := path
  have nodup := no_path_if_fewer_vertices point inj
  have nq : q * p - 2 + 2 = q * p := by omega
  have circular (i j : Fin ((3 * q - 3) + 1)) :
      circleNeighbor q p (q * p - 2) (point i).val (point j).val ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val :=
    (arithmetic_circle_eq hq nq (point i).isLt (point j).isLt).trans (adjacency i j)
  obtain ⟨label, legal, _, matchEdges⟩ :=
    normalize_circle_path (by omega) (by omega) point inj circular
  exact ⟨label, legal, matchEdges⟩
