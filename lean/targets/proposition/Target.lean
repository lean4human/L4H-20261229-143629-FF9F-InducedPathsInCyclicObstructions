import Mathlib

def wishpool_target_prop : Prop := (
∀ q p : Nat, 3 ≤ q → q % 2 = 1 → 1 ≤ p →
  ¬ ∃ vertex : Fin (3 * q - 2) → Fin (q * p - 2),
    (∀ i j, vertex i = vertex j → i = j) ∧
      ∀ i j,
        let d := max (vertex i).val (vertex j).val - min (vertex i).val (vertex j).val
        (0 < d ∧ (d = 1 ∨ d + 1 = q * p - 2 ∨ d % q = q - 1)) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val
)
