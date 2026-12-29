import CyclicPaths.ResidueRuns
import CyclicPaths.RunTable

namespace LongestInducedPath

def cyclicNext (q s : Nat) : Nat := (s + 1) % q

def cyclicPrev (q s : Nat) : Nat := (s + q - 1) % q

theorem nextPrev (q s : Nat) (hq : 3 ≤ q) (hs : s < q) :
    cyclicNext q (cyclicPrev q s) = s := by
  by_cases h0 : s = 0
  · subst s
    unfold cyclicNext cyclicPrev
    have less : q - 1 < q := by omega
    rw [Nat.zero_add, Nat.mod_eq_of_lt less]
    have eq : q - 1 + 1 = q := by omega
    simp [eq]
  · have he : s + q - 1 = (s - 1) + q := by omega
    unfold cyclicNext cyclicPrev
    rw [he, Nat.add_mod_right]
    rw [Nat.mod_eq_of_lt (show s - 1 < q by omega)]
    have eq : s - 1 + 1 = s := by omega
    rw [eq, Nat.mod_eq_of_lt hs]

theorem prevNext (q s : Nat) (hq : 3 ≤ q) (hs : s < q) :
    cyclicPrev q (cyclicNext q s) = s := by
  unfold cyclicPrev cyclicNext
  by_cases sh : s + 1 = q
  · rw [sh, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (show q - 1 < q by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show s + 1 < q by omega)]
    have he : s + 1 + q - 1 = s + q := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hs]

theorem next_ne_self (q s : Nat) (hq : 3 ≤ q) (hs : s < q) :
    cyclicNext q s ≠ s := by
  unfold cyclicNext
  by_cases sh : s + 1 = q
  · rw [sh, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show s + 1 < q by omega)]
    omega

theorem next_twice_ne_self (q s : Nat) (hq : 3 ≤ q) (hs : s < q) :
    cyclicNext q (cyclicNext q s) ≠ s := by
  unfold cyclicNext
  rw [Nat.mod_add_mod]
  by_cases sh : q ≤ s + 1 + 1
  · rw [Nat.mod_eq_sub_mod sh, Nat.mod_eq_of_lt (show s + 1 + 1 - q < q by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show s + 1 + 1 < q by omega)]
    omega

def directionNext (q : Nat) (forward : Bool) (s : Nat) : Nat :=
  if forward then cyclicNext q s else cyclicPrev q s

theorem directionNext_bound (q : Nat) (forward : Bool) (s : Nat) (hq : 3 ≤ q) :
    directionNext q forward s < q := by
  cases forward <;> exact Nat.mod_lt _ (by omega)

theorem directed_ne_back (q : Nat) (forward : Bool) (s : Nat) (hq : 3 ≤ q)
    (hs : s < q) : directionNext q forward (directionNext q forward s) ≠ s := by
  cases forward with
  | false =>
    change cyclicPrev q (cyclicPrev q s) ≠ s
    intro he
    have hp : cyclicPrev q s < q := Nat.mod_lt _ (by omega)
    have hx := congrArg (cyclicNext q) he
    rw [nextPrev q _ hq hp] at hx
    have hy := congrArg (cyclicNext q) hx
    rw [nextPrev q _ hq hs] at hy
    exact next_twice_ne_self q s hq hs hy.symm
  | true => exact next_twice_ne_self q s hq hs

theorem nextOrPrev_of_adjacent (q s t : Nat) (hq : 3 ≤ q)
    (hs : s < q) (ht : t < q) (hne : s ≠ t)
    (adj : ∃ x, (x = s ∨ x = cyclicNext q s) ∧ (x = t ∨ x = cyclicNext q t)) :
    t = cyclicNext q s ∨ t = cyclicPrev q s := by
  obtain ⟨x, hsx, htx⟩ := adj
  rcases hsx with hsx | hsx <;> rcases htx with htx | htx
  · exact False.elim (hne (hsx.symm.trans htx))
  · right
    rw [hsx] at htx
    rw [htx, prevNext q t hq ht]
  · exact Or.inl (htx.symm.trans hsx)
  · have hs' : cyclicNext q s = cyclicNext q t := hsx.symm.trans htx
    have he := congrArg (cyclicPrev q) hs'
    rw [prevNext q s hq hs, prevNext q t hq ht] at he
    exact False.elim (hne he)

theorem forward_fixed (q s t u : Nat) (forward : Bool) (hq : 3 ≤ q)
    (hs : s < q) (_ht : t < q) (hst : t = directionNext q forward s) (hne : u ≠ s)
    (hnext : u = cyclicNext q t ∨ u = cyclicPrev q t) : u = directionNext q forward t := by
  cases forward with
  | false =>
    change t = cyclicPrev q s at hst
    change u = cyclicPrev q t
    rcases hnext with hn | hp
    · rw [hst, nextPrev q s hq hs] at hn
      exact False.elim (hne hn)
    · exact hp
  | true =>
    change t = cyclicNext q s at hst
    change u = cyclicNext q t
    rcases hnext with hn | hp
    · exact hn
    · rw [hst, prevNext q s hq hs] at hp
      exact False.elim (hne hp)


theorem uniform_direction (q count : Nat) (types : Nat → Nat)
    (hq : 3 ≤ q) (hc : 2 ≤ count)
    (bounds : ∀ i < count, types i < q)
    (distinct : ∀ i j, i < count → j < count → types i = types j → i = j)
    (shared : ∀ i, i + 1 < count → ∃ x,
      (x = types i ∨ x = cyclicNext q (types i)) ∧
      (x = types (i + 1) ∨ x = cyclicNext q (types (i + 1)))) :
    ∃ forward : Bool, ∀ i, i + 1 < count → types (i + 1) = directionNext q forward (types i) := by
  have neighbor : ∀ i, i + 1 < count →
      types (i + 1) = cyclicNext q (types i) ∨ types (i + 1) = cyclicPrev q (types i) := by
    intro i hi
    exact nextOrPrev_of_adjacent q _ _ hq (bounds i (by omega)) (bounds (i + 1) hi)
      (fun he => by have h := distinct i (i + 1) (by omega) hi he; omega) (shared i hi)
  have propagate (forward : Bool) (first : types 1 = directionNext q forward (types 0)) :
      ∀ i, i + 1 < count → types (i + 1) = directionNext q forward (types i) := by
    intro i
    induction i with
    | zero => intro _; exact first
    | succ i ih =>
      intro hi
      have hn : types (i + 1 + 1) ≠ types i := by
        intro he
        have bad := distinct (i + 1 + 1) i hi (by omega) he
        omega
      exact forward_fixed q _ _ _ forward hq (bounds i (by omega)) (bounds (i + 1) (by omega))
        (ih (by omega)) hn (neighbor (i + 1) hi)
  rcases neighbor 0 (by omega) with hf | hb
  · exact ⟨true, propagate true hf⟩
  · exact ⟨false, propagate false hb⟩

def turnCycle (q : Nat) (forward : Bool) (base i : Nat) : Nat :=
  if forward then (base + i) % q else (base + (q - i)) % q

theorem turn_start (q base : Nat) (forward : Bool) (hb : base < q) :
    turnCycle q forward base 0 = base := by
  cases forward
  · simp [turnCycle, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · simp [turnCycle, Nat.mod_eq_of_lt hb]

theorem turn_return (q base : Nat) (forward : Bool) :
    turnCycle q forward base q = turnCycle q forward base 0 := by
  cases forward <;> simp [turnCycle, Nat.add_mod_right]

theorem turn_step (q base i : Nat) (forward : Bool) (hq : 3 ≤ q) (hi : i < q) :
    turnCycle q forward base (i + 1) = directionNext q forward (turnCycle q forward base i) := by
  cases forward
  · change (base + (q - (i + 1))) % q = cyclicPrev q ((base + (q - i)) % q)
    have leftNext : cyclicNext q ((base + (q - (i + 1))) % q) = (base + (q - i)) % q := by
      unfold cyclicNext
      rw [Nat.mod_add_mod]
      congr 1
      omega
    rw [← leftNext, prevNext q _ hq (Nat.mod_lt _ (by omega))]
  · change (base + (i + 1)) % q = cyclicNext q ((base + i) % q)
    unfold cyclicNext
    rw [Nat.mod_add_mod, Nat.add_assoc]

theorem turn_bound (q base i : Nat) (forward : Bool) (hq : 3 ≤ q) :
    turnCycle q forward base i < q := by
  cases forward <;> exact Nat.mod_lt _ (by omega)

theorem turn_covers (q base : Nat) (forward : Bool) (hq : 3 ≤ q) (hb : base < q) :
    ∀ s < q, ∃ i < q, turnCycle q forward base i = s := by
  intro s hs
  have direct : ∃ j < q, (base + j) % q = s := by
    by_cases le : base ≤ s
    · refine ⟨s - base, by omega, ?_⟩
      have he : base + (s - base) = s := by omega
      rw [he, Nat.mod_eq_of_lt hs]
    · refine ⟨q + s - base, by omega, ?_⟩
      have he : base + (q + s - base) = s + q := by omega
      rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  obtain ⟨j, hj, eq⟩ := direct
  cases forward with
  | true => exact ⟨j, hj, eq⟩
  | false =>
    by_cases h0 : j = 0
    · refine ⟨0, by omega, ?_⟩
      rw [turn_start _ _ _ hb]
      simpa [h0, Nat.mod_eq_of_lt hb] using eq
    · refine ⟨q - j, by omega, ?_⟩
      change (base + (q - (q - j))) % q = s
      have he : q - (q - j) = j := by omega
      rwa [he]

theorem turn_one_distinct (q base i : Nat) (forward : Bool) (hq : 3 ≤ q) (hi : i < q) :
    turnCycle q forward base i ≠ turnCycle q forward base (i + 1) := by
  rw [turn_step _ _ _ _ hq hi]
  have hbound := turn_bound q base i forward hq
  generalize turnCycle q forward base i = s at *
  cases forward
  · change s ≠ cyclicPrev q s
    intro he
    have ht := congrArg (cyclicNext q) he
    rw [nextPrev q s hq hbound] at ht
    exact next_ne_self q s hq hbound ht
  · exact (next_ne_self q s hq hbound).symm

theorem turn_two_distinct (q base i : Nat) (forward : Bool) (hq : 3 ≤ q) (hi : i + 1 < q) :
    turnCycle q forward base i ≠ turnCycle q forward base (i + 1 + 1) := by
  rw [turn_step _ _ _ _ hq hi, turn_step _ _ _ _ hq (by omega)]
  exact (directed_ne_back q forward _ hq (turn_bound q base i forward hq)).symm

theorem position_forward (q count : Nat) (types : Nat → Nat) (hq : 3 ≤ q)
    (hc : count ≤ q) (_hn : 2 ≤ count) (hb : ∀ i < count, types i < q)
    (steps : ∀ i, i + 1 < count → types (i + 1) = cyclicNext q (types i)) :
    ∀ i < count, types i = turnCycle q true (types 0) i := by
  intro i hi
  induction i with
  | zero => exact (turn_start q _ _ (hb 0 (by omega))).symm
  | succ i ih =>
    rw [steps i hi, ih (by omega), turn_step q _ i true hq (by omega)]
    rfl

theorem position_backward (q count : Nat) (types : Nat → Nat) (hq : 3 ≤ q)
    (hc : count ≤ q) (_hn : 2 ≤ count) (hb : ∀ i < count, types i < q)
    (steps : ∀ i, i + 1 < count → types (i + 1) = cyclicPrev q (types i)) :
    ∀ i < count, types i = turnCycle q false (cyclicNext q (types 0)) (i + 1) := by
  intro i hi
  induction i with
  | zero =>
    rw [turn_step q _ 0 false hq (by omega),
      turn_start q (cyclicNext q (types 0)) false (Nat.mod_lt _ (by omega))]
    change types 0 = cyclicPrev q (cyclicNext q (types 0))
    exact (prevNext q _ hq (hb 0 (by omega))).symm
  | succ i ih =>
    rw [steps i hi, ih (by omega), turn_step q _ (i + 1) false hq (by omega)]
    rfl

end LongestInducedPath
