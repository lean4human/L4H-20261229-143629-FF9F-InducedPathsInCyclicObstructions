
def cycleGap (n a b : Nat) : Nat :=
  (b + n - a) % n

def circleNeighbor (q p n a b : Nat) : Prop :=
  let gap := cycleGap n a b
  a ≠ b ∧ (gap = 1 ∨ gap + 1 = n ∨ ∃ j, 1 ≤ j ∧ j < p ∧ gap + 1 = q * j)

theorem cycleGap_lt {n a b : Nat} (hn : 0 < n) :
    cycleGap n a b < n := by
  exact Nat.mod_lt _ hn

theorem cycleGap_recovers {n a b : Nat} (ha : a < n) (hb : b < n) :
    (a + cycleGap n a b) % n = b := by
  unfold cycleGap
  rw [Nat.add_mod_mod]
  have identity : a + (b + n - a) = b + n := by omega
  rw [identity]
  simpa using Nat.mod_eq_of_lt hb

theorem circle_add_injective {n a x y : Nat} (ha : a < n)
    (hx : x < n) (hy : y < n)
    (equal : (a + x) % n = (a + y) % n) : x = y := by
  by_cases sx : a + x < n
  · rw [Nat.mod_eq_of_lt sx] at equal
    by_cases sy : a + y < n
    · rw [Nat.mod_eq_of_lt sy] at equal
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a + y),
          Nat.mod_eq_of_lt (by omega : a + y - n < n)] at equal
      omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a + x),
        Nat.mod_eq_of_lt (by omega : a + x - n < n)] at equal
    by_cases sy : a + y < n
    · rw [Nat.mod_eq_of_lt sy] at equal
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ a + y),
          Nat.mod_eq_of_lt (by omega : a + y - n < n)] at equal
      omega

theorem circle_rotation_injective {n a b r : Nat} (ha : a < n) (hb : b < n)
    (equal : (a + r) % n = (b + r) % n) : a = b := by
  have eq' : (r % n + a) % n = (r % n + b) % n := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_comm r a, Nat.add_comm r b]
    exact equal
  exact circle_add_injective (Nat.mod_lt _ (by omega)) ha hb eq'

theorem cycleGap_rotate {n a b : Nat} (ha : a < n) (hb : b < n) (r : Nat) :
    cycleGap n ((a + r) % n) ((b + r) % n) = cycleGap n a b := by
  have hn : 0 < n := by omega
  have hA : (a + r) % n < n := Nat.mod_lt _ hn
  have hB : (b + r) % n < n := Nat.mod_lt _ hn
  apply circle_add_injective hA (cycleGap_lt hn) (cycleGap_lt hn)
  rw [cycleGap_recovers hA hB, Nat.mod_add_mod]
  calc
    (b + r) % n = ((a + cycleGap n a b) % n + r) % n := by
      rw [cycleGap_recovers ha hb]
    _ = (a + r + cycleGap n a b) % n := by
      rw [Nat.mod_add_mod]
      congr 1
      omega

theorem circleNeighbor_rotate {q p n a b : Nat}
    (ha : a < n) (hb : b < n) (r : Nat) :
    circleNeighbor q p n ((a + r) % n) ((b + r) % n) ↔
      circleNeighbor q p n a b := by
  unfold circleNeighbor
  rw [cycleGap_rotate ha hb]
  have eq' : (a + r) % n = (b + r) % n ↔ a = b := by
    constructor
    · exact circle_rotation_injective ha hb
    · intro h
      rw [h]
  dsimp only
  simp only [ne_eq, eq']

theorem omitted_label_of_path {q p n m : Nat} (hn : 2 < n) (hm : 1 < m)
    (point : Fin m → Fin n)
    (adjacency : ∀ i j, circleNeighbor q p n (point i).val (point j).val ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ z : Fin n, ∀ i, point i ≠ z := by
  let start : Fin m := ⟨0, by omega⟩
  let center := (point start).val
  have hc : center < n := (point start).isLt
  let r := n - center
  have start_zero : (center + r) % n = 0 := by
    have ident : center + r = n := by dsimp [r]; omega
    rw [ident, Nat.mod_self]
  let right : Fin n := ⟨(center + 1) % n, Nat.mod_lt _ (by omega)⟩
  let left : Fin n := ⟨(center + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hR : (right.val + r) % n = 1 := by
    dsimp [right]
    rw [Nat.mod_add_mod]
    have ident : center + 1 + r = 1 + n := by dsimp [r]; omega
    rw [ident]
    simpa using (Nat.mod_eq_of_lt (by omega : 1 < n))
  have hL : (left.val + r) % n = n - 1 := by
    dsimp [left]
    rw [Nat.mod_add_mod]
    have ident : center + (n - 1) + r = (n - 1) + n := by dsimp [r]; omega
    rw [ident]
    simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  classical
  by_cases missing : ∃ z : Fin n, ∀ i, point i ≠ z
  · exact missing
  have covered : ∀ z : Fin n, ∃ i, point i = z := by
    intro z
    by_cases found : ∃ i, point i = z
    · exact found
    · exact False.elim (missing ⟨z, fun i hi => found ⟨i, hi⟩⟩)
  obtain ⟨i, hi⟩ := covered right
  obtain ⟨j, hj⟩ := covered left
  have adjR : circleNeighbor q p n center right.val := by
    apply (circleNeighbor_rotate hc right.isLt r).mp
    rw [start_zero, hR]
    have gap : cycleGap n 0 1 = 1 := by
      unfold cycleGap
      simpa using (Nat.mod_eq_of_lt (by omega : 1 < n))
    exact ⟨by omega, Or.inl gap⟩
  have adjL : circleNeighbor q p n center left.val := by
    apply (circleNeighbor_rotate hc left.isLt r).mp
    rw [start_zero, hL]
    have gap : cycleGap n 0 (n - 1) = n - 1 := by
      unfold cycleGap
      simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    exact ⟨by omega, Or.inr (Or.inl (by omega))⟩
  have hIndR := (adjacency start i).mp (hi ▸ adjR)
  have hIndL := (adjacency start j).mp (hj ▸ adjL)
  have i_eq_j : i = j := by
    apply Fin.eq_of_val_eq
    dsimp [start] at hIndR hIndL
    omega
  have right_left : right = left := hi.symm.trans (i_eq_j ▸ hj)
  have values := congrArg (fun z : Fin n => (z.val + r) % n) right_left
  rw [hR, hL] at values
  omega

theorem cycleGap_of_lt {n a b : Nat} (h : a < b) (hb : b < n) :
    cycleGap n a b = b - a := by
  unfold cycleGap
  have split : b + n - a = (b - a) + n := by omega
  rw [split, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cycleGap_of_gt {n a b : Nat} (h : b < a) (ha : a < n) :
    cycleGap n a b = n - (a - b) := by
  unfold cycleGap
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem symmetric_chord {q p n d : Nat} (nSize : n + 2 = q * p)
    (hd : d < n) (i : Nat) (hi : 1 ≤ i) (hp : i < p)
    (gap : d + 1 = q * i) :
    1 ≤ p - i ∧ p - i < p ∧ n - d + 1 = q * (p - i) := by
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.mul_sub]
  omega

theorem circleNeighbor_symm {q p n a b : Nat}
    (nSize : n + 2 = q * p) (ha : a < n) (hb : b < n) :
    circleNeighbor q p n a b → circleNeighbor q p n b a := by
  intro source
  obtain ⟨ne, rule⟩ := source
  refine ⟨Ne.symm ne, ?_⟩
  have sum : cycleGap n a b + cycleGap n b a = n := by
    by_cases h : a < b
    · rw [cycleGap_of_lt h hb, cycleGap_of_gt h hb]
      omega
    · have rev : b < a := by omega
      rw [cycleGap_of_gt rev ha, cycleGap_of_lt rev ha]
      omega
  rcases rule with single | last | ⟨i, hi, hp, chord⟩
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)
  · have rest := symmetric_chord nSize (cycleGap_lt (by omega)) i hi hp chord
    exact Or.inr (Or.inr ⟨p - i, rest.1, rest.2.1, by omega⟩)

theorem zero_succ_mod {q d : Nat} (hq : 3 ≤ q) :
    (d + 1) % q = 0 ↔ d % q = q - 1 := by
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
  have bound := Nat.mod_lt d (by omega : 0 < q)
  by_cases small : d % q + 1 < q
  · rw [Nat.mod_eq_of_lt small]
    omega
  · have exactFull : d % q + 1 = q := by omega
    rw [exactFull, Nat.mod_self]
    omega

theorem linear_chord {q p n d : Nat} (hq : 3 ≤ q)
    (nSize : n + 2 = q * p) (hd : d < n) :
    (∃ j, 1 ≤ j ∧ j < p ∧ d + 1 = q * j) ↔ d % q = q - 1 := by
  rw [← zero_succ_mod hq]
  constructor
  · rintro ⟨j, _, _, eq⟩
    rw [eq, Nat.mul_mod_right]
  · intro div
    have eq : d + 1 = q * ((d + 1) / q) := by
      have decomposed := Nat.mod_add_div (d + 1) q
      omega
    let j := (d + 1) / q
    have jpositive : 1 ≤ j := by
      by_cases jzero : j = 0
      · have ident : d + 1 = q * 0 := eq.trans (congrArg (q * ·) jzero)
        simp at ident
      · exact Nat.pos_of_ne_zero jzero
    have jsmall : j < p := by
      apply Nat.lt_of_mul_lt_mul_left
      show q * ((d + 1) / q) < q * p
      omega
    exact ⟨j, jpositive, jsmall, eq⟩

theorem linear_circleNeighbor {q p n a b : Nat} (hq : 3 ≤ q)
    (nSize : n + 2 = q * p) (ha : a < b) (hb : b + 1 < n) :
    circleNeighbor q p n a b ↔ b = a + 1 ∨ (b - a) % q = q - 1 := by
  unfold circleNeighbor
  dsimp only
  rw [cycleGap_of_lt ha (by omega), linear_chord hq nSize (by omega)]
  constructor
  · rintro ⟨_, one | wrap | chord⟩
    · exact Or.inl (by omega)
    · omega
    · exact Or.inr chord
  · rintro (one | chord)
    · exact ⟨by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, Or.inr (Or.inr chord)⟩

theorem ordered_residue_step {q x y : Nat} (hq : 3 ≤ q) (h : x ≤ y) :
    y % q = (x % q + 1) % q ↔ (y - x) % q = 1 := by
  have yt : y = x + (y - x) := by omega
  have lhs : y % q = (x + (y - x)) % q := congrArg (· % q) yt
  rw [lhs]
  rw [Nat.add_mod, ← Nat.add_mod_mod (x % q) 1 q, Nat.mod_eq_of_lt (by omega : 1 < q)]
  constructor
  · exact circle_add_injective (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (by omega)
  · intro eq
    rw [eq]

theorem mod_succ_distinct {q s : Nat} (hq : 3 ≤ q) (hs : s < q) :
    (s + 1) % q ≠ s := by
  by_cases short : s + 1 < q
  · rw [Nat.mod_eq_of_lt short]
    omega
  · have eq : s + 1 = q := by omega
    rw [eq, Nat.mod_self]
    omega

theorem inverse_residue_step {q x y : Nat} (hq : 3 ≤ q) (h : y ≤ x)
    (clockwise : y % q = (x % q + 1) % q) :
    (x - y) % q = q - 1 := by
  have rem : (x + 1) % q = y % q := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q), clockwise]
  have split : x + 1 = y + ((x - y) + 1) := by omega
  rw [split, Nat.add_mod] at rem
  have rem0 : (y % q + 0) % q = y % q := by
    simp
  have eq : ((x - y) + 1) % q = 0 :=
    circle_add_injective (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (by omega) (rem.trans rem0.symm)
  exact (zero_succ_mod hq).mp eq

theorem successor_threshold {q p n x y : Nat}
    (hq : 3 ≤ q) (nSize : n + 2 = q * p)
    (hx : x + 1 < n) (hy : y + 1 < n)
    (clockwise : y % q = (x % q + 1) % q) :
    circleNeighbor q p n x y ↔ y ≤ x + 1 := by
  have distinct : x ≠ y := by
    intro equal
    subst y
    exact mod_succ_distinct hq (Nat.mod_lt _ (by omega)) clockwise.symm
  by_cases xy : x < y
  · rw [linear_circleNeighbor hq nSize xy hy]
    have modulusOne := (ordered_residue_step hq (by omega)).mp clockwise
    rw [modulusOne]
    omega
  · have yx : y < x := by omega
    have back : circleNeighbor q p n y x := by
      apply (linear_circleNeighbor hq nSize yx hx).mpr
      exact Or.inr (inverse_residue_step hq (by omega) clockwise)
    exact ⟨fun _ => by omega, fun _ => circleNeighbor_symm nSize (by omega) (by omega) back⟩

theorem edge_residue_direction {q p n a b : Nat}
    (hq : 3 ≤ q) (nSize : n + 2 = q * p)
    (ha : a + 1 < n) (hb : b + 1 < n)
    (edge : circleNeighbor q p n a b) :
    b % q = (a % q + 1) % q ∨ a % q = (b % q + 1) % q := by
  have along : ∀ x y, x < y → y + 1 < n → circleNeighbor q p n x y →
      y % q = (x % q + 1) % q ∨ x % q = (y % q + 1) % q := by
    intro x y lt bound e
    have linear := (linear_circleNeighbor hq nSize lt bound).mp e
    rcases linear with next | back
    · exact Or.inl ((ordered_residue_step (x := x) (y := y) hq (by omega)).mpr (by
        have diff : y - x = 1 := by omega
        rw [diff, Nat.mod_eq_of_lt (by omega : 1 < q)]))
    · have zeros := (zero_succ_mod hq).mpr back
      have eq : y + 1 = x + ((y - x) + 1) := by omega
      have modEq : (y + 1) % q = x % q := by
        rw [eq, Nat.add_mod, zeros]
        simp
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < q)] at modEq
      exact Or.inr modEq.symm
  by_cases ab : a < b
  · exact along a b ab hb edge
  · have ba : b < a := by
      have ne := edge.1
      omega
    have edge' := circleNeighbor_symm nSize (by omega : a < n) (by omega : b < n) edge
    exact (along b a ba ha edge').symm

theorem no_independent_residue_cover {q p n : Nat} (hq : 3 ≤ q)
    (nSize : n + 2 = q * p) (x : Fin q → Nat)
    (inside : ∀ s, x s + 1 < n) (residue : ∀ s, x s % q = s.val)
    (independent : ∀ s t, s ≠ t → ¬ circleNeighbor q p n (x s) (x t)) : False := by
  let first : Fin q := ⟨0, by omega⟩
  let last : Fin q := ⟨q - 1, by omega⟩
  have increase : ∀ s t : Fin q, t.val = (s.val + 1) % q → x s + 1 < x t := by
    intro s t next
    have clockwise : x t % q = (x s % q + 1) % q := by
      rw [residue, residue, next]
    have dist : s ≠ t := by
      intro equal
      subst t
      exact mod_succ_distinct hq s.isLt next.symm
    have ht := (successor_threshold hq nSize (inside s) (inside t) clockwise).2
    have no := independent s t dist
    by_cases lt : x s + 1 < x t
    · exact lt
    · exact False.elim (no (ht (by omega)))
  have increasing : ∀ s : Nat, ∀ hs : s < q, x first ≤ x ⟨s, hs⟩ := by
    intro s
    induction s with
    | zero => intro hs; exact Nat.le_refl _
    | succ s prev =>
      intro hs
      let a : Fin q := ⟨s, by omega⟩
      let b : Fin q := ⟨s + 1, hs⟩
      have next_ab : b.val = (a.val + 1) % q := (Nat.mod_eq_of_lt hs).symm
      have smaller := prev a.isLt
      have step := increase a b next_ab
      exact Nat.le_trans smaller (Nat.le_of_lt (Nat.lt_of_succ_lt step))
  have wrap : first.val = (last.val + 1) % q := by
    have ident : last.val + 1 = q := by dsimp [last]; omega
    rw [ident, Nat.mod_self]
  have impossible := increase last first wrap
  have le : x first ≤ x last := increasing (q - 1) last.isLt
  omega

theorem normalize_circle_path {q p n m : Nat} (hn : 2 < n) (hm : 1 < m)
    (point : Fin m → Fin n)
    (injective : ∀ i j, point i = point j → i = j)
    (adjacency : ∀ i j, circleNeighbor q p n (point i).val (point j).val ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    ∃ label : Fin m → Nat,
      (∀ i, label i + 1 < n) ∧
      (∀ i j, label i = label j → i = j) ∧
      (∀ i j, circleNeighbor q p n (label i) (label j) ↔
        i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  obtain ⟨omitted, missing⟩ := omitted_label_of_path hn hm point adjacency
  let shift := n - 1 - omitted.val
  let label (i : Fin m) : Nat := ((point i).val + shift) % n
  have omittedlast : (omitted.val + shift) % n = n - 1 := by
    have iden : omitted.val + shift = n - 1 := by
      have bound := omitted.isLt
      dsimp [shift]
      omega
    rw [iden, Nat.mod_eq_of_lt (by omega)]
  refine ⟨label, ?_, ?_, ?_⟩
  · intro i
    have norm := Nat.mod_lt ((point i).val + shift) (by omega : 0 < n)
    have labelNe : label i ≠ n - 1 := by
      intro skipped
      have eq := circle_rotation_injective (point i).isLt omitted.isLt
        (skipped.trans omittedlast.symm)
      exact missing i (Fin.eq_of_val_eq eq)
    dsimp [label] at labelNe ⊢
    omega
  · intro i j equal
    apply injective i j
    apply Fin.eq_of_val_eq
    exact circle_rotation_injective (point i).isLt (point j).isLt equal
  · intro i j
    exact (circleNeighbor_rotate (point i).isLt (point j).isLt shift).trans (adjacency i j)

theorem arithmetic_circle_eq {q p n a b : Nat} (hq : 3 ≤ q)
    (nSize : n + 2 = q * p) (ha : a < n) (hb : b < n) :
    let d := max a b - min a b
    circleNeighbor q p n a b ↔ 0 < d ∧ (d = 1 ∨ d + 1 = n ∨ d % q = q - 1) := by
  have ordered : ∀ x y, x < y → y < n → (
      circleNeighbor q p n x y ↔
        0 < y - x ∧ (y - x = 1 ∨ y - x + 1 = n ∨ (y - x) % q = q - 1)) := by
    intro x y asc bound
    unfold circleNeighbor
    dsimp only
    rw [cycleGap_of_lt asc bound, linear_chord hq nSize (by omega)]
    exact and_congr (iff_of_true (by omega) (by omega)) Iff.rfl
  by_cases ab : a < b
  · dsimp only
    rw [Nat.max_eq_right (by omega), Nat.min_eq_left (by omega)]
    exact ordered a b ab hb
  · by_cases aa : a = b
    · subst b
      simp [circleNeighbor]
    · have ba : b < a := by omega
      dsimp only
      rw [Nat.max_eq_left (by omega), Nat.min_eq_right (by omega)]
      apply Iff.trans ?_ (ordered b a ba ha)
      exact ⟨circleNeighbor_symm nSize ha hb, circleNeighbor_symm nSize hb ha⟩
