
namespace LongestInducedPath

def lengthCount (length : Nat → Nat) (value : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => lengthCount length value n + if length n = value then 1 else 0

theorem lengthCount_zero_iff (length : Nat → Nat) (value n : Nat) :
    lengthCount length value n = 0 ↔ ∀ i < n, length i ≠ value := by
  induction n with
  | zero => simp [lengthCount]
  | succ n ih =>
    rw [lengthCount, Nat.add_eq_zero_iff, ih]
    by_cases h : length n = value
    · simp only [h, ite_true, Nat.one_ne_zero, and_false, false_iff]
      intro bad
      exact bad n (Nat.lt_succ_self n) h
    · simp only [h, ite_false, and_true]
      constructor
      · intro old i hi
        by_cases eq : i = n
        · simpa [eq] using h
        · exact old i (by omega)
      · intro all i hi
        exact all i (by omega)

theorem lengthCount_append_singleton (length : Nat → Nat) (value n : Nat)
    (heq : lengthCount length value n = 1) :
    ∃ k, k < n ∧ length k = value ∧ ∀ i < n, length i = value → i = k := by
  induction n with
  | zero => simp [lengthCount] at heq
  | succ n ih =>
    rw [lengthCount] at heq
    by_cases h : length n = value
    · have hn : lengthCount length value n = 0 := by simpa [h] using heq
      refine ⟨n, Nat.lt_succ_self n, h, ?_⟩
      intro i hi hval
      by_cases hne : i = n
      · exact hne
      · exact False.elim ((lengthCount_zero_iff length value n).mp hn i (by omega) hval)
    · have hprev : lengthCount length value n = 1 := by simpa [h] using heq
      obtain ⟨k, hk, hv, hu⟩ := ih hprev
      refine ⟨k, by omega, hv, ?_⟩
      intro i hi hval
      have hine : i ≠ n := by
        intro hi'
        apply h
        simpa [hi'] using hval
      exact hu i (by omega) hval

theorem lengthCount_eq_indicator (length : Nat → Nat) (value k n : Nat)
    (hk : length k = value) (hu : ∀ i < n, length i = value → i = k) :
    lengthCount length value n = if k < n then 1 else 0 := by
  induction n with
  | zero => simp [lengthCount]
  | succ n ih =>
    have hold : ∀ i < n, length i = value → i = k :=
      fun i hi hval => hu i (by omega) hval
    rw [lengthCount, ih hold]
    have heq : length n = value ↔ n = k := by
      constructor
      · exact hu n (Nat.lt_succ_self n)
      · intro hn
        simpa [hn] using hk
    simp only [heq]
    by_cases kn : k < n
    · have ka : k < n + 1 := by omega
      have ne : n ≠ k := by omega
      simp [kn, ka, ne]
    · by_cases eq : n = k
      · simp [eq]
      · have ka : ¬ k < n + 1 := by omega
        simp [kn, eq, ka]

structure RunLengths (q : Nat) where
  count : Nat
  length : Nat → Nat
  start : Nat → Nat
  startZero : start 0 = 0
  startSucc : ∀ i < count, start (i + 1) = start i + length i
  total : start count = 3 * q - 3
  bounds : ∀ i < count, 1 ≤ length i ∧ length i ≤ 3
  insideOdd : ∀ i, 0 < i → i + 1 < count → length i ≠ 2
  countUpper : count ≤ q

namespace RunLengths

theorem start_le (runs : RunLengths q) (n : Nat) (hn : n ≤ runs.count) :
    runs.start n ≤ 3 * n := by
  induction n with
  | zero => simp [runs.startZero]
  | succ n ih =>
    have hb := runs.bounds n (by omega)
    have hs := runs.startSucc n (by omega)
    specialize ih (by omega)
    omega

theorem start_mass (runs : RunLengths q) (n : Nat) (hn : n ≤ runs.count) :
    runs.start n + 2 * lengthCount runs.length 1 n + lengthCount runs.length 2 n = 3 * n := by
  induction n with
  | zero => simp [runs.startZero, lengthCount]
  | succ n ih =>
    have hb := runs.bounds n (by omega)
    have hs := runs.startSucc n (by omega)
    specialize ih (by omega)
    rw [hs, lengthCount, lengthCount]
    by_cases h1 : runs.length n = 1 <;>
      by_cases h2 : runs.length n = 2 <;>
      simp [h1, h2] <;> omega

theorem count_cases (runs : RunLengths q) (hq : 3 ≤ q) :
    runs.count = q - 1 ∨ runs.count = q := by
  have hs := runs.start_le runs.count (Nat.le_refl _)
  have ht := runs.total
  have hb := runs.countUpper
  omega

theorem packed (runs : RunLengths q) (hq : 3 ≤ q) (hcount : runs.count = q - 1) :
    (∀ i < runs.count, runs.length i = 3) ∧
      (∀ i ≤ runs.count, runs.start i = 3 * i) := by
  have hm := runs.start_mass runs.count (Nat.le_refl _)
  have ht := runs.total
  have h1 : lengthCount runs.length 1 runs.count = 0 := by omega
  have h2 : lengthCount runs.length 2 runs.count = 0 := by omega
  have hl : ∀ i < runs.count, runs.length i = 3 := by
    intro i hi
    have hb := runs.bounds i hi
    have hn1 := (lengthCount_zero_iff _ _ _).mp h1 i hi
    have hn2 := (lengthCount_zero_iff _ _ _).mp h2 i hi
    omega
  refine ⟨hl, ?_⟩
  intro i hi
  induction i with
  | zero => simp [runs.startZero]
  | succ i ih =>
    rw [runs.startSucc i (by omega), hl i (by omega), ih (by omega)]
    omega

theorem twos_prefix (runs : RunLengths q) (n : Nat)
    (hn : 1 ≤ n) (hn' : n < runs.count) :
    lengthCount runs.length 2 n = lengthCount runs.length 2 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rfl
    · rw [lengthCount, ih (by omega) (by omega)]
      have he := runs.insideOdd n (by omega) (by omega)
      simp [he]

theorem count_twos_le (runs : RunLengths q) (hc : 3 ≤ runs.count) :
    lengthCount runs.length 2 runs.count ≤ 2 := by
  have hp := runs.twos_prefix (runs.count - 1) (by omega) (by omega)
  have he : runs.count - 1 + 1 = runs.count := by omega
  have hc' : lengthCount runs.length 2 runs.count =
    lengthCount runs.length 2 (runs.count - 1) + if runs.length (runs.count - 1) = 2 then 1 else 0 := by
    rw [← he] at ⊢
    exact rfl
  rw [hc', hp]
  simp only [lengthCount, Nat.zero_add]
  split <;> split <;> omega

theorem full_profile (runs : RunLengths q) (hq : 3 ≤ q) (hcount : runs.count = q) :
    ∃ k t, k < q ∧ t < q ∧ runs.length k = 1 ∧ runs.length t = 2 ∧
      (t = 0 ∨ t + 1 = q) ∧
      (∀ i < q, runs.length i = 1 → i = k) ∧
      (∀ i < q, runs.length i = 2 → i = t) ∧
      ∀ i ≤ q, runs.start i =
        3 * i - 2 * (if k < i then 1 else 0) - (if t < i then 1 else 0) := by
  have hcount' : 3 ≤ runs.count := by omega
  have htwo := runs.count_twos_le hcount'
  have hm := runs.start_mass runs.count (Nat.le_refl _)
  have ht := runs.total
  have h1 : lengthCount runs.length 1 runs.count = 1 := by omega
  have h2 : lengthCount runs.length 2 runs.count = 1 := by omega
  obtain ⟨k, hk, hkl, hku⟩ := lengthCount_append_singleton _ _ _ h1
  obtain ⟨t, ht', htl, htu⟩ := lengthCount_append_singleton _ _ _ h2
  have tEnd : t = 0 ∨ t + 1 = q := by
    by_cases he : t = 0
    · exact Or.inl he
    · by_cases he' : t + 1 = q
      · exact Or.inr he'
      · exact False.elim (runs.insideOdd t (by omega) (by omega) htl)
  refine ⟨k, t, by omega, by omega, hkl, htl, tEnd, ?_, ?_, ?_⟩
  · exact fun i hi => hku i (by omega)
  · exact fun i hi => htu i (by omega)
  · intro i hi
    have mi := runs.start_mass i (by omega)
    rw [lengthCount_eq_indicator _ _ k _ hkl (fun j hj => hku j (by omega)),
        lengthCount_eq_indicator _ _ t _ htl (fun j hj => htu j (by omega))] at mi
    omega

end RunLengths

structure RunResidues {q : Nat} (runs : RunLengths q) (residue : Nat → Nat) where
  cycle : Nat → Nat
  firstEven : runs.length 0 = 2 → residue 0 = cycle 1
  firstOdd : runs.length 0 ≠ 2 → residue 0 = cycle 0
  oddOffset : ∀ i < runs.count, ∀ d ≤ runs.length i, d % 2 = 1 →
    (0 < i ∨ runs.length 0 ≠ 2) → residue (runs.start i + d) = cycle (i + 1)
  evenOffset : ∀ i < runs.count, ∀ d ≤ runs.length i, d % 2 = 0 → 0 < i →
    residue (runs.start i + d) = cycle i
  covers : ∀ s < q, ∃ i < q, cycle i = s
  returns : cycle q = cycle 0

namespace RunResidues

theorem samples (runs : RunLengths q) (residue : Nat → Nat)
    (r : RunResidues runs residue) (hq : 3 ≤ q) :
    ∃ shift ≤ 1, ∀ i < q, residue (3 * i) = r.cycle (i + shift) := by
  rcases runs.count_cases hq with hc | hc
  · obtain ⟨length, start⟩ := runs.packed hq hc
    have hFirst : runs.length 0 ≠ 2 := by
      rw [length 0 (by omega)]
      decide
    refine ⟨0, by decide, ?_⟩
    intro i hi
    cases i with
    | zero => simpa using r.firstOdd hFirst
    | succ i =>
      have hn : i < runs.count := by omega
      have hLength : 3 ≤ runs.length i := by simp [length i hn]
      have hOdd := r.oddOffset i hn 3 hLength (by decide) (Or.inr hFirst)
      rw [start i (by omega)] at hOdd
      have hIndex : 3 * (i + 1) = 3 * i + 3 := by omega
      simpa [hIndex] using hOdd
  · obtain ⟨k, t, hk, ht, hOne, hTwo, endTwo, onlyOne, onlyTwo, start⟩ :=
      runs.full_profile hq hc
    have other : k ≠ t := by
      intro eq
      rw [eq, hTwo] at hOne
      contradiction
    have long : ∀ i < q, i ≠ k → i ≠ t → runs.length i = 3 := by
      intro i hi hneK hneT
      have hBounds := runs.bounds i (by omega)
      have hNotOne : runs.length i ≠ 1 := fun e => hneK (onlyOne i hi e)
      have hNotTwo : runs.length i ≠ 2 := fun e => hneT (onlyTwo i hi e)
      omega
    rcases endTwo with ht0 | htLast
    · subst t
      refine ⟨1, by decide, ?_⟩
      intro i hi
      by_cases h0 : i = 0
      · simpa [h0] using r.firstEven hTwo
      · by_cases hki : k < i
        · have hLen := long i hi (by omega) h0
          have hStart := start i (by omega)
          have hlt : 0 < i := by omega
          simp [hki, hlt] at hStart
          have hAt : runs.start i + 3 = 3 * i := by omega
          have hAtRes := r.oddOffset i (by omega) 3 (by omega) (by decide) (Or.inl hlt)
          rwa [hAt] at hAtRes
        · have hStart := start i (by omega)
          have hlt : 0 < i := by omega
          simp [hki, hlt] at hStart
          have hAt : runs.start i + 1 = 3 * i := by omega
          have hBound := runs.bounds i (by omega)
          have hAtRes := r.oddOffset i (by omega) 1 hBound.1 (by decide) (Or.inl hlt)
          rwa [hAt] at hAtRes
    · have hFirst : runs.length 0 ≠ 2 := by
        intro h
        have hz := onlyTwo 0 (by omega) h
        omega
      refine ⟨0, by decide, ?_⟩
      intro i hi
      simp only [Nat.add_zero]
      by_cases h0 : i = 0
      · simpa [h0] using r.firstOdd hFirst
      · have htNot : ¬ t < i := by omega
        have hlt : 0 < i := by omega
        have hStart := start i (by omega)
        by_cases hki : k < i
        · have hLen : 2 ≤ runs.length i := by
            by_cases hit : i = t
            · simp [hit, hTwo]
            · have h3 := long i hi (by omega) hit
              omega
          simp [htNot, hki] at hStart
          have hAt : runs.start i + 2 = 3 * i := by omega
          have hAtRes := r.evenOffset i (by omega) 2 hLen (by decide) hlt
          rwa [hAt] at hAtRes
        · simp [htNot, hki] at hStart
          have hAtRes := r.evenOffset i (by omega) 0 (Nat.zero_le _) (by decide) hlt
          simpa [hStart] using hAtRes

theorem samples_cover (runs : RunLengths q) (residue : Nat → Nat)
    (r : RunResidues runs residue) (hq : 3 ≤ q) :
    ∀ s < q, ∃ i < q, residue (3 * i) = s := by
  obtain ⟨shift, hs, sample⟩ := r.samples runs residue hq
  intro s h
  obtain ⟨i, hi, he⟩ := r.covers s h
  by_cases hz : shift = 0
  · exact ⟨i, hi, by simpa [hz, he] using sample i hi⟩
  · have ho : shift = 1 := by omega
    by_cases h0 : i = 0
    · have last : q - 1 + shift = q := by omega
      refine ⟨q - 1, by omega, ?_⟩
      have result := sample (q - 1) (by omega)
      rw [last, r.returns] at result
      rw [h0] at he
      exact result.trans he
    · have earlier : i - 1 + shift = i := by omega
      refine ⟨i - 1, by omega, ?_⟩
      have result := sample (i - 1) (by omega)
      simpa [earlier, he] using result

end RunResidues
end LongestInducedPath
