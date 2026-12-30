import FourPointLines.Constructions

/-!
# Exact values for at most eleven points

The upper bounds come from the moment bounds for linear four-families.  The lower bounds come from
integer witnesses: for `4 ≤ n ≤ 10`, the first `n` of the ten points `(-(i+j), -ij)`, `i < j`, in which
the five lines `y = i x + i²`, `0 ≤ i ≤ 4`, meet; for `n = 11`, two points and the nine intersections of
three lines through each of them.  The last results describe the incidence structure forced when the
moment bound is saturated.
-/

namespace FourPointLines

/-- A set of 4 points with 1 four-point line. -/
def points4 : Finset (ℤ × ℤ) :=
   {(-1, 0), (-2, 0), (-3, 0), (-4, 0)}

/-- Pairs spanning the four-point lines of `points4`. -/
def pairs4 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((-1, 0), (-2, 0))}

theorem isWitness4 : IsWitness points4 pairs4 := by decide +kernel

theorem le_max_4 : 1 ≤ numLinesWithFourPointMax 4 := isWitness4.card_le_max

/-- A set of 5 points with 1 four-point line. -/
def points5 : Finset (ℤ × ℤ) :=
   {(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, -2)}

/-- Pairs spanning the four-point lines of `points5`. -/
def pairs5 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((-1, 0), (-2, 0))}

theorem isWitness5 : IsWitness points5 pairs5 := by decide +kernel

theorem le_max_5 : 1 ≤ numLinesWithFourPointMax 5 := isWitness5.card_le_max

/-- A set of 6 points with 1 four-point line. -/
def points6 : Finset (ℤ × ℤ) :=
   {(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, -2), (-4, -3)}

/-- Pairs spanning the four-point lines of `points6`. -/
def pairs6 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((-1, 0), (-2, 0))}

theorem isWitness6 : IsWitness points6 pairs6 := by decide +kernel

theorem le_max_6 : 1 ≤ numLinesWithFourPointMax 6 := isWitness6.card_le_max

/-- A set of 7 points with 2 four-point lines. -/
def points7 : Finset (ℤ × ℤ) :=
   {(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, -2), (-4, -3), (-5, -4)}

/-- Pairs spanning the four-point lines of `points7`. -/
def pairs7 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((-1, 0), (-2, 0)), ((-1, 0), (-3, -2))}

theorem isWitness7 : IsWitness points7 pairs7 := by decide +kernel

theorem le_max_7 : 2 ≤ numLinesWithFourPointMax 7 := isWitness7.card_le_max

/-- A set of 8 points with 2 four-point lines. -/
def points8 : Finset (ℤ × ℤ) :=
   {(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, -2), (-4, -3), (-5, -4), (-5, -6)}

/-- Pairs spanning the four-point lines of `points8`. -/
def pairs8 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((-1, 0), (-2, 0)), ((-1, 0), (-3, -2))}

theorem isWitness8 : IsWitness points8 pairs8 := by decide +kernel

theorem le_max_8 : 2 ≤ numLinesWithFourPointMax 8 := isWitness8.card_le_max

/-- A set of 9 points with 3 four-point lines. -/
def points9 : Finset (ℤ × ℤ) :=
   {(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, -2), (-4, -3), (-5, -4), (-5, -6), (-6, -8)}

/-- Pairs spanning the four-point lines of `points9`. -/
def pairs9 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((-1, 0), (-2, 0)), ((-1, 0), (-3, -2)), ((-2, 0), (-3, -2))}

theorem isWitness9 : IsWitness points9 pairs9 := by decide +kernel

theorem le_max_9 : 3 ≤ numLinesWithFourPointMax 9 := isWitness9.card_le_max

/-- A set of 10 points with 5 four-point lines. -/
def points10 : Finset (ℤ × ℤ) :=
   {(-1, 0), (-2, 0), (-3, 0), (-4, 0), (-3, -2), (-4, -3), (-5, -4), (-5, -6), (-6, -8),
    (-7, -12)}

/-- Pairs spanning the four-point lines of `points10`. -/
def pairs10 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((-1, 0), (-2, 0)), ((-1, 0), (-3, -2)), ((-2, 0), (-3, -2)), ((-3, 0), (-4, -3)),
    ((-4, 0), (-5, -4))}

theorem isWitness10 : IsWitness points10 pairs10 := by decide +kernel

theorem le_max_10 : 5 ≤ numLinesWithFourPointMax 10 := isWitness10.card_le_max

/-- A set of 11 points with 6 four-point lines. -/
def points11 : Finset (ℤ × ℤ) :=
   {(0, 0), (60, 0), (30, 30), (40, 40), (45, 45), (20, 40), (30, 60), (36, 72), (15, 45),
    (24, 72), (30, 90)}

/-- Pairs spanning the four-point lines of `points11`. -/
def pairs11 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((0, 0), (30, 30)), ((0, 0), (20, 40)), ((0, 0), (15, 45)), ((60, 0), (30, 30)),
    ((60, 0), (40, 40)), ((60, 0), (45, 45))}

theorem isWitness11 : IsWitness points11 pairs11 := by decide +kernel

theorem le_max_11 : 6 ≤ numLinesWithFourPointMax 11 := isWitness11.card_le_max

/-- A set of 12 points with 7 four-point lines. -/
def points12 : Finset (ℤ × ℤ) :=
   {(0, 0), (0, 4), (2, 4), (4, 2), (0, 6), (8, 4), (4, 8), (-2, -4), (1, 5), (-8, -4),
    (0, -2), (6, 4)}

/-- Pairs spanning the four-point lines of `points12`. -/
def pairs12 : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
   {((0, 0), (0, 4)), ((0, 0), (2, 4)), ((0, 0), (4, 2)), ((0, 4), (2, 4)),
    ((0, 4), (4, 8)), ((2, 4), (4, 2)), ((4, 2), (-2, -4))}

theorem isWitness12 : IsWitness points12 pairs12 := by decide +kernel

theorem le_max_12 : 7 ≤ numLinesWithFourPointMax 12 := isWitness12.card_le_max

/-- `t(n) = 0` for `n ≤ 3`. -/
theorem max_eq_zero {n : ℕ} (hn : n ≤ 3) : numLinesWithFourPointMax n = 0 :=
  Nat.le_zero.mp <| max_le_of_family fun P B hP hB => by
    let _ := Classical.decEq ℝ²
    exact (hB.card_eq_zero_of_le_three (hP ▸ hn)).le

/-- `t(n) ≤ 1` for `n ≤ 6`. -/
theorem max_le_one {n : ℕ} (hn : n ≤ 6) : numLinesWithFourPointMax n ≤ 1 :=
  max_le_of_family fun P B hP hB => by
    let _ := Classical.decEq ℝ²
    exact hB.card_le_one_of_le_six (hP ▸ hn)

/-- `t(n) ≤ 2` for `n ≤ 8`. -/
theorem max_le_two {n : ℕ} (hn : n ≤ 8) : numLinesWithFourPointMax n ≤ 2 :=
  max_le_of_family fun P B hP hB => by
    let _ := Classical.decEq ℝ²
    exact hB.card_le_two_of_le_eight (hP ▸ hn)

/-- `t(n) ≤ 3` for `n ≤ 9`. -/
theorem max_le_three {n : ℕ} (hn : n ≤ 9) : numLinesWithFourPointMax n ≤ 3 :=
  max_le_of_family fun P B hP hB => by
    let _ := Classical.decEq ℝ²
    exact hB.card_le_three_of_le_nine (hP ▸ hn)

/-- `t(n) ≤ 5` for `n ≤ 10`. -/
theorem max_le_five {n : ℕ} (hn : n ≤ 10) : numLinesWithFourPointMax n ≤ 5 :=
  max_le_of_family fun P B hP hB => by
    let _ := Classical.decEq ℝ²
    exact hB.card_le_five_of_le_ten (hP ▸ hn)

/-- `t(n) ≤ 6` for `n ≤ 11`. -/
theorem max_le_six {n : ℕ} (hn : n ≤ 11) : numLinesWithFourPointMax n ≤ 6 :=
  max_le_of_family fun P B hP hB => by
    let _ := Classical.decEq ℝ²
    exact hB.card_le_six_of_le_eleven (hP ▸ hn)

theorem max_four : numLinesWithFourPointMax 4 = 1 :=
  le_antisymm (max_le_one (by norm_num)) le_max_4

theorem max_five : numLinesWithFourPointMax 5 = 1 :=
  le_antisymm (max_le_one (by norm_num)) le_max_5

theorem max_six : numLinesWithFourPointMax 6 = 1 :=
  le_antisymm (max_le_one (by norm_num)) le_max_6

theorem max_seven : numLinesWithFourPointMax 7 = 2 :=
  le_antisymm (max_le_two (by norm_num)) le_max_7

theorem max_eight : numLinesWithFourPointMax 8 = 2 :=
  le_antisymm (max_le_two (by norm_num)) le_max_8

theorem max_nine : numLinesWithFourPointMax 9 = 3 :=
  le_antisymm (max_le_three (by norm_num)) le_max_9

theorem max_ten : numLinesWithFourPointMax 10 = 5 :=
  le_antisymm (max_le_five (by norm_num)) le_max_10

theorem max_eleven : numLinesWithFourPointMax 11 = 6 :=
  le_antisymm (max_le_six (by norm_num)) le_max_11

/-- For twelve points only the range `7 ≤ t(12) ≤ 9` is proved here. -/
theorem max_twelve_mem : 7 ≤ numLinesWithFourPointMax 12 ∧ numLinesWithFourPointMax 12 ≤ 9 :=
  ⟨le_max_12, by have := four_mul_max_le 12; omega⟩

/-- **Exact values** of the extremal function for all `n ≤ 11`. -/
theorem max_values :
    (List.range 12).map numLinesWithFourPointMax = [0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 5, 6] := by
  have h (n : ℕ) (hn : n ≤ 3) := max_eq_zero hn
  simp [List.range_succ, h 0, h 1, h 2, h 3, max_four, max_five, max_six, max_seven, max_eight,
    max_nine, max_ten, max_eleven]

/-- **Extremal ten-point sets.**  If ten points of the plane have five four-point lines (the maximum when
no five are collinear), then every point lies on exactly two of the lines and any two lines meet in a
point of the set: the set consists of the ten pairwise intersections of the five lines. -/
theorem plane_ten_five (P : Finset ℝ²) (hP : P.card = 10)
    (ht : (linesWithPointsFor 4 (P : Set ℝ²)).ncard = 5) :
    (∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∀ M ∈ linesWithPointsFor 4 (P : Set ℝ²), L ≠ M →
      ∃ x ∈ P, x ∈ L ∧ x ∈ M) ∧
    ∀ x ∈ P, {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = 2 := by
  obtain ⟨h1, h2, -⟩ := plane_saturated P (r := 2) (by rw [hP, ht]; rfl)
  obtain ⟨-, h3, -⟩ := plane_saturated P (r := 1) (by rw [hP, ht]; rfl)
  refine ⟨h1, fun x hx => ?_⟩
  have := h2 x hx
  have := h3 x hx
  omega

/-- **Extremal eleven-point sets.**  With six four-point lines, any two lines meet in a point of the set,
and exactly two points lie on three lines while all others lie on two. -/
theorem plane_eleven_six (P : Finset ℝ²) (hP : P.card = 11)
    (ht : (linesWithPointsFor 4 (P : Set ℝ²)).ncard = 6) :
    (∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∀ M ∈ linesWithPointsFor 4 (P : Set ℝ²), L ≠ M →
      ∃ x ∈ P, x ∈ L ∧ x ∈ M) ∧
    (∀ x ∈ P, {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = 2 ∨
      {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = 3) ∧
    {x ∈ (P : Set ℝ²) | {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = 3}.ncard = 2 := by
  obtain ⟨h1, h2, h3⟩ := plane_saturated P (r := 2) (by rw [hP, ht]; rfl)
  exact ⟨h1, h2, by rw [hP, ht] at h3; exact Nat.add_left_cancel (n := 22) h3⟩

/-- **Twelve points, eight lines** (necessary structure only; existence is not decided here): any two
lines meet in a point of the set, and exactly eight points lie on three lines, the others on two. -/
theorem plane_twelve_eight (P : Finset ℝ²) (hP : P.card = 12)
    (ht : (linesWithPointsFor 4 (P : Set ℝ²)).ncard = 8) :
    (∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∀ M ∈ linesWithPointsFor 4 (P : Set ℝ²), L ≠ M →
      ∃ x ∈ P, x ∈ L ∧ x ∈ M) ∧
    (∀ x ∈ P, {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = 2 ∨
      {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = 3) ∧
    {x ∈ (P : Set ℝ²) | {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = 3}.ncard = 8 := by
  obtain ⟨h1, h2, h3⟩ := plane_saturated P (r := 2) (by rw [hP, ht]; rfl)
  exact ⟨h1, h2, by rw [hP, ht] at h3; exact Nat.add_left_cancel (n := 24) h3⟩

/-- **Twelve points, nine lines** (necessary structure only; existence is not decided here): any two
lines meet in a point of the set and every point lies on exactly three lines. -/
theorem plane_twelve_nine (P : Finset ℝ²) (hP : P.card = 12)
    (ht : (linesWithPointsFor 4 (P : Set ℝ²)).ncard = 9) :
    (∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∀ M ∈ linesWithPointsFor 4 (P : Set ℝ²), L ≠ M →
      ∃ x ∈ P, x ∈ L ∧ x ∈ M) ∧
    ∀ x ∈ P, {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = 3 := by
  obtain ⟨h1, h2, -⟩ := plane_saturated P (r := 2) (by rw [hP, ht]; rfl)
  obtain ⟨-, h3, -⟩ := plane_saturated P (r := 3) (by rw [hP, ht]; rfl)
  refine ⟨h1, fun x hx => ?_⟩
  have := h2 x hx
  have := h3 x hx
  omega

end FourPointLines
