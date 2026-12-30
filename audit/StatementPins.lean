import FourPointLines

/-! Restates the headline results with the definitions unfolded, so that a changed definition or
statement makes this file fail. -/

open FourPointLines

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The extremal function, fully unfolded. -/
example (n : ℕ) : numLinesWithFourPointMax n =
    sSup {m : ℕ | ∃ S : Set E, S.ncard = n ∧ S.Finite ∧
      (∀ A : Set E, A ⊆ S → A.Finite → A.ncard = 5 → ¬ Collinear ℝ A) ∧
      {L : AffineSubspace ℝ E | (∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L) ∧
        ((L : Set E) ∩ S).ncard = 4}.ncard = m} := by
  simp only [numLinesWithFourPointMax, NonCollinearFor, linesWithPointsFor, exists_prop]
  rfl

example : numLinesWithFourPointMax 0 = 0 ∧ numLinesWithFourPointMax 1 = 0 ∧
    numLinesWithFourPointMax 2 = 0 ∧ numLinesWithFourPointMax 3 = 0 :=
  ⟨max_eq_zero (by norm_num), max_eq_zero (by norm_num), max_eq_zero (by norm_num),
    max_eq_zero (by norm_num)⟩
example : numLinesWithFourPointMax 4 = 1 := max_four
example : numLinesWithFourPointMax 5 = 1 := max_five
example : numLinesWithFourPointMax 6 = 1 := max_six
example : numLinesWithFourPointMax 7 = 2 := max_seven
example : numLinesWithFourPointMax 8 = 2 := max_eight
example : numLinesWithFourPointMax 9 = 3 := max_nine
example : numLinesWithFourPointMax 10 = 5 := max_ten
example : numLinesWithFourPointMax 11 = 6 := max_eleven
example : 7 ≤ numLinesWithFourPointMax 12 ∧ numLinesWithFourPointMax 12 ≤ 9 := max_twelve_mem
example (n : ℕ) : 4 * numLinesWithFourPointMax n ≤ n * ((n - 1) / 3) := four_mul_max_le n
example (n : ℕ) : numLinesWithFourPointMax n ≤ n * (n - 1) / 12 := max_le_div_twelve n

example {α : Type*} [DecidableEq α] {P : Finset α} {B : Finset (Finset α)}
    (h1 : ∀ b ∈ B, b ⊆ P) (h2 : ∀ b ∈ B, b.card = 4)
    (h3 : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b ∩ c).card ≤ 1) (r : ℕ) :
    6 * B.card ≤ P.card.choose 2 ∧ 4 * B.card ≤ P.card * ((P.card - 1) / 3) ∧
    4 * r * B.card ≤ P.card * (r + 1).choose 2 + B.card.choose 2 ∧
    4 * B.card ≤ (B.biUnion id).card + B.card.choose 2 :=
  have h : IsLinearFourFamily P B := ⟨h1, h2, h3⟩
  ⟨h.six_mul_card_le, h.four_mul_card_le, h.moment_bound r, h.union_growth⟩

/-! Incidence defect for arbitrary block sizes, with the auxiliary definitions unfolded. -/

example {α : Type*} [DecidableEq α] {P : Finset α} {B : Finset (Finset α)}
    (h1 : ∀ b ∈ B, b ⊆ P) (h2 : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b ∩ c).card ≤ 1) (r : ℕ) :
    2 * ((B.card.choose 2 : ℕ) : ℤ) + P.card * (r * (r + 1)) =
      2 * r * ((∑ b ∈ B, b.card : ℕ) : ℤ)
      + 2 * ((B.powersetCard 2).filter
          (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b)).card
      + ∑ x ∈ P, (((B.filter (fun b => x ∈ b)).card : ℤ) - r)
          * ((B.filter (fun b => x ∈ b)).card - r - 1) :=
  (IsLinearSystem.mk h1 h2).defect_identity r

example {α : Type*} [DecidableEq α] {P : Finset α} {B : Finset (Finset α)}
    (h1 : ∀ b ∈ B, b ⊆ P) (h2 : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b ∩ c).card ≤ 1) (r : ℕ) :
    r * (∑ b ∈ B, b.card) = P.card * (r + 1).choose 2 + B.card.choose 2 ↔
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ Disjoint a b) ∧
        ∀ x ∈ P, (B.filter (fun b => x ∈ b)).card = r ∨ (B.filter (fun b => x ∈ b)).card = r + 1 :=
  (IsLinearSystem.mk h1 h2).saturation_iff r

example {α : Type*} [DecidableEq α] {P : Finset α} {B : Finset (Finset α)}
    (h1 : ∀ b ∈ B, b ⊆ P) (h2 : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b ∩ c).card ≤ 1) (r : ℕ) :
    r * (∑ b ∈ B, b.card)
      + (((B.powersetCard 2).filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b)).card
        + (P.filter (fun x => ¬ ((B.filter (fun b => x ∈ b)).card = r
            ∨ (B.filter (fun b => x ∈ b)).card = r + 1))).card)
      ≤ P.card * (r + 1).choose 2 + B.card.choose 2 :=
  (IsLinearSystem.mk h1 h2).stability r
