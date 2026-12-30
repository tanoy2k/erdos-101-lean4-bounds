import FourPointLines.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Second-moment and union-growth obstructions

The collision packing `∑ C(deg p, 2) ≤ C(k, 2)` is combined with the integral tangent-line
inequality `r d ≤ C(r+1, 2) + C(d, 2)`.  The exact form, for arbitrary block sizes, is
`IsLinearSystem.defect_identity`, with its equality case `saturation_iff` and `stability`.
-/

namespace FourPointLines

open Finset

/-- Integral tangent-line inequality for `d ↦ C(d, 2)`; it says `(d - r)(d - r - 1) ≥ 0`. -/
theorem mul_le_choose_add_choose (r d : ℕ) : r * d ≤ (r + 1).choose 2 + d.choose 2 := by
  have key : ∀ n : ℕ, 2 * ((n.choose 2 : ℕ) : ℤ) = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      push_cast
      linarith
  have h1 := key (r + 1)
  have h2 := key d
  have h3 : (0 : ℤ) ≤ ((d : ℤ) - r) * (d - r - 1) := by
    rcases Nat.lt_or_ge r d with h | h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  push_cast at h1
  zify
  nlinarith

namespace IsLinearFourFamily

variable {α : Type*} [DecidableEq α] {P : Finset α} {B : Finset (Finset α)}

/-- **Second-moment bound**, for every natural `r`: `4 r k ≤ n C(r+1, 2) + C(k, 2)`. -/
theorem moment_bound (h : IsLinearFourFamily P B) (r : ℕ) :
    4 * r * B.card ≤ P.card * (r + 1).choose 2 + B.card.choose 2 := by
  calc 4 * r * B.card = ∑ p ∈ P, r * degree B p := by
        rw [← Finset.mul_sum, h.sum_degree]; ring
    _ ≤ ∑ p ∈ P, ((r + 1).choose 2 + (degree B p).choose 2) :=
        Finset.sum_le_sum fun p _ => mul_le_choose_add_choose r _
    _ = P.card * (r + 1).choose 2 + ∑ p ∈ P, (degree B p).choose 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_left h.sum_choose_degree_le _

/-- The case `r = 2`: `8 k ≤ 3 n + C(k, 2)`. -/
theorem eight_mul_card_le (h : IsLinearFourFamily P B) :
    8 * B.card ≤ 3 * P.card + B.card.choose 2 := by
  have h1 := h.moment_bound 2
  have h2 : (2 + 1).choose 2 = 3 := rfl
  rw [h2] at h1
  omega

/-- **Union growth**: `k` distinct blocks cover at least `4 k - C(k, 2)` points. -/
theorem union_growth (h : IsLinearFourFamily P B) :
    4 * B.card ≤ (B.biUnion id).card + B.card.choose 2 := by
  have h1 := h.restrict_union.moment_bound 1
  have h2 : (1 + 1).choose 2 = 1 := rfl
  rw [h2] at h1
  omega

/-- **Exclusion by a fixed-size subfamily.**  If `k + 1` blocks violate some moment bound, then every
linear four-family on `P` has at most `k` blocks.  A subfamily of size exactly `k + 1` is extracted,
because the moment bound is not monotone in the number of blocks. -/
theorem card_le_of_moment (h : IsLinearFourFamily P B) (r k : ℕ)
    (hv : P.card * (r + 1).choose 2 + (k + 1).choose 2 < 4 * r * (k + 1)) : B.card ≤ k := by
  by_contra hk
  obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ B.card by omega)
  have := (h.mono hC).moment_bound r
  rw [hcard] at this
  omega

theorem card_eq_zero_of_le_three (h : IsLinearFourFamily P B) (hP : P.card ≤ 3) : B.card = 0 :=
  Nat.le_zero.mp <| h.card_le_of_moment 1 0 (by simp [Nat.choose]; omega)

theorem card_le_one_of_le_six (h : IsLinearFourFamily P B) (hP : P.card ≤ 6) : B.card ≤ 1 :=
  h.card_le_of_moment 1 1 (by simp [Nat.choose]; omega)

theorem card_le_two_of_le_eight (h : IsLinearFourFamily P B) (hP : P.card ≤ 8) : B.card ≤ 2 :=
  h.card_le_of_moment 1 2 (by simp [Nat.choose]; omega)

theorem card_le_three_of_le_nine (h : IsLinearFourFamily P B) (hP : P.card ≤ 9) : B.card ≤ 3 :=
  h.card_le_of_moment 1 3 (by simp [Nat.choose]; omega)

theorem card_le_five_of_le_ten (h : IsLinearFourFamily P B) (hP : P.card ≤ 10) : B.card ≤ 5 :=
  h.card_le_of_moment 2 5 (by simp [Nat.choose]; omega)

theorem card_le_six_of_le_eleven (h : IsLinearFourFamily P B) (hP : P.card ≤ 11) : B.card ≤ 6 :=
  h.card_le_of_moment 2 6 (by simp [Nat.choose]; omega)

/-- **Rigidity at twelve points.**  Eight blocks on twelve points attain equality in the moment bound:
eight points have degree three, the other four have degree two, and any two blocks meet.  Whether real
lines can realise such a family is not addressed here. -/
theorem rigidity_twelve_eight (h : IsLinearFourFamily P B) (hP : P.card = 12) (hB : B.card = 8) :
    (∀ p ∈ P, degree B p = 2 ∨ degree B p = 3) ∧
      (P.filter (fun p => degree B p = 3)).card = 8 ∧
      ∑ p ∈ P, (degree B p).choose 2 = B.card.choose 2 := by
  have h1 := h.sum_degree
  have h2 := h.sum_choose_degree_le
  have hle : ∀ p ∈ P, 2 * degree B p ≤ 3 + (degree B p).choose 2 :=
    fun p _ => mul_le_choose_add_choose 2 _
  have h3 := Finset.sum_le_sum hle
  have h4 : ∑ p ∈ P, 2 * degree B p = 64 := by rw [← Finset.mul_sum, h1, hB]; norm_num
  have h5 : ∑ p ∈ P, (3 + (degree B p).choose 2) = 36 + ∑ p ∈ P, (degree B p).choose 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, hP, smul_eq_mul]
  have h6 : (8 : ℕ).choose 2 = 28 := rfl
  rw [hB, h6] at h2 ⊢
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (by omega)
  have hdeg : ∀ p ∈ P, degree B p = 2 ∨ degree B p = 3 := by
    intro p hp
    have e := heq p hp
    rcases Nat.lt_or_ge (degree B p) 4 with hd | hd
    · interval_cases degree B p <;> simp_all [Nat.choose]
    · have := mul_le_choose_add_choose 3 (degree B p)
      have h7 : (3 + 1).choose 2 = 6 := rfl
      omega
  refine ⟨hdeg, ?_, by omega⟩
  have h8 : ∑ p ∈ P, degree B p = ∑ p ∈ P, (2 + if degree B p = 3 then 1 else 0) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rcases hdeg p hp with e | e <;> simp [e]
  rw [Finset.sum_add_distrib, Finset.sum_const, hP, smul_eq_mul, ← Finset.card_filter, h1, hB] at h8
  omega

end IsLinearFourFamily

/-! ### Exact incidence defect of a linear set system

No uniformity of the block sizes is assumed, and empty blocks and isolated points are allowed. -/

/-- Blocks inside `P`, two distinct blocks sharing at most one point; block sizes are arbitrary. -/
structure IsLinearSystem {α : Type*} [DecidableEq α] (P : Finset α) (B : Finset (Finset α)) :
    Prop where
  subset : ∀ b ∈ B, b ⊆ P
  inter_le_one : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b ∩ c).card ≤ 1

/-- The unordered pairs of distinct disjoint blocks, as two-element subsets of `B`. -/
def disjointPairs {α : Type*} [DecidableEq α] (B : Finset (Finset α)) : Finset (Finset (Finset α)) :=
  (B.powersetCard 2).filter (fun s => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b)

/-- The points of `P` whose degree is neither `r` nor `r + 1`. -/
def exceptionalPoints {α : Type*} [DecidableEq α] (P : Finset α) (B : Finset (Finset α)) (r : ℕ) :
    Finset α :=
  P.filter (fun x => ¬ (degree B x = r ∨ degree B x = r + 1))

/-- `2 C(n, 2) = n (n - 1)` over the integers. -/
theorem two_mul_choose_two (n : ℕ) : 2 * ((n.choose 2 : ℕ) : ℤ) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    push_cast
    linarith

/-- The pointwise defect is nonnegative. -/
theorem defect_nonneg (r d : ℕ) : (0 : ℤ) ≤ ((d : ℤ) - r) * (d - r - 1) := by
  rcases Nat.lt_or_ge r d with h | h
  · exact mul_nonneg (by omega) (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- The pointwise defect vanishes exactly at `r` and `r + 1`. -/
theorem defect_eq_zero_iff (r d : ℕ) :
    ((d : ℤ) - r) * (d - r - 1) = 0 ↔ d = r ∨ d = r + 1 := by
  rw [mul_eq_zero]
  omega

/-- Away from `r` and `r + 1` the pointwise defect is at least two. -/
theorem two_le_defect {r d : ℕ} (h : ¬ (d = r ∨ d = r + 1)) :
    (2 : ℤ) ≤ ((d : ℤ) - r) * (d - r - 1) := by
  rcases Nat.lt_or_ge r d with h1 | h1
  · have h2 : (2 : ℤ) ≤ (d : ℤ) - r := by omega
    nlinarith
  · have h2 : (d : ℤ) - r ≤ -1 := by omega
    nlinarith

namespace IsLinearSystem

variable {α : Type*} [DecidableEq α] {P : Finset α} {B : Finset (Finset α)}

/-- Incidence count for arbitrary block sizes. -/
theorem sum_degree (h : IsLinearSystem P B) : ∑ x ∈ P, degree B x = ∑ b ∈ B, b.card := by
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := B) (t := P) (fun b p => p ∈ b)
  have h2 : ∑ b ∈ B, (P.bipartiteAbove (fun b p => p ∈ b) b).card = ∑ b ∈ B, b.card := by
    refine Finset.sum_congr rfl fun b hb => ?_
    congr 1
    ext p
    simp only [Finset.mem_bipartiteAbove]
    exact ⟨fun hp => hp.2, fun hp => ⟨h.subset b hb hp, hp⟩⟩
  rw [← h2, h1]
  rfl

/-- **Exact pair count**: every pair of blocks is disjoint or meets in exactly one point of `P`. -/
theorem sum_choose_degree_add_disjointPairs (h : IsLinearSystem P B) :
    ∑ x ∈ P, (degree B x).choose 2 + (disjointPairs B).card = B.card.choose 2 := by
  have hd : (P.biUnion fun x => (B.filter (fun b => x ∈ b)).powersetCard 2).card
      = ∑ x ∈ P, ((B.filter (fun b => x ∈ b)).powersetCard 2).card := by
    apply Finset.card_biUnion
    intro x _ y _ hxy
    change Disjoint ((B.filter (fun b => x ∈ b)).powersetCard 2)
      ((B.filter (fun b => y ∈ b)).powersetCard 2)
    rw [Finset.disjoint_left]
    intro s hs ht
    rw [Finset.mem_powersetCard] at hs ht
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
    have hax := Finset.mem_filter.mp (hs.1 ha)
    have hbx := Finset.mem_filter.mp (hs.1 hb)
    have hay := Finset.mem_filter.mp (ht.1 ha)
    have hby := Finset.mem_filter.mp (ht.1 hb)
    exact hxy (Finset.card_le_one.mp (h.inter_le_one a hax.1 b hbx.1 hab) x
      (Finset.mem_inter.mpr ⟨hax.2, hbx.2⟩) y (Finset.mem_inter.mpr ⟨hay.2, hby.2⟩))
  simp only [Finset.card_powersetCard] at hd
  have hm : (P.biUnion fun x => (B.filter (fun b => x ∈ b)).powersetCard 2)
      = (B.powersetCard 2).filter (fun s => ¬ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b) := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨x, -, hs, hc⟩
      refine ⟨⟨fun a ha => (Finset.mem_filter.mp (hs ha)).1, hc⟩, fun hall => ?_⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      exact Finset.disjoint_left.mp (hall a ha b hb hab) (Finset.mem_filter.mp (hs ha)).2
        (Finset.mem_filter.mp (hs hb)).2
    · rintro ⟨⟨hs, hc⟩, hn⟩
      push Not at hn
      obtain ⟨a, ha, b, hb, hab, hdis⟩ := hn
      obtain ⟨x, hxa, hxb⟩ := Finset.not_disjoint_iff.mp hdis
      have hsab : ({a, b} : Finset (Finset α)) = s :=
        Finset.eq_of_subset_of_card_le (by
          intro c hc'
          rcases Finset.mem_insert.mp hc' with rfl | hc'
          · exact ha
          · exact Finset.mem_singleton.mp hc' ▸ hb) (by rw [Finset.card_pair hab, hc])
      refine ⟨x, h.subset a (hs ha) hxa, fun c hc' => ?_, hc⟩
      refine Finset.mem_filter.mpr ⟨hs hc', ?_⟩
      rw [← hsab, Finset.mem_insert, Finset.mem_singleton] at hc'
      rcases hc' with rfl | rfl
      · exact hxa
      · exact hxb
  have hsplit := Finset.card_filter_add_card_filter_not (s := B.powersetCard 2)
    (fun s : Finset (Finset α) => ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a b)
  rw [Finset.card_powersetCard, ← hm, hd] at hsplit
  rw [add_comm]
  exact hsplit

/-- **Incidence-defect identity.**  With `k` blocks, `n` points, `I` incidences and `D` unordered
disjoint pairs: `2 C(k, 2) + n r (r + 1) = 2 r I + 2 D + ∑ (d x - r) (d x - r - 1)`. -/
theorem defect_identity (h : IsLinearSystem P B) (r : ℕ) :
    2 * ((B.card.choose 2 : ℕ) : ℤ) + P.card * (r * (r + 1)) =
      2 * r * ((∑ b ∈ B, b.card : ℕ) : ℤ) + 2 * (disjointPairs B).card +
        ∑ x ∈ P, ((degree B x : ℤ) - r) * (degree B x - r - 1) := by
  have h1 : ∑ x ∈ P, ((degree B x : ℤ) - r) * (degree B x - r - 1)
      = 2 * ((∑ x ∈ P, (degree B x).choose 2 : ℕ) : ℤ)
        - 2 * r * ((∑ x ∈ P, degree B x : ℕ) : ℤ) + P.card * (r * (r + 1)) := by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul,
      ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [two_mul_choose_two]
    ring
  rw [h1, h.sum_degree, ← h.sum_choose_degree_add_disjointPairs]
  push_cast
  ring

/-- **Stability**: the disjoint pairs and the points of exceptional degree are together at most the
slack in the moment bound. -/
theorem stability (h : IsLinearSystem P B) (r : ℕ) :
    r * (∑ b ∈ B, b.card) + ((disjointPairs B).card + (exceptionalPoints P B r).card)
      ≤ P.card * (r + 1).choose 2 + B.card.choose 2 := by
  have h1 := h.defect_identity r
  have h2 : 2 * ((exceptionalPoints P B r).card : ℤ)
      ≤ ∑ x ∈ P, ((degree B x : ℤ) - r) * (degree B x - r - 1) := by
    calc 2 * ((exceptionalPoints P B r).card : ℤ)
        = ∑ _x ∈ exceptionalPoints P B r, (2 : ℤ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ exceptionalPoints P B r, ((degree B x : ℤ) - r) * (degree B x - r - 1) :=
          Finset.sum_le_sum fun x hx => two_le_defect (Finset.mem_filter.mp hx).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ => defect_nonneg r _
  have h3 := two_mul_choose_two (r + 1)
  have h4 : (P.card : ℤ) * (r * (r + 1)) = 2 * (P.card * ((r + 1).choose 2 : ℕ)) := by
    push_cast at h3
    linear_combination -(P.card : ℤ) * h3
  zify
  push_cast at h1 h4 ⊢
  linarith

/-- **Equality rigidity**: the moment bound is saturated exactly when any two blocks meet and every
point has degree `r` or `r + 1`. -/
theorem saturation_iff (h : IsLinearSystem P B) (r : ℕ) :
    r * (∑ b ∈ B, b.card) = P.card * (r + 1).choose 2 + B.card.choose 2 ↔
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ Disjoint a b) ∧
        ∀ x ∈ P, degree B x = r ∨ degree B x = r + 1 := by
  constructor
  · intro heq
    have hs := h.stability r
    have hD : disjointPairs B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hE : exceptionalPoints P B r = ∅ := Finset.card_eq_zero.mp (by omega)
    constructor
    · intro a ha b hb hab hdis
      have : ({a, b} : Finset (Finset α)) ∈ disjointPairs B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩, ?_⟩
        · intro c hc
          rcases Finset.mem_insert.mp hc with rfl | hc
          · exact ha
          · exact Finset.mem_singleton.mp hc ▸ hb
        · intro c hc d hd hcd
          rw [Finset.mem_insert, Finset.mem_singleton] at hc hd
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact absurd rfl hcd
          · exact hdis
          · exact hdis.symm
          · exact absurd rfl hcd
      rw [hD] at this
      exact absurd this (Finset.notMem_empty _)
    · intro x hx
      by_contra hne
      have : x ∈ exceptionalPoints P B r := Finset.mem_filter.mpr ⟨hx, hne⟩
      rw [hE] at this
      exact absurd this (Finset.notMem_empty _)
  · rintro ⟨hmeet, hdeg⟩
    have hD : (disjointPairs B).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro s hs
      obtain ⟨hs, hall⟩ := Finset.mem_filter.mp hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
      exact hmeet a (hs.1 ha) b (hs.1 hb) hab (hall a ha b hb hab)
    have h1 := h.defect_identity r
    rw [hD, Finset.sum_eq_zero fun x hx => (defect_eq_zero_iff r _).mpr (hdeg x hx)] at h1
    have h3 := two_mul_choose_two (r + 1)
    zify
    push_cast at h1 h3 ⊢
    nlinarith

/-- If all degrees are `r` or `r + 1`, the number of points of degree `r + 1` is `I - r n`. -/
theorem card_degree_succ (h : IsLinearSystem P B) {r : ℕ}
    (hdeg : ∀ x ∈ P, degree B x = r ∨ degree B x = r + 1) :
    P.card * r + (P.filter (fun x => degree B x = r + 1)).card = ∑ b ∈ B, b.card := by
  rw [← h.sum_degree, Finset.card_filter, ← smul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rcases hdeg x hx with e | e <;> simp [e]

end IsLinearSystem

namespace IsLinearFourFamily

variable {α : Type*} [DecidableEq α] {P : Finset α} {B : Finset (Finset α)}

/-- Forget that the blocks have four elements. -/
theorem toLinearSystem (h : IsLinearFourFamily P B) : IsLinearSystem P B :=
  ⟨h.subset, h.inter_le_one⟩

theorem sum_card (h : IsLinearFourFamily P B) : ∑ b ∈ B, b.card = 4 * B.card := by
  rw [Finset.sum_const_nat h.card_four, mul_comm]

/-- **Saturated four-families**: any two blocks meet, the degrees are `r` or `r + 1`, and the number of
points of degree `r + 1` is determined. -/
theorem saturated (h : IsLinearFourFamily P B) {r : ℕ}
    (heq : 4 * r * B.card = P.card * (r + 1).choose 2 + B.card.choose 2) :
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ Disjoint a b) ∧
      (∀ x ∈ P, degree B x = r ∨ degree B x = r + 1) ∧
      P.card * r + (P.filter (fun x => degree B x = r + 1)).card = 4 * B.card := by
  have h1 := (h.toLinearSystem.saturation_iff r).mp (by rw [h.sum_card, ← heq]; ring)
  exact ⟨h1.1, h1.2, h.sum_card ▸ h.toLinearSystem.card_degree_succ h1.2⟩

/-- Nine blocks on twelve points: any two blocks meet and every point has degree three.  Such abstract
families exist, so this alone excludes nothing. -/
theorem rigidity_twelve_nine (h : IsLinearFourFamily P B) (hP : P.card = 12) (hB : B.card = 9) :
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ Disjoint a b) ∧ ∀ x ∈ P, degree B x = 3 := by
  obtain ⟨h1, -, h3⟩ := h.saturated (r := 2) (by rw [hP, hB]; rfl)
  refine ⟨h1, fun x hx => ?_⟩
  have h4 : P.filter (fun x => degree B x = 2 + 1) = P :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  rw [← h4] at hx
  exact (Finset.mem_filter.mp hx).2

/-- Eight blocks on twelve points: any two blocks meet, eight points have degree three and four have
degree two. -/
theorem rigidity_twelve_eight_meet (h : IsLinearFourFamily P B) (hP : P.card = 12)
    (hB : B.card = 8) :
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → ¬ Disjoint a b) ∧
      (P.filter (fun x => degree B x = 3)).card = 8 ∧
      (P.filter (fun x => degree B x = 2)).card = 4 := by
  obtain ⟨h1, h2, h3⟩ := h.saturated (r := 2) (by rw [hP, hB]; rfl)
  have h4 := Finset.card_filter_add_card_filter_not (s := P) (fun x => degree B x = 2 + 1)
  have h5 : P.filter (fun x => ¬ degree B x = 2 + 1) = P.filter (fun x => degree B x = 2) := by
    refine Finset.filter_congr fun x hx => ?_
    have := h2 x hx
    omega
  rw [h5] at h4
  exact ⟨h1, by change (P.filter (fun x => degree B x = 2 + 1)).card = 8; omega, by omega⟩

end IsLinearFourFamily

end FourPointLines
