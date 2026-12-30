import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Linear families of four-element blocks: packing bounds

A *linear four-family* on a finite ground set is a finite set of four-element subsets, any two
distinct ones meeting in at most one point.  This is purely combinatorial: no claim is made that
such a family is realised by lines of the real plane.
-/

namespace FourPointLines

open Finset

variable {α : Type*} [DecidableEq α]

/-- Four-element blocks in `P`, two distinct blocks sharing at most one point. -/
structure IsLinearFourFamily (P : Finset α) (B : Finset (Finset α)) : Prop where
  subset : ∀ b ∈ B, b ⊆ P
  card_four : ∀ b ∈ B, b.card = 4
  inter_le_one : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → (b ∩ c).card ≤ 1

/-- The number of blocks through a point. -/
def degree (B : Finset (Finset α)) (p : α) : ℕ := (B.filter (fun b => p ∈ b)).card

namespace IsLinearFourFamily

variable {P : Finset α} {B : Finset (Finset α)}

/-- Subfamilies of linear four-families are linear four-families. -/
theorem mono (h : IsLinearFourFamily P B) {C : Finset (Finset α)} (hC : C ⊆ B) :
    IsLinearFourFamily P C :=
  ⟨fun b hb => h.subset b (hC hb), fun b hb => h.card_four b (hC hb),
    fun b hb c hc => h.inter_le_one b (hC hb) c (hC hc)⟩

/-- The ground set may be replaced by the union of the blocks. -/
theorem restrict_union (h : IsLinearFourFamily P B) : IsLinearFourFamily (B.biUnion id) B :=
  ⟨fun _ hb => Finset.subset_biUnion_of_mem id hb, h.card_four, h.inter_le_one⟩

/-- Two distinct blocks cannot share two distinct points. -/
theorem eq_of_two_mem (h : IsLinearFourFamily P B) {b c : Finset α} (hb : b ∈ B) (hc : c ∈ B)
    {p q : α} (hpq : p ≠ q) (hpb : p ∈ b) (hqb : q ∈ b) (hpc : p ∈ c) (hqc : q ∈ c) : b = c := by
  by_contra hne
  exact hpq (Finset.card_le_one.mp (h.inter_le_one b hb c hc hne) p
    (Finset.mem_inter.mpr ⟨hpb, hpc⟩) q (Finset.mem_inter.mpr ⟨hqb, hqc⟩))

end IsLinearFourFamily

/-- **Generic pair packing.**  If the sets `f i ⊆ Q` pairwise share at most one element, then their
unordered pairs are disjoint inside the pairs of `Q`.  No uniformity of the sizes is needed. -/
theorem sum_choose_two_le {ι β : Type*} [DecidableEq β] (I : Finset ι) (f : ι → Finset β)
    (Q : Finset β) (hsub : ∀ i ∈ I, f i ⊆ Q)
    (hint : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (f i ∩ f j).card ≤ 1) :
    ∑ i ∈ I, (f i).card.choose 2 ≤ Q.card.choose 2 := by
  have hd : (I.biUnion fun i => (f i).powersetCard 2).card
      = ∑ i ∈ I, ((f i).powersetCard 2).card := by
    apply Finset.card_biUnion
    intro i hi j hj hij
    change Disjoint ((f i).powersetCard 2) ((f j).powersetCard 2)
    rw [Finset.disjoint_left]
    intro s hs ht
    rw [Finset.mem_powersetCard] at hs ht
    have h1 := Finset.card_le_card (Finset.subset_inter hs.1 ht.1)
    have h2 := hint i hi j hj hij
    omega
  simp only [Finset.card_powersetCard] at hd
  rw [← hd, ← Finset.card_powersetCard]
  apply Finset.card_le_card
  intro s hs
  obtain ⟨i, hi, hs⟩ := Finset.mem_biUnion.mp hs
  rw [Finset.mem_powersetCard] at hs ⊢
  exact ⟨hs.1.trans (hsub i hi), hs.2⟩

namespace IsLinearFourFamily

variable {P : Finset α} {B : Finset (Finset α)}

/-- **Pair packing**: six pairs per block, all distinct. -/
theorem six_mul_card_le (h : IsLinearFourFamily P B) : 6 * B.card ≤ P.card.choose 2 := by
  have h1 := sum_choose_two_le B id P h.subset h.inter_le_one
  have h2 : ∑ b ∈ B, (id b).card.choose 2 = B.card * 6 :=
    Finset.sum_const_nat fun b hb => by rw [id, h.card_four b hb]; rfl
  omega

/-- Pair packing, divided form. -/
theorem card_le_choose_div (h : IsLinearFourFamily P B) : B.card ≤ P.card.choose 2 / 6 := by
  have := h.six_mul_card_le
  omega

/-- Pair packing, `n(n-1)/12` form. -/
theorem card_le_div_twelve (h : IsLinearFourFamily P B) :
    B.card ≤ P.card * (P.card - 1) / 12 := by
  have h1 := h.card_le_choose_div
  rwa [Nat.choose_two_right, Nat.div_div_eq_div_mul] at h1

/-- **Incidence count**: the point degrees sum to four times the number of blocks. -/
theorem sum_degree (h : IsLinearFourFamily P B) : ∑ p ∈ P, degree B p = 4 * B.card := by
  have h1 := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := B) (t := P) (fun b p => p ∈ b)
  have h2 : ∑ b ∈ B, (P.bipartiteAbove (fun b p => p ∈ b) b).card = B.card * 4 := by
    refine Finset.sum_const_nat fun b hb => ?_
    rw [← h.card_four b hb]
    congr 1
    ext p
    simp only [Finset.mem_bipartiteAbove]
    exact ⟨fun hp => hp.2, fun hp => ⟨h.subset b hb hp, hp⟩⟩
  rw [h2] at h1
  simp only [degree]
  rw [mul_comm, h1]
  rfl

/-- **Local packing at a point**: the blocks through `p` give disjoint triples in `P \ {p}`. -/
theorem degree_le (h : IsLinearFourFamily P B) {p : α} (hp : p ∈ P) :
    degree B p ≤ (P.card - 1) / 3 := by
  rw [Nat.le_div_iff_mul_le (by norm_num), degree]
  have hd : ((B.filter (fun b => p ∈ b)).biUnion (fun b => b.erase p)).card
      = ∑ b ∈ B.filter (fun b => p ∈ b), (b.erase p).card := by
    apply Finset.card_biUnion
    intro b hb c hc hbc
    rw [Finset.mem_coe, Finset.mem_filter] at hb hc
    change Disjoint (b.erase p) (c.erase p)
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [Finset.mem_erase] at hx hy
    exact hbc (h.eq_of_two_mem hb.1 hc.1 hx.1 hx.2 hb.2 hy.2 hc.2)
  have he : ∑ b ∈ B.filter (fun b => p ∈ b), (b.erase p).card
      = (B.filter (fun b => p ∈ b)).card * 3 := by
    refine Finset.sum_const_nat fun b hb => ?_
    rw [Finset.mem_filter] at hb
    rw [Finset.card_erase_of_mem hb.2, h.card_four b hb.1]
  rw [← he, ← hd, ← Finset.card_erase_of_mem hp]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase] at hx ⊢
  obtain ⟨b, hb, hx⟩ := hx
  exact ⟨hx.1, h.subset b hb.1 hx.2⟩

/-- **Local packing bound.** -/
theorem four_mul_card_le (h : IsLinearFourFamily P B) :
    4 * B.card ≤ P.card * ((P.card - 1) / 3) := by
  rw [← h.sum_degree]
  calc ∑ p ∈ P, degree B p ≤ ∑ _p ∈ P, (P.card - 1) / 3 := Finset.sum_le_sum fun p hp => h.degree_le hp
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

/-- **Collision packing** (the transpose of pair packing): each unordered pair of blocks meets in at
most one point, so the pairs of blocks through the various points are all distinct. -/
theorem sum_choose_degree_le (h : IsLinearFourFamily P B) :
    ∑ p ∈ P, (degree B p).choose 2 ≤ B.card.choose 2 := by
  refine sum_choose_two_le P (fun p => B.filter (fun b => p ∈ b)) B
    (fun p _ => Finset.filter_subset _ _) ?_
  intro p _ q _ hpq
  rw [Finset.card_le_one]
  intro b hb c hc
  simp only [Finset.mem_inter, Finset.mem_filter] at hb hc
  exact h.eq_of_two_mem hb.1.1 hc.1.1 hpq hb.1.2 hb.2.2 hc.1.2 hc.2.2

end IsLinearFourFamily

end FourPointLines
