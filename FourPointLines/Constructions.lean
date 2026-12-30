import FourPointLines.Incidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Integer-coordinate witnesses

A finite set of integer points together with a list of spanning pairs is checked by determinants.
`IsWitness.card_le_max` turns such a finite integer check into a lower bound for the extremal
function over the real Euclidean plane.
-/

namespace FourPointLines

open Finset

/-- Twice the signed area of the triangle `p q r`. -/
def det (p q r : ℤ × ℤ) : ℤ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- The real plane point with the given integer coordinates. -/
noncomputable def toPlane (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

@[simp] theorem toPlane_zero (p : ℤ × ℤ) : toPlane p 0 = p.1 := by simp [toPlane]

@[simp] theorem toPlane_one (p : ℤ × ℤ) : toPlane p 1 = p.2 := by simp [toPlane]

theorem toPlane_injective : Function.Injective toPlane := by
  intro p q h
  have h0 := congrArg (fun v : ℝ² => v 0) h
  have h1 := congrArg (fun v : ℝ² => v 1) h
  simp only [toPlane_zero, toPlane_one, Int.cast_inj] at h0 h1
  exact Prod.ext h0 h1

/-- Membership in a real line through two integer points is a determinant condition. -/
theorem toPlane_mem_line_iff {p q : ℤ × ℤ} (hpq : p ≠ q) (r : ℤ × ℤ) :
    toPlane r ∈ line[ℝ, toPlane p, toPlane q] ↔ det p q r = 0 := by
  have hcast : det p q r = 0 ↔
      ((q.1 : ℝ) - p.1) * (r.2 - p.2) - ((q.2 : ℝ) - p.2) * (r.1 - p.1) = 0 := by
    rw [det]; exact_mod_cast Iff.rfl
  rw [hcast, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    have h0 := congrArg (fun v : ℝ² => v 0) ht
    have h1 := congrArg (fun v : ℝ² => v 1) ht
    simp [AffineMap.lineMap_apply] at h0 h1
    rw [← h0, ← h1]
    ring
  · intro h
    by_cases hx : (q.1 : ℝ) - p.1 = 0
    · have hy : (q.2 : ℝ) - p.2 ≠ 0 := by
        intro hy
        apply hpq
        have h1 : q.1 = p.1 := by exact_mod_cast sub_eq_zero.mp hx
        have h2 : q.2 = p.2 := by exact_mod_cast sub_eq_zero.mp hy
        exact (Prod.ext h1 h2).symm
      have hr : (r.1 : ℝ) - p.1 = 0 := by
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hy
      refine ⟨((r.2 : ℝ) - p.2) / (q.2 - p.2), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply, hx]
        exact_mod_cast (sub_eq_zero.mp hr).symm
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
    · refine ⟨((r.1 : ℝ) - p.1) / (q.1 - p.1), ?_⟩
      ext i
      fin_cases i
      · simp [AffineMap.lineMap_apply]
        field_simp
        ring
      · simp [AffineMap.lineMap_apply]
        field_simp
        linear_combination -h

/-- The points of `P` on the line through `p` and `q`. -/
def onLine (P : Finset (ℤ × ℤ)) (p q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  P.filter (fun r => det p q r = 0)

/-- A finite, decidable certificate: `P` has no five collinear points, and the pairs in `L` span
pairwise distinct lines with exactly four points of `P` each. -/
def IsWitness (P : Finset (ℤ × ℤ)) (L : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
  (∀ p ∈ P, ∀ q ∈ P, p ≠ q → (onLine P p q).card ≤ 4) ∧
  (∀ l ∈ L, l.1 ∈ P ∧ l.2 ∈ P ∧ l.1 ≠ l.2 ∧ (onLine P l.1 l.2).card = 4) ∧
  (∀ l ∈ L, ∀ m ∈ L, l ≠ m → ¬ (det l.1 l.2 m.1 = 0 ∧ det l.1 l.2 m.2 = 0))

instance (P : Finset (ℤ × ℤ)) (L : Finset ((ℤ × ℤ) × (ℤ × ℤ))) : Decidable (IsWitness P L) := by
  unfold IsWitness; infer_instance

/-- The real trace of a line through two integer points is the image of its integer trace. -/
theorem line_inter_image (P : Finset (ℤ × ℤ)) {p q : ℤ × ℤ} (hpq : p ≠ q) :
    (line[ℝ, toPlane p, toPlane q] : Set ℝ²) ∩ toPlane '' (P : Set (ℤ × ℤ))
      = toPlane '' (onLine P p q : Set (ℤ × ℤ)) := by
  ext x
  constructor
  · rintro ⟨hx, r, hr, rfl⟩
    exact ⟨r, by simpa [onLine] using ⟨hr, (toPlane_mem_line_iff hpq r).mp hx⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    have hr' : r ∈ P ∧ det p q r = 0 := by simpa [onLine] using hr
    exact ⟨(toPlane_mem_line_iff hpq r).mpr hr'.2, r, hr'.1, rfl⟩

namespace IsWitness

variable {P : Finset (ℤ × ℤ)} {L : Finset ((ℤ × ℤ) × (ℤ × ℤ))}

/-- A checked configuration has no five collinear points in the real plane. -/
theorem nonCollinearFor (h : IsWitness P L) :
    NonCollinearFor 5 (toPlane '' (P : Set (ℤ × ℤ))) := by
  intro A hA hfin hcard hcol
  obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard hfin).mp (by omega : 1 < A.ncard)
  obtain ⟨p, hp, rfl⟩ := hA ha
  obtain ⟨q, hq, rfl⟩ := hA hb
  have hpq : p ≠ q := fun e => hab (by rw [e])
  have hsub : A ⊆ toPlane '' (onLine P p q : Set (ℤ × ℤ)) := by
    rw [← line_inter_image P hpq]
    exact fun x hx => ⟨hcol.mem_affineSpan_of_mem_of_ne ha hb hx hab, hA hx⟩
  have h1 := Set.ncard_le_ncard hsub ((Finset.finite_toSet _).image _)
  rw [Set.ncard_image_of_injective _ toPlane_injective, Set.ncard_coe_finset] at h1
  have h2 := h.1 p hp q hq hpq
  omega

/-- A checked configuration has at least as many four-point lines as listed pairs. -/
theorem card_le_ncard (h : IsWitness P L) :
    L.card ≤ (linesWithPointsFor 4 (toPlane '' (P : Set (ℤ × ℤ)))).ncard := by
  rw [← Set.ncard_coe_finset L]
  refine Set.ncard_le_ncard_of_injOn (fun l => line[ℝ, toPlane l.1, toPlane l.2]) ?_ ?_
    (linesWithPointsFor_finite 4 (P.finite_toSet.image _))
  · intro l hl
    obtain ⟨h1, h2, h3, h4⟩ := h.2.1 l hl
    refine ⟨⟨_, ⟨l.1, h1, rfl⟩, _, ⟨l.2, h2, rfl⟩, toPlane_injective.ne h3, rfl⟩, ?_⟩
    rw [line_inter_image P h3, Set.ncard_image_of_injective _ toPlane_injective,
      Set.ncard_coe_finset, h4]
  · intro l hl m hm e
    by_contra hne
    change line[ℝ, toPlane l.1, toPlane l.2] = line[ℝ, toPlane m.1, toPlane m.2] at e
    have h3 := (h.2.1 l hl).2.2.1
    refine h.2.2 l hl m hm hne ⟨(toPlane_mem_line_iff h3 _).mp ?_, (toPlane_mem_line_iff h3 _).mp ?_⟩
    · rw [e]; exact left_mem_affineSpan_pair ℝ _ _
    · rw [e]; exact right_mem_affineSpan_pair ℝ _ _

/-- **Witness principle**: a checked integer configuration bounds the extremal function below. -/
theorem card_le_max (h : IsWitness P L) : L.card ≤ numLinesWithFourPointMax P.card := by
  have h1 := ncard_lines_le_max (P.finite_toSet.image toPlane) h.nonCollinearFor
  rw [Set.ncard_image_of_injective _ toPlane_injective, Set.ncard_coe_finset] at h1
  exact h.card_le_ncard.trans h1

end IsWitness

end FourPointLines
