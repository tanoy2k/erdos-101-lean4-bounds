import FourPointLines.Obstructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Set.Card

/-!
# Four-point lines in the real plane

The definitions `NonCollinearFor`, `linesWithPointsFor` and `numLinesWithFourPointMax` reproduce, with
unchanged bodies, those behind the Formal Conjectures statement of Erdős Problem 101.  The main result
is that the point traces of the four-point lines of a finite set form a linear four-family with
exactly as many blocks as there are lines, so every bound for such families applies to the plane.
-/

namespace FourPointLines

open Finset

/-- The Euclidean plane. -/
notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- No `n` points of `S` are collinear. -/
def NonCollinearFor {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (n : ℕ) (S : Set P) : Prop :=
  ∀ (A : Set P), A ⊆ S → A.Finite → A.ncard = n → ¬ Collinear ℝ A

/-- The lines spanned by two points of `S` that contain exactly `k` points of `S`. -/
noncomputable def linesWithPointsFor (k : ℕ) (S : Set ℝ²) : Set (AffineSubspace ℝ ℝ²) :=
  let determined_lines := { affineSpan ℝ {p, q} | (p ∈ S) (q ∈ S) (_ : p ≠ q) }
  { L ∈ determined_lines | (↑L ∩ S).ncard = k }

/-- The maximum number of lines containing exactly four points, over all `n`-point sets of the plane
with no five collinear points. -/
noncomputable def numLinesWithFourPointMax (n : ℕ) : ℕ :=
  sSup {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
    (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)}

/-- Two-point uniqueness: a line is spanned by any two of its distinct points. -/
theorem line_eq_of_mem {p q x y : ℝ²} (hx : x ∈ line[ℝ, p, q]) (hy : y ∈ line[ℝ, p, q])
    (hxy : x ≠ y) : line[ℝ, p, q] = line[ℝ, x, y] := by
  have hc : Collinear ℝ ({x, y, p, q} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hx hy
  apply le_antisymm
  · rw [affineSpan_le]
    rintro z (rfl | rfl)
    · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
    · exact hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hxy
  · rw [affineSpan_le]
    rintro z (rfl | rfl)
    · exact hx
    · exact hy

theorem linesWithPointsFor_finite (k : ℕ) {S : Set ℝ²} (hS : S.Finite) :
    (linesWithPointsFor k S).Finite := by
  apply ((hS.prod hS).image (fun z : ℝ² × ℝ² => line[ℝ, z.1, z.2])).subset
  rintro L ⟨⟨p, hp, q, hq, -, rfl⟩, -⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

/-- **Geometry to traces.**  For a finite plane set `P`, the traces of its four-point lines form a linear
four-family whose cardinality is the number of four-point lines.  The hypothesis that no five points
are collinear is not needed, since the lines counted contain exactly four points. -/
theorem exists_trace_family (P : Finset ℝ²) :
    ∃ B : Finset (Finset ℝ²), @IsLinearFourFamily _ (Classical.decEq _) P B ∧
      B.card = (linesWithPointsFor 4 (P : Set ℝ²)).ncard ∧
      ∀ b : Finset ℝ², b ∈ B ↔
        ∃ L ∈ linesWithPointsFor 4 (P : Set ℝ²), (b : Set ℝ²) = ↑L ∩ (P : Set ℝ²) := by
  classical
  have hT := linesWithPointsFor_finite 4 P.finite_toSet
  let g : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => P.filter (fun x => x ∈ L)
  have hg : ∀ L, ((g L : Finset ℝ²) : Set ℝ²) = ↑L ∩ (P : Set ℝ²) := by
    intro L; ext x; simp [g, and_comm]
  have hc : ∀ L ∈ hT.toFinset, (g L).card = 4 := by
    intro L hL
    rw [Set.Finite.mem_toFinset] at hL
    rw [← Set.ncard_coe_finset, hg]; exact hL.2
  have key : ∀ L ∈ hT.toFinset, ∀ M ∈ hT.toFinset, 1 < (g L ∩ g M).card → L = M := by
    intro L hL M hM h
    rw [Set.Finite.mem_toFinset] at hL hM
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h
    simp only [g, Finset.mem_inter, Finset.mem_filter] at hx hy
    obtain ⟨⟨p, -, q, -, -, rfl⟩, -⟩ := hL
    obtain ⟨⟨p', -, q', -, -, rfl⟩, -⟩ := hM
    rw [line_eq_of_mem hx.1.2 hy.1.2 hxy, line_eq_of_mem hx.2.2 hy.2.2 hxy]
  have hinj : Set.InjOn g (hT.toFinset : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL M hM h
    apply key L hL M hM
    rw [← h, Finset.inter_self, hc L hL]; norm_num
  refine ⟨hT.toFinset.image g, ?_, ?_, ?_⟩
  · have : IsLinearFourFamily P (hT.toFinset.image g) := by
      refine ⟨?_, ?_, ?_⟩
      · intro A hA
        obtain ⟨L, -, rfl⟩ := Finset.mem_image.mp hA
        exact Finset.filter_subset _ _
      · intro A hA
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hA
        exact hc L hL
      · intro A hA B hB hAB
        obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hB
        by_contra h
        exact hAB (by rw [key L hL M hM (by omega)])
    convert this
  · rw [Finset.card_image_of_injOn hinj, ← Set.ncard_eq_toFinset_card _ hT]
  · intro b
    rw [Finset.mem_image]
    constructor
    · rintro ⟨L, hL, rfl⟩
      exact ⟨L, hT.mem_toFinset.mp hL, hg L⟩
    · rintro ⟨L, hL, hb⟩
      exact ⟨L, hT.mem_toFinset.mpr hL, Finset.coe_injective ((hg L).trans hb.symm)⟩

/-- Every cardinality bound for linear four-families transfers to four-point lines of a plane set. -/
theorem ncard_lines_le_of_family {S : Set ℝ²} (hS : S.Finite) {k : ℕ}
    (hk : ∀ (P : Finset ℝ²) (B : Finset (Finset ℝ²)), P.card = S.ncard →
      @IsLinearFourFamily _ (Classical.decEq _) P B → B.card ≤ k) :
    (linesWithPointsFor 4 S).ncard ≤ k := by
  obtain ⟨B, hB, hcard, -⟩ := exists_trace_family hS.toFinset
  rw [Set.Finite.coe_toFinset] at hcard
  rw [← hcard]
  exact hk _ B (Set.ncard_eq_toFinset_card _ hS).symm hB

/-- Transfer of a family bound to the extremal function. -/
theorem max_le_of_family {n k : ℕ}
    (hk : ∀ (P : Finset ℝ²) (B : Finset (Finset ℝ²)), P.card = n →
      @IsLinearFourFamily _ (Classical.decEq _) P B → B.card ≤ k) :
    numLinesWithFourPointMax n ≤ k := by
  apply csSup_le'
  rintro _ ⟨S, hn, hS, -, rfl⟩
  exact ncard_lines_le_of_family hS (hn ▸ hk)

/-- Pair packing in the plane: `t(n) ≤ ⌊n(n-1)/12⌋`. -/
theorem max_le_div_twelve (n : ℕ) : numLinesWithFourPointMax n ≤ n * (n - 1) / 12 :=
  max_le_of_family fun P B hP hB => by
    let _ := Classical.decEq ℝ²
    exact hP ▸ hB.card_le_div_twelve

/-- Local packing in the plane: `4 t(n) ≤ n ⌊(n-1)/3⌋`. -/
theorem four_mul_max_le (n : ℕ) : 4 * numLinesWithFourPointMax n ≤ n * ((n - 1) / 3) := by
  have h : numLinesWithFourPointMax n ≤ n * ((n - 1) / 3) / 4 :=
    max_le_of_family fun P B hP hB => by
      let _ := Classical.decEq ℝ²
      have := hB.four_mul_card_le
      rw [hP] at this
      omega
  omega

/-- The set of attained values is bounded, so the supremum is not a junk value. -/
theorem attained_bddAbove (n : ℕ) :
    BddAbove {((linesWithPointsFor 4 S).ncard)| (S : Set ℝ²)
      (_ : S.ncard = n) (_ : S.Finite) (_ : NonCollinearFor 5 S)} := by
  refine ⟨n * (n - 1) / 12, ?_⟩
  rintro _ ⟨S, hn, hS, -, rfl⟩
  refine ncard_lines_le_of_family hS fun P B hP hB => ?_
  let _ := Classical.decEq ℝ²
  exact (hP.trans hn) ▸ hB.card_le_div_twelve

/-- Any admissible plane set gives a lower bound for the extremal function. -/
theorem ncard_lines_le_max {S : Set ℝ²} (hS : S.Finite) (h5 : NonCollinearFor 5 S) :
    (linesWithPointsFor 4 S).ncard ≤ numLinesWithFourPointMax S.ncard :=
  le_csSup (attained_bddAbove _) ⟨S, rfl, hS, h5, rfl⟩

/-- Two counted lines sharing two distinct points are equal. -/
theorem lines_eq_of_two_mem {k : ℕ} {S : Set ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k S) (hM : M ∈ linesWithPointsFor k S) {x y : ℝ²} (hxy : x ≠ y)
    (hxL : x ∈ L) (hyL : y ∈ L) (hxM : x ∈ M) (hyM : y ∈ M) : L = M := by
  obtain ⟨⟨p, -, q, -, -, rfl⟩, -⟩ := hL
  obtain ⟨⟨p', -, q', -, -, rfl⟩, -⟩ := hM
  rw [line_eq_of_mem hxL hyL hxy, line_eq_of_mem hxM hyM hxy]

/-- **Equality rigidity in the plane.**  If the number `t` of four-point lines of an `n`-point set
saturates the moment bound, `4 r t = n C(r+1, 2) + C(t, 2)`, then any two of these lines meet in a point
of the set, every point lies on `r` or `r + 1` of them, and `4 t - r n` points lie on `r + 1`. -/
theorem plane_saturated (P : Finset ℝ²) {r : ℕ}
    (heq : 4 * r * (linesWithPointsFor 4 (P : Set ℝ²)).ncard =
      P.card * (r + 1).choose 2 + (linesWithPointsFor 4 (P : Set ℝ²)).ncard.choose 2) :
    (∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∀ M ∈ linesWithPointsFor 4 (P : Set ℝ²), L ≠ M →
      ∃ x ∈ P, x ∈ L ∧ x ∈ M) ∧
    (∀ x ∈ P, {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = r ∨
      {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = r + 1) ∧
    P.card * r + {x ∈ (P : Set ℝ²) |
      {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = r + 1}.ncard =
        4 * (linesWithPointsFor 4 (P : Set ℝ²)).ncard := by
  let _ := Classical.decEq ℝ²
  classical
  obtain ⟨B, hB, hcard, hmem⟩ := exists_trace_family P
  let g : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => P.filter (fun x => x ∈ L)
  have hg : ∀ L, ((g L : Finset ℝ²) : Set ℝ²) = ↑L ∩ (P : Set ℝ²) := by
    intro L; ext x; simp [g, and_comm]
  have hgB : ∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), g L ∈ B :=
    fun L hL => (hmem _).mpr ⟨L, hL, hg L⟩
  have hinj : ∀ L ∈ linesWithPointsFor 4 (P : Set ℝ²), ∀ M ∈ linesWithPointsFor 4 (P : Set ℝ²),
      g L = g M → L = M := by
    intro L hL M hM h
    have h4 := hB.card_four _ (hgB L hL)
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (g L).card)
    have hx' := hx
    have hy' := hy
    rw [h] at hx' hy'
    exact lines_eq_of_two_mem hL hM hxy (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hy').2
  have hdeg : ∀ x ∈ P, {L ∈ linesWithPointsFor 4 (P : Set ℝ²) | x ∈ L}.ncard = degree B x := by
    intro x hx
    rw [degree, ← Set.ncard_coe_finset]
    refine Set.ncard_congr (fun L _ => g L) ?_ ?_ ?_
    · rintro L ⟨hL, hxL⟩
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨hgB L hL, Finset.mem_filter.mpr ⟨hx, hxL⟩⟩)
    · rintro L M ⟨hL, -⟩ ⟨hM, -⟩ h
      exact hinj L hL M hM h
    · intro b hb
      obtain ⟨hb, hxb⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      obtain ⟨L, hL, hbL⟩ := (hmem b).mp hb
      have hbg : g L = b := Finset.coe_injective ((hg L).trans hbL.symm)
      refine ⟨L, ⟨hL, ?_⟩, hbg⟩
      rw [← hbg] at hxb
      exact (Finset.mem_filter.mp hxb).2
  rw [← hcard] at heq ⊢
  obtain ⟨h1, h2, h3⟩ := hB.saturated heq
  refine ⟨fun L hL M hM hLM => ?_, fun x hx => by rw [hdeg x hx]; exact h2 x hx, ?_⟩
  · have hn := h1 _ (hgB L hL) _ (hgB M hM) fun h => hLM (hinj L hL M hM h)
    obtain ⟨x, hx, hy⟩ := Finset.not_disjoint_iff.mp hn
    exact ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩
  · rw [← h3, ← Set.ncard_coe_finset (P.filter fun x => degree B x = r + 1)]
    refine congrArg (fun s : Set ℝ² => P.card * r + s.ncard) ?_
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    exact and_congr_right fun hx => by rw [hdeg x hx]

end FourPointLines
