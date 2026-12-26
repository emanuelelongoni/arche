import Arche.Lessons.Constructions.Coordinates
import Mathlib.Topology.Instances.Rat

/-! # A ruler and a stick of length one

The definition `fld.reach.stick`, and the step from "can be constructed with a ruler, for every
free choice" (`geo.constructions.ruler`) to "can be found with ruler and stick": a free choice is
made in a nonempty open set, and such a set contains a rational point, which is marked from the
beginning. So `geo.constructions.coordinates` applies to the points that can be found.
-/

noncomputable section
namespace Arche.Lessons.Next.N3Reach.Stick
open Arche.Lessons.Constructions Ruler Coordinates

/-- The points with rational coordinates. -/
def Rational : Set Pt := {p | ∃ a b : ℚ, p = ((a : ℝ), (b : ℝ))}

/-- `fld.reach.stick`. `Marks M`: after finitely many moves the marks can be the points of `M`.
At the beginning the rational points are marked. The ruler marks the common point `q` of two
different lines, each through two different marks. The stick marks the points of the line through
two different marks `A`, `B` that have the distance `1` from `A` (`stick_points`: they are two). -/
inductive Marks : Set Pt → Prop
  | start : Marks Rational
  | ruler {M : Set Pt} {A B C D q : Pt} : Marks M → A ∈ M → B ∈ M → C ∈ M → D ∈ M → A ≠ B → C ≠ D →
      Line A B ≠ Line C D → q ∈ Line A B → q ∈ Line C D → Marks (insert q M)
  | stick {M : Set Pt} {A B : Pt} : Marks M → A ∈ M → B ∈ M → A ≠ B →
      Marks (M ∪ (Line A B ∩ Circ A 1))

/-- The point `p` can be found with ruler and stick. -/
def Found (p : Pt) : Prop := ∃ M, Marks M ∧ p ∈ M

/-- The length of `B - A` is not zero. -/
theorem length_pos {A B : Pt} (h : A ≠ B) : 0 < (B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2 := by
  rcases coord_ne h with k | k <;> positivity

/-- The two points of the stick are `A ± (B - A) / |B - A|`. -/
theorem stick_points {A B : Pt} (h : A ≠ B) : Line A B ∩ Circ A 1 =
    {A + (√((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2))⁻¹ • (B - A),
      A - (√((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2))⁻¹ • (B - A)} := by
  have pos := length_pos h
  have sq := Real.sq_sqrt pos.le
  have r0 := (Real.sqrt_pos.2 pos).ne'
  set r := √((B.1 - A.1) ^ 2 + (B.2 - A.2) ^ 2)
  ext q
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨t, rfl⟩ := param h h1
    have h3 : (t * r) ^ 2 = 1 := by
      simp only [Circ, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h2
      rw [mul_pow, sq]; linear_combination h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h3.trans (one_pow 2).symm) with k | k
    · left; rw [eq_inv_of_mul_eq_one_left k]
    · right
      have : t = -r⁻¹ := by field_simp; linear_combination k
      rw [Set.mem_singleton_iff, this]; module
  · have key : ∀ s : ℝ, s ^ 2 = 1 → A + (s * r⁻¹) • (B - A) ∈ Line A B ∩ Circ A 1 := by
      intro s hs
      refine ⟨mem_of_param A B _, ?_⟩
      simp only [Circ, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
      field_simp
      linear_combination r ^ 2 * hs - s ^ 2 * sq
    rintro (rfl | rfl)
    · convert key 1 (by norm_num) using 1; module
    · convert key (-1) (by norm_num) using 1; module

/-! ### Two findings can be carried out one after the other -/

theorem Marks.rational {M : Set Pt} (h : Marks M) : Rational ⊆ M := by
  induction h with
  | start => exact le_rfl
  | ruler _ _ _ _ _ _ _ _ _ _ ih => exact ih.trans (Set.subset_insert _ _)
  | stick _ _ _ _ ih => exact ih.trans Set.subset_union_left

theorem Marks.union {M N : Set Pt} (h : Marks M) (k : Marks N) : Marks (M ∪ N) := by
  induction k with
  | start => rwa [Set.union_eq_self_of_subset_right h.rational]
  | ruler _ a b c d ab cd ne h1 h2 ih =>
    rw [Set.union_insert]
    exact .ruler ih (.inr a) (.inr b) (.inr c) (.inr d) ab cd ne h1 h2
  | stick _ a b ab ih =>
    rw [← Set.union_assoc]
    exact .stick ih (.inr a) (.inr b) ab

theorem found_rational (a b : ℚ) : Found ((a : ℝ), (b : ℝ)) := ⟨_, .start, a, b, rfl⟩

theorem Found.meet {A B C D q : Pt} (hA : Found A) (hB : Found B) (hC : Found C) (hD : Found D)
    (ab : A ≠ B) (cd : C ≠ D) (ne : Line A B ≠ Line C D) (h1 : q ∈ Line A B) (h2 : q ∈ Line C D) :
    Found q := by
  obtain ⟨M, m, a⟩ := hA
  obtain ⟨N, n, b⟩ := hB
  obtain ⟨P, p, c⟩ := hC
  obtain ⟨Q, k, d⟩ := hD
  exact ⟨_, .ruler ((m.union n).union (p.union k)) (.inl (.inl a)) (.inl (.inr b)) (.inr (.inl c))
    (.inr (.inr d)) ab cd ne h1 h2, Set.mem_insert _ _⟩

theorem Found.stick {A B q : Pt} (hA : Found A) (hB : Found B) (ab : A ≠ B) (h1 : q ∈ Line A B)
    (h2 : q ∈ Circ A 1) : Found q := by
  obtain ⟨M, m, a⟩ := hA
  obtain ⟨N, n, b⟩ := hB
  exact ⟨_, .stick (m.union n) (.inl a) (.inr b) ab, .inr ⟨h1, h2⟩⟩

/-! ### All free choices can be made among the rational points -/

/-- A nonempty open set of the plane contains a rational point. -/
theorem exists_rational {U : Set Pt} (o : IsOpen U) (n : U.Nonempty) :
    ∃ a b : ℚ, ((a : ℝ), (b : ℝ)) ∈ U := by
  obtain ⟨⟨a, b⟩, h⟩ :=
    ((Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))).exists_mem_open o n
  exact ⟨a, b, h⟩

/-- What a ruler constructs, for every free choice, from points that can be found with ruler and
stick can be found with ruler and stick. No circle is drawn. -/
theorem found_of_con {S : Set Pt} {p : Pt} (h : Con ∅ S p) : (∀ s ∈ S, Found s) → Found p := by
  induction h with
  | mem h => exact fun k => k _ h
  | cross ha hb hc hd ab cd ne h1 h2 _ ih =>
    exact fun k => ih (Set.forall_mem_insert.2
      ⟨(k _ ha).meet (k _ hb) (k _ hc) (k _ hd) ab cd ne h1 h2, k⟩)
  | round _ _ _ _ h _ _ => exact absurd h (Set.notMem_empty _)
  | free o n _ ih =>
    intro k
    obtain ⟨a, b, hab⟩ := exists_rational o n
    exact ih _ hab (Set.forall_mem_insert.2 ⟨found_rational a b, k⟩)
  | freeRound _ n _ _ => simp at n

theorem con_iff (p : Pt) : Con ∅ {s | Found s} p ↔ Found p :=
  ⟨fun h => found_of_con h fun _ => id, fun h => .mem h⟩

/-- The rational points contain the five points of `geo.constructions.coordinates`. -/
theorem five : Five {s | Found s} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using found_rational 0 0
  · simpa using found_rational 1 0
  · simpa using found_rational (-1) 0
  · simpa using found_rational 0 1
  · simpa using found_rational 0 (-1)

/-- The numbers `x` for which `(x, 0)` can be found with ruler and stick. -/
def F : Set ℝ := {x | Found (x, 0)}

/-- `geo.constructions.coordinates` for ruler and stick: the numbers form a field, and a point can
be found if and only if both coordinates lie in it. -/
theorem calculate : (∃ K : Subfield ℝ, (K : Set ℝ) = F) ∧
    ∀ x y : ℝ, Found (x, y) ↔ x ∈ F ∧ y ∈ F := by
  have eq : Coordinates.F ∅ {s | Found s} = F := Set.ext fun x => con_iff (x, 0)
  obtain ⟨h, K, hK⟩ := (coordinates five).1 ∅
  refine ⟨⟨K, hK.trans eq⟩, fun x y => ?_⟩
  rw [← con_iff, h, eq]

end Arche.Lessons.Next.N3Reach.Stick
