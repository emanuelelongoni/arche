import Arche.Developments.TwoClimbers.Claim1
import Arche.Developments.TwoClimbers.Claim3

set_option autoImplicit false

namespace Arche.Drills.Items.TwoClimbers

/-!
Certificates for the drills of `library/drills/dev.top.limits.pushout.factor.two-climbers.yaml`.
-/

open Set Function
open Arche.Developments.TwoClimbers.Claim1 (way entry CanClimb Leg canClimb_of_legs legs_heights
  way_nat way_piece between exists_piece way_up way_down way_up_run)
open Arche.Developments.TwoClimbers.Claim3 (D rim OnRim onRim_iff)
open Arche.Developments.TwoClimbers.Claim4 (Glued left right factor seam_rel)

/-! ### Can they keep their promise? -/

/-- A way stays between two heights if its named heights do. -/
theorem way_between (L : List ℝ) (hL : 1 < L.length) {c d : ℝ}
    (h : ∀ i < L.length, entry L i ∈ Icc c d) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (L.length - 1)) :
    way L x ∈ Icc c d := by
  have e : ((L.length - 1 : ℕ) : ℝ) = L.length - 1 := by rw [Nat.cast_sub hL.le, Nat.cast_one]
  rw [← e] at hx
  obtain ⟨i, hi, h1, h2⟩ := exists_piece (by omega) hx
  have := way_piece L (i := i) (by omega) (u := x - i) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel] at this
  rw [this]
  exact between ⟨by linarith, by linarith⟩ (h i (by omega)) (h (i + 1) (by omega))

/-- A climber passes every point of the way. -/
theorem passes {a : Icc (0 : ℝ) 1 → ℝ} (ha : Continuous a) {m x : ℝ} (h0 : a 0 = 0) (h1 : a 1 = m)
    (hx : x ∈ Icc 0 m) : ∃ t, a t = x :=
  mem_range_of_exists_le_of_exists_ge ha ⟨0, h0.trans_le hx.1⟩ ⟨1, hx.2.trans h1.ge⟩

/-- Drill `dev.top.limits.pushout.factor.two-climbers/which-climbs`. `way L` is the height on the way
with the heights `L` at `0, 1, …, n`, linear between, and `CanClimb F G` says that there are continuous
maps from `[0, 1]` to the two ways, with the right beginnings and ends, and with equal heights at every
moment. The climb is possible in the first, the second and the fourth case, and not in the others. -/
theorem which_climbs :
    (CanClimb [0, 2, 1, 3] [0, 3] ∧ CanClimb [0, 3, 2, 4] [0, 2, 1, 4] ∧
      ¬ CanClimb [1, 0, 3] [1, 3] ∧ CanClimb [0, 3, 1, 3] [0, 3] ∧ ¬ CanClimb [0, 2] [0, 3, 2]) ∧
    -- the first and the fourth case: the second way only goes up, and it has all heights of the first
    (StrictMonoOn (way [0, 3]) (Icc 0 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 3, ∃ y ∈ Icc (0 : ℝ) 1, way [0, 3] y = way [0, 2, 1, 3] x) ∧
      ∀ x ∈ Icc (0 : ℝ) 3, ∃ y ∈ Icc (0 : ℝ) 1, way [0, 3] y = way [0, 3, 1, 3] x) ∧
    -- the second case: a walk. In the second fifth the first climber goes back down while the second one
    -- crosses the dip, which has the height `1`; in the fourth fifth the second one goes back while the
    -- first one crosses the dip, which has the height `2`
    (∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧ (a 0, b 0) = (0, 0) ∧ (a 5, b 5) = (3, 3) ∧
      (∀ t ∈ Icc (0 : ℝ) 5, a t ∈ Icc (0 : ℝ) 3 ∧ b t ∈ Icc (0 : ℝ) 3 ∧
        way [0, 3, 2, 4] (a t) = way [0, 2, 1, 4] (b t)) ∧
      (StrictAntiOn a (Icc 1 2) ∧ StrictMonoOn b (Icc 0 3) ∧ b 2 = 2 ∧ way [0, 2, 1, 4] 2 = 1) ∧
      StrictAntiOn b (Icc 3 4) ∧ StrictMonoOn a (Icc 2 5) ∧ a 4 = 2 ∧ way [0, 3, 2, 4] 2 = 2) ∧
    -- the third case: the first climber has to pass the height `0`, the second is never below `1`
    ((∀ a : Icc (0 : ℝ) 1 → ℝ, Continuous a → a 0 = 0 → a 1 = 2 → ∃ t, way [1, 0, 3] (a t) = 0) ∧
      ∀ y ∈ Icc (0 : ℝ) 1, 1 ≤ way [1, 3] y) ∧
    -- the last case: the second climber has to pass the height `3`, the first is never above `2`
    ((∀ b : Icc (0 : ℝ) 1 → ℝ, Continuous b → b 0 = 0 → b 1 = 2 → ∃ t, way [0, 3, 2] (b t) = 3) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, way [0, 2] x ≤ 2) := by
  have low (a : Icc (0 : ℝ) 1 → ℝ) (ha : Continuous a) (h0 : a 0 = 0) (h1 : a 1 = 2) :
      ∃ t, way [1, 0, 3] (a t) = 0 := by
    obtain ⟨t, ht⟩ := passes ha h0 h1 (x := (1 : ℕ)) (by norm_num)
    exact ⟨t, by rw [ht, way_nat _ (by simp)]; rfl⟩
  have high (b : Icc (0 : ℝ) 1 → ℝ) (hb : Continuous b) (h0 : b 0 = 0) (h1 : b 1 = 2) :
      ∃ t, way [0, 3, 2] (b t) = 3 := by
    obtain ⟨t, ht⟩ := passes hb h0 h1 (x := (1 : ℕ)) (by norm_num)
    exact ⟨t, by rw [ht, way_nat _ (by simp)]; rfl⟩
  have above (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 1 ≤ way [1, 3] y := by
    refine (way_between [1, 3] (c := 1) (d := 3) (by simp) (fun i hi => ?_) (by norm_num; exact hy)).1
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> norm_num [entry]
  have below (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : way [0, 2] x ≤ 2 := by
    refine (way_between [0, 2] (c := 0) (d := 2) (by simp) (fun i hi => ?_) (by norm_num; exact hx)).2
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> norm_num [entry]
  have straight (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 3) : ∃ y ∈ Icc (0 : ℝ) 1, way [0, 3] y = z := by
    have h : z / 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    refine ⟨z / 3, h, ?_⟩
    have := way_piece [0, 3] (i := 0) (by simp) h
    norm_num [entry] at this
    rw [this]
  have legs2 : ∀ k < 5, Leg [0, 3, 2, 4] [0, 2, 1, 4] [0, 2 / 3, 1 / 3, 1, 2, 3]
      [0, 1, 2, 8 / 3, 7 / 3, 3] k := by
    intro k hk
    interval_cases k
    · exact ⟨0, 0, by norm_num [entry]⟩
    · exact ⟨0, 1, by norm_num [entry]⟩
    · exact ⟨0, 2, by norm_num [entry]⟩
    · exact ⟨1, 2, by norm_num [entry]⟩
    · exact ⟨2, 2, by norm_num [entry]⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, fun x hx => straight _ ?_, fun x hx => straight _ ?_⟩, ?_,
    ⟨low, above⟩, high, below⟩
  · refine canClimb_of_legs [0, 1, 2, 3] [0, 2 / 3, 1 / 3, 1] (n := 3) (by norm_num) rfl rfl
      (fun k hk => ?_) rfl rfl (by norm_num [entry]) (by norm_num [entry])
    interval_cases k
    · exact ⟨0, 0, by norm_num [entry]⟩
    · exact ⟨1, 0, by norm_num [entry]⟩
    · exact ⟨2, 0, by norm_num [entry]⟩
  · exact canClimb_of_legs _ _ (n := 5) (by norm_num) rfl rfl legs2 rfl rfl (by norm_num [entry])
      (by norm_num [entry])
  · rintro ⟨a, b, ha, -, -, hb, a0, -, a1, -, h⟩
    obtain ⟨t, ht⟩ := low a ha a0 (by rw [a1]; norm_num)
    have := above (b t) (by have := hb t; norm_num at this; exact this)
    rw [← h, ht] at this
    linarith
  · refine canClimb_of_legs [0, 1, 2, 3] [0, 1, 1 / 3, 1] (n := 3) (by norm_num) rfl rfl
      (fun k hk => ?_) rfl rfl (by norm_num [entry]) (by norm_num [entry])
    interval_cases k
    · exact ⟨0, 0, by norm_num [entry]⟩
    · exact ⟨1, 0, by norm_num [entry]⟩
    · exact ⟨2, 0, by norm_num [entry]⟩
  · rintro ⟨a, b, -, hb, ha, -, -, b0, -, b1, h⟩
    obtain ⟨t, ht⟩ := high b hb b0 (by rw [b1]; norm_num)
    have := below (a t) (by have := ha t; norm_num at this; exact this)
    rw [h, ht] at this
    linarith
  · have := way_up [0, 3] (i := 0) (by simp) (by norm_num [entry])
    norm_num at this
    exact this
  · refine way_between [0, 2, 1, 3] (by simp) (fun i hi => ?_) (by norm_num; exact hx)
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> norm_num [entry]
  · refine way_between [0, 3, 1, 3] (by simp) (fun i hi => ?_) (by norm_num; exact hx)
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> norm_num [entry]
  · have value (L : List ℝ) (i : ℕ) (hi : i < L.length) := way_nat L hi
    refine ⟨way [0, 2 / 3, 1 / 3, 1, 2, 3], way [0, 1, 2, 8 / 3, 7 / 3, 3],
      Arche.Developments.TwoClimbers.Claim1.continuous_way _,
      Arche.Developments.TwoClimbers.Claim1.continuous_way _, ?_, ?_, fun t ht => ?_,
      ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have h1 := value [0, 2 / 3, 1 / 3, 1, 2, 3] 0 (by simp)
      have h2 := value [0, 1, 2, 8 / 3, 7 / 3, 3] 0 (by simp)
      norm_num [entry] at h1 h2
      rw [h1, h2]
    · have h1 := value [0, 2 / 3, 1 / 3, 1, 2, 3] 5 (by simp)
      have h2 := value [0, 1, 2, 8 / 3, 7 / 3, 3] 5 (by simp)
      norm_num [entry] at h1 h2
      rw [h1, h2]
    · have := legs_heights (n := 5) (by norm_num) rfl rfl legs2 (by exact_mod_cast ht)
      norm_num at this
      exact this
    · have := way_down [0, 2 / 3, 1 / 3, 1, 2, 3] (i := 1) (by simp) (by norm_num [entry])
      norm_num at this
      exact this
    · have := way_up_run [0, 1, 2, 8 / 3, 7 / 3, 3] (i := 0) (j := 3) (by simp) (by simp)
        (by intro k h1 h2; interval_cases k <;> norm_num [entry])
      exact_mod_cast this
    · have := value [0, 1, 2, 8 / 3, 7 / 3, 3] 2 (by simp)
      norm_num [entry] at this
      exact this
    · have := value [0, 2, 1, 4] 2 (by simp)
      norm_num [entry] at this
      exact this
    · have := way_down [0, 1, 2, 8 / 3, 7 / 3, 3] (i := 3) (by simp) (by norm_num [entry])
      norm_num at this
      exact this
    · have := way_up_run [0, 2 / 3, 1 / 3, 1, 2, 3] (i := 2) (j := 5) (by simp) (by simp)
        (by intro k h1 h2; interval_cases k <;> norm_num [entry])
      exact_mod_cast this
    · have := value [0, 2 / 3, 1 / 3, 1, 2, 3] 4 (by simp)
      norm_num [entry] at this
      exact this
    · have := value [0, 3, 2, 4] 2 (by simp)
      norm_num [entry] at this
      exact this

/-! ### Count the matching pairs -/

/-- Drill `dev.top.limits.pushout.factor.two-climbers/count-pairs`: `12`, `9` and `0` pairs, with the
counts of the explanation. -/
theorem count_pairs :
    let A : Finset ℤ := {0, 1, 2, 3}
    let B : Finset ℤ := {0, 1, 2, 3, 4, 5}
    let C : Finset ℤ := {-2, -1, 0, 1, 2}
    let E : Finset ℤ := {1, 2, 3}
    let F : Finset ℤ := {1, 2}
    (((A ×ˢ B).filter fun p => (Even p.1 ∧ Even p.2) ∨ (Odd p.1 ∧ Odd p.2)).card = 12 ∧
      ((C ×ˢ C).filter fun p => p.1 ^ 2 = p.2 ^ 2).card = 9 ∧
      ((E ×ˢ F).filter fun p => 2 * p.1 = 2 * p.2 + 1).card = 0) ∧
    ((A.filter Even).card = 2 ∧ (A.filter Odd).card = 2 ∧ (B.filter Even).card = 3 ∧
      (B.filter Odd).card = 3) ∧
    (C.image (· ^ 2) = {0, 1, 4} ∧ (C.filter (· ^ 2 = 0)).card = 1 ∧
      (C.filter (· ^ 2 = 1)).card = 2 ∧ (C.filter (· ^ 2 = 4)).card = 2) ∧
    Disjoint (E.image (2 * ·)) (F.image (2 * · + 1)) := by
  decide

/-! ### Along the seam -/

/-- The functions `a` on the first disc and `b` on the second are together a continuous function on the
two discs glued along their rims. -/
def Together (a b : D → ℝ) : Prop :=
  ∃ v : Glued rim rim → ℝ, Continuous v ∧ (∀ p, v (left rim rim p) = a p) ∧
    ∀ p, v (right rim rim p) = b p

/-- What counts is whether they agree on the rim. -/
theorem together_iff {a b : D → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Together a b ↔ ∀ p, OnRim p → a p = b p := by
  constructor
  · rintro ⟨v, -, h1, h2⟩ p hp
    obtain ⟨z, rfl⟩ := (onRim_iff p).1 hp
    rw [← h1, ← h2]
    exact congrArg v (Quotient.sound (seam_rel rim rim z))
  · intro h
    obtain ⟨v, h1, h2, h3, -⟩ := factor rim rim ha hb fun z => h _ z.2
    exact ⟨v, h3, h1, h2⟩

/-- Drill `dev.top.limits.pushout.factor.two-climbers/two-halves`: the first, the second and the fourth
pair of functions are together a continuous function on the glued space, the others are not; and two
continuous functions are if and only if they agree on the rim. -/
theorem two_halves :
    (∀ a b : D → ℝ, Continuous a → Continuous b →
      (Together a b ↔ ∀ p : D, p.1.1 ^ 2 + p.1.2 ^ 2 = 1 → a p = b p)) ∧
    Together (fun p => p.1.1) (fun p => p.1.1) ∧
    Together (fun p => p.1.1 ^ 2 + p.1.2 ^ 2) (fun _ => 1) ∧
    (¬ Together (fun p => p.1.1) (fun p => p.1.2) ∧
      ∃ p : D, p.1 = (1, 0) ∧ p.1.1 = 1 ∧ p.1.2 = 0) ∧
    (Together (fun p => p.1.1 ^ 2) (fun p => 1 - p.1.2 ^ 2) ∧
      ∀ p : D, p.1.1 ^ 2 + p.1.2 ^ 2 = 1 → p.1.1 ^ 2 = 1 - p.1.2 ^ 2) ∧
    ¬ Together (fun _ => 0) (fun p => p.1.1 ^ 2 + p.1.2 ^ 2) := by
  let q : D := ⟨(1, 0), by norm_num⟩
  have hq : OnRim q := show (1 : ℝ) ^ 2 + 0 ^ 2 = 1 by norm_num
  refine ⟨fun a b ha hb => together_iff ha hb, ?_, ?_, ⟨fun h => ?_, q, rfl, rfl, rfl⟩,
    ⟨?_, fun p hp => by linarith⟩, fun h => ?_⟩
  · exact (together_iff (by fun_prop) (by fun_prop)).2 fun _ _ => rfl
  · exact (together_iff (by fun_prop) (by fun_prop)).2 fun _ hp => hp
  · have : (1 : ℝ) = 0 := (together_iff (by fun_prop) (by fun_prop)).1 h q hq
    exact one_ne_zero this
  · exact (together_iff (by fun_prop) (by fun_prop)).2 fun p hp => eq_sub_of_add_eq hp
  · have : (0 : ℝ) = 1 ^ 2 + 0 ^ 2 := (together_iff (by fun_prop) (by fun_prop)).1 h q hq
    norm_num at this

/-- The sets `{1, 2, 3}` and `{4, 5}` side by side. -/
abbrev Side : Type := ({1, 2, 3} : Finset ℕ) ⊕ ({4, 5} : Finset ℕ)

/-- The number that a point is. -/
def num : Side → ℕ := Sum.elim (↑) (↑)

/-- The smallest equivalence relation that relates the two numbers of each pair of `R`. -/
def glue (R : List (ℕ × ℕ)) : Setoid Side := Relation.EqvGen.setoid fun p q => (num p, num q) ∈ R

/-- The point with a given number; numbers that do not occur are sent to `3`. -/
def pt (n : ℕ) : Side :=
  if n = 1 then .inl ⟨1, by decide⟩ else if n = 2 then .inl ⟨2, by decide⟩ else
  if n = 4 then .inr ⟨4, by decide⟩ else if n = 5 then .inr ⟨5, by decide⟩ else .inl ⟨3, by decide⟩

/-- If each point is equal or glued to its successor `s`, and glued points come to the same point after
three steps, then two points are in one class if and only if they come to the same point, and the
classes can be counted. -/
theorem classes (R : List (ℕ × ℕ)) (s : ℕ → ℕ)
    (h1 : ∀ p : Side, pt (s (num p)) = p ∨ (num p, num (pt (s (num p)))) ∈ R ∨
      (num (pt (s (num p))), num p) ∈ R)
    (h2 : ∀ p q : Side, (num p, num q) ∈ R →
      (fun p => pt (s (num p)))^[3] p = (fun p => pt (s (num p)))^[3] q) :
    (∀ p q, glue R p q ↔ (fun p => pt (s (num p)))^[3] p = (fun p => pt (s (num p)))^[3] q) ∧
      Nat.card (Quotient (glue R)) =
        (Finset.univ.image (fun p => pt (s (num p)))^[3]).card := by
  set f : Side → Side := fun p => pt (s (num p)) with hf
  have step (p : Side) : glue R p (f p) := by
    rcases h1 p with h | h | h
    · change glue R p (pt (s (num p)))
      rw [h]
    · exact .rel _ _ h
    · exact (glue R).symm (.rel _ _ h)
  have three (p : Side) : glue R p (f^[3] p) :=
    (glue R).trans (step p) ((glue R).trans (step _) (step _))
  have key (p q : Side) : glue R p q ↔ f^[3] p = f^[3] q := by
    constructor
    · intro h
      induction h with
      | rel _ _ h => exact h2 _ _ h
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    · intro h
      exact (glue R).trans (three p) (h ▸ (glue R).symm (three q))
  refine ⟨key, ?_⟩
  let g : Quotient (glue R) → Side := Quotient.lift f^[3] fun p q => (key p q).1
  have hg : Injective g := by
    rintro ⟨p⟩ ⟨q⟩ h
    exact Quotient.sound ((key p q).2 h)
  have hr : range g = (Finset.univ.image f^[3] : Finset Side) := by
    ext y
    simp only [Finset.coe_image, Finset.coe_univ, image_univ]
    exact ⟨by rintro ⟨⟨p⟩, rfl⟩; exact ⟨p, rfl⟩, by rintro ⟨p, rfl⟩; exact ⟨Quotient.mk _ p, rfl⟩⟩
  rw [← Nat.card_range_of_injective hg, hr, Nat.card_coe_set_eq, ncard_coe_finset]

/-- Drill `dev.top.limits.pushout.factor.two-climbers/count-glued`: the glued sets have `5`, `4`, `3`
and `2` points. In each case it is also said which points are glued: none; `1` and `4`; `1`, `2` and
`4`; `1`, `2`, `4` and `5`. -/
theorem count_glued :
    (Nat.card (Quotient (glue [])) = 5 ∧ Nat.card (Quotient (glue [(1, 4)])) = 4 ∧
      Nat.card (Quotient (glue [(1, 4), (2, 4)])) = 3 ∧
      Nat.card (Quotient (glue [(1, 4), (2, 4), (2, 5)])) = 2) ∧
    ∀ p q : Side, (glue [] p q ↔ p = q) ∧
      (glue [(1, 4)] p q ↔ p = q ∨ (num p ∈ [1, 4] ∧ num q ∈ [1, 4])) ∧
      (glue [(1, 4), (2, 4)] p q ↔ p = q ∨ (num p ∈ [1, 2, 4] ∧ num q ∈ [1, 2, 4])) ∧
      (glue [(1, 4), (2, 4), (2, 5)] p q ↔
        p = q ∨ (num p ∈ [1, 2, 4, 5] ∧ num q ∈ [1, 2, 4, 5])) := by
  obtain ⟨r0, c0⟩ := classes [] id (by decide) (by decide)
  obtain ⟨r1, c1⟩ := classes [(1, 4)] (fun n => if n = 4 then 1 else n) (by decide) (by decide)
  obtain ⟨r2, c2⟩ := classes [(1, 4), (2, 4)]
    (fun n => if n = 4 then 1 else if n = 2 then 4 else n) (by decide) (by decide)
  obtain ⟨r3, c3⟩ := classes [(1, 4), (2, 4), (2, 5)]
    (fun n => if n = 4 then 1 else if n = 2 then 4 else if n = 5 then 2 else n) (by decide)
    (by decide)
  refine ⟨⟨c0.trans (by decide), c1.trans (by decide), c2.trans (by decide), c3.trans (by decide)⟩,
    fun p q => ⟨(r0 p q).trans ?_, (r1 p q).trans ?_, (r2 p q).trans ?_, (r3 p q).trans ?_⟩⟩ <;>
  · revert p q
    decide

end Arche.Drills.Items.TwoClimbers
