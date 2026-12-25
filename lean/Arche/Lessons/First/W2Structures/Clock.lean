import Arche.Lessons.First.W2Structures.IrreducibleGroups

/-! # Congruences on a clock

The hours are the elements of `ZMod 12`, as an algebra with the operations `0`, `-` and `+` of an
abelian group (`abAlg` of `IrreducibleGroups`). -/

namespace Arche.Lessons.First.W2Structures.Clock
open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Structures.Basic
open Arche.Lessons.First.W2Structures.OneClass Arche.Lessons.First.W2Structures.Isomorphisms
open Arche.Lessons.First.W2Structures.IrreducibleGroups
universe u v

/-! ## The relation "the difference is divisible by `d`" -/
section
variable {R : Type u} [CommRing R]

/-- The equivalence relation `d ∣ a - b`. -/
def diffSetoid (d : R) : Setoid (abAlg R) where
  r (a b : R) := d ∣ a - b
  iseqv := ⟨fun (a : R) => (sub_self a).symm ▸ dvd_zero d, fun h => dvd_sub_comm.mp h,
    fun {a b c : R} h k => sub_add_sub_cancel a b c ▸ dvd_add h k⟩

lemma add_step {d a b : R} (c : R) (h : d ∣ a - b) : d ∣ (a + c) - (b + c) := by
  rwa [add_sub_add_right_eq_sub]

lemma neg_step {d a b : R} (h : d ∣ a - b) : d ∣ -a - -b := by
  rwa [neg_sub_neg, dvd_sub_comm]

/-- The test in one place at a time. -/
lemma diff_onePlace (d : R) : OnePlace (abAlg R) (diffSetoid d) := by
  rintro (_ | _ | _) i e (a : R) (b : R) (h : d ∣ a - b)
  · exact i.elim0
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact neg_step h
  · let e' : Fin 2 → R := e
    revert i
    refine Fin.forall_fin_two.mpr ⟨add_step (e' 1) h, ?_⟩
    change d ∣ (e' 0 + a) - (e' 0 + b)
    rw [add_comm _ a, add_comm _ b]
    exact add_step (e' 0) h

/-- The congruence "the difference is divisible by `d`". -/
def diff (d : R) : Cong (abAlg R) :=
  ⟨(diffSetoid d).r, (diffSetoid d).iseqv, respects_iff_onePlace.mpr (diff_onePlace d)⟩

/-- An additive map is a homomorphism of algebras. -/
def abHom {G : Type u} {H : Type v} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    Hom (abAlg G) (abAlg H) where
  toFun := f
  map_op
    | .zero, _ => map_zero f
    | .neg, _ => map_neg f _
    | .add, _ => map_add f _ _

/-- The class of `a`. -/
def cl {G : Type u} [AddCommGroup G] (α : Cong (abAlg G)) (a : G) : Set G := {b | α.rel a b}
end

/-- Remainder of an hour. -/
def rem {n d : ℕ} (h : d ∣ n) : Hom (abAlg (ZMod n)) (abAlg (ZMod d)) :=
  abHom (ZMod.castHom h (ZMod d)).toAddMonoidHom

lemma rem_surjective {n d : ℕ} (h : d ∣ n) : Function.Surjective (rem h) :=
  ZMod.ringHom_surjective (ZMod.castHom h (ZMod d))

/-- If `α` is the kernel of the remainder, then the classes form the group `ZMod d`. -/
lemma quotient_iso {n d : ℕ} (h : d ∣ n) {α : Cong (abAlg (ZMod n))} (e : α = ker (rem h)) :
    ∃ E : Hom α.quotient (abAlg (ZMod d)), Function.Bijective E ∧ ∀ a, E (α.proj a) = rem h a := by
  obtain ⟨E, hE⟩ := (exists_factor_iff α (rem h)).mpr (e ▸ cong_le_refl _)
  refine ⟨E, ⟨(factor_injective_iff hE).mpr e, ?_⟩, hE⟩
  exact fun y => (rem_surjective h y).imp' α.proj fun a k => (hE a).trans k

lemma card_quotient {n d : ℕ} (h : d ∣ n) {α : Cong (abAlg (ZMod n))} (e : α = ker (rem h)) :
    Nat.card α.quotient = d := by
  obtain ⟨E, hE, -⟩ := quotient_iso h e
  exact (Nat.card_congr (Equiv.ofBijective E hE)).trans (Nat.card_zmod d)

/-! ## Twelve hours -/

lemma four_ker : diff (4 : ZMod 12) = ker (rem (show 4 ∣ 12 by decide)) := by
  refine cong_ext fun a b => ?_
  exact (by decide : ∀ a b : ZMod 12, (∃ c, a - b = 4 * c) ↔
    ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) a = ZMod.castHom (show 4 ∣ 12 by decide) _ b) a b

lemma three_ker : diff (3 : ZMod 12) = ker (rem (show 3 ∣ 12 by decide)) := by
  refine cong_ext fun a b => ?_
  exact (by decide : ∀ a b : ZMod 12, (∃ c, a - b = 3 * c) ↔
    ZMod.castHom (show 3 ∣ 12 by decide) (ZMod 3) a = ZMod.castHom (show 3 ∣ 12 by decide) _ b) a b

lemma two_ker : diff (2 : ZMod 12) = ker (rem (show 2 ∣ 12 by decide)) := by
  refine cong_ext fun a b => ?_
  exact (by decide : ∀ a b : ZMod 12, (∃ c, a - b = 2 * c) ↔
    ZMod.castHom (show 2 ∣ 12 by decide) (ZMod 2) a = ZMod.castHom (show 2 ∣ 12 by decide) _ b) a b

/-- The four heaps. -/
lemma heaps : cl (diff (4 : ZMod 12)) 0 = {0, 4, 8} ∧ cl (diff (4 : ZMod 12)) 1 = {1, 5, 9} ∧
    cl (diff (4 : ZMod 12)) 2 = {2, 6, 10} ∧ cl (diff (4 : ZMod 12)) 3 = {3, 7, 11} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext b
  · change (∃ c : ZMod 12, 0 - b = 4 * c) ↔ b = 0 ∨ b = 4 ∨ b = 8
    revert b; decide
  · change (∃ c : ZMod 12, 1 - b = 4 * c) ↔ b = 1 ∨ b = 5 ∨ b = 9
    revert b; decide
  · change (∃ c : ZMod 12, 2 - b = 4 * c) ↔ b = 2 ∨ b = 6 ∨ b = 10
    revert b; decide
  · change (∃ c : ZMod 12, 3 - b = 4 * c) ↔ b = 3 ∨ b = 7 ∨ b = 11
    revert b; decide

/-- Related elements have the same class. -/
lemma cl_eq {G : Type u} [AddCommGroup G] (α : Cong (abAlg G)) {a b : G} (h : α.rel a b) :
    cl α a = cl α b :=
  Set.ext fun _ => ⟨α.equiv.trans (α.equiv.symm h), α.equiv.trans h⟩

/-- The class of `a` is `a + N`, where `N` is the class of `0`. -/
lemma cl_translate {G : Type u} [AddCommGroup G] (α : Cong (abAlg G)) (a : G) :
    cl α a = (fun n => a + n) '' cl α 0 := by
  ext b
  constructor
  · intro h
    refine ⟨b - a, α.equiv.symm ((ab_rel_iff α b a).mp (α.equiv.symm h)), ?_⟩
    exact add_sub_cancel a b
  · rintro ⟨n, h, rfl⟩
    have := ab_add α (α.equiv.refl a) h
    rwa [add_zero] at this

/-- Adding `c` moves the class of `a` onto the class of `a + c`. -/
lemma cl_shift {G : Type u} [AddCommGroup G] (α : Cong (abAlg G)) (a c : G) :
    (fun b => b + c) '' cl α a = cl α (a + c) := by
  rw [cl_translate α a, cl_translate α (a + c), Set.image_image]
  exact congrArg (· '' _) (funext fun n => add_right_comm a n c)

/-- The relation with the two heaps `0, …, 5` and `6, …, 11`. -/
def half : Setoid (abAlg (ZMod 12)) where
  r (a b : ZMod 12) := (a.val < 6 ↔ b.val < 6)
  iseqv := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩

/-- `alg.structures.eg-clock`. On `ZMod 12` let `a α b` mean that `4` divides `a - b`. The classes
are the four heaps of the page; `α` respects `a ↦ a + c` and `a ↦ -a` and is a congruence. The sums
of a member of the class of `3` and a member of the class of `2` are exactly the members of the class
of `1`, the sum `5` comes from the three pairs of the page only,
so the classes add, and they form the group `ZMod 4`. The class of `a` is `a + N` with
`N = {0, 4, 8}`, adding `1` moves each class onto the next, and all have three elements. The relation
with the heaps `0, …, 5` and `6, …, 11` is not a congruence, and the heaps cannot be added. -/
theorem eg_clock :
    -- the classes
    ((cl (diff (4 : ZMod 12)) 0 = {0, 4, 8} ∧ cl (diff (4 : ZMod 12)) 1 = {1, 5, 9} ∧
        cl (diff (4 : ZMod 12)) 2 = {2, 6, 10} ∧ cl (diff (4 : ZMod 12)) 3 = {3, 7, 11}) ∧
      (∀ a, cl (diff (4 : ZMod 12)) a ∈ ({{0, 4, 8}, {1, 5, 9}, {2, 6, 10}, {3, 7, 11}} :
        Set (Set (ZMod 12)))) ∧
      (∀ a b c : ZMod 12, 4 ∣ a - b → 4 ∣ (a + c) - (b + c)) ∧
      (∀ a b : ZMod 12, 4 ∣ a - b → 4 ∣ -a - -b) ∧
      ∃ α : Cong (abAlg (ZMod 12)), ∀ a b : ZMod 12, α.rel a b ↔ 4 ∣ a - b) ∧
    -- calculating with heaps
    (((3 + 2 : ZMod 12) = 5 ∧ (7 + 10 : ZMod 12) = 5 ∧ (11 + 6 : ZMod 12) = 5 ∧
        (3 + 6 : ZMod 12) = 9) ∧
      (∀ a ∈ cl (diff (4 : ZMod 12)) 3, ∀ b ∈ cl (diff (4 : ZMod 12)) 2,
        ((a, b) = (3, 2) ∨ (a, b) = (7, 10) ∨ (a, b) = (11, 6)) ∨ a + b = 1 ∨ a + b = 9) ∧
      {s : ZMod 12 | ∃ a ∈ cl (diff (4 : ZMod 12)) 3, ∃ b ∈ cl (diff (4 : ZMod 12)) 2, a + b = s} =
        cl (diff (4 : ZMod 12)) 1 ∧
      (diff (4 : ZMod 12)).quotient.op AbSym.add
        (fun i : Fin 2 => (diff (4 : ZMod 12)).proj ((![3, 2] : Fin 2 → ZMod 12) i)) =
        (diff (4 : ZMod 12)).proj (1 : ZMod 12) ∧
      Isomorphic (diff (4 : ZMod 12)).quotient (abAlg (ZMod 4))) ∧
    -- one heap tells all
    ((∀ a, cl (diff (4 : ZMod 12)) a = (fun n => a + n) '' {0, 4, 8}) ∧
      (∀ a, (fun b => b + 1) '' cl (diff (4 : ZMod 12)) a = cl (diff (4 : ZMod 12)) (a + 1)) ∧
      ∀ a, (cl (diff (4 : ZMod 12)) a).ncard = 3) ∧
    -- a relation that does not
    ({b : ZMod 12 | half.r (0 : ZMod 12) b} = {0, 1, 2, 3, 4, 5} ∧
      {b : ZMod 12 | half.r (6 : ZMod 12) b} = {6, 7, 8, 9, 10, 11} ∧
      half.r (1 : ZMod 12) (4 : ZMod 12) ∧ (1 + 4 : ZMod 12) = 5 ∧ (4 + 4 : ZMod 12) = 8 ∧
      ¬ half.r (5 : ZMod 12) (8 : ZMod 12) ∧
      (¬ ∃ α : Cong (abAlg (ZMod 12)), ∀ a b, α.rel a b ↔ half.r a b) ∧
      ¬ ∃ op, ProjHom (abAlg (ZMod 12)) half op) := by
  have h14 : half.r (1 : ZMod 12) (4 : ZMod 12) := by
    change ((1 : ZMod 12).val < 6 ↔ (4 : ZMod 12).val < 6); decide
  have h58 : ¬ half.r (5 : ZMod 12) (8 : ZMod 12) := by
    change ¬ ((5 : ZMod 12).val < 6 ↔ (8 : ZMod 12).val < 6); decide
  have no : ¬ ∃ α : Cong (abAlg (ZMod 12)), ∀ a b, α.rel a b ↔ half.r a b := by
    rintro ⟨α, h⟩
    exact h58 ((h _ _).mp (ab_add α ((h _ _).mpr h14) (α.equiv.refl (4 : ZMod 12))))
  have shift := cl_shift (diff (4 : ZMod 12))
  refine ⟨⟨heaps, fun a => ?_, fun _ _ c => add_step c, fun _ _ => neg_step,
    diff 4, fun _ _ => Iff.rfl⟩, ⟨by decide, ?_, ?_, ?_, ?_⟩,
    ⟨fun a => ?_, fun a => shift a 1, fun a => ?_⟩,
    ?_, ?_, h14, by decide, by decide, h58, no, fun h => no ((quotient _ half).1.mp h)⟩
  · have : (∃ c, a - 0 = 4 * c) ∨ (∃ c, a - 1 = 4 * c) ∨ (∃ c, a - 2 = 4 * c) ∨
      ∃ c, a - 3 = 4 * c := by revert a; decide
    obtain ⟨h0, h1, h2, h3⟩ := heaps
    rcases this with h | h | h | h
    · exact Or.inl ((cl_eq (diff (4 : ZMod 12)) h).trans h0)
    · exact Or.inr (Or.inl ((cl_eq (diff (4 : ZMod 12)) h).trans h1))
    · exact Or.inr (Or.inr (Or.inl ((cl_eq (diff (4 : ZMod 12)) h).trans h2)))
    · exact Or.inr (Or.inr (Or.inr ((cl_eq (diff (4 : ZMod 12)) h).trans h3)))
  · rw [heaps.2.2.1, heaps.2.2.2]
    exact (by decide : ∀ a : ZMod 12, (a = 3 ∨ a = 7 ∨ a = 11) → ∀ b : ZMod 12,
      (b = 2 ∨ b = 6 ∨ b = 10) →
        ((a, b) = (3, 2) ∨ (a, b) = (7, 10) ∨ (a, b) = (11, 6)) ∨ a + b = 1 ∨ a + b = 9)
  · obtain ⟨-, h1, h2, h3⟩ := heaps
    rw [h1, h2, h3]
    ext s
    change (∃ a, (a = 3 ∨ a = 7 ∨ a = 11) ∧ ∃ b, (b = 2 ∨ b = 6 ∨ b = 10) ∧ a + b = s) ↔
      s = 1 ∨ s = 5 ∨ s = 9
    revert s; decide
  · refine ((diff (4 : ZMod 12)).proj.map_op AbSym.add (![3, 2] : Fin 2 → ZMod 12)).symm.trans ?_
    exact ((diff (4 : ZMod 12)).proj_eq _ _).mpr (show ∃ c : ZMod 12, 3 + 2 - 1 = 4 * c by decide)
  · obtain ⟨E, hE, -⟩ := quotient_iso _ four_ker
    exact ⟨E, hE⟩
  · rw [cl_translate, heaps.1]
  · rw [cl_translate, heaps.1, Set.ncard_image_of_injective _ (add_right_injective a)]
    exact Set.ncard_eq_three.mpr ⟨0, 4, 8, by decide, by decide, by decide, rfl⟩
  · ext b
    change ((0 : ZMod 12).val < 6 ↔ b.val < 6) ↔ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5
    revert b; decide
  · ext b
    change ((6 : ZMod 12).val < 6 ↔ b.val < 6) ↔ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11
    revert b; decide

/-! ## The congruences of the group with four elements -/

/-- In `ZMod n` the multiples of `d` are the members of the subgroup generated by `d`. -/
lemma mem_iff_dvd {n : ℕ} (d x : ZMod n) : x ∈ AddSubgroup.zmultiples d ↔ d ∣ x := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by rw [zsmul_eq_mul, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective c
    exact ⟨k, by rw [zsmul_eq_mul, mul_comm]⟩

/-- `diff d` belongs to the subgroup generated by `d`. -/
lemma congSubgroup_diff {n : ℕ} (d : ZMod n) :
    congSubgroup (diff d) = AddSubgroup.zmultiples d := by
  ext x
  rw [mem_iff_dvd]
  change d ∣ x - 0 ↔ _
  rw [sub_zero]

lemma diff_zero {n : ℕ} : diff (0 : ZMod n) = eqCong (abAlg (ZMod n)) :=
  cong_ext fun (_ _ : ZMod n) => zero_dvd_iff.trans sub_eq_zero

lemma diff_one {n : ℕ} (a b : ZMod n) : (diff (1 : ZMod n)).rel a b := one_dvd _

/-- The subgroups of `ZMod 4`. -/
lemma subgroups_four (H : AddSubgroup (ZMod 4)) :
    H = AddSubgroup.zmultiples 0 ∨ H = AddSubgroup.zmultiples 2 ∨ H = AddSubgroup.zmultiples 1 := by
  obtain ⟨j, hj, e⟩ := subgroups_zmod (p := 2) (k := 2) Nat.prime_two H
  interval_cases j
  · exact Or.inr (Or.inr e)
  · exact Or.inr (Or.inl e)
  · exact Or.inl e

/-- The congruences on `ZMod 4`: equality, "the difference is even", and the full relation. -/
lemma congruences_four (γ : Cong (abAlg (ZMod 4))) :
    γ = diff (0 : ZMod 4) ∨ γ = diff (2 : ZMod 4) ∨ γ = diff (1 : ZMod 4) := by
  have key (d : ZMod 4) (h : congSubgroup γ = AddSubgroup.zmultiples d) : γ = diff d :=
    congSubgroup.injective (h.trans (congSubgroup_diff d).symm)
  exact (subgroups_four (congSubgroup γ)).imp (key 0) (Or.imp (key 2) (key 1))

/-! ## The three theorems -/

/-- The homomorphism `a ↦ 3a`. -/
def triple : Hom (abAlg (ZMod 12)) (abAlg (ZMod 12)) := abHom (AddMonoidHom.mulLeft (3 : ZMod 12))

lemma triple_ker : diff (4 : ZMod 12) = ker triple := by
  refine cong_ext fun a b => ?_
  exact (by decide : ∀ a b : ZMod 12, (∃ c, a - b = 4 * c) ↔ 3 * a = 3 * b) a b

/-- The subalgebra of the even hours. -/
def evens : Subalg (abAlg (ZMod 12)) where
  set := ({0, 2, 4, 6, 8, 10} : Set (ZMod 12))
  closed
    | .zero, _, _ => Or.inl rfl
    | .neg, _, h => (by decide : ∀ x : ZMod 12, (x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 10) →
        (-x = 0 ∨ -x = 2 ∨ -x = 4 ∨ -x = 6 ∨ -x = 8 ∨ -x = 10)) _ (h (0 : Fin 1))
    | .add, _, h => (by decide : ∀ x y : ZMod 12,
        (x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 ∨ x = 8 ∨ x = 10) →
        (y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 6 ∨ y = 8 ∨ y = 10) →
        (x + y = 0 ∨ x + y = 2 ∨ x + y = 4 ∨ x + y = 6 ∨ x + y = 8 ∨ x + y = 10)) _ _
        (h (0 : Fin 2)) (h (1 : Fin 2))

lemma classes_three : cl (diff (3 : ZMod 12)) 0 = {0, 3, 6, 9} ∧
    cl (diff (3 : ZMod 12)) 1 = {1, 4, 7, 10} ∧ cl (diff (3 : ZMod 12)) 2 = {2, 5, 8, 11} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext b
  · change (∃ c : ZMod 12, 0 - b = 3 * c) ↔ b = 0 ∨ b = 3 ∨ b = 6 ∨ b = 9
    revert b; decide
  · change (∃ c : ZMod 12, 1 - b = 3 * c) ↔ b = 1 ∨ b = 4 ∨ b = 7 ∨ b = 10
    revert b; decide
  · change (∃ c : ZMod 12, 2 - b = 3 * c) ↔ b = 2 ∨ b = 5 ∨ b = 8 ∨ b = 11
    revert b; decide

lemma small_heaps : cl (diff (3 : ZMod 12)) 0 ∩ evens.set = ({0, 6} : Set (ZMod 12)) ∧
    cl (diff (3 : ZMod 12)) 1 ∩ evens.set = ({4, 10} : Set (ZMod 12)) ∧
    cl (diff (3 : ZMod 12)) 2 ∩ evens.set = ({2, 8} : Set (ZMod 12)) := by
  obtain ⟨h0, h1, h2⟩ := classes_three
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> ext b
  · change (b = 0 ∨ b = 3 ∨ b = 6 ∨ b = 9) ∧ (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10) ↔
      b = 0 ∨ b = 6
    revert b; decide
  · change (b = 1 ∨ b = 4 ∨ b = 7 ∨ b = 10) ∧ (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10) ↔
      b = 4 ∨ b = 10
    revert b; decide
  · change (b = 2 ∨ b = 5 ∨ b = 8 ∨ b = 11) ∧ (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10) ↔
      b = 2 ∨ b = 8
    revert b; decide

/-- All classes modulo `3` meet the even hours. -/
lemma enlarge_evens : (enlarge (diff (3 : ZMod 12)) evens).set = Set.univ := by
  refine Set.eq_univ_of_forall fun a => ?_
  exact (by decide : ∀ a : ZMod 12, ∃ b, (b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10) ∧
    ∃ c, a - b = 3 * c) a

/-- The second theorem, when `B^α` is the whole algebra: `B/α|_B ≅ A/α`. -/
lemma second_full {σ : Signature} {A : Alg σ} (α : Cong A) (B : Subalg A)
    (h : (enlarge α B).set = Set.univ) :
    ∃ F : Hom (restrict α B).quotient α.quotient, Function.Bijective F ∧
      ∀ b : B.alg, F ((restrict α B).proj b) = α.proj b.1 := by
  obtain ⟨F, hF, eF⟩ := (second α B).2
  have e := restrict_eq_ker α (enlarge α B)
  obtain ⟨G, hG⟩ := (exists_factor_iff (restrict α (enlarge α B))
    (α.proj.comp (incl (enlarge α B)))).mpr (e ▸ cong_le_refl _)
  have bij : Function.Bijective G := by
    refine ⟨(factor_injective_iff hG).mpr e, fun q => ?_⟩
    obtain ⟨a, rfl⟩ := α.proj_surjective q
    exact ⟨(restrict α (enlarge α B)).proj ⟨a, h ▸ Set.mem_univ a⟩, hG _⟩
  exact ⟨G.comp F, bij.comp hF, fun b => (congrArg G (eF b)).trans (hG _)⟩

lemma four_le_two : diff (4 : ZMod 12) ≤ diff (2 : ZMod 12) :=
  fun (_ _ : ZMod 12) h => dvd_trans (⟨2, by decide⟩ : (2 : ZMod 12) ∣ 4) h

lemma le_one (α : Cong (abAlg (ZMod 12))) : α ≤ diff (1 : ZMod 12) := fun _ _ _ => one_dvd _

/-- A congruence on `A/≡₄` is read on `ZMod 4` through the isomorphism, so there are three. -/
lemma quotient_congruences {E : Hom (diff (4 : ZMod 12)).quotient (abAlg (ZMod 4))}
    (hE : Function.Bijective E) (γ : Cong (diff (4 : ZMod 12)).quotient) :
    ∃ d : ZMod 4, (d = 0 ∨ d = 2 ∨ d = 1) ∧ ∀ p q, γ.rel p q ↔ (diff d).rel (E p) (E q) := by
  obtain ⟨K, hl, -⟩ := exists_inverse E hE
  have key (p q) : γ.rel p q ↔ (ker (γ.proj.comp K)).rel (E p) (E q) := by
    change _ ↔ γ.proj (K (E p)) = γ.proj (K (E q))
    rw [hl, hl, γ.proj_eq]
  rcases congruences_four (ker (γ.proj.comp K)) with h | h | h
  · exact ⟨0, Or.inl rfl, h ▸ key⟩
  · exact ⟨2, Or.inr (Or.inl rfl), h ▸ key⟩
  · exact ⟨1, Or.inr (Or.inr rfl), h ▸ key⟩

/-- The three relations of the quotient, read on `ZMod 4`. -/
lemma over_read {E : Hom (diff (4 : ZMod 12)).quotient (abAlg (ZMod 4))}
    (eE : ∀ a, E ((diff (4 : ZMod 12)).proj a) = rem (show 4 ∣ 12 by decide) a) :
    (∀ p q, (overCong (cong_le_refl (diff (4 : ZMod 12)))).rel p q ↔ (diff (0 : ZMod 4)).rel (E p) (E q)) ∧
    (∀ p q, (overCong four_le_two).rel p q ↔ (diff (2 : ZMod 4)).rel (E p) (E q)) ∧
    ∀ p q, (overCong (le_one (diff (4 : ZMod 12)))).rel p q ↔ (diff (1 : ZMod 4)).rel (E p) (E q) := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;>
    obtain ⟨a, rfl⟩ := (diff (4 : ZMod 12)).proj_surjective p <;>
    obtain ⟨b, rfl⟩ := (diff (4 : ZMod 12)).proj_surjective q <;>
    rw [over_rel, eE, eE]
  · exact (by decide : ∀ a b : ZMod 12, (∃ c, a - b = 4 * c) ↔
      ∃ c, ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) a -
        ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) b = 0 * c) a b
  · exact (by decide : ∀ a b : ZMod 12, (∃ c, a - b = 2 * c) ↔
      ∃ c, ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) a -
        ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) b = 2 * c) a b
  · exact iff_of_true (diff_one _ _) (diff_one _ _)

/-- The congruences on the clock that contain `≡₄`, by the correspondence of the third theorem. -/
lemma above_four (β : Cong (abAlg (ZMod 12))) (h : diff (4 : ZMod 12) ≤ β) :
    β = diff (4 : ZMod 12) ∨ β = diff (2 : ZMod 12) ∨ β = diff (1 : ZMod 12) := by
  obtain ⟨E, hE, eE⟩ := quotient_iso _ four_ker
  obtain ⟨r4, r2, r1⟩ := over_read eE
  have inj {β' : Cong (abAlg (ZMod 12))} (h' : diff (4 : ZMod 12) ≤ β')
      (e : overCong h = overCong h') : β = β' :=
    congrArg Subtype.val ((over_bijective (diff (4 : ZMod 12))).1 (a₁ := ⟨β, h⟩) (a₂ := ⟨β', h'⟩) e)
  obtain ⟨d, hd, key⟩ := quotient_congruences hE (overCong h)
  rcases hd with rfl | rfl | rfl
  · exact Or.inl (inj _ (cong_ext fun p q => (key p q).trans (r4 p q).symm))
  · exact Or.inr (Or.inl (inj _ (cong_ext fun p q => (key p q).trans (r2 p q).symm)))
  · exact Or.inr (Or.inr (inj _ (cong_ext fun p q => (key p q).trans (r1 p q).symm)))

/-- `alg.structures.eg-three-theorems`. On `A = ZMod 12` let `≡_d` be `diff d`.
First theorem: `a ↦ 3a` has the kernel `≡₄` and the image `{0, 3, 6, 9}`, and
`{a, a+4, a+8} ↦ 3a` is an isomorphism of `A/≡₄` onto it.
Second theorem: for the even hours `B` and `α = ≡₃` all classes meet `B`, so `B^α = A`; the classes
in `B` are `{0, 6}`, `{4, 10}`, `{2, 8}`, and `[b] ↦ [b]` is an isomorphism `B/α|_B ≅ A/α`.
Third theorem: `A/≡₄` has the classes of `0, 1, 2, 3`, the relation `≡₂` on them relates `[0]` with
`[2]` and `[1]` with `[3]`, and dividing by it gives `A/≡₂` with two classes. The congruences that
contain `≡₄` are `≡₄, ≡₂, ≡₁`; those of `ZMod 4` are equality, "the difference is even" and the full
relation; they correspond in this order. -/
theorem eg_three_theorems :
    -- the first theorem
    ((∀ a : ZMod 12, triple a = (3 * a : ZMod 12)) ∧
      (∀ a b : ZMod 12, (3 * a = 3 * b ↔ 4 ∣ a - b)) ∧ ker triple = diff (4 : ZMod 12) ∧
      triple.range.set = ({0, 3, 6, 9} : Set (ZMod 12)) ∧
      (∀ a : ZMod 12, cl (diff (4 : ZMod 12)) a = {a, a + 4, a + 8}) ∧
      ∃ F : Hom (diff (4 : ZMod 12)).quotient triple.range.alg, Function.Bijective F ∧
        ∀ a : ZMod 12, (F ((diff (4 : ZMod 12)).proj a)).1 = (3 * a : ZMod 12)) ∧
    -- the second theorem
    ((cl (diff (3 : ZMod 12)) 0 = {0, 3, 6, 9} ∧ cl (diff (3 : ZMod 12)) 1 = {1, 4, 7, 10} ∧
        cl (diff (3 : ZMod 12)) 2 = {2, 5, 8, 11}) ∧
      evens.set = ({0, 2, 4, 6, 8, 10} : Set (ZMod 12)) ∧
      (∀ a : ZMod 12, (cl (diff (3 : ZMod 12)) a ∩ evens.set).Nonempty) ∧
      (enlarge (diff (3 : ZMod 12)) evens).set = Set.univ ∧
      (cl (diff (3 : ZMod 12)) 0 ∩ evens.set = ({0, 6} : Set (ZMod 12)) ∧
        cl (diff (3 : ZMod 12)) 1 ∩ evens.set = ({4, 10} : Set (ZMod 12)) ∧
        cl (diff (3 : ZMod 12)) 2 ∩ evens.set = ({2, 8} : Set (ZMod 12))) ∧
      Nat.card (diff (3 : ZMod 12)).quotient = 3 ∧
      Nat.card (restrict (diff (3 : ZMod 12)) evens).quotient = 3 ∧
      ∃ F : Hom (restrict (diff (3 : ZMod 12)) evens).quotient (diff (3 : ZMod 12)).quotient,
        Function.Bijective F ∧ ∀ b : evens.alg,
          F ((restrict (diff (3 : ZMod 12)) evens).proj b) = (diff (3 : ZMod 12)).proj b.1) ∧
    -- the third theorem
    (Function.Bijective (fun i : Fin 4 => (diff (4 : ZMod 12)).proj ((i.1 : ℕ) : ZMod 12)) ∧
      (∀ i j : Fin 4, (overCong four_le_two).rel ((diff (4 : ZMod 12)).proj ((i.1 : ℕ) : ZMod 12))
        ((diff (4 : ZMod 12)).proj ((j.1 : ℕ) : ZMod 12)) ↔
          i = j ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)) ∧
      (cl (diff (2 : ZMod 12)) 0 = {0, 2, 4, 6, 8, 10} ∧
        cl (diff (2 : ZMod 12)) 1 = {1, 3, 5, 7, 9, 11}) ∧
      Nat.card (overCong four_le_two).quotient = 2 ∧ Nat.card (diff (2 : ZMod 12)).quotient = 2 ∧
      ∃ F : Hom (overCong four_le_two).quotient (diff (2 : ZMod 12)).quotient,
        Function.Bijective F ∧ ∀ a, F ((overCong four_le_two).proj ((diff (4 : ZMod 12)).proj a)) =
          (diff (2 : ZMod 12)).proj a) ∧
    -- the correspondence
    ({β | diff (4 : ZMod 12) ≤ β} = {diff (4 : ZMod 12), diff (2 : ZMod 12), diff (1 : ZMod 12)} ∧
      (diff (4 : ZMod 12) ≠ diff (2 : ZMod 12) ∧ diff (4 : ZMod 12) ≠ diff (1 : ZMod 12) ∧
        diff (2 : ZMod 12) ≠ diff (1 : ZMod 12)) ∧
      (∀ γ : Cong (abAlg (ZMod 4)),
        γ = eqCong _ ∨ γ = diff (2 : ZMod 4) ∨ γ = diff (1 : ZMod 4)) ∧
      (∀ a b : ZMod 4, (diff (1 : ZMod 4)).rel a b) ∧
      ∃ E : Hom (diff (4 : ZMod 12)).quotient (abAlg (ZMod 4)), Function.Bijective E ∧
        (∀ p q, (overCong (cong_le_refl (diff (4 : ZMod 12)))).rel p q ↔ E p = E q) ∧
        (∀ p q, (overCong four_le_two).rel p q ↔ (diff (2 : ZMod 4)).rel (E p) (E q)) ∧
        ∀ p q, (overCong (le_one (diff (4 : ZMod 12)))).rel p q) := by
  obtain ⟨F, bF, eF⟩ := iso_range triple_ker
  obtain ⟨S, bS, eS⟩ := second_full _ _ enlarge_evens
  obtain ⟨T, bT, eT⟩ := two_steps four_le_two
  obtain ⟨E, bE, eE⟩ := quotient_iso _ four_ker
  have c2 := card_quotient _ two_ker
  have c3 := card_quotient _ three_ker
  refine ⟨⟨fun _ => rfl, fun a b => ?_, triple_ker.symm, ?_, fun a => ?_, F, bF, eF⟩,
    ⟨classes_three, rfl, fun a => ?_, enlarge_evens, small_heaps, c3,
      (Nat.card_congr (Equiv.ofBijective S bS)).trans c3, S, bS, eS⟩,
    ⟨?_, fun i j => ?_, ⟨?_, ?_⟩, (Nat.card_congr (Equiv.ofBijective T bT)).trans c2, c2, T, bT, eT⟩,
    ?_, ⟨?_, ?_, ?_⟩, fun γ => diff_zero (n := 4) ▸ congruences_four γ, diff_one, E, bE, ?_,
    (over_read eE).2.1, fun p q => ((over_read eE).2.2 p q).mpr (diff_one _ _)⟩
  · change _ ↔ ∃ c, a - b = 4 * c
    revert a b; decide
  · refine Set.ext fun y => ?_
    exact (by decide : ∀ y : ZMod 12, (∃ a, 3 * a = y) ↔ y = 0 ∨ y = 3 ∨ y = 6 ∨ y = 9) y
  · ext b
    change (∃ c, a - b = 4 * c) ↔ b = a ∨ b = a + 4 ∨ b = a + 8
    revert a b; decide
  · obtain ⟨b, hb, h⟩ : a ∈ (enlarge (diff (3 : ZMod 12)) evens).set := enlarge_evens ▸ Set.mem_univ a
    exact ⟨b, h, hb⟩
  · refine (Function.Bijective.of_comp_iff' bE _).mp ?_
    have : (E ∘ fun i : Fin 4 => (diff (4 : ZMod 12)).proj ((i.1 : ℕ) : ZMod 12)) =
        fun i : Fin 4 => ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) ((i.1 : ℕ) : ZMod 12) :=
      funext fun i => eE _
    rw [this]
    exact (by decide : Function.Bijective fun i : Fin 4 =>
      ZMod.castHom (show 4 ∣ 12 by decide) (ZMod 4) ((i.1 : ℕ) : ZMod 12))
  · refine (over_rel four_le_two _ _).trans ?_
    change (∃ c : ZMod 12, ((i.1 : ℕ) : ZMod 12) - ((j.1 : ℕ) : ZMod 12) = 2 * c) ↔ _
    revert i j; decide
  · ext b
    change (∃ c : ZMod 12, 0 - b = 2 * c) ↔ b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10
    revert b; decide
  · ext b
    change (∃ c : ZMod 12, 1 - b = 2 * c) ↔ b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7 ∨ b = 9 ∨ b = 11
    revert b; decide
  · ext β
    refine ⟨above_four β, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact cong_le_refl _
    · exact four_le_two
    · exact le_one _
  · intro e
    have h : (diff (2 : ZMod 12)).rel (2 : ZMod 12) (0 : ZMod 12) := ⟨1, by decide⟩
    rw [← e] at h
    exact (by decide : ¬ ∃ c : ZMod 12, 2 - 0 = 4 * c) h
  · intro e
    have h := diff_one (n := 12) 1 0
    rw [← e] at h
    exact (by decide : ¬ ∃ c : ZMod 12, 1 - 0 = 4 * c) h
  · intro e
    have h := diff_one (n := 12) 1 0
    rw [← e] at h
    exact (by decide : ¬ ∃ c : ZMod 12, 1 - 0 = 2 * c) h
  · intro p q
    rw [(over_read eE).1 p q, diff_zero]
    exact Iff.rfl

end Arche.Lessons.First.W2Structures.Clock
