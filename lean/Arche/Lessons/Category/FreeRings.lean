import Arche.Lessons.Category.MonoidColimits
import Arche.Lessons.Rings.ForcedMaps
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
The free ring on a set, and coequalisers and coproducts of rings (issue 516). In Lean, `f ≫ g` is the
prose `g ∘ f`. The free ring is the set of finitely supported functions on words, with the product given
by cuts. Mathlib's free algebras, monoid algebras, ring quotients by relations and limits of rings are
not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FreeRings

open CategoryTheory Arche.Lessons.Category.Universal
open MonoidColimits (value value_append)
open scoped Polynomial

universe u v w s

/-! ### cat.cocomplete.free-ring -/

/-- Functions on words that are zero at all but finitely many words. -/
def FreeRing (X : Type u) : Type u := List X →₀ ℤ

/-- Addition word by word. -/
noncomputable instance (X : Type u) : AddCommGroup (FreeRing X) :=
  inferInstanceAs (AddCommGroup (List X →₀ ℤ))

section Construction
variable {X : Type u}

/-- The value of an element at a word. -/
def at' (c : FreeRing X) (w : List X) : ℤ := Finsupp.toFun c w

theorem ext_at {c d : FreeRing X} (h : ∀ w, at' c w = at' d w) : c = d := Finsupp.ext h

theorem at_add (c d : FreeRing X) (w : List X) : at' (c + d) w = at' c w + at' d w := rfl

/-- The sum over the ways to cut `w` into a first and a second part. -/
def cuts (c d : FreeRing X) (w : List X) : ℤ :=
  ∑ i ∈ Finset.range (w.length + 1), at' c (w.take i) * at' d (w.drop i)

/-- cat.cocomplete.free-ring.proof step 1 (product). The product is zero at all but finitely many words. -/
theorem finiteCuts (c d : FreeRing X) : (Function.support (cuts c d)).Finite := by
  classical
  have hc : (Function.support (at' c)).Finite :=
    (Finset.finite_toSet (Finsupp.support (c : List X →₀ ℤ))).subset fun _ h => Finsupp.mem_support_iff.mpr h
  have hd : (Function.support (at' d)).Finite :=
    (Finset.finite_toSet (Finsupp.support (d : List X →₀ ℤ))).subset fun _ h => Finsupp.mem_support_iff.mpr h
  refine ((hc.prod hd).image fun p : List X × List X => p.1 ++ p.2).subset fun w hw => ?_
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact ⟨(w.take i, w.drop i), ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩, List.take_append_drop i w⟩

noncomputable instance : Mul (FreeRing X) :=
  ⟨fun c d => (Finsupp.ofSupportFinite (cuts c d) (finiteCuts c d) : List X →₀ ℤ)⟩

theorem at_mul (c d : FreeRing X) (w : List X) : at' (c * d) w = cuts c d w := rfl

/-- The function that is 1 at `w` and 0 elsewhere. -/
noncomputable def word (w : List X) : FreeRing X := (Finsupp.single w 1 : List X →₀ ℤ)

open Classical in
theorem at_word (a w : List X) : at' (word a) w = if a = w then 1 else 0 :=
  (Finsupp.single_apply (M := ℤ) (α := List X)).trans (by by_cases h : a = w <;> simp [h, eq_comm])

noncomputable instance : One (FreeRing X) := ⟨word []⟩

theorem left_add (c c' d : FreeRing X) : (c + c') * d = c * d + c' * d := ext_at fun w => by
  rw [at_add, at_mul, at_mul, at_mul, cuts, cuts, cuts, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [at_add, add_mul]

theorem right_add (c d d' : FreeRing X) : c * (d + d') = c * d + c * d' := ext_at fun w => by
  rw [at_add, at_mul, at_mul, at_mul, cuts, cuts, cuts, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [at_add, mul_add]

/-- cat.cocomplete.free-ring.proof step 2 (words). Words are multiplied by concatenation. -/
theorem word_mul (a b : List X) : word a * word b = word (a ++ b) := ext_at fun w => by
  classical
  rw [at_mul, cuts, at_word]
  -- A cut with first part `a` is the cut at the length of `a`.
  have first (i : ℕ) (h : a = w.take i) (hi : i ≤ w.length) : i = a.length := by
    rw [h, List.length_take, min_eq_left hi]
  by_cases h : a ++ b = w
  · subst h
    rw [ite_eq_left rfl, Finset.sum_eq_single a.length, at_word, at_word, List.take_left, List.drop_left,
      ite_eq_left rfl, ite_eq_left rfl, one_mul]
    · intro i hi ne
      rw [at_word, ite_eq_right, zero_mul]
      exact fun eq => ne (first i eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    · intro no
      exact absurd (Finset.mem_range.mpr (by rw [List.length_append]; omega)) no
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [at_word, at_word]
    by_cases ha : a = w.take i
    · have hb : b ≠ w.drop i := by
        rintro rfl
        exact h (by rw [ha, List.take_append_drop])
      rw [ite_eq_right hb, mul_zero]
    · rw [ite_eq_right ha, zero_mul]

/-- The finitely many words at which an element is not zero. -/
def support (c : FreeRing X) : Finset (List X) := Finsupp.support (c : List X →₀ ℤ)

theorem mem_support (c : FreeRing X) (w : List X) : w ∈ support c ↔ at' c w ≠ 0 :=
  Finsupp.mem_support_iff (f := (c : List X →₀ ℤ))

/-- cat.cocomplete.free-ring.proof step 2 (words). Every element is the finite sum of the `c(w) w`. -/
theorem sum_words (c : FreeRing X) : c = ∑ w ∈ support c, at' c w • word w := by
  have each (w : List X) (n : ℤ) : (Finsupp.single w n : List X →₀ ℤ) = n • Finsupp.single w 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have parts : c = ∑ w ∈ support c, (Finsupp.single w (at' c w) : List X →₀ ℤ) :=
    (Finsupp.sum_single (c : List X →₀ ℤ)).symm
  exact parts.trans (Finset.sum_congr rfl fun w _ => each w _)

/-- Two additive functions that agree on words agree everywhere. -/
theorem additive_ext {B : Type v} [AddCommGroup B] {f g : FreeRing X →+ B}
    (h : ∀ w, f (word w) = g (word w)) : f = g := by
  ext c
  rw [sum_words c, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [map_zsmul, map_zsmul, h]

/-- Multiplication by a fixed element, on the right and on the left. -/
noncomputable def byRight (d : FreeRing X) : FreeRing X →+ FreeRing X :=
  AddMonoidHom.mk' (· * d) fun c c' => left_add c c' d

noncomputable def byLeft (c : FreeRing X) : FreeRing X →+ FreeRing X :=
  AddMonoidHom.mk' (c * ·) (right_add c)

/-- cat.cocomplete.free-ring.proof step 3 (laws). The laws hold for words, and both sides are additive in
every entry. -/
theorem assoc (a b c : FreeRing X) : a * b * c = a * (b * c) := by
  have three (a b c : List X) : word a * word b * word c = word a * (word b * word c) := by
    rw [word_mul, word_mul, word_mul, word_mul, List.append_assoc]
  have two (a b : List X) (c : FreeRing X) : word a * word b * c = word a * (word b * c) :=
    DFunLike.congr_fun (additive_ext (f := byLeft (word a * word b))
      (g := (byLeft (word a)).comp (byLeft (word b))) (three a b)) c
  have one (a : List X) (b c : FreeRing X) : word a * b * c = word a * (b * c) :=
    DFunLike.congr_fun (additive_ext (f := (byRight c).comp (byLeft (word a)))
      (g := (byLeft (word a)).comp (byRight c)) fun b => two a b c) b
  exact DFunLike.congr_fun (additive_ext (f := (byRight c).comp (byRight b))
    (g := byRight (b * c)) fun a => one a b c) a

theorem identity (a : FreeRing X) : 1 * a = a ∧ a * 1 = a :=
  ⟨DFunLike.congr_fun (additive_ext (f := byLeft 1) (g := .id _) fun a => word_mul [] a) a,
    DFunLike.congr_fun (additive_ext (f := byRight 1) (g := .id _) fun a =>
      (word_mul a []).trans (congrArg word (List.append_nil a))) a⟩

noncomputable instance : Ring (FreeRing X) :=
  { (inferInstance : AddCommGroup (FreeRing X)) with
    mul := (· * ·)
    one := 1
    left_distrib := right_add
    right_distrib := left_add
    zero_mul := fun a => map_zero (byRight a)
    mul_zero := fun a => map_zero (byLeft a)
    mul_assoc := assoc
    one_mul := fun a => (identity a).1
    mul_one := fun a => (identity a).2 }

/-- A letter as an element of the ring. -/
noncomputable def gen (x : X) : FreeRing X := word [x]

/-- cat.cocomplete.free-ring.proof step 4 (unique). A homomorphism is determined by the letters. -/
theorem hom_ext {R : Type v} [Ring R] {f g : FreeRing X →+* R} (h : ∀ x, f (gen x) = g (gen x)) :
    f = g := by
  have words (w : List X) : f (word w) = g (word w) := by
    induction w with
    | nil => exact (map_one f).trans (map_one g).symm
    | cons x w ih =>
      have split : word (x :: w) = gen x * word w := (word_mul [x] w).symm
      rw [split, map_mul, map_mul, h, ih]
  exact RingHom.ext fun c =>
    DFunLike.congr_fun (additive_ext (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) words) c

section Values
variable {R : Type v} [Ring R] (φ : X → R)

/-- The formula `h(c) = Σ c(w) h(w)`. -/
noncomputable def sumValue : FreeRing X →+ R where
  toFun c := Finsupp.sum (c : List X →₀ ℤ) fun w n => n • value φ w
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) fun _ _ _ => add_smul _ _ _

theorem sumValue_formula (c : FreeRing X) :
    sumValue φ c = ∑ w ∈ support c, at' c w • value φ w := rfl

theorem sumValue_word (w : List X) : sumValue φ (word w) = value φ w :=
  (Finsupp.sum_single_index (h := fun w (n : ℤ) => n • value φ w) (zero_smul ℤ (value φ w))).trans
    (one_smul ℤ (value φ w))

/-- cat.cocomplete.free-ring.proof step 5 (exists). -/
theorem sumValue_mul (c d : FreeRing X) : sumValue φ (c * d) = sumValue φ c * sumValue φ d := by
  have words (a b : List X) : sumValue φ (word a * word b) = sumValue φ (word a) * sumValue φ (word b) := by
    rw [word_mul, sumValue_word, sumValue_word, sumValue_word, value_append]
  -- Both sides are additive in `d`, and then in `c`.
  have right (a : List X) (d : FreeRing X) : sumValue φ (word a * d) = sumValue φ (word a) * sumValue φ d :=
    DFunLike.congr_fun (additive_ext (f := (sumValue φ).comp (byLeft (word a)))
      (g := (AddMonoidHom.mulLeft (sumValue φ (word a))).comp (sumValue φ)) (words a)) d
  exact DFunLike.congr_fun (additive_ext (f := (sumValue φ).comp (byRight d))
    (g := (AddMonoidHom.mulRight (sumValue φ d)).comp (sumValue φ)) fun a => right a d) c

theorem universal : ∃! h : FreeRing X →+* R, ∀ x, h (gen x) = φ x := by
  let h : FreeRing X →+* R :=
    { sumValue φ with
      map_one' := sumValue_word φ []
      map_mul' := sumValue_mul φ }
  have letters (x : X) : h (gen x) = φ x := (sumValue_word φ [x]).trans (mul_one _)
  exact ⟨h, letters, fun h' hh' => hom_ext fun x => (hh' x).trans (letters x).symm⟩

end Values

/-- With one letter the free ring is the polynomial ring, and without letters it is `ℤ`. -/
theorem smallCases :
    (∀ [Unique X], ∃ e : FreeRing X ≃+* ℤ[X], ∀ x, e (gen x) = Polynomial.X) ∧
    (IsEmpty X → Nonempty (FreeRing X ≃+* ℤ)) := by
  constructor
  · intro _
    obtain ⟨f, hf, _⟩ := universal fun _ : X => (Polynomial.X : ℤ[X])
    let g : ℤ[X] →+* FreeRing X := Polynomial.eval₂RingHom' (Int.castRingHom _) (gen default)
      fun n => Int.cast_commute n _
    have hg : g Polynomial.X = gen default := Polynomial.eval₂_X _ _
    refine ⟨RingEquiv.ofRingHom f g (Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_)
      (hom_ext fun x => ?_), hf⟩
    · change f (g _) = _
      rw [hg, hf]
      rfl
    · obtain rfl := Unique.eq_default x
      change g (f _) = _
      rw [hf, hg]
      rfl
  · intro _
    obtain ⟨f, _, _⟩ := universal fun x : X => (isEmptyElim x : ℤ)
    exact ⟨RingEquiv.ofRingHom f (Int.castRingHom _) (RingHom.ext_int _ _)
      (hom_ext fun x => isEmptyElim x)⟩

/-- Different words are different elements. -/
theorem word_injective : Function.Injective (word : List X → FreeRing X) := by
  classical
  intro a b h
  have := congrArg (fun c => at' c b) h
  simp only [at_word, ite_true] at this
  by_contra ne
  rw [ite_eq_right ne] at this
  exact zero_ne_one this

end Construction

/-- cat.cocomplete.free-ring.proof, clauses 1 and 2 and the remarks. Test rings lie in any universe. -/
theorem freeRing :
    (∀ {X : Type u},
      (∀ (c d : FreeRing X) w, at' (c * d) w =
        ∑ i ∈ Finset.range (w.length + 1), at' c (w.take i) * at' d (w.drop i)) ∧
      (∀ (c : FreeRing X) (w : List X), w ∈ support c ↔ at' c w ≠ 0) ∧
      (∀ a w : List X, at' (word a) a = 1 ∧ (a ≠ w → at' (word a) w = 0)) ∧
      (∀ a b : List X, word a * word b = word (a ++ b)) ∧ (1 : FreeRing X) = word [] ∧
      ∀ c : FreeRing X, c = ∑ w ∈ support c, at' c w • word w) ∧
    (∀ {X : Type u} {R : Type v} [Ring R] (φ : X → R),
      ∃! h : FreeRing X →+* R, ∀ x, h (gen x) = φ x) ∧
    (∀ {X : Type u} (x y : X), x ≠ y → gen x * gen y ≠ gen y * gen x) ∧
    (∀ {X : Type u} [Unique X], ∃ e : FreeRing X ≃+* ℤ[X], ∀ x, e (gen x) = Polynomial.X) ∧
    ∀ {X : Type u}, IsEmpty X → Nonempty (FreeRing X ≃+* ℤ) := by
  refine ⟨⟨fun _ _ _ => rfl, mem_support, fun a w => ⟨?_, fun h => ?_⟩, word_mul, rfl, sum_words⟩,
    universal, fun x y ne h => ?_, smallCases.1, smallCases.2⟩
  · rw [at_word, ite_eq_left rfl]
  · rw [at_word, ite_eq_right h]
  · rw [gen, gen, word_mul, word_mul] at h
    exact ne (List.cons.inj (word_injective h)).1

/-! ### cat.cocomplete.rings -/

section Forcing
variable {S : Type u} [Ring S]

/-- The intersection of the two-sided ideals that contain `A`. -/
def ideal (A : Set S) : Ideal S := sInf {I | I.IsTwoSided ∧ A ⊆ I}

instance (A : Set S) : (ideal A).IsTwoSided where
  mul_mem_of_left b h := by
    rw [ideal, Submodule.mem_sInf] at h ⊢
    exact fun I hI => hI.1.mul_mem_of_left b (h I hI)

theorem ideal_contains (A : Set S) : A ⊆ ideal A := fun a ha => by
  rw [SetLike.mem_coe, ideal, Submodule.mem_sInf]
  exact fun I hI => hI.2 ha

theorem ideal_least {A : Set S} {I : Ideal S} (hI : I.IsTwoSided) (h : A ⊆ I) : ideal A ≤ I :=
  sInf_le ⟨hI, h⟩

/-- The projection onto the quotient by the ideal that `A` generates. -/
abbrev onto (A : Set S) : S →+* S ⧸ ideal A := Ideal.Quotient.mk (ideal A)

theorem onto_zero {A : Set S} {a : S} (ha : a ∈ A) : onto A a = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (ideal_contains A ha)

/-- cat.cocomplete.rings.proof step 1 (force), for a test ring in any universe. -/
theorem force (A : Set S) {T : Type v} [Ring T] (k : S →+* T) :
    ((∀ a ∈ A, k a = 0) ↔ ∃ u : S ⧸ ideal A →+* T, u.comp (onto A) = k) ∧
    ∀ u u' : S ⧸ ideal A →+* T, u.comp (onto A) = u'.comp (onto A) → u = u' := by
  refine ⟨⟨fun h => ?_, ?_⟩, fun u u' h => RingHom.ext fun c => ?_⟩
  · -- The kernel is a two-sided ideal that contains `A`.
    have inside : ideal A ≤ RingHom.ker k := ideal_least inferInstance fun a ha => h a ha
    obtain ⟨u, hu, _⟩ := (ForcedMaps.descent (ideal A) k).mpr inside
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩ a ha
    rw [RingHom.comp_apply, onto_zero ha, map_zero]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact DFunLike.congr_fun h a

end Forcing

section Coequalise
variable {R : Type v} {S : Type u} [Ring R] [Ring S] (f g : R →+* S)

/-- The elements `f r - g r`. -/
def differences : Set S := Set.range fun r => f r - g r

/-- cat.cocomplete.rings.proof step 2 (coequaliser), clause 1, for rings in any universes. -/
theorem coequalise :
    (onto (differences f g)).comp f = (onto (differences f g)).comp g ∧
    ∀ {T : Type w} [Ring T] (k : S →+* T), k.comp f = k.comp g →
      ∃! u : S ⧸ ideal (differences f g) →+* T, u.comp (onto _) = k := by
  constructor
  · refine RingHom.ext fun r => sub_eq_zero.mp ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    exact onto_zero ⟨r, rfl⟩
  · intro T _ k h
    have zero : ∀ a ∈ differences f g, k a = 0 := by
      rintro _ ⟨r, rfl⟩
      exact (map_sub k _ _).trans (sub_eq_zero.mpr (DFunLike.congr_fun h r))
    obtain ⟨u, hu⟩ := (force _ k).1.mp zero
    exact ⟨u, hu, fun u' hu' => (force _ k).2 u' u (hu'.trans hu.symm)⟩

end Coequalise

theorem ringCoequaliser {A B : RingCat.{u}} (f g : A ⟶ B) :
    Coequaliser (Q := RingCat.of (B ⧸ ideal (differences f.hom g.hom))) f g
      (RingCat.ofHom (onto (differences f.hom g.hom))) := by
  refine ⟨RingCat.hom_ext (coequalise.{u, u, u} f.hom g.hom).1, fun S k h => ?_⟩
  obtain ⟨u, hu, only⟩ := (coequalise f.hom g.hom).2 k.hom (congrArg RingCat.Hom.hom h)
  exact ⟨RingCat.ofHom u, RingCat.hom_ext hu, fun u' hu' =>
    RingCat.hom_ext (only u'.hom (congrArg RingCat.Hom.hom hu'))⟩

theorem commRingCoequaliser {A B : CommRingCat.{u}} (f g : A ⟶ B) :
    Coequaliser (Q := CommRingCat.of (B ⧸ ideal (differences f.hom g.hom))) f g
      (CommRingCat.ofHom (onto (differences f.hom g.hom))) := by
  refine ⟨CommRingCat.hom_ext (coequalise.{u, u, u} f.hom g.hom).1, fun S k h => ?_⟩
  obtain ⟨u, hu, only⟩ := (coequalise f.hom g.hom).2 k.hom (congrArg CommRingCat.Hom.hom h)
  exact ⟨CommRingCat.ofHom u, CommRingCat.hom_ext hu, fun u' hu' =>
    CommRingCat.hom_ext (only u'.hom (congrArg CommRingCat.Hom.hom hu'))⟩

section Coproduct
variable {J : Type w} (R : J → Type v) [∀ j, Ring (R j)]

/-- The three kinds of generators of the ideal `K`. -/
inductive Generators : FreeRing (Σ j, R j) → Prop
  | sum (j : J) (r s : R j) : Generators (gen ⟨j, r⟩ + gen ⟨j, s⟩ - gen ⟨j, r + s⟩)
  | product (j : J) (r s : R j) : Generators (gen ⟨j, r⟩ * gen ⟨j, s⟩ - gen ⟨j, r * s⟩)
  | unit (j : J) : Generators (gen ⟨j, 1⟩ - 1)

/-- The coproduct: the free ring modulo the ideal `K`. -/
abbrev Sum : Type (max w v) := FreeRing (Σ j, R j) ⧸ ideal (Set.ofPred (Generators R))

/-- cat.cocomplete.rings.proof step 3 (injections). -/
noncomputable def into (j : J) : R j →+* Sum R :=
  RingHom.mk' ⟨⟨fun r => onto (Set.ofPred (Generators R)) (gen ⟨j, r⟩),
    sub_eq_zero.mp ((map_sub _ _ _).symm.trans (onto_zero (Generators.unit j)))⟩,
    fun r s => by
      have zero := onto_zero (A := Set.ofPred (Generators R)) (Generators.product j r s)
      rw [map_sub, map_mul] at zero
      exact (sub_eq_zero.mp zero).symm⟩
    fun r s => by
      have zero := onto_zero (A := Set.ofPred (Generators R)) (Generators.sum j r s)
      rw [map_sub, map_add] at zero
      exact (sub_eq_zero.mp zero).symm

/-- cat.cocomplete.rings.proof step 4 (coproduct), clause 2, for rings in any universes. -/
theorem copairing {T : Type s} [Ring T] (a : ∀ j, R j →+* T) :
    ∃! u : Sum R →+* T, ∀ j, u.comp (into R j) = a j := by
  obtain ⟨h, hh, _⟩ := universal fun p : Σ j, R j => a p.1 p.2
  have at_gen (j : J) (r : R j) : h (gen ⟨j, r⟩) = a j r := hh ⟨j, r⟩
  -- The decisive step. The generators go to zero.
  have zero : ∀ c ∈ Set.ofPred (Generators R), h c = 0 := by
    rintro _ (⟨j, r, s⟩ | ⟨j, r, s⟩ | ⟨j⟩)
    · rw [map_sub, map_add, at_gen, at_gen, at_gen, map_add, sub_self]
    · rw [map_sub, map_mul, at_gen, at_gen, at_gen, map_mul, sub_self]
    · rw [map_sub, at_gen, map_one, map_one, sub_self]
  obtain ⟨u, hu⟩ := (force _ h).1.mp zero
  refine ⟨u, fun j => RingHom.ext fun r => (DFunLike.congr_fun hu _).trans (at_gen j r),
    fun u' hu' => (force _ h).2 u' u ?_⟩
  refine (hom_ext fun p => ?_).trans hu.symm
  exact (DFunLike.congr_fun (hu' p.1) p.2).trans (at_gen p.1 p.2).symm

end Coproduct

theorem ringCoproduct {J : Type u} (R : J → RingCat.{u}) :
    FamilyCoproduct (P := RingCat.of (Sum fun j => R j)) (X := R)
      (fun j => RingCat.ofHom (into (fun j => R j) j)) := by
  intro S a
  obtain ⟨u, hu, only⟩ := copairing (fun j => R j) fun j => (a j).hom
  exact ⟨RingCat.ofHom u, fun j => RingCat.hom_ext (hu j), fun u' hu' =>
    RingCat.hom_ext (only u'.hom fun j => congrArg RingCat.Hom.hom (hu' j))⟩

section Commutative

/-- The elements `ab - ba`. -/
def commutators (P : Type u) [Ring P] : Set P := {c | ∃ a b, c = a * b - b * a}

/-- The quotient by the commutators is commutative. -/
@[reducible] def commQuotient (P : Type u) [Ring P] : CommRing (P ⧸ ideal (commutators P)) :=
  { (inferInstance : Ring (P ⧸ ideal (commutators P))) with
    mul_comm := fun x y => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      have zero := onto_zero (A := commutators P) ⟨a, b, rfl⟩
      rw [map_sub, map_mul, map_mul] at zero
      exact sub_eq_zero.mp zero }

variable {J : Type w} (R : J → Type v) [∀ j, Ring (R j)]

/-- The coproduct among commutative rings. -/
abbrev CommSum : Type (max w v) := Sum R ⧸ ideal (commutators (Sum R))

noncomputable def commInto (j : J) : R j →+* CommSum R := (onto (commutators (Sum R))).comp (into R j)

/-- cat.cocomplete.rings.proof step 5 (commutative). The test ring is commutative. -/
theorem commCopairing {T : Type s} [CommRing T] (a : ∀ j, R j →+* T) :
    ∃! u : CommSum R →+* T, ∀ j, u.comp (commInto R j) = a j := by
  obtain ⟨u, hu, only⟩ := copairing R a
  have zero : ∀ c ∈ commutators (Sum R), u c = 0 := by
    rintro _ ⟨a, b, rfl⟩
    rw [map_sub, map_mul, map_mul, mul_comm, sub_self]
  obtain ⟨z, hz⟩ := (force _ u).1.mp zero
  refine ⟨z, fun j => (congrArg (fun m : Sum R →+* T => m.comp (into R j)) hz).trans (hu j),
    fun z' hz' => (force _ u).2 z' z ?_⟩
  exact (only (z'.comp (onto _)) hz').trans hz.symm

end Commutative

theorem commRingCoproduct {J : Type u} (R : J → CommRingCat.{u}) :
    letI := commQuotient (Sum fun j => R j)
    FamilyCoproduct (P := CommRingCat.of (CommSum fun j => R j)) (X := R)
      (fun j => CommRingCat.ofHom (commInto (fun j => R j) j)) := by
  intro S a
  obtain ⟨u, hu, only⟩ := commCopairing (fun j => R j) fun j => (a j).hom
  let _ := commQuotient (Sum fun j => R j)
  exact ⟨CommRingCat.ofHom u, fun j => CommRingCat.hom_ext (hu j), fun u' hu' =>
    CommRingCat.hom_ext (only u'.hom fun j => congrArg CommRingCat.Hom.hom (hu' j))⟩

/-- The two matrices. -/
def matrixA : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 0, 0]
def matrixB : Matrix (Fin 2) (Fin 2) ℤ := !![0, 0; 1, 0]

/-- cat.cocomplete.rings.proof step 6 (matrices), clause 4. -/
theorem notCommutative :
    matrixA * matrixB = !![1, 0; 0, 0] ∧ matrixB * matrixA = !![0, 0; 0, 1] ∧
    into (fun _ : Bool => ℤ[X]) true Polynomial.X * into (fun _ : Bool => ℤ[X]) false Polynomial.X ≠
      into (fun _ : Bool => ℤ[X]) false Polynomial.X *
        into (fun _ : Bool => ℤ[X]) true Polynomial.X := by
  have ab : matrixA * matrixB = !![1, 0; 0, 0] := by decide
  have ba : matrixB * matrixA = !![0, 0; 0, 1] := by decide
  refine ⟨ab, ba, fun h => ?_⟩
  -- A polynomial has a value at a matrix.
  let at_matrix (m : Matrix (Fin 2) (Fin 2) ℤ) : ℤ[X] →+* Matrix (Fin 2) (Fin 2) ℤ :=
    Polynomial.eval₂RingHom' (Int.castRingHom _) m fun n => Int.cast_commute n m
  have at_x (m) : at_matrix m Polynomial.X = m := Polynomial.eval₂_X _ _
  obtain ⟨u, hu, _⟩ := copairing (fun _ : Bool => ℤ[X]) fun j => at_matrix (cond j matrixA matrixB)
  have values (j : Bool) : u (into (fun _ : Bool => ℤ[X]) j Polynomial.X) = cond j matrixA matrixB :=
    (DFunLike.congr_fun (hu j) Polynomial.X).trans (at_x _)
  have same := congrArg u h
  rw [map_mul, map_mul, values, values] at same
  exact absurd ((ab.symm.trans same).trans ba) (by decide)

/-- cat.cocomplete.rings, the example. The coproduct of `ℤ/2` and `ℤ/3` has only one element. -/
theorem oneElement : Subsingleton (Sum fun j : Bool => ZMod (cond j 2 3)) := by
  let i (j : Bool) := into (fun j : Bool => ZMod (cond j 2 3)) j
  have two : (2 : Sum fun j : Bool => ZMod (cond j 2 3)) = 0 := by
    have : (2 : ZMod 2) = 0 := by decide
    calc
      2 = i true 2 := (map_ofNat (i true) 2).symm
      _ = i true 0 := congrArg (i true) this
      _ = 0 := map_zero _
  have three : (3 : Sum fun j : Bool => ZMod (cond j 2 3)) = 0 := by
    have : (3 : ZMod 3) = 0 := by decide
    calc
      3 = i false 3 := (map_ofNat (i false) 3).symm
      _ = i false 0 := congrArg (i false) this
      _ = 0 := map_zero _
  have one : (1 : Sum fun j : Bool => ZMod (cond j 2 3)) = 0 := by
    calc
      (1 : Sum fun j : Bool => ZMod (cond j 2 3)) = 3 - 2 := by norm_num
      _ = 0 := by rw [two, three, sub_zero]
  exact subsingleton_of_zero_eq_one one.symm

/-- cat.cocomplete.rings.proof, clauses 1 to 4 and the example. -/
theorem rings :
    (∀ {S : Type u} [Ring S] (A : Set S), (ideal A).IsTwoSided ∧ A ⊆ ideal A ∧
      ∀ I : Ideal S, I.IsTwoSided → A ⊆ I → ideal A ≤ I) ∧
    ((∀ {R : Type v} {S : Type u} [Ring R] [Ring S] (f g : R →+* S),
        (onto (differences f g)).comp f = (onto (differences f g)).comp g ∧
        ∀ {T : Type w} [Ring T] (k : S →+* T), k.comp f = k.comp g →
          ∃! u : S ⧸ ideal (differences f g) →+* T, u.comp (onto _) = k) ∧
      ∀ {A B : RingCat.{u}} (f g : A ⟶ B),
        Coequaliser (Q := RingCat.of (B ⧸ ideal (differences f.hom g.hom))) f g
          (RingCat.ofHom (onto (differences f.hom g.hom)))) ∧
    ((∀ {J : Type w} (R : J → Type v) [∀ j, Ring (R j)] {T : Type s} [Ring T] (a : ∀ j, R j →+* T),
        ∃! u : Sum R →+* T, ∀ j, u.comp (into R j) = a j) ∧
      ∀ {J : Type u} (R : J → RingCat.{u}), FamilyCoproduct (P := RingCat.of (Sum fun j => R j)) (X := R)
        (fun j => RingCat.ofHom (into (fun j => R j) j))) ∧
    ((∀ {A B : CommRingCat.{u}} (f g : A ⟶ B),
        Coequaliser (Q := CommRingCat.of (B ⧸ ideal (differences f.hom g.hom))) f g
          (CommRingCat.ofHom (onto (differences f.hom g.hom)))) ∧
      (∀ {J : Type w} (R : J → Type v) [∀ j, Ring (R j)] {T : Type s} [CommRing T]
        (a : ∀ j, R j →+* T), ∃! u : CommSum R →+* T, ∀ j, u.comp (commInto R j) = a j) ∧
      ∀ {J : Type u} (R : J → CommRingCat.{u}),
        letI := commQuotient (Sum fun j => R j)
        FamilyCoproduct (P := CommRingCat.of (CommSum fun j => R j)) (X := R)
          (fun j => CommRingCat.ofHom (commInto (fun j => R j) j))) ∧
    (into (fun _ : Bool => ℤ[X]) true Polynomial.X * into (fun _ : Bool => ℤ[X]) false Polynomial.X ≠
      into (fun _ : Bool => ℤ[X]) false Polynomial.X *
        into (fun _ : Bool => ℤ[X]) true Polynomial.X) ∧
    Subsingleton (Sum fun j : Bool => ZMod (cond j 2 3)) :=
  ⟨fun A => ⟨inferInstance, ideal_contains A, fun _ hI h => ideal_least hI h⟩,
    ⟨fun f g => coequalise f g, ringCoequaliser⟩, ⟨fun R _ => copairing R, ringCoproduct⟩,
    ⟨commRingCoequaliser, fun R _ => commCopairing R, commRingCoproduct⟩, notCommutative.2.2, oneElement⟩

end Arche.Lessons.Category.FreeRings
