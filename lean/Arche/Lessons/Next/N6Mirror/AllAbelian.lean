import Arche.Lessons.First.W3Natural.Equivalences
import Arche.Lessons.Category.FormalDuality
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
The category of all abelian groups is not equivalent to its opposite: the inclusion of an infinite
sum in the product is monic, and its mirror image would be such an inclusion too, and epic.
In Lean `f ≫ g` is the prose `g ∘ f`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N6Mirror.AllAbelian

open CategoryTheory Opposite
open Arche.Lessons.First.W3Natural.Equivalences (Initial Terminal)

universe u v w

/-! ### Sums and products of countably many copies, and what a mirror equivalence does to them -/

section Families

variable {C : Type w} [Category.{v} C]

/-- `S` with the arrows `i n` is a sum of copies of `B`. -/
def IsSum {B S : C} (i : ℕ → (B ⟶ S)) : Prop :=
  ∀ (X : C) (f : ℕ → (B ⟶ X)), ∃! g : S ⟶ X, ∀ n, i n ≫ g = f n

/-- `P` with the arrows `p n` is a product of copies of `B`. -/
def IsProd {B P : C} (p : ℕ → (P ⟶ B)) : Prop :=
  ∀ (X : C) (f : ℕ → (X ⟶ B)), ∃! g : X ⟶ P, ∀ n, g ≫ p n = f n

variable (D : Cᵒᵖ ⥤ C) [D.IsEquivalence]

/-- An arrow between images is the image of an arrow in the other direction. -/
theorem exists_map {A B : C} (g : D.obj (op A) ⟶ D.obj (op B)) :
    ∃ f : B ⟶ A, D.map f.op = g := by
  obtain ⟨f, hf⟩ := D.map_surjective g
  exact ⟨f.unop, hf⟩

theorem map_inj {A B : C} {f g : A ⟶ B} (h : D.map f.op = D.map g.op) : f = g :=
  Quiver.Hom.op_inj (D.map_injective h)

omit [D.IsEquivalence] in
theorem map_comp' {A B E : C} (f : A ⟶ B) (g : B ⟶ E) :
    D.map (f ≫ g).op = D.map g.op ≫ D.map f.op := by rw [op_comp, D.map_comp]

/-- `D` sends a product to a sum. -/
theorem sum_of_prod {B P : C} {p : ℕ → (P ⟶ B)} (hp : IsProd p) :
    IsSum fun n => D.map (p n).op := by
  intro Y f
  obtain ⟨⟨X⟩, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage D Y
  choose f' hf' using fun n => exists_map D (f n ≫ t.inv)
  obtain ⟨g, hg, only⟩ := hp X f'
  refine ⟨D.map g.op ≫ t.hom, fun n => ?_, fun k hk => ?_⟩
  · change D.map (p n).op ≫ D.map g.op ≫ t.hom = f n
    rw [← Category.assoc, ← map_comp', hg, hf', Category.assoc, t.inv_hom_id, Category.comp_id]
  · obtain ⟨k', hk'⟩ := exists_map D (k ≫ t.inv)
    have : k' = g := only k' fun n => map_inj D (by
      rw [map_comp', hk', hf', ← hk n, Category.assoc])
    rw [← this, hk', Category.assoc, t.inv_hom_id, Category.comp_id]

/-- `D` sends a sum to a product. -/
theorem prod_of_sum {B S : C} {i : ℕ → (B ⟶ S)} (hi : IsSum i) :
    IsProd fun n => D.map (i n).op := by
  intro Y f
  obtain ⟨⟨X⟩, ⟨t⟩⟩ := Functor.EssSurj.mem_essImage D Y
  choose f' hf' using fun n => exists_map D (t.hom ≫ f n)
  obtain ⟨g, hg, only⟩ := hi X f'
  refine ⟨t.inv ≫ D.map g.op, fun n => ?_, fun k hk => ?_⟩
  · change (t.inv ≫ D.map g.op) ≫ D.map (i n).op = f n
    rw [Category.assoc, ← map_comp', hg, hf', ← Category.assoc, t.inv_hom_id, Category.id_comp]
  · obtain ⟨k', hk'⟩ := exists_map D (t.hom ≫ k)
    have : k' = g := only k' fun n => map_inj D (by
      rw [map_comp', hk', hf', ← hk n, Category.assoc])
    rw [← this, hk', ← Category.assoc, t.inv_hom_id, Category.id_comp]

end Families

/-! ### The sum and the product of countably many copies of an abelian group -/

section Copies

variable (B : AddCommGrpCat.{u})

/-- The sum: the sequences in `B` with all but finitely many entries `0`. -/
noncomputable abbrev Sum : AddCommGrpCat.{u} := AddCommGrpCat.of (ℕ →₀ B)

/-- The product: all sequences in `B`. -/
abbrev Prod : AddCommGrpCat.{u} := AddCommGrpCat.of (ℕ → B)

/-- The inclusion `i_n`. -/
noncomputable abbrev inj (n : ℕ) : B ⟶ Sum B := AddCommGrpCat.ofHom (Finsupp.singleAddHom n)

/-- The projection `p_n`. -/
abbrev proj (n : ℕ) : Prod B ⟶ B := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun _ : ℕ => B) n)

/-- A sequence of the sum, read as a sequence. -/
def asSequence : (ℕ →₀ B) →+ (ℕ → B) where
  toFun s := s
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The inclusion `c` of the sum in the product. -/
noncomputable abbrev incl : Sum B ⟶ Prod B := AddCommGrpCat.ofHom (asSequence B)

theorem isSum : IsSum (inj B) := by
  intro X f
  refine ⟨AddCommGrpCat.ofHom (Finsupp.liftAddHom fun n => (f n).hom), fun n => ?_, fun g hg => ?_⟩
  · ext b
    exact Finsupp.liftAddHom_apply_single (fun n => (f n).hom) n b
  · apply AddCommGrpCat.hom_ext
    refine Finsupp.addHom_ext fun n b => ?_
    refine Eq.trans ?_ (Finsupp.liftAddHom_apply_single (fun n => (f n).hom) n b).symm
    exact ConcreteCategory.congr_hom (hg n) b

theorem isProd : IsProd (proj B) := by
  intro X f
  refine ⟨AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x n => f n x) fun x y => ?_),
    fun n => rfl, fun g hg => ?_⟩
  · funext n
    exact map_add (f n).hom x y
  · ext x n
    exact ConcreteCategory.congr_hom (hg n) x

/-- `p_m ∘ c ∘ i_n` is the identity for `m = n` and `0` otherwise. -/
theorem entries (m n : ℕ) : inj B n ≫ incl B ≫ proj B m = if m = n then 𝟙 B else 0 := by
  ext b
  change (Finsupp.single n b) m = _
  split_ifs with h
  · subst h
    simp
  · rw [Finsupp.single_apply, ite_eq_right h]
    rfl

/-- Step 1. The arrow `c` is injective, so it is monic. -/
theorem incl_mono : Mono (incl B) := by
  refine ⟨fun g h e => ?_⟩
  apply AddCommGrpCat.hom_ext
  refine AddMonoidHom.ext fun x => ?_
  have injective : Function.Injective (asSequence B) := DFunLike.coe_injective
  exact injective (ConcreteCategory.congr_hom e x)

/-- Step 3. For `B ≠ 0` the inclusion of the sum in the product is not epic: a sequence with no
entry `0` is not in the sum, so the quotient map and the homomorphism `0` are different, and they
agree on the sum. -/
theorem incl_not_epi (b : B) (hb : b ≠ 0) : ¬ Epi (incl B) := by
  intro he
  let H : AddSubgroup (ℕ → B) := (asSequence B).range
  let q : Prod B ⟶ AddCommGrpCat.of ((ℕ → B) ⧸ H) := AddCommGrpCat.ofHom (QuotientAddGroup.mk' H)
  have agree : incl B ≫ q = incl B ≫ 0 := by
    apply AddCommGrpCat.hom_ext
    refine AddMonoidHom.ext fun s => ?_
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨s, rfl⟩
  have hq : q = 0 := he.left_cancellation _ _ agree
  have h1 : (QuotientAddGroup.mk' H) (fun _ => b) = 0 :=
    ConcreteCategory.congr_hom hq (fun _ : ℕ => b)
  obtain ⟨s, hs⟩ := (QuotientAddGroup.eq_zero_iff _).1 h1
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s.support
  exact hb ((congrFun hs n).symm.trans (Finsupp.notMem_support_iff.1 hn))

end Copies

/-! ### Step 2: the mirror image of the inclusion -/

section Mirror

variable (D : AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}) [D.IsEquivalence]

/-- The group with one element. -/
abbrev one : AddCommGrpCat.{u} := AddCommGrpCat.of PUnit

theorem one_initial : Initial one.{u} := fun X => ⟨0, fun g => by
  ext x
  obtain rfl : x = 0 := Subsingleton.elim _ _
  rw [map_zero, map_zero]⟩

/-- The arrow `0` factors through the group with one element, which `D` sends to a terminal group,
so `D(0) = 0`. -/
theorem map_zero' (A B : AddCommGrpCat.{u}) : D.map (0 : A ⟶ B).op = 0 := by
  have opp : Terminal (op one.{u}) :=
    ((Category.FormalDuality.notions (𝟙 one.{u})).2.2.2 one).1.1 one_initial
  have term : Terminal (D.obj (op one.{u})) :=
    (First.W3Natural.Equivalences.equivalence_keeps D (𝟙 (op one.{u}))).2.2.2.1 opp
  have fac : (0 : A ⟶ B) = (0 : A ⟶ one) ≫ (0 : one ⟶ B) := by ext x; rfl
  obtain ⟨z, hz⟩ := term (D.obj (op B))
  have zero : D.map (0 : one ⟶ B).op = 0 := (hz _).trans (hz _).symm
  rw [fac, map_comp', zero]
  ext x
  exact map_zero (D.map (0 : A ⟶ one).op).hom

/-- `D(i_n) ∘ D(c) ∘ D(p_m) = D(p_m ∘ c ∘ i_n)` is the identity for `m = n` and `0` otherwise. -/
theorem mirror_entries (B : AddCommGrpCat.{u}) (m n : ℕ) :
    D.map (proj B m).op ≫ D.map (incl B).op ≫ D.map (inj B n).op = if m = n then 𝟙 _ else 0 := by
  rw [← map_comp', ← map_comp', Category.assoc, entries]
  split_ifs
  · rw [op_id, D.map_id]
  · exact map_zero' D B B

/-- Step 2. With `A = D(B)` there are isomorphisms `a` from the sum of the copies of `A` to `D(P)`
and `b` from `D(S)` to the product, and `b ∘ D(c) ∘ a` is the inclusion. -/
theorem mirror_incl (B : AddCommGrpCat.{u}) :
    ∃ (a : Sum (D.obj (op B)) ≅ D.obj (op (Prod B)))
      (b : D.obj (op (Sum B)) ≅ Prod (D.obj (op B))),
      a.hom ≫ D.map (incl B).op ≫ b.hom = incl (D.obj (op B)) := by
  set A := D.obj (op B)
  have hs : IsSum fun n => D.map (proj B n).op := sum_of_prod D (isProd B)
  have hp : IsProd fun n => D.map (inj B n).op := prod_of_sum D (isSum B)
  -- two sums of the same objects are isomorphic, and two products
  obtain ⟨a, ha, -⟩ := isSum A _ fun n => D.map (proj B n).op
  obtain ⟨a', ha', -⟩ := hs _ (inj A)
  obtain ⟨b, hb, -⟩ := isProd A _ fun n => D.map (inj B n).op
  obtain ⟨b', hb', -⟩ := hp _ (proj A)
  have ha' : ∀ n, D.map (proj B n).op ≫ a' = inj A n := ha'
  have hb' : ∀ n, b' ≫ D.map (inj B n).op = proj A n := hb'
  have aa' : a ≫ a' = 𝟙 _ := (isSum A _ (inj A)).unique
    (fun n => by rw [← Category.assoc, ha, ha']) fun n => Category.comp_id _
  have a'a : a' ≫ a = 𝟙 _ := (hs _ fun n => D.map (proj B n).op).unique
    (fun n => by
      change D.map (proj B n).op ≫ a' ≫ a = _
      rw [← Category.assoc, ha', ha]) fun n => Category.comp_id _
  have bb' : b ≫ b' = 𝟙 _ := (hp _ fun n => D.map (inj B n).op).unique
    (fun n => by
      change (b ≫ b') ≫ D.map (inj B n).op = _
      rw [Category.assoc, hb', hb]) fun n => Category.id_comp _
  have b'b : b' ≫ b = 𝟙 _ := (isProd A _ (proj A)).unique
    (fun n => by rw [Category.assoc, hb, hb']) fun n => Category.id_comp _
  refine ⟨⟨a, a', aa', a'a⟩, ⟨b, b', bb', b'b⟩, ?_⟩
  -- the equations for the entries determine the arrow
  refine (isSum A _ fun m => inj A m ≫ incl A).unique (fun m => ?_) fun _ => rfl
  refine (isProd A _ fun n => inj A m ≫ incl A ≫ proj A n).unique (fun n => ?_) fun _ => rfl
  change (inj A m ≫ a ≫ D.map (incl B).op ≫ b) ≫ proj A n = _
  rw [entries, Category.assoc, Category.assoc, Category.assoc, hb, ← Category.assoc, ha,
    mirror_entries]
  exact if_congr eq_comm rfl rfl

end Mirror

/-- `cat.mirror.false-all-abelian.witness`. There is no equivalence from the opposite of the category
of abelian groups to this category, and none in the other direction. -/
theorem no_mirror :
    (¬ ∃ D : AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}, D.IsEquivalence) ∧
      IsEmpty (AddCommGrpCat.{u} ≌ AddCommGrpCat.{u}ᵒᵖ) := by
  have main : ¬ ∃ D : AddCommGrpCat.{u}ᵒᵖ ⥤ AddCommGrpCat.{u}, D.IsEquivalence := by
    rintro ⟨D, _⟩
    -- `B` with `D(B) ≅ ℤ/2`
    obtain ⟨⟨B⟩, ⟨t⟩⟩ :=
      Functor.EssSurj.mem_essImage D (AddCommGrpCat.of (ULift.{u} (ZMod 2)))
    -- the element of `D(B)` that corresponds to `1`
    let x : D.obj (op B) := t.inv (ULift.up 1)
    have hx : x ≠ 0 := by
      intro h0
      have h1 : t.hom x = ULift.up 1 := ConcreteCategory.congr_hom t.inv_hom_id (ULift.up 1)
      rw [h0, map_zero] at h1
      exact absurd (congrArg ULift.down h1) (by decide)
    -- `c` is monic, so it is epic in the opposite category, and `D(c)` is epic
    have opp : Epi (incl B).op :=
      (Category.FormalDuality.notions (incl B)).1.1.1 (incl_mono B)
    have epic : Epi (D.map (incl B).op) :=
      (First.W3Natural.Equivalences.equivalence_keeps D (incl B).op).2.1.2.1 opp
    obtain ⟨a, b, hab⟩ := mirror_incl D B
    refine incl_not_epi (D.obj (op B)) x hx ?_
    rw [← hab]
    infer_instance
  exact ⟨main, ⟨fun e => main ⟨e.inverse, e.isEquivalence_inverse⟩⟩⟩

end Arche.Lessons.Next.N6Mirror.AllAbelian
