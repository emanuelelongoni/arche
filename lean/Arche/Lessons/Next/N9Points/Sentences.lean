import Arche.Lessons.TruthInStructures.Deduction
import Arche.Lessons.TruthInStructures.Stone
import Arche.Lessons.First.W2Laws.Boolean
import Mathlib.Tactic

/-!
# The algebra of sentences

Formulas and derivations are those of the certificate of `logic.models.deduction`, with the letters
of any set `P` in place of the natural numbers. Its rules (b), (c), (d) are carried over by putting
formulas for the letters. Ultrafilters are those of the certificate of `logic.models.stone`.
-/

namespace Arche.Lessons.Next.N9Points.Sentences

open Arche.Lessons.TruthInStructures
open Arche.Lessons.TruthInStructures.Stone (Ultra Proper Point)

universe u v

/-- Formulas in the letters of `P`. -/
inductive F (P : Type u) : Type u where
  | p : P → F P
  | neg : F P → F P
  | imp : F P → F P → F P

open F
infixr:60 " ⟶ₚ " => F.imp

variable {P : Type u}

/-- `A ∨ B` is `¬A → B`. -/
def or (a b : F P) : F P := neg a ⟶ₚ b

/-- `A ∧ B` is `¬(A → ¬B)`. -/
def and (a b : F P) : F P := neg (a ⟶ₚ neg b)

/-- `Γ ⊢ A`: the three axioms, the members of `Γ`, and the rule. -/
inductive D (g : Set (F P)) : F P → Prop where
  | hyp {a} : a ∈ g → D g a
  | k (a b) : D g (a ⟶ₚ b ⟶ₚ a)
  | s (a b c) : D g ((a ⟶ₚ b ⟶ₚ c) ⟶ₚ (a ⟶ₚ b) ⟶ₚ a ⟶ₚ c)
  | contra (a b) : D g ((neg a ⟶ₚ neg b) ⟶ₚ b ⟶ₚ a)
  | mp {a b} : D g (a ⟶ₚ b) → D g a → D g b

open D
variable {g h : Set (F P)} {a b c d : F P}

/-- What is derived from derivable formulas is derivable. -/
lemma cut (d : D h a) (i : ∀ x ∈ h, D g x) : D g a := by
  induction d with
  | hyp m => exact i _ m
  | k => exact k _ _
  | s => exact s _ _ _
  | contra => exact contra _ _
  | mp _ _ f x => exact mp f x

lemma weaken (i : g ⊆ h) (d : D g a) : D h a := cut d fun _ m => hyp (i m)

lemma first (a : F P) : D (insert a g) a := hyp (Set.mem_insert _ _)
lemma keep (d : D g b) : D (insert a g) b := weaken (Set.subset_insert _ _) d

/-! ### The rules of `logic.models.deduction` -/

/-- Put formulas for the letters. -/
def put (σ : ℕ → F P) : Deduction.F → F P
  | .p n => σ n
  | .neg a => neg (put σ a)
  | .imp a b => put σ a ⟶ₚ put σ b

lemma put_D (σ : ℕ → F P) {g : Set Deduction.F} {a : Deduction.F} (d : Deduction.D g a) :
    D (put σ '' g) (put σ a) := by
  induction d with
  | hyp m => exact hyp ⟨_, m, rfl⟩
  | k => exact k _ _
  | s => exact s _ _ _
  | contra => exact contra _ _
  | mp _ _ f x => exact mp f x

/-- (a), the deduction theorem, for any set of letters. -/
theorem deduct (d : D (insert a g) b) : D g (a ⟶ₚ b) := by
  induction d with
  | hyp m =>
    rcases Set.mem_insert_iff.mp m with e | m
    · rw [e]
      exact mp (mp (s a (a ⟶ₚ a) a) (k _ _)) (k a a)
    · exact mp (k _ _) (hyp m)
  | k => exact mp (k _ _) (k _ _)
  | s => exact mp (k _ _) (s _ _ _)
  | contra => exact mp (k _ _) (contra _ _)
  | mp _ _ f x => exact mp (mp (s _ _ _) f) x

/-- The letters `0` and `1` stand for `a` and `b`. -/
def two (a b : F P) (n : ℕ) : F P := if n = 0 then a else b

lemma explode (d : D g (neg a)) : D g (a ⟶ₚ b) :=
  cut (put_D (two a b) (Deduction.deduction ∅ (.p 0) (.p 1)).2.1) (by rintro _ ⟨_, rfl, rfl⟩; exact d)

lemma elim (d : D g (neg (neg a))) : D g a :=
  cut (put_D (two a a) (Deduction.deduction ∅ (.p 0) (.p 1)).2.2.1) (by rintro _ ⟨_, rfl, rfl⟩; exact d)

lemma double (d : D g a) : D g (neg (neg a)) :=
  cut (put_D (two a a) (Deduction.deduction ∅ (.p 0) (.p 1)).2.2.2.1) (by rintro _ ⟨_, rfl, rfl⟩; exact d)

lemma cp (d : D g (a ⟶ₚ b)) : D g (neg b ⟶ₚ neg a) :=
  cut (put_D (two a b) (Deduction.deduction ∅ (.p 0) (.p 1)).2.2.2.2.1) (by rintro _ ⟨_, rfl, rfl⟩; exact d)

lemma reject (d : D g a) (e : D g (neg b)) : D g (neg (a ⟶ₚ b)) :=
  cut (put_D (two a b) (Deduction.deduction ∅ (.p 0) (.p 1)).2.2.2.2.2.1)
    (by rintro _ ⟨_, rfl | rfl, rfl⟩; exacts [d, e])

lemma splitD (d : D g (a ⟶ₚ b)) (e : D g (neg a ⟶ₚ b)) : D g b :=
  cut (put_D (two a b) (Deduction.deduction ∅ (.p 0) (.p 1)).2.2.2.2.2.2)
    (by rintro _ ⟨_, rfl | rfl, rfl⟩; exacts [d, e])

/-- By (a), `⊢ A → B` is the same as `A ⊢ B`. -/
lemma imp_iff : D ∅ (a ⟶ₚ b) ↔ D {a} b := by
  constructor
  · intro d
    exact mp (weaken (Set.empty_subset _) d) (hyp rfl)
  · intro d
    exact deduct (by simpa using d)

lemma use (d : D {a} b) (e : D g a) : D g b := cut d (by rintro _ rfl; exact e)

/-! ### Step 1: an order -/

/-- `A` and `B` are equivalent: `⊢ A → B` and `⊢ B → A`. -/
instance equivalent (P : Type u) : Setoid (F P) where
  r a b := D ∅ (a ⟶ₚ b) ∧ D ∅ (b ⟶ₚ a)
  iseqv :=
    { refl := fun _ => ⟨deduct (first _), deduct (first _)⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h i => ⟨deduct (mp (keep i.1) (mp (keep h.1) (first _))),
        deduct (mp (keep h.2) (mp (keep i.2) (first _)))⟩ }

/-- The set of the classes. -/
def L (P : Type u) : Type u := Quotient (equivalent P)

/-- The class `[A]`. -/
def cls (a : F P) : L P := Quotient.mk _ a

lemma cls_surjective : Function.Surjective (cls (P := P)) := Quotient.mk_surjective

/-- `[A] ≤ [B]` if `A ⊢ B`. -/
instance order (P : Type u) : PartialOrder (L P) where
  le := Quotient.lift₂ (fun a b => D {a} b) fun _ _ _ _ h i => propext
    ⟨fun d => use (imp_iff.mp i.1) (use d (imp_iff.mp h.2)),
      fun d => use (imp_iff.mp i.2) (use d (imp_iff.mp h.1))⟩
  le_refl := by rintro ⟨a⟩; exact hyp rfl
  le_trans := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ d e; exact use e d
  le_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ d e
    exact Quotient.sound ⟨imp_iff.mpr d, imp_iff.mpr e⟩

lemma le_def : cls a ≤ cls b ↔ D {a} b := Iff.rfl

lemma neg_le (l : cls a ≤ cls b) : cls (neg b) ≤ cls (neg a) :=
  imp_iff.mp (cp (imp_iff.mpr (le_def.mp l)))

/-- The map `[A] ↦ [¬A]`. -/
def N : L P → L P := Quotient.lift (fun a => cls (neg a)) fun _ _ h =>
  le_antisymm (neg_le (imp_iff.mp h.2)) (neg_le (imp_iff.mp h.1))

lemma N_cls (a : F P) : N (cls a) = cls (neg a) := rfl

/-- It is its own inverse. -/
lemma N_N (x : L P) : N (N x) = x := by
  obtain ⟨a, rfl⟩ := cls_surjective x
  exact le_antisymm (elim (hyp rfl)) (double (hyp rfl))

/-- It turns the order round. -/
lemma N_le {x y : L P} : N y ≤ N x ↔ x ≤ y := by
  have down {x y : L P} (l : x ≤ y) : N y ≤ N x := by
    obtain ⟨a, rfl⟩ := cls_surjective x
    obtain ⟨b, rfl⟩ := cls_surjective y
    exact neg_le l
  exact ⟨fun l => by simpa only [N_N] using down l, down⟩

lemma greatest (d : D ∅ a) (x : L P) : x ≤ cls a := by
  obtain ⟨b, rfl⟩ := cls_surjective x
  exact weaken (Set.empty_subset _) d

lemma derivable_of_greatest (l : ∀ x : L P, x ≤ cls a) : D ∅ a :=
  mp (imp_iff.mpr (l (cls (a ⟶ₚ a)))) (deduct (first _))

/-! ### Step 2: suprema and infima -/

lemma le_or_left : cls a ≤ cls (or a b) := explode (double (hyp rfl))

lemma le_or_right : cls b ≤ cls (or a b) := mp (k _ _) (hyp rfl)

lemma or_le (l : cls a ≤ cls c) (r : cls b ≤ cls c) : cls (or a b) ≤ cls c := by
  have e : D {or a b} (neg a ⟶ₚ c) :=
    deduct (use r (mp (keep (hyp rfl)) (first _)))
  exact splitD (weaken (Set.empty_subset _) (imp_iff.mpr l)) e

/-- The supremum. It depends only on the classes, because it is a supremum. -/
def join : L P → L P → L P := Quotient.lift₂ (fun a b => cls (or a b)) fun a b a' b' h i => by
  have ha : cls a = cls a' := Quotient.sound h
  have hb : cls b = cls b' := Quotient.sound i
  exact le_antisymm
    (or_le (ha.le.trans le_or_left) (hb.le.trans le_or_right))
    (or_le (ha.ge.trans le_or_left) (hb.ge.trans le_or_right))

/-- The infimum: the image of the supremum of the images under `[A] ↦ [¬A]`. -/
def meet (x y : L P) : L P := N (join (N x) (N y))

/-- `A → ¬B` and `¬¬A → ¬B` are equivalent. -/
lemma meet_cls (a b : F P) : meet (cls a) (cls b) = cls (and a b) := by
  change N (cls (neg (neg a) ⟶ₚ neg b)) = N (cls (a ⟶ₚ neg b))
  exact congrArg N (le_antisymm
    (deduct (mp (keep (hyp rfl)) (double (first _))))
    (deduct (mp (keep (hyp rfl)) (elim (first _)))))

instance lattice (P : Type u) : Lattice (L P) where
  sup := join
  inf := meet
  le_sup_left := by rintro ⟨a⟩ ⟨b⟩; exact le_or_left
  le_sup_right := by rintro ⟨a⟩ ⟨b⟩; exact le_or_right
  sup_le := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact or_le
  inf_le_left := by
    intro x y
    rw [← N_le, meet, N_N]
    generalize N x = x, N y = y
    obtain ⟨a, rfl⟩ := cls_surjective x
    obtain ⟨b, rfl⟩ := cls_surjective y
    exact le_or_left
  inf_le_right := by
    intro x y
    rw [← N_le, meet, N_N]
    generalize N x = x, N y = y
    obtain ⟨a, rfl⟩ := cls_surjective x
    obtain ⟨b, rfl⟩ := cls_surjective y
    exact le_or_right
  le_inf := by
    intro x y z l r
    rw [← N_le] at l r ⊢
    rw [meet, N_N]
    revert l r
    generalize N x = x, N y = y, N z = z
    obtain ⟨a, rfl⟩ := cls_surjective x
    obtain ⟨b, rfl⟩ := cls_surjective y
    obtain ⟨c, rfl⟩ := cls_surjective z
    exact or_le

lemma sup_cls (a b : F P) : cls a ⊔ cls b = cls (or a b) := rfl
lemma inf_cls (a b : F P) : cls a ⊓ cls b = cls (and a b) := meet_cls a b

/-! ### Step 3: a Boolean algebra -/

/-- `A, B ⊢ A ∧ B`. -/
lemma both (d : D g a) (e : D g b) : D g (and a b) := reject d (double e)

lemma and_left (d : D g (and a b)) : D g a :=
  use (show cls (and a b) ≤ cls a by rw [← inf_cls]; exact inf_le_left) d

lemma and_right (d : D g (and a b)) : D g b :=
  use (show cls (and a b) ≤ cls b by rw [← inf_cls]; exact inf_le_right) d

lemma distributive (x y z : L P) : x ⊓ (y ⊔ z) ≤ x ⊓ y ⊔ x ⊓ z := by
  obtain ⟨a, rfl⟩ := cls_surjective x
  obtain ⟨b, rfl⟩ := cls_surjective y
  obtain ⟨c, rfl⟩ := cls_surjective z
  rw [sup_cls, inf_cls, inf_cls, inf_cls, sup_cls, le_def]
  have ha : D {and a (or b c)} a := and_left (hyp rfl)
  have ho : D {and a (or b c)} (neg b ⟶ₚ c) := and_right (hyp rfl)
  have hb : D {and a (or b c)} (b ⟶ₚ or (and a b) (and a c)) :=
    deduct (use le_or_left (both (keep ha) (first _)))
  have hc : D {and a (or b c)} (neg b ⟶ₚ or (and a b) (and a c)) :=
    deduct (use le_or_right (both (keep ha) (mp (keep ho) (first _))))
  exact splitD hb hc

/-- `p → p` for some letter. Here `P` is not empty. -/
noncomputable def truth (P : Type u) [Nonempty P] : F P :=
  p (Classical.arbitrary P) ⟶ₚ p (Classical.arbitrary P)

lemma truth_D [Nonempty P] : D g (truth P) := deduct (first _)

noncomputable instance algebra (P : Type u) [Nonempty P] : BooleanAlgebra (L P) :=
  { DistribLattice.ofInfSupLe (α := L P) distributive with
    compl := N
    top := cls (truth P)
    bot := N (cls (truth P))
    le_top := greatest truth_D
    bot_le := fun x => by rw [← N_le, N_N]; exact greatest truth_D _
    top_le_sup_compl := by
      intro x
      obtain ⟨a, rfl⟩ := cls_surjective x
      exact greatest (a := or a (neg a)) (deduct (first _)) _
    inf_compl_le_bot := by
      intro x
      change N (join (N x) (N (N x))) ≤ _
      rw [N_le]
      generalize N x = y
      obtain ⟨a, rfl⟩ := cls_surjective y
      exact greatest (a := or a (neg a)) (deduct (first _)) _ }

lemma compl_cls [Nonempty P] (a : F P) : (cls a)ᶜ = cls (neg a) := rfl

lemma top_iff [Nonempty P] : cls a = ⊤ ↔ D ∅ a :=
  ⟨fun e => derivable_of_greatest fun _ => e ▸ le_top, fun d => top_le_iff.mp (greatest d _)⟩

lemma imp_cls [Nonempty P] (a b : F P) : cls (a ⟶ₚ b) = (cls a)ᶜ ⊔ cls b := by
  rw [compl_cls, sup_cls]
  exact le_antisymm (deduct (mp (keep (hyp rfl)) (elim (first _))))
    (deduct (mp (keep (hyp rfl)) (double (first _))))

/-! ### Step 4: homomorphisms -/

section Values

variable {B : Type v} [BooleanAlgebra B]

/-- The value `e(A)` that belongs to `f : P → B`. -/
def e (f : P → B) : F P → B
  | p x => f x
  | neg a => (e f a)ᶜ
  | imp a c => (e f a)ᶜ ⊔ e f c

/-- `x' ∨ y = 1` says `x ≤ y`. -/
lemma le_iff (x y : B) : xᶜ ⊔ y = ⊤ ↔ x ≤ y := by
  rw [sup_comm, ← himp_eq, himp_eq_top_iff]

/-- The axioms have the value `1`, and the rule leads from `1` to `1`. -/
lemma value_top (f : P → B) (hg : ∀ x ∈ g, e f x = ⊤) (d : D g a) : e f a = ⊤ := by
  induction d with
  | hyp m => exact hg _ m
  | k a b => exact (le_iff _ _).mpr le_sup_right
  | s a b c =>
    refine (le_iff _ _).mpr ?_
    simp only [e]
    generalize e f a = a, e f b = b, e f c = c
    have : (aᶜ ⊔ b)ᶜ ⊔ (aᶜ ⊔ c) = aᶜ ⊔ (bᶜ ⊔ c) := by
      rw [compl_sup, compl_compl, ← sup_assoc, ← sup_assoc, sup_comm (a ⊓ bᶜ), sup_inf_left,
        compl_sup_eq_top, top_inf_eq]
    exact this.ge
  | contra a b =>
    refine (le_iff _ _).mpr ?_
    simp only [e, compl_compl]
    exact (sup_comm _ _).le
  | mp _ _ hf hx =>
    simp only [e, hx, compl_top, bot_sup_eq] at hf
    exact hf

lemma value_le (f : P → B) (d : D {a} c) : e f a ≤ e f c :=
  (le_iff _ _).mp (value_top f (g := ∅) (by simp) (imp_iff.mpr d))

/-- The homomorphism `[A] ↦ e(A)`. -/
noncomputable def hom [Nonempty P] (f : P → B) : BoundedLatticeHom (L P) B where
  toFun := Quotient.lift (e f) fun _ _ h =>
    le_antisymm (value_le f (imp_iff.mp h.1)) (value_le f (imp_iff.mp h.2))
  map_sup' := by
    rintro ⟨a⟩ ⟨b⟩
    change (e f a)ᶜᶜ ⊔ e f b = e f a ⊔ e f b
    rw [compl_compl]
  map_inf' := by
    intro x y
    obtain ⟨a, rfl⟩ := cls_surjective x
    obtain ⟨b, rfl⟩ := cls_surjective y
    rw [inf_cls]
    change ((e f a)ᶜ ⊔ (e f b)ᶜ)ᶜ = e f a ⊓ e f b
    rw [compl_sup, compl_compl, compl_compl]
  map_top' := value_top f (g := ∅) (by simp) truth_D
  map_bot' := by
    change (e f (truth P))ᶜ = ⊥
    rw [value_top f (g := ∅) (by simp) truth_D, compl_top]

lemma hom_cls [Nonempty P] (f : P → B) (a : F P) : hom f (cls a) = e f a := rfl

/-- The classes of the letters generate the algebra. -/
lemma hom_unique [Nonempty P] (f : P → B) (φ : BoundedLatticeHom (L P) B)
    (h : ∀ x, φ (cls (p x)) = f x) (a : F P) : φ (cls a) = e f a := by
  induction a with
  | p x => exact h x
  | neg a ih => rw [← compl_cls, map_compl', ih]; rfl
  | imp a c ha hc => rw [imp_cls, map_sup, map_compl', ha, hc]; rfl

end Values

/-! ### Step 5: valuations -/

/-- The value of a formula for the valuation `w`: `¬A` is true if `A` is false, and `A → B` is false
only if `A` is true and `B` is false. -/
def val (w : P → Prop) : F P → Prop
  | p x => w x
  | neg a => ¬ val w a
  | imp a b => val w a → val w b

/-- For the algebra of the two truth values the maps `f` are the valuations. -/
lemma e_iff (w : P → Prop) (a : F P) : e w a ↔ val w a := by
  induction a with
  | p x => rfl
  | neg a ih => exact not_congr ih
  | imp a b ha hb =>
    change ¬ e w a ∨ e w b ↔ (val w a → val w b)
    rw [ha, hb, imp_iff_not_or]

/-- An ultrafilter gives a homomorphism to `{0,1}`. -/
def ofUltra {B : Type v} [BooleanAlgebra B] (G : Point B) : BoundedLatticeHom B Prop where
  toFun x := x ∈ G.val
  map_sup' x y := propext (Set.ext_iff.mp (Stone.joinB x y) G)
  map_inf' x y := propext (Set.ext_iff.mp (Stone.meet x y) G)
  map_top' := propext ⟨fun _ => trivial, fun _ => G.property.one⟩
  map_bot' := propext ⟨G.property.zero, False.elim⟩

/-- A homomorphism `φ` to `{0,1}` gives the ultrafilter `φ⁻¹(1)`. -/
def toUltra {B : Type v} [BooleanAlgebra B] (φ : BoundedLatticeHom B Prop) : Point B :=
  ⟨{x | φ x}, ⟨⟨by rw [Set.mem_ofPred_eq, map_top]; trivial,
      by rw [Set.mem_ofPred_eq, map_bot]; exact id,
      fun {a b} ha hb => by rw [Set.mem_ofPred_eq, map_inf]; exact ⟨ha, hb⟩,
      fun {a b} ha l => (OrderHomClass.mono φ l : φ a ≤ φ b) ha⟩,
    fun a => by
      change φ a ∨ φ aᶜ
      rw [map_compl']
      exact Classical.em _⟩⟩

/-- The valuation `v_F`: `p` is true exactly if `[p] ∈ F`. -/
def valuation [Nonempty P] (G : Point (L P)) : P → Prop := fun x => cls (p x) ∈ G.val

lemma mem_iff [Nonempty P] (G : Point (L P)) (a : F P) : val (valuation G) a ↔ cls a ∈ G.val := by
  rw [← e_iff]
  exact (hom_unique (valuation G) (ofUltra G) (fun _ => rfl) a).symm.to_iff

lemma valuation_bijective [Nonempty P] : Function.Bijective (valuation (P := P)) := by
  constructor
  · intro G H h
    refine Subtype.ext (Set.ext fun x => ?_)
    obtain ⟨a, rfl⟩ := cls_surjective x
    rw [← mem_iff, ← mem_iff, h]
  · intro w
    exact ⟨toUltra (hom w), rfl⟩

lemma nontrivial [Nonempty P] : (⊥ : L P) ≠ ⊤ := fun h => by
  have e := congrArg (hom fun _ : P => True) h
  rw [map_bot, map_top] at e
  exact bot_ne_top e

/-- `alg.points.sentences.proof`. The set `P` of letters is any set that is not empty.
(a) The classes are a Boolean algebra `algebra P` with the named operations; `[A] ≤ [B]` iff
`⊢ A → B`, `[A] = 1` iff `⊢ A`, and `0 ≠ 1`.
(b) A map from `P` to a Boolean algebra extends to exactly one homomorphism.
(c) `F ↦ v_F` is a bijection from the ultrafilters to the valuations, and `A` is true for `v_F`
exactly if `[A] ∈ F`. -/
theorem sentences (P : Type u) [Nonempty P] :
    ((∀ a b : F P, cls a ⊔ cls b = cls (or a b)) ∧ (∀ a b : F P, cls a ⊓ cls b = cls (and a b)) ∧
      (∀ a : F P, (cls a)ᶜ = cls (neg a)) ∧
      (∀ a b : F P, cls a = cls b ↔ D ∅ (a ⟶ₚ b) ∧ D ∅ (b ⟶ₚ a)) ∧
      (∀ a b : F P, cls a ≤ cls b ↔ D ∅ (a ⟶ₚ b)) ∧ (∀ a : F P, cls a = ⊤ ↔ D ∅ a) ∧
      (⊥ : L P) ≠ ⊤) ∧
    (∀ (B : Type v) [BooleanAlgebra B] (f : P → B),
      ∃! φ : BoundedLatticeHom (L P) B, ∀ x, φ (cls (p x)) = f x) ∧
    Function.Bijective (fun (G : Point (L P)) (x : P) => cls (p x) ∈ G.val) ∧
    ∀ (G : Point (L P)) (a : F P), val (fun x => cls (p x) ∈ G.val) a ↔ cls a ∈ G.val := by
  refine ⟨⟨sup_cls, inf_cls, compl_cls, fun a b => ⟨Quotient.exact, fun h => Quotient.sound h⟩,
    fun a b => le_def.trans imp_iff.symm, fun a => top_iff, nontrivial⟩, fun B _ f => ?_,
    valuation_bijective, mem_iff⟩
  refine ⟨hom f, fun _ => rfl, fun φ h => DFunLike.ext _ _ fun x => ?_⟩
  obtain ⟨a, rfl⟩ := cls_surjective x
  exact hom_unique f φ h a

/-! ### `alg.points.theories` -/

/-- `Γ ⊨ A`. -/
def Entails (g : Set (F P)) (a : F P) : Prop := ∀ w : P → Prop, (∀ x ∈ g, val w x) → val w a

/-- Steps 1 and 2: the filter of the classes that `Γ ∪ {¬A}` derives. -/
lemma counterexample [Nonempty P] (bad : ¬ D g a) :
    ∃ w : P → Prop, (∀ x ∈ g, val w x) ∧ ¬ val w a := by
  let G : Set (L P) := {x | ∃ c, cls c = x ∧ D (insert (neg a) g) c}
  have up {x y : L P} (hx : x ∈ G) (l : x ≤ y) : y ∈ G := by
    obtain ⟨c, rfl, hc⟩ := hx
    obtain ⟨d, rfl⟩ := cls_surjective y
    exact ⟨d, rfl, use l hc⟩
  have zero : ⊥ ∉ G := by
    intro z
    obtain ⟨c, e, hc⟩ := up z (bot_le (a := cls a))
    have ha : D (insert (neg a) g) a := use (e.le : cls c ≤ cls a) hc
    exact bad (splitD (deduct (first _)) (deduct ha))
  have proper : Proper G := by
    refine ⟨⟨_, rfl, truth_D⟩, zero, ?_, up⟩
    rintro _ _ ⟨c, rfl, hc⟩ ⟨d, rfl, hd⟩
    exact ⟨_, (inf_cls c d).symm, both hc hd⟩
  obtain ⟨t, i, u⟩ := Stone.extend proper
  have good {c : F P} (hc : D (insert (neg a) g) c) : val (valuation ⟨t, u⟩) c :=
    (mem_iff ⟨t, u⟩ c).mpr (i ⟨c, rfl, hc⟩)
  exact ⟨_, fun x hx => good (keep (hyp hx)), good (first _)⟩

/-- Step 3, soundness: the axioms have the value `1` in the algebra of the truth values. -/
lemma sound (d : D g a) : Entails g a := fun w hw => by
  have := value_top w (fun x hx => eq_true ((e_iff w x).mpr (hw x hx))) d
  exact (e_iff w a).mp (this ▸ trivial)

/-- A derivation uses only finitely many premises. -/
lemma finite_part (d : D g a) : ∃ t : Set (F P), t.Finite ∧ t ⊆ g ∧ D t a := by
  induction d with
  | hyp m => exact ⟨{_}, Set.finite_singleton _, Set.singleton_subset_iff.mpr m, hyp rfl⟩
  | k => exact ⟨∅, Set.finite_empty, Set.empty_subset _, k _ _⟩
  | s => exact ⟨∅, Set.finite_empty, Set.empty_subset _, s _ _ _⟩
  | contra => exact ⟨∅, Set.finite_empty, Set.empty_subset _, contra _ _⟩
  | mp _ _ hf hx =>
    obtain ⟨t, h1, h2, h3⟩ := hf
    obtain ⟨t', i1, i2, i3⟩ := hx
    exact ⟨t ∪ t', h1.union i1, Set.union_subset h2 i2,
      mp (weaken Set.subset_union_left h3) (weaken Set.subset_union_right i3)⟩

/-- `alg.points.theories.proof`, for any set of letters that is not empty and any set `Γ`. -/
theorem theories (P : Type u) [Nonempty P] (g : Set (F P)) :
    (∀ a, ¬ D g a → ∃ w : P → Prop, (∀ x ∈ g, val w x) ∧ ¬ val w a) ∧
    (∀ a, D g a ↔ Entails g a) ∧
    ((∀ t ⊆ g, t.Finite → ∃ w : P → Prop, ∀ x ∈ t, val w x) →
      ∃ w : P → Prop, ∀ x ∈ g, val w x) := by
  refine ⟨fun a => counterexample, fun a => ⟨sound, fun h => ?_⟩, fun h => ?_⟩
  · by_contra bad
    obtain ⟨w, hw, n⟩ := counterexample bad
    exact n (h w hw)
  · -- `¬(p → p)` is false for every valuation
    have bad : ¬ D g (neg (truth P)) := by
      intro d
      obtain ⟨t, ht, i, d⟩ := finite_part d
      obtain ⟨w, hw⟩ := h t i ht
      exact sound d w hw id
    obtain ⟨w, hw, -⟩ := counterexample bad
    exact ⟨w, hw⟩

/-! ### `alg.points.eg-sixteen` -/

/-- Classes are compared by the rows in which they are true. -/
lemma le_table [Nonempty P] (a b : F P) : cls a ≤ cls b ↔ ∀ w, val w a → val w b := by
  rw [le_def, ← imp_iff, (theories P ∅).2.1]
  simp [Entails, val]

lemma eq_table [Nonempty P] (a b : F P) : cls a = cls b ↔ ∀ w, (val w a ↔ val w b) := by
  rw [le_antisymm_iff, le_table, le_table, ← forall_and]
  exact forall_congr' fun _ => iff_iff_implies_and_implies.symm

section Tables

open Arche.Lessons.UniversalAlgebra.Free Arche.Lessons.First.W2Laws

/-- A term in the operation `x ∣ y = 1 - xy` is read as a formula, with `A → ¬B` for `∣`. -/
def ofTerm {n : ℕ} (q : Fin n → P) : Term Boolean.barSig (Fin n) → F P
  | .var i => p (q i)
  | .app _ t => ofTerm q (t (0 : Fin 2)) ⟶ₚ neg (ofTerm q (t (1 : Fin 2)))

open Classical in
lemma ofTerm_val {n : ℕ} (q : Fin n → P) (w : P → Prop) (t : Term Boolean.barSig (Fin n)) :
    value (A := Boolean.bar) (fun i => (if w (q i) then 1 else 0 : Fin 2)) t = (1 : Fin 2) ↔
      val w (ofTerm q t) := by
  induction t with
  | var i =>
    change (if w (q i) then 1 else 0 : Fin 2) = 1 ↔ w (q i)
    split_ifs with h <;> simp [h]
  | app c t ih =>
    change _ ↔ (val w (ofTerm q (t (0 : Fin 2))) → ¬ val w (ofTerm q (t (1 : Fin 2))))
    rw [← ih (0 : Fin 2), ← ih (1 : Fin 2)]
    exact (show ∀ x y : Fin 2, 1 - x * y = 1 ↔ (x = 1 → ¬ y = 1) by decide) _ _

open Classical in
/-- Every table belongs to a formula, by `alg.laws.boolean-operations`. -/
lemma every_table [Finite P] [Nonempty P] (T : (P → Prop) → Prop) :
    ∃ a : F P, ∀ w, val w a ↔ T w := by
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin P
  have hn : 1 ≤ n := (q (Classical.arbitrary P)).pos
  obtain ⟨-, t, ht⟩ := (Boolean.boolean_operations.1 n hn).1
    (fun x => if T fun y => x (q y) = 1 then 1 else 0)
  refine ⟨ofTerm q.symm t, fun w => ?_⟩
  rw [← ofTerm_val]
  have := congrFun ht fun i => if w (q.symm i) then 1 else 0
  simp only [Clone.termOp] at this
  rw [← this]
  have hw : (fun y => (if w (q.symm (q y)) then 1 else 0 : Fin 2) = 1) = w := by
    funext y
    rw [q.symm_apply_apply]
    split_ifs with h <;> simp [h]
  rw [hw]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun z => absurd z (show ¬ (0 : Fin 2) = 1 by decide), fun z => absurd z h⟩

end Tables

/-- The set of the rows in which a class is true. -/
def rowsOf [Nonempty P] : L P → Set (P → Prop) :=
  Quotient.lift (fun a => {w | val w a}) fun a b h =>
    Set.ext ((eq_table a b).mp (Quotient.sound h))

/-- For finitely many letters the classes are the tables. -/
noncomputable def rows (P : Type u) [Finite P] [Nonempty P] : L P ≃o Set (P → Prop) :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff rowsOf fun x y => by
      obtain ⟨a, rfl⟩ := cls_surjective x
      obtain ⟨b, rfl⟩ := cls_surjective y
      exact (le_table a b).symm)
    fun T => by
      obtain ⟨a, ha⟩ := every_table (· ∈ T)
      exact ⟨cls a, Set.ext ha⟩

lemma rows_cls [Finite P] [Nonempty P] (a : F P) : rows P (cls a) = {w | val w a} := rfl

lemma card_rows (P : Type u) [Finite P] : Nat.card (P → Prop) = 2 ^ Nat.card P := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Prop), Fintype.card_prop]

lemma card_classes (P : Type u) [Finite P] [Nonempty P] :
    Nat.card (L P) = 2 ^ 2 ^ Nat.card P := by
  classical
  have := Fintype.ofFinite (P → Prop)
  rw [Nat.card_congr (rows P).toEquiv, Nat.card_eq_fintype_card, Fintype.card_set,
    ← Nat.card_eq_fintype_card, card_rows]

/-- The smallest classes above `0` are those that are true in exactly one row. -/
lemma atom_iff [Finite P] [Nonempty P] (a : F P) : IsAtom (cls a) ↔ ∃! w, val w a := by
  rw [← (rows P).isAtom_iff, rows_cls, Set.isAtom_iff]
  exact exists_congr fun w => Set.eq_singleton_iff_unique_mem

/-- It rains. -/
def rain : F (Fin 2) := p 0
/-- It is windy. -/
def wind : F (Fin 2) := p 1

/-- The four complete reports. -/
def reports : Set (F (Fin 2)) :=
  {and rain wind, and rain (neg wind), and (neg rain) wind, and (neg rain) (neg wind)}

lemma val_and (w : P → Prop) (a b : F P) : val w (and a b) ↔ val w a ∧ val w b := by
  simp only [and, val]; tauto

lemma row_ext (w w' : Fin 2 → Prop) : w = w' ↔ (w 0 ↔ w' 0) ∧ (w 1 ↔ w' 1) := by
  rw [funext_iff, Fin.forall_fin_two, eq_iff_iff, eq_iff_iff]

lemma rain_rows : {w | val w rain}.ncard = 2 := by
  rw [Set.ncard_eq_two]
  refine ⟨![True, True], ![True, False], fun h => ?_, Set.ext fun w => ?_⟩
  · simpa using congrFun h 1
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, row_ext, rain, val, Set.mem_ofPred_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto

/-- A report is true in exactly one row. -/
lemma report_row {c : F (Fin 2)} (hc : c ∈ reports) : ∃! w, val w c := by
  rcases hc with rfl | rfl | rfl | rfl
  · refine ⟨![True, True], ?_, fun w h => ?_⟩
    all_goals simp_all [val_and, rain, wind, val, row_ext]
  · refine ⟨![True, False], ?_, fun w h => ?_⟩
    all_goals simp_all [val_and, rain, wind, val, row_ext]
  · refine ⟨![False, True], ?_, fun w h => ?_⟩
    all_goals simp_all [val_and, rain, wind, val, row_ext]
  · refine ⟨![False, False], ?_, fun w h => ?_⟩
    all_goals simp_all [val_and, rain, wind, val, row_ext]

/-- In each row exactly one report is true. -/
lemma row_report (w : Fin 2 → Prop) : ∃! c, c ∈ reports ∧ val w c := by
  by_cases h0 : w 0 <;> by_cases h1 : w 1
  · refine ⟨and rain wind, ⟨by simp [reports], by simp [val_and, rain, wind, val, h0, h1]⟩, ?_⟩
    rintro c ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all [val_and, rain, wind, val]
  · refine ⟨and rain (neg wind), ⟨by simp [reports], by simp [val_and, rain, wind, val, h0, h1]⟩, ?_⟩
    rintro c ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all [val_and, rain, wind, val]
  · refine ⟨and (neg rain) wind, ⟨by simp [reports], by simp [val_and, rain, wind, val, h0, h1]⟩, ?_⟩
    rintro c ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all [val_and, rain, wind, val]
  · refine ⟨and (neg rain) (neg wind),
      ⟨by simp [reports], by simp [val_and, rain, wind, val, h0, h1]⟩, ?_⟩
    rintro c ⟨rfl | rfl | rfl | rfl, h⟩ <;> simp_all [val_and, rain, wind, val]

/-- The smallest classes above `0` are the classes of the four reports. -/
lemma atoms_eq : {x : L (Fin 2) | IsAtom x} = cls '' reports := by
  ext x
  obtain ⟨a, rfl⟩ := cls_surjective x
  constructor
  · intro h
    obtain ⟨w, hw, uw⟩ := (atom_iff a).mp h
    obtain ⟨c, ⟨hc, hwc⟩, -⟩ := row_report w
    refine ⟨c, hc, (eq_table c a).mpr fun w' => ⟨fun h' => ?_, fun h' => uw w' h' ▸ hwc⟩⟩
    exact (report_row hc).unique h' hwc ▸ hw
  · rintro ⟨c, hc, e⟩
    rw [Set.mem_ofPred_eq, ← e]
    exact (atom_iff c).mpr (report_row hc)

lemma not_derivable (a : F P) (w : P → Prop) (h : ¬ val w a) : ¬ D ∅ a :=
  fun d => h (sound d w (by simp))

/-- `alg.points.eg-sixteen`. First for a finite set of letters that is not empty: the number of the
rows, equal tables, the operation `A → ¬B`, all tables, and the number of the classes. Then `4` and
`16`. Then the sentences about rain and wind; the smallest classes above `0` are those of the four
reports, and reports and rows correspond to each other. -/
theorem sixteen :
    (∀ (P : Type u) [Finite P] [Nonempty P],
      Nat.card (P → Prop) = 2 ^ Nat.card P ∧
      (∀ a b : F P, cls a = cls b ↔ ∀ w, (val w a ↔ val w b)) ∧
      (∀ w (a b : F P), ¬ val w (a ⟶ₚ neg b) ↔ val w a ∧ val w b) ∧
      (∀ T : (P → Prop) → Prop, ∃ a : F P, ∀ w, val w a ↔ T w) ∧
      Nat.card (L P) = 2 ^ 2 ^ Nat.card P) ∧
    Nat.card (L (Fin 1)) = 4 ∧ Nat.card (L (Fin 2)) = 16 ∧
    (∀ w, val w (or (rain ⟶ₚ wind) (wind ⟶ₚ rain))) ∧
    cls (or (rain ⟶ₚ wind) (wind ⟶ₚ rain)) = ⊤ ∧
    ¬ D ∅ (rain ⟶ₚ wind) ∧ ¬ D ∅ (wind ⟶ₚ rain) ∧
    cls rain ≠ ⊤ ∧ cls rain ≠ ⊥ ∧ {w | val w rain}.ncard = 2 ∧
    {x : L (Fin 2) | IsAtom x} = cls '' reports ∧
    (∀ c ∈ reports, ∃! w, val w c) ∧ ∀ w, ∃! c, c ∈ reports ∧ val w c := by
  have taut (w : Fin 2 → Prop) : val w (or (rain ⟶ₚ wind) (wind ⟶ₚ rain)) := by
    simp only [or, val]; tauto
  refine ⟨fun P _ _ => ⟨card_rows P, eq_table, fun w a b => val_and w a b, every_table,
    card_classes P⟩, by simp [card_classes], by simp [card_classes], taut,
    top_iff.mpr (((theories _ ∅).2.1 _).mpr fun w _ => taut w),
    not_derivable _ ![True, False] (by simp [val, rain, wind]),
    not_derivable _ ![False, True] (by simp [val, rain, wind]),
    fun h => not_derivable rain (fun _ => False) id (top_iff.mp h), fun h => ?_,
    rain_rows, atoms_eq, fun c => report_row, row_report⟩
  exact not_derivable (neg rain) (fun _ => True) (fun n => n trivial)
    (top_iff.mp (by rw [← compl_cls, h, compl_bot]))

/-! ### `x.alg.points.sentences` -/

/-- The letters that occur in a formula. -/
def letters : F P → Set P
  | p x => {x}
  | neg a => letters a
  | imp a b => letters a ∪ letters b

lemma letters_finite (a : F P) : (letters a).Finite := by
  induction a with
  | p x => exact Set.finite_singleton x
  | neg a ih => exact ih
  | imp a b ha hb => exact ha.union hb

/-- The value depends only on the letters that occur. -/
lemma val_congr {w w' : P → Prop} (a : F P) (h : ∀ x ∈ letters a, w x = w' x) :
    val w a ↔ val w' a := by
  induction a with
  | p x => exact (h x rfl).to_iff
  | neg a ih => exact not_congr (ih h)
  | imp a b ha hb =>
    exact imp_congr (ha fun x m => h x (Or.inl m)) (hb fun x m => h x (Or.inr m))

/-- Step 3: a letter that does not occur in `A`. -/
lemma between [Nonempty P] {a : F P} (ha : cls a ≠ ⊥) {q : P} (hq : q ∉ letters a) :
    ⊥ < cls (and a (p q)) ∧ cls (and a (p q)) < cls a := by
  classical
  have nd : ¬ D ∅ (neg a) := fun d => ha (by
    rw [← compl_compl (cls a), compl_cls, top_iff.mpr d, compl_top])
  obtain ⟨w, -, hw⟩ := (theories P ∅).1 _ nd
  have hw : val w a := not_not.mp hw
  have change (t : Prop) : val (Function.update w q t) a :=
    (val_congr a fun x m => by
      rw [Function.update_of_ne (by rintro rfl; exact hq m)]).mpr hw
  constructor
  · refine bot_lt_iff_ne_bot.mpr fun h => ?_
    refine not_derivable (neg (and a (p q))) (Function.update w q True) (fun n => n ?_)
      (top_iff.mp (by rw [← compl_cls, h, compl_bot]))
    exact (val_and _ _ _).mpr ⟨change _, by simp [val]⟩
  · refine lt_of_le_of_ne (by rw [← inf_cls]; exact inf_le_left) fun h => ?_
    have := (val_and _ _ _).mp (((eq_table _ _).mp h (Function.update w q False)).mpr (change _))
    simpa [val] using this.2

/-- Step 1: `(p' ∨ q)' ∨ p = (p ∧ q') ∨ p = p`. -/
lemma peirce [Nonempty P] (a b : F P) : cls (((a ⟶ₚ b) ⟶ₚ a) ⟶ₚ a) = ⊤ := by
  have h : cls ((a ⟶ₚ b) ⟶ₚ a) = cls a := by
    rw [imp_cls, imp_cls, compl_sup, compl_compl, sup_comm, sup_inf_self]
  rw [imp_cls, h, compl_sup_eq_top]

/-- Step 2: the two rows in which `p` is true have four sets of rows. -/
lemma below_rain : {x : L (Fin 2) | x ≤ cls rain}.ncard = 4 := by
  have e : {x : L (Fin 2) | x ≤ cls rain} =
      (rows (Fin 2)).symm '' (𝒫 {w | val w rain}) := by
    ext x
    constructor
    · exact fun h => ⟨rows _ x, (rows (Fin 2)).le_iff_le.mpr h, (rows (Fin 2)).symm_apply_apply x⟩
    · rintro ⟨T, hT, rfl⟩
      exact (rows (Fin 2)).symm_apply_le.mpr hT
  rw [e, Set.ncard_image_of_injective _ (rows (Fin 2)).symm.injective, Set.ncard_powerset, rain_rows]
  rfl

/-- `x.alg.points.sentences.solution`. (a) The formula can be derived, for any two letters. (b) Four
classes lie below `[p]`. (c) `C = A ∧ q` for every letter `q` that does not occur in `A`, and there
is such a letter. -/
theorem sentences_solution :
    (∀ (P : Type u) (x y : P), D ∅ (((p x ⟶ₚ p y) ⟶ₚ p x) ⟶ₚ p x)) ∧
    {x : L (Fin 2) | x ≤ cls (p 0)}.ncard = 4 ∧
    ∀ (P : Type u) [Infinite P] (a : F P), cls a ≠ ⊥ → (∃ q, q ∉ letters a) ∧
      ∀ q, q ∉ letters a → ⊥ < cls (and a (p q)) ∧ cls (and a (p q)) < cls a := by
  refine ⟨fun P x y => ?_, below_rain, fun P _ a ha =>
    ⟨(letters_finite a).exists_notMem, fun q => between ha⟩⟩
  have : Nonempty P := ⟨x⟩
  exact top_iff.mp (peirce _ _)

end Arche.Lessons.Next.N9Points.Sentences
