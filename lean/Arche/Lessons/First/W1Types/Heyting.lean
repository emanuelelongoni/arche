import Mathlib.Order.Fin.Basic
import Mathlib.Order.Antisymmetrization
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Order.Real
import Mathlib.Tactic
import Arche.Lessons.First.W1Types.Terms

/-!
Values of formulas in Heyting algebras, as in `logic.typed.heyting`: deduction respects the order, the
classes of formulas form a Heyting algebra, and two small algebras refute the excluded middle and some
of its relatives.
-/

set_option autoImplicit false

namespace Arche.Lessons.First.W1Types.Heyting

open Arche.Lessons.Lambda.Kripke (F D neg)
open TopologicalSpace (Opens)
open Terms (Ty Tm Has forms form)

universe u

/-- The value of a formula, computed with the operations of the algebra. -/
def val {H : Type u} [HeytingAlgebra H] (v : ℕ → H) : F → H
  | .p i => v i
  | .bot => ⊥
  | .conj x y => val v x ⊓ val v y
  | .disj x y => val v x ⊔ val v y
  | .imp x y => val v x ⇨ val v y

/-! ### Step 1: the rules respect the order -/

section Sound

variable {H : Type u} [HeytingAlgebra H] (v : ℕ → H)

/-- Step 1, rule by rule, for an element `g` below the values of all assumptions. -/
theorem sound {S : Set F} {x : F} (d : D S x) :
    ∀ g : H, (∀ a ∈ S, g ≤ val v a) → g ≤ val v x := by
  induction d with
  | hyp m => exact fun g h => h _ m
  | pair _ _ i j => exact fun g h => le_inf (i g h) (j g h)
  | fst _ i => exact fun g h => (i g h).trans inf_le_left
  | snd _ i => exact fun g h => (i g h).trans inf_le_right
  | left _ i => exact fun g h => (i g h).trans le_sup_left
  | right _ i => exact fun g h => (i g h).trans le_sup_right
  | @casesOnOr S a b c _ _ _ i j k =>
    intro g h
    have ha : g ⊓ val v a ≤ val v c := j _ <| by
      rintro y (rfl | hy)
      · exact inf_le_right
      · exact inf_le_left.trans (h y hy)
    have hb : g ⊓ val v b ≤ val v c := k _ <| by
      rintro y (rfl | hy)
      · exact inf_le_right
      · exact inf_le_left.trans (h y hy)
    have ha' : val v a ≤ g ⇨ val v c := le_himp_iff.mpr (inf_comm g _ ▸ ha)
    have hb' : val v b ≤ g ⇨ val v c := le_himp_iff.mpr (inf_comm g _ ▸ hb)
    have hg : g ≤ g ⇨ val v c := (i g h).trans (sup_le ha' hb')
    calc g = g ⊓ g := (inf_idem g).symm
      _ ≤ val v c := le_himp_iff.mp hg
  | intro _ i =>
    intro g h
    refine le_himp_iff.mpr (i _ ?_)
    rintro y (rfl | hy)
    · exact inf_le_right
    · exact inf_le_left.trans (h y hy)
  | mp _ _ i j =>
    exact fun g h => (le_inf le_rfl (j g h)).trans (le_himp_iff.mp (i g h))
  | absurd _ i => exact fun g h => (i g h).trans bot_le

/-- `v(A₁) ∧ ⋯ ∧ v(Aₙ)`, which is `1` for the empty list. -/
def meet (Γ : List F) : H := (Γ.map (val v)).foldr (· ⊓ ·) ⊤

lemma meet_le {Γ : List F} {a : F} (h : a ∈ Γ) : meet v Γ ≤ val v a := by
  induction Γ with
  | nil => cases h
  | cons b Γ i =>
    rcases List.mem_cons.mp h with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (i h)

/-- Statement (a). -/
theorem sound_list {Γ : List F} {x : F} (d : D {a | a ∈ Γ} x) : meet v Γ ≤ val v x :=
  sound v d _ fun _ h => meet_le v h

/-- Statement (a) for `n = 0`. -/
theorem sound_empty {x : F} (d : D ∅ x) : val v x = ⊤ :=
  top_le_iff.mp (sound v d ⊤ (by simp))

end Sound

/-! ### Step 2: the algebra of formulas -/

/-- What can be deduced from `b` can be deduced from whatever gives `b`. -/
lemma cut {S : Set F} {b c : F} (d : D S b) (e : D {b} c) : D S c :=
  .mp (.intro (e.weaken (by simp))) d

/-- `A ≤ B` means that `B` can be deduced from `A`. -/
instance : Preorder F where
  le a b := D {a} b
  le_refl a := .hyp rfl
  le_trans _ _ _ d e := cut d e

lemma le_def {a b : F} : a ≤ b ↔ D {a} b := Iff.rfl

/-- The classes of formulas that can be deduced from each other, with the order of the classes. -/
abbrev L := Antisymmetrization F (· ≤ ·)

/-- The class `[A]`. -/
def cls (a : F) : L := toAntisymmetrization (· ≤ ·) a

lemma cls_le {a b : F} : cls a ≤ cls b ↔ D {a} b := Iff.rfl

/-- Two classes are equal exactly if the formulas can be deduced from each other. -/
lemma cls_eq {a b : F} : cls a = cls b ↔ D {a} b ∧ D {b} a := by
  rw [le_antisymm_iff, cls_le, cls_le]

lemma conj_le_left (a b : F) : F.conj a b ≤ a := .fst (.hyp rfl)
lemma conj_le_right (a b : F) : F.conj a b ≤ b := .snd (.hyp rfl)
lemma le_conj {a b c : F} (h : c ≤ a) (k : c ≤ b) : c ≤ F.conj a b := .pair h k
lemma le_disj_left (a b : F) : a ≤ F.disj a b := .left (.hyp rfl)
lemma le_disj_right (a b : F) : b ≤ F.disj a b := .right (.hyp rfl)
lemma disj_le {a b c : F} (h : a ≤ c) (k : b ≤ c) : F.disj a b ≤ c :=
  .casesOnOr (.hyp rfl) (D.weaken h (by simp)) (D.weaken k (by simp))

/-- `B` can be deduced from `C ∧ A` exactly if `A → B` can be deduced from `C`. -/
lemma le_imp_iff {a b c : F} : c ≤ F.imp a b ↔ F.conj c a ≤ b := by
  constructor
  · intro h
    exact .mp (cut (.fst (.hyp rfl)) h) (.snd (.hyp rfl))
  · intro h
    exact .intro (cut (.pair (.hyp (by simp)) (.hyp (by simp))) h)

lemma imp_mono {a a' b b' : F} (h : a' ≤ a) (k : b ≤ b') : F.imp a b ≤ F.imp a' b' :=
  le_imp_iff.mpr <| (le_conj (conj_le_left _ _) ((conj_le_right _ _).trans h)).trans <|
    (le_imp_iff.mp le_rfl).trans k

/-- Step 2. The classes form a Heyting algebra, with operations given by the signs. -/
instance : HeytingAlgebra L where
  inf := Quotient.map₂ F.conj fun _ _ h _ _ k =>
    ⟨le_conj ((conj_le_left _ _).trans h.1) ((conj_le_right _ _).trans k.1),
      le_conj ((conj_le_left _ _).trans h.2) ((conj_le_right _ _).trans k.2)⟩
  sup := Quotient.map₂ F.disj fun _ _ h _ _ k =>
    ⟨disj_le (h.1.trans (le_disj_left _ _)) (k.1.trans (le_disj_right _ _)),
      disj_le (h.2.trans (le_disj_left _ _)) (k.2.trans (le_disj_right _ _))⟩
  himp := Quotient.map₂ F.imp fun _ _ h _ _ k => ⟨imp_mono h.2 k.1, imp_mono h.1 k.2⟩
  compl := Quotient.map neg fun _ _ h => ⟨imp_mono h.2 le_rfl, imp_mono h.1 le_rfl⟩
  top := cls (.imp .bot .bot)
  bot := cls .bot
  inf_le_left := by rintro ⟨a⟩ ⟨b⟩; exact conj_le_left a b
  inf_le_right := by rintro ⟨a⟩ ⟨b⟩; exact conj_le_right a b
  le_inf := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h k; exact le_conj (c := a) h k
  le_sup_left := by rintro ⟨a⟩ ⟨b⟩; exact le_disj_left a b
  le_sup_right := by rintro ⟨a⟩ ⟨b⟩; exact le_disj_right a b
  sup_le := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩ h k; exact disj_le (c := c) h k
  le_top := by rintro ⟨a⟩; exact D.intro (.hyp (Set.mem_insert _ _))
  bot_le := by rintro ⟨a⟩; exact D.absurd (.hyp rfl)
  le_himp_iff := by rintro ⟨c⟩ ⟨a⟩ ⟨b⟩; exact le_imp_iff (a := a) (b := b) (c := c)
  himp_bot := by rintro ⟨a⟩; rfl

/-! ### Step 3: only provable formulas have the value one there -/

/-- With the value `[p]` for each variable `p`, every formula `A` has the value `[A]`. -/
lemma val_cls (x : F) : val (fun i => cls (.p i)) x = cls x := by
  induction x with
  | p i => rfl
  | bot => rfl
  | conj a b i j => rw [val, i, j]; rfl
  | disj a b i j => rw [val, i, j]; rfl
  | imp a b i j => rw [val, i, j]; rfl

/-- Step 3, statement (b). The value `1` in the algebra of formulas is enough. -/
theorem complete {x : F} (h : val (fun i => cls (.p i)) x = ⊤) : D ∅ x := by
  rw [val_cls] at h
  have d : D {F.imp .bot .bot} x := (cls_eq.mp h).2
  exact cut (.intro (.hyp (Set.mem_insert _ _))) d

/-! ### Step 4: three values and open sets -/

/-- On the three values `0 < ½ < 1`, here `0 < 1 < 2`, the operations are those of the text. -/
theorem three_values (a b : Fin 3) :
    a ⊓ b = min a b ∧ a ⊔ b = max a b ∧ a ⇨ b = if a ≤ b then 2 else b := by
  revert a b
  decide

/-- The open sets of Mathlib are those of the text: with each point they contain an interval around it. -/
theorem open_iff (U : Set ℝ) : IsOpen U ↔ ∀ x ∈ U, ∃ a b, a < x ∧ x < b ∧ Set.Ioo a b ⊆ U := by
  simp only [isOpen_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset, Set.mem_Ioo, and_assoc]

/-- `U → V` is the union of all open sets `W` with `W ∩ U ⊆ V`. -/
theorem himp_opens (U V : Opens ℝ) : U ⇨ V = sSup {W | W ⊓ U ≤ V} :=
  le_antisymm (le_sSup (show (U ⇨ V) ⊓ U ≤ V from himp_inf_le)) (sSup_le fun _ h => le_himp_iff.mpr h)

/-- The open set `{x : x > 0}`. -/
def pos : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- The open set `{x : x < 0}`. -/
def negative : Opens ℝ := ⟨Set.Iio 0, isOpen_Iio⟩

lemma disjoint_halves : negative ⊓ pos = ⊥ := by
  ext x
  simp only [negative, pos, Opens.coe_inf, Opens.coe_mk, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi,
    Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  exact fun h => lt_asymm h.1 h.2

/-- `¬{x : x > 0} = {x : x < 0}`. -/
theorem compl_pos : posᶜ = negative := by
  apply le_antisymm
  · intro x hx
    change x < 0
    by_contra hn
    obtain ⟨a, b, ha, hb, hs⟩ := (open_iff _).mp (posᶜ).isOpen x hx
    have hy : (x + b) / 2 ∈ posᶜ ⊓ pos :=
      ⟨hs ⟨by linarith, by linarith⟩, show (0 : ℝ) < (x + b) / 2 by linarith⟩
    rw [compl_inf_self] at hy
    exact hy
  · exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr disjoint_halves)

/-- `¬{x : x < 0} = {x : x > 0}`. -/
theorem compl_negative : negativeᶜ = pos := by
  apply le_antisymm
  · intro x hx
    change 0 < x
    by_contra hn
    obtain ⟨a, b, ha, hb, hs⟩ := (open_iff _).mp (negativeᶜ).isOpen x hx
    have hy : (a + x) / 2 ∈ negativeᶜ ⊓ negative :=
      ⟨hs ⟨by linarith, by linarith⟩, show (a + x) / 2 < (0 : ℝ) by linarith⟩
    rw [compl_inf_self] at hy
    exact hy
  · exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (inf_comm negative pos ▸ disjoint_halves))

/-- The point `0` is missing in the union. -/
lemma halves_ne_top : negative ⊔ pos ≠ ⊤ := by
  intro h
  have h0 : (0 : ℝ) ∈ negative ⊔ pos := h ▸ Opens.mem_top 0
  rcases h0 with h0 | h0
  · exact lt_irrefl (0 : ℝ) h0
  · exact lt_irrefl (0 : ℝ) h0

lemma val_neg {H : Type u} [HeytingAlgebra H] (v : ℕ → H) (x : F) : val v (neg x) = (val v x)ᶜ :=
  himp_bot _

/-- Step 4. `p ∨ ¬p` has the value `½` if `p` has the value `½`. -/
lemma em_value (i : ℕ) : val (fun _ => (1 : Fin 3)) (.disj (.p i) (neg (.p i))) = 1 := by
  simp only [val, neg]; decide

/-- Step 4. `¬¬p → p` has the value `½` if `p` has the value `½`. -/
lemma dne_value (i : ℕ) : val (fun _ => (1 : Fin 3)) (.imp (neg (neg (.p i))) (.p i)) = 1 := by
  simp only [val, neg]; decide

/-- Step 4. `¬p ∨ ¬¬p` has the value `{x : x < 0} ∪ {x : x > 0}` if `p` has the value `{x : x > 0}`. -/
lemma wem_value (i : ℕ) :
    val (fun _ => pos) (.disj (neg (.p i)) (neg (neg (.p i)))) = negative ⊔ pos := by
  rw [val, val_neg, val_neg, val_neg, val, compl_pos, compl_negative]

/-- **logic.typed.heyting-complete.proof.** (a) If `B` can be deduced from `A₁, …, Aₙ`, then
`v(A₁) ∧ ⋯ ∧ v(Aₙ) ≤ v(B)` in every Heyting algebra, and `v(B) = 1` for `n = 0`. (b) If `B` has the
value `1` for all values of the variables in all Heyting algebras, then `B` can be deduced without
assumptions. (c) `p ∨ ¬p`, `¬¬p → p` and `¬p ∨ ¬¬p` cannot be deduced. So no term has the type
`P + ¬P` in the empty context, for a basic type `P`. -/
theorem heyting_complete :
    ((∀ (H : Type u) [HeytingAlgebra H] (v : ℕ → H) (Γ : List F) (B : F),
        D {a | a ∈ Γ} B → (Γ.map (val v)).foldr (· ⊓ ·) ⊤ ≤ val v B) ∧
      ∀ (H : Type u) [HeytingAlgebra H] (v : ℕ → H) (B : F), D ∅ B → val v B = ⊤) ∧
    (∀ B : F, (∀ (H : Type) [HeytingAlgebra H] (v : ℕ → H), val v B = ⊤) → D ∅ B) ∧
    (∀ i : ℕ, ¬ D ∅ (.disj (.p i) (neg (.p i))) ∧ ¬ D ∅ (.imp (neg (neg (.p i))) (.p i)) ∧
      ¬ D ∅ (.disj (neg (.p i)) (neg (neg (.p i))))) ∧
    ∀ i : ℕ, ¬ ∃ t : Tm, Has [] t (.sum (.base i) (Ty.base i).not) := by
  have em (i : ℕ) : ¬ D ∅ (.disj (.p i) (neg (.p i))) := fun d =>
    absurd ((em_value i).symm.trans (sound_empty _ d)) (by decide)
  refine ⟨⟨fun H _ v Γ B d => sound_list v d, fun H _ v B d => sound_empty v d⟩,
    fun B h => complete (h L _), fun i => ⟨em i, fun d => ?_, fun d => ?_⟩, fun i h => ?_⟩
  · exact absurd ((dne_value i).symm.trans (sound_empty _ d)) (by decide)
  · exact halves_ne_top ((wem_value i).symm.trans (sound_empty _ d))
  · have d := (Terms.term_iff_deduction _ _).mp h
    have e : forms [] = ∅ := by simp [forms]
    exact em i (e ▸ d)

/-! ### The problem -/

section Problem

open Terms.Ty Terms.Tm

/-- `(p → q) → (¬q → ¬p)`, as a type. -/
def A₁ (P Q : Ty) : Ty := arr (arr P Q) (arr Q.not P.not)
/-- `(¬q → ¬p) → (p → q)`, as a type. -/
def A₂ (P Q : Ty) : Ty := arr (arr Q.not P.not) (arr P Q)
/-- `¬¬¬p → ¬p`, as a type. -/
def A₃ (P : Ty) : Ty := arr P.not.not.not P.not
/-- `¬(p ∧ q) → (¬p ∨ ¬q)`, as a type. -/
def A₄ (P Q : Ty) : Ty := arr (prod P Q).not (sum P.not Q.not)
/-- `¬¬(p ∨ ¬p)`, as a type. -/
def A₅ (P : Ty) : Ty := (sum P P.not).not.not

/-- `λf.λg.λx.g(f x)`. -/
def t₁ : Tm := lam (lam (lam (app (var 1) (app (var 2) (var 0)))))
/-- `λn.λx.n(λk.k x)`. -/
def t₃ : Tm := lam (lam (app (var 1) (lam (app (var 0) (var 1)))))
/-- `λk.k(inr(λx.k(inl x)))`. -/
def t₅ : Tm := lam (app (var 0) (inr (lam (app (var 1) (inl (var 0))))))

/-- Step 1. The three terms have the types of (a), (c) and (e). -/
theorem terms_have_types (Γ : List Ty) (P Q : Ty) :
    Has Γ t₁ (A₁ P Q) ∧ Has Γ t₃ (A₃ P) ∧ Has Γ t₅ (A₅ P) :=
  ⟨.lam (.lam (.lam (.app (.var rfl) (.app (.var rfl) (.var rfl))))),
    .lam (.lam (.app (.var rfl) (.lam (.app (.var rfl) (.var rfl))))),
    .lam (.app (.var rfl) (.inr (.lam (.app (.var rfl) (.inl (.var rfl))))))⟩

/-- A closed term gives a deduction without assumptions. -/
lemma deduce {t : Tm} {A : Ty} (h : Has [] t A) : D ∅ (form A) := by
  have e : forms [] = ∅ := by simp [forms]
  exact e ▸ Terms.erase h

/-- Step 2. With `p = 1` and `q = ½` the formula (b) has the value `½`. -/
lemma contraposition_value :
    val (fun i => if i = 0 then (2 : Fin 3) else 1) (form (A₂ (base 0) (base 1))) = 1 := by
  simp only [A₂, Ty.not, form, val]; decide

/-- Step 3. With `p = {x : x < 0}` and `q = {x : x > 0}` the value of (d) is the union of the two. -/
lemma de_morgan_value :
    val (fun i => if i = 0 then negative else pos) (form (A₄ (base 0) (base 1))) = negative ⊔ pos := by
  simp only [A₄, Ty.not, form, val, ite_true, one_ne_zero, ite_false, himp_bot, disjoint_halves,
    compl_bot, compl_pos, compl_negative, top_himp]
  exact sup_comm _ _

/-- **x.logic.typed.which.solution.** For the variables `p = p₀` and `q = p₁`: all five formulas are
true for all truth values. The formulas (a), (c) and (e) can be deduced without assumptions, and the
three given terms have their types. The formula (b) has the value `½` in the algebra of three values,
the formula (d) does not have the value `1` in the algebra of open sets of the real line, and neither
can be deduced. -/
theorem which_solution :
    (∀ (v : ℕ → Bool), ∀ A ∈ [A₁ (base 0) (base 1), A₂ (base 0) (base 1), A₃ (base 0),
      A₄ (base 0) (base 1), A₅ (base 0)], val v (form A) = ⊤) ∧
    (Has [] t₁ (A₁ (base 0) (base 1)) ∧ D ∅ (form (A₁ (base 0) (base 1)))) ∧
    (val (fun i => if i = 0 then (2 : Fin 3) else 1) (form (A₂ (base 0) (base 1))) = 1 ∧
      ¬ D ∅ (form (A₂ (base 0) (base 1)))) ∧
    (Has [] t₃ (A₃ (base 0)) ∧ D ∅ (form (A₃ (base 0)))) ∧
    (val (fun i => if i = 0 then negative else pos) (form (A₄ (base 0) (base 1))) ≠ ⊤ ∧
      ¬ D ∅ (form (A₄ (base 0) (base 1)))) ∧
    (Has [] t₅ (A₅ (base 0)) ∧ D ∅ (form (A₅ (base 0)))) := by
  obtain ⟨h₁, h₃, h₅⟩ := terms_have_types [] (base 0) (base 1)
  have hd : val (fun i => if i = 0 then negative else pos) (form (A₄ (base 0) (base 1))) ≠ ⊤ :=
    de_morgan_value ▸ halves_ne_top
  refine ⟨?_, ⟨h₁, deduce h₁⟩, ⟨contraposition_value, fun d => ?_⟩, ⟨h₃, deduce h₃⟩,
    ⟨hd, fun d => hd (sound_empty _ d)⟩, ⟨h₅, deduce h₅⟩⟩
  · intro v A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl <;>
      simp only [A₁, A₂, A₃, A₄, A₅, Ty.not, form, val] <;>
      generalize v 0 = a <;> generalize v 1 = b <;> revert a b <;> decide
  · exact absurd (contraposition_value.symm.trans (sound_empty _ d)) (by decide)

end Problem

end Arche.Lessons.First.W1Types.Heyting
