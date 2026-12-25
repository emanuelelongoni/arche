import Arche.Lessons.First.W1Types.Univalence
import Arche.Lessons.TypesAndTruth.EgDependentTypes
import Arche.Lessons.TypesAndTruth.SetModel

/-!
# In the reading by sets the universe is not univalent

Certificate for `logic.typed.false-sets-univalent.witness`. The reading by sets is the certified
model of `logic.lambda.set-model`: expressions have values in `ZFSet`, and the value of the type of
small types is a closed set `W`.
-/

namespace Arche.Lessons.First.W1Types.SetsNotUnivalent
open Arche.Lessons.TypesAndTruth DependentTypes DependentTypes.Tm DependentTypes.Judg SetModel
open Univalence (IsEqv SmallSets.reading)

universe v

/-- The elements of a set, as a type -/
abbrev Elts (A : ZFSet.{v}) : Type (v + 1) := {x : ZFSet.{v} // x ∈ A}

/-! ### The types of the text and their sets -/

/-- `∑ n : N, ∑ m : N, (n + m = s 0)` -/
abbrev T : Tm :=
  .sig .nat (.sig .nat (.eq .nat (EgDependentTypes.add (.var 1) (.var 0)) (.succ .zero)))

/-- `A ≃ B` for the variables `A = var 1` and `B = var 0`, as in `logic.typed.equivalence`:
`∑ f : A → B, (∑ g : B → A, ∏ a : A, g (f a) = a) × (∑ h : B → A, ∏ b : B, f (h b) = b)` -/
abbrev equivTy : Tm :=
  .sig (arr (.var 1) (.var 0))
    (.sig (.sig (arr (.var 1) (.var 2)) (.pi (.var 3)
        (.eq (.var 4) (.app (.var 1) (.app (.var 2) (.var 0))) (.var 0))))
      (.sig (arr (.var 2) (.var 3)) (.pi (.var 3)
        (.eq (.var 4) (.app (.var 3) (.app (.var 1) (.var 0))) (.var 0)))))

/-- The small type `T` can be derived. -/
lemma T_type : Der True (tm [] T .U) := by
  have c0 : Der True (ctx []) := .nil
  have c1 := Der.cons c0 (.nat c0)
  have c2 := Der.cons c1 (.nat c1)
  exact .sigU trivial (.natU trivial c0) (.sigU trivial (.natU trivial c1)
    (.eqU trivial (.natU trivial c2)
      (EgDependentTypes.add_type (.var c2 (.succ .zero)) (.var c2 .zero)) (.succ (.zero c2))))

/-- The set for the type `T` -/
noncomputable def two (W : ZFSet.{v}) : ZFSet.{v} := val W T fun _ => ∅

/-- The set for the type `A =_U B` -/
noncomputable def eqU (W A B : ZFSet.{v}) : ZFSet.{v} :=
  val W (.eq .U (.var 1) (.var 0)) (cons B (cons A fun _ => ∅))

/-- The set for the type `A ≃ B` -/
noncomputable def eqvU (W A B : ZFSet.{v}) : ZFSet.{v} :=
  val W equivTy (cons B (cons A fun _ => ∅))

lemma two_mem {W : ZFSet.{v}} (hW : Closed W) : two W ∈ W :=
  sound (fun _ => hW) T_type _ trivial

lemma recS_add (m n : ℕ) :
    recS (num.{v} m) (fun (_ : ZFSet.{v}) u => insert u u) (num n) = num (m + n) := by
  rw [recS_num]
  induction n with
  | zero => rfl
  | succ n ih => change insert _ _ = insert (num (m + n)) (num (m + n)); rw [← ih]

/-- The pair with `n = 0` -/
noncomputable def x₀ : ZFSet.{v} := ZFSet.pair (num 0) (ZFSet.pair (num 1) ∅)
/-- The pair with `n = 1` -/
noncomputable def x₁ : ZFSet.{v} := ZFSet.pair (num 1) (ZFSet.pair (num 0) ∅)

lemma x_ne : x₀.{v} ≠ x₁ := fun h => absurd (num_injective (ZFSet.pair_inj.1 h).1) (by decide)

lemma two_eq (W : ZFSet.{v}) : two W = sigSet Nn fun x => sigSet Nn fun m =>
    eqSet (recS x (fun (_ : ZFSet.{v}) u => insert u u) m) (num 1) := rfl

/-- The set for `T` consists of these two pairs. -/
lemma mem_two {W z : ZFSet.{v}} : z ∈ two W ↔ z = x₀ ∨ z = x₁ := by
  have key : z ∈ two W ↔ ∃ x ∈ Nn, ∃ y ∈ sigSet Nn (fun m =>
      eqSet (recS x (fun (_ : ZFSet.{v}) u => insert u u) m) (num 1)), ZFSet.pair x y = z := by
    rw [two_eq, mem_sigSet]
  rw [key]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨m, hm, q, hq, rfl⟩ := mem_sigSet.1 hy
    obtain ⟨n, rfl⟩ := mem_Nn.1 hx
    obtain ⟨m, rfl⟩ := mem_Nn.1 hm
    obtain ⟨e, rfl⟩ := mem_eqSet.1 hq
    rw [recS_add] at e
    have e := num_injective e
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : n = 0 ∧ m = 1 ∨ n = 1 ∧ m = 0 := by omega
    · exact .inl rfl
    · exact .inr rfl
  · have mk (n m : ℕ) (h : n + m = 1) : ∃ x ∈ Nn, ∃ y ∈ sigSet Nn (fun m =>
        eqSet (recS x (fun (_ : ZFSet.{v}) u => insert u u) m) (num 1)),
        ZFSet.pair x y = ZFSet.pair (num.{v} n) (ZFSet.pair (num m) ∅) :=
      ⟨_, mem_Nn.2 ⟨n, rfl⟩, _, mem_sigSet.2 ⟨_, mem_Nn.2 ⟨m, rfl⟩, ∅,
        mem_eqSet.2 ⟨by rw [recS_add, h], rfl⟩, rfl⟩, rfl⟩
    rintro (rfl | rfl)
    · exact mk 0 1 rfl
    · exact mk 1 0 rfl

/-- `A =_U A` is a set with one element, `refl = ∅`. -/
lemma mem_eqU (W A : ZFSet.{v}) {p : ZFSet} : p ∈ eqU W A A ↔ p = ∅ :=
  mem_eqSet.trans (and_iff_right rfl)

/-- `A =_U B` has exactly one element if `A` and `B` are the same, and otherwise it is empty. -/
lemma mem_eqU' (W A B : ZFSet.{v}) {p : ZFSet} : p ∈ eqU W A B ↔ A = B ∧ p = ∅ := mem_eqSet

/-- No set of numbers is in bijection with the set of all maps `ℕ → ℕ` (Cantor's diagonal). -/
lemma too_small (S : Set ℕ) : ¬ Nonempty (S ≃ (ℕ → ℕ)) := by
  rintro ⟨e⟩
  -- `F` lists all maps `ℕ → ℕ`; the map `n ↦ F n n + 1` is not on the list
  classical
  let F (n : ℕ) : ℕ → ℕ := if h : n ∈ S then e ⟨n, h⟩ else fun _ => 0
  let n := e.symm fun k => F k k + 1
  have h : F n.1 = fun k => F k k + 1 := by
    change (if h : n.1 ∈ S then e ⟨n.1, h⟩ else fun _ => 0) = _
    rw [dite_eq_left n.2]
    exact e.apply_symm_apply _
  have := congrFun h n.1
  omega

/-! ### The two bijections -/

open Classical in
/-- The exchange of the two pairs -/
noncomputable def ex (z : ZFSet.{v}) : ZFSet.{v} := if z = x₀ then x₁ else x₀

lemma ex₀ : ex.{v} x₀ = x₁ := ite_eq_left rfl
lemma ex₁ : ex.{v} x₁ = x₀ := ite_eq_right x_ne.symm

lemma ex_mem {W z : ZFSet.{v}} (h : z ∈ two W) : ex z ∈ two W := by
  rcases mem_two.1 h with rfl | rfl
  · rw [ex₀]; exact mem_two.2 (.inr rfl)
  · rw [ex₁]; exact mem_two.2 (.inl rfl)

lemma ex_ex {W z : ZFSet.{v}} (h : z ∈ two W) : ex (ex z) = z := by
  rcases mem_two.1 h with rfl | rfl
  · rw [ex₀, ex₁]
  · rw [ex₁, ex₀]

/-- The exchange as a map from the set to itself -/
noncomputable def exMap (W : ZFSet.{v}) (z : Elts (two W)) : Elts (two W) := ⟨ex z.1, ex_mem z.2⟩

/-- The bijections of the set with itself are exactly the identity and the exchange, and these are
different. -/
lemma bijections (W : ZFSet.{v}) :
    (∀ s : Elts (two W) → Elts (two W), Function.Bijective s ↔ s = id ∨ s = exMap W) ∧
      id ≠ exMap W := by
  let a : Elts (two W) := ⟨x₀, mem_two.2 (.inl rfl)⟩
  let b : Elts (two W) := ⟨x₁, mem_two.2 (.inr rfl)⟩
  have hab : a ≠ b := fun h => x_ne (congrArg Subtype.val h)
  have all (z : Elts (two W)) : z = a ∨ z = b :=
    (mem_two.1 z.2).imp (fun h => Subtype.ext h) fun h => Subtype.ext h
  have ea : exMap W a = b := Subtype.ext ex₀
  have eb : exMap W b = a := Subtype.ext ex₁
  refine ⟨fun s => ⟨fun hs => ?_, ?_⟩, fun h => hab ((congrFun h a).trans ea)⟩
  · have ne : s a ≠ s b := fun h => hab (hs.1 h)
    rcases all (s a) with h | h <;> rcases all (s b) with k | k
    · exact absurd (h.trans k.symm) ne
    · left; funext z; rcases all z with rfl | rfl <;> assumption
    · right; funext z; rcases all z with rfl | rfl
      · rw [h, ea]
      · rw [k, eb]
    · exact absurd (h.trans k.symm) ne
  · rintro (rfl | rfl)
    · exact Function.bijective_id
    · have inv (z) : exMap W (exMap W z) = z := Subtype.ext (ex_ex z.2)
      exact ⟨Function.LeftInverse.injective inv, Function.RightInverse.surjective inv⟩

/-- The element of the set for `A ≃ A` that belongs to a map `s` with `s (s a) = a` -/
noncomputable def elt (A : ZFSet.{v}) (s : ZFSet.{v} → ZFSet) : ZFSet.{v} :=
  ZFSet.pair (graph A s) (ZFSet.pair (ZFSet.pair (graph A s) (graph A fun _ => ∅))
    (ZFSet.pair (graph A s) (graph A fun _ => ∅)))

lemma eqvU_eq (W A B : ZFSet.{v}) : eqvU W A B = sigSet (piSet A fun _ => B) fun f => sigSet
    (sigSet (piSet B fun _ => A) fun g => piSet A fun a => eqSet (app g (app f a)) a) fun _ =>
      sigSet (piSet B fun _ => A) fun h => piSet B fun b => eqSet (app f (app h b)) b := rfl

lemma elt_mem (W : ZFSet.{v}) {A : ZFSet.{v}} {s : ZFSet → ZFSet} (hs : ∀ a ∈ A, s a ∈ A)
    (h : ∀ a ∈ A, s (s a) = a) : elt A s ∈ eqvU W A A := by
  have hf : graph A s ∈ piSet A fun _ => A := mem_piSet.2 ⟨s, hs, rfl⟩
  have hq : graph A (fun _ => ∅) ∈
      piSet A fun a => eqSet (app (graph A s) (app (graph A s) a)) a :=
    mem_piSet.2 ⟨_, fun a ha => mem_eqSet.2
      ⟨by rw [app_graph ha, app_graph (hs a ha), h a ha], rfl⟩, rfl⟩
  rw [eqvU_eq]
  exact mem_sigSet.2 ⟨_, hf, _, mem_sigSet.2 ⟨_, mem_sigSet.2 ⟨_, hf, _, hq, rfl⟩, _,
    mem_sigSet.2 ⟨_, hf, _, hq, rfl⟩, rfl⟩, rfl⟩

/-- The identity and the exchange give two different elements of the set for `A ≃ A`. -/
lemma two_equivalences (W : ZFSet.{v}) :
    elt (two W) (fun z => z) ∈ eqvU W (two W) (two W) ∧ elt (two W) ex ∈ eqvU W (two W) (two W) ∧
      elt (two W) (fun z => z) ≠ elt (two W) ex := by
  refine ⟨elt_mem W (fun _ h => h) fun _ _ => rfl, elt_mem W (fun _ => ex_mem) fun _ => ex_ex,
    fun h => ?_⟩
  have h0 : x₀ ∈ two W := mem_two.2 (.inl rfl)
  have k := congrArg (fun f => app f x₀) (ZFSet.pair_inj.1 h).1
  simp only [app_graph h0, ex₀] at k
  exact x_ne k

/-- No function from `A =_U A` to `A ≃ A` is surjective. -/
lemma no_bijection (W : ZFSet.{v}) (F : Elts (eqU W (two W) (two W)) →
    Elts (eqvU W (two W) (two W))) : ¬ Function.Surjective F := by
  intro hF
  obtain ⟨h1, h2, ne⟩ := two_equivalences W
  obtain ⟨p, hp⟩ := hF ⟨_, h1⟩
  obtain ⟨q, hq⟩ := hF ⟨_, h2⟩
  have : p = q := Subtype.ext (((mem_eqU W _).1 p.2).trans ((mem_eqU W _).1 q.2).symm)
  rw [this, hq] at hp
  exact ne (congrArg Subtype.val hp).symm

/-! ### The witness -/

/-- `logic.typed.false-sets-univalent.witness`. Let the closed set `W` be the value of `U` in the
reading by sets; there is such a model, in a sufficiently large universe of sets.
The claim is refuted: whatever functions `eqv` from the set for `A =_U B` to the set for `A ≃ B` are
given for all `A`, `B` in `W`, not all of them are equivalences.
The example: the set `two W` for `∑ n m, n + m = s 0` is in `W` and consists of two different pairs,
`two W =_U two W` has exactly one element, the bijections of `two W` with itself are the identity and
the exchange, `two W ≃ two W` has two different elements, and no function from the one to the other is
bijective.
Where the argument breaks: `{0}` and `{1}` are in bijection and different.
The other reading: in the universe of the subsets of `ℕ`, where an equation `A = B` is a bijection, the
transport along it for the sets themselves is this bijection, and the universe is univalent. It is too small for
the type of the functions `ℕ → ℕ`. -/
theorem setsNotUnivalent :
    (∃ W : ZFSet.{1}, Closed W) ∧
    (∀ W : ZFSet.{v}, Closed W →
      (∀ eqv : ∀ A B : Elts W, Elts (eqU W A.1 B.1) → Elts (eqvU W A.1 B.1),
        ¬ ∀ A B, IsEqv (eqv A B)) ∧
      two W ∈ W ∧ (∀ z, z ∈ two W ↔ z = x₀ ∨ z = x₁) ∧ x₀.{v} ≠ x₁ ∧
      (∀ A B p, p ∈ eqU W A B ↔ A = B ∧ p = ∅) ∧
      (∀ p, p ∈ eqU W (two W) (two W) ↔ p = ∅) ∧
      ((∀ s : Elts (two W) → Elts (two W), Function.Bijective s ↔ s = id ∨ s = exMap W) ∧
        id ≠ exMap W) ∧
      (∃ e ∈ eqvU W (two W) (two W), ∃ e' ∈ eqvU W (two W) (two W), e ≠ e') ∧
      ∀ F : Elts (eqU W (two W) (two W)) → Elts (eqvU W (two W) (two W)), ¬ Function.Bijective F) ∧
    (Nonempty (Elts {num.{v} 0} ≃ Elts {num.{v} 1}) ∧ ({num 0} : ZFSet.{v}) ≠ {num 1}) ∧
    ((∀ (A B : Set ℕ) (q : A ≃ B),
        SmallSets.reading.tr SmallSets.reading.elFam (A := A) (B := B) q = q) ∧
      SmallSets.reading.Univalent ∧ ∀ S : Set ℕ, ¬ Nonempty (S ≃ (ℕ → ℕ))) := by
  refine ⟨⟨_, closed_vonNeumann (κ := Cardinal.univ.{0, 1}) Cardinal.IsInaccessible.univ⟩,
    fun W hW => ⟨fun eqv h => ?_, two_mem hW, fun z => mem_two, x_ne,
      fun A B p => mem_eqU' W A B, fun p => mem_eqU W _,
      bijections W, ?_, fun F hF => no_bijection W F hF.2⟩, ⟨?_, ?_⟩,
    fun A B q => Univalence.SmallSets.tr_eq q, Univalence.SmallSets.univalent, too_small⟩
  · obtain ⟨_, k, hk⟩ := h ⟨_, two_mem hW⟩ ⟨_, two_mem hW⟩
    exact no_bijection W _ fun e => ⟨k e, hk e⟩
  · obtain ⟨h1, h2, ne⟩ := two_equivalences W
    exact ⟨_, h1, _, h2, ne⟩
  · have u (x : ZFSet.{v}) : Unique (Elts {x}) :=
      ⟨⟨⟨x, ZFSet.mem_singleton.2 rfl⟩⟩, fun y => Subtype.ext (ZFSet.mem_singleton.1 y.2)⟩
    have := u (num 0)
    have := u (num 1)
    exact ⟨Equiv.ofUnique _ _⟩
  · intro h
    exact absurd (num_injective (ZFSet.singleton_injective h)) (by decide)

end Arche.Lessons.First.W1Types.SetsNotUnivalent
