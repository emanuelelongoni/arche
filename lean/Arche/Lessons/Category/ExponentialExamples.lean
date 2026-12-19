import Arche.Lessons.Category.OneObjectMonoids
import Arche.Lessons.Category.ProductExamples
import Arche.Lessons.Category.Transposes

/-!
Certificates for exponentials in particular categories (issue 506). In Lean, `f ≫ g` is the prose
`g ∘ f`. Exponentials are `Universal.Exponential`: every arrow has exactly one transpose, for every
product of the parameter with the exponent. All transposes are written out. Mathlib's exponentials,
Heyting algebras and orders on sets of monotone maps are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.ExponentialExamples

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Thin Arche.Lessons.Category.Universal
open ProductArrows ProductExamples ConcreteCategories StructuredCategories MultigraphCategory
  SetsWithAction Transposes

universe u v w u' v' w' t

/-- cat.exponentials.addition. `K` and `U` are the two rules of cat.exponentials.cards. -/
theorem addition :
    let s : ℕ × ℕ → ℕ := fun p => p.1 + p.2
    let a : ℕ → ℕ → ℕ := fun m n => m + n
    a = Arche.Evaluation.K s ∧ s = Arche.Evaluation.U a ∧ a 3 4 = 7 ∧ a 0 = id ∧
    (∀ m n : ℕ, a m n = a n m) ∧
    ((fun m n : ℤ => m - n) ≠ fun n m : ℤ => m - n) := by
  refine ⟨rfl, rfl, rfl, funext Nat.zero_add, Nat.add_comm, fun h => ?_⟩
  exact absurd (congrFun (congrFun h 1) 0) (by decide)

/-! ### Preorders -/

section Preorders

variable {P : Type u} {r : P → P → Prop}

/-- The arrow that records `x ≼ y`. -/
def below (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) {x y : P} (h : r x y) :
    (show ThinOb hr ht from x) ⟶ (show ThinOb hr ht from y) := (⟨h⟩ : Arr r x y)

/-- cat.exponentials.preorder.proof, step 1. The equations hold by themselves. The products are the
given greatest lower bounds for evaluation, and any products for the transposes. -/
theorem preorder_exp (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) {meet : P → P → P}
    (hm : ∀ x y, IsMeet r x y (meet x y)) (b k e : P) :
    (∃ ev : (show ThinOb hr ht from meet e b) ⟶ (show ThinOb hr ht from k),
      Exponential (C := ThinOb hr ht) (below hr ht (hm e b).1.1) (below hr ht (hm e b).1.2) ev) ↔
    r (meet e b) k ∧ ∀ x, r (meet x b) k → r x e := by
  constructor
  · rintro ⟨ev, H⟩
    refine ⟨ev.holds, fun x hx => ?_⟩
    obtain ⟨p₁, p₂, hP⟩ := (product_iff hr ht x b (meet x b)).mpr (hm x b)
    obtain ⟨h, _⟩ := H.transpose p₁ p₂ hP ⟨hx⟩
    exact h.holds
  · rintro ⟨he, greatest⟩
    refine ⟨⟨he⟩, ?_, fun {A Q} p₁ p₂ hQ f => ?_⟩
    · obtain ⟨p₁, p₂, hP⟩ := (product_iff hr ht e b (meet e b)).mpr (hm e b)
      exact hP
    · have isMeet := (product_iff hr ht A b Q).mp ⟨p₁, p₂, hQ⟩
      have below : r (meet A b) k := ht _ _ _ (isMeet.2 _ (hm A b).1.1 (hm A b).1.2) f.holds
      exact ⟨⟨greatest A below⟩, fun _ _ _ => ends _ _, fun _ _ => ends _ _⟩

/-- cat.exponentials.preorder.proof, steps 2 and 3. -/
theorem two_way (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c) {meet : P → P → P}
    (hm : ∀ x y, IsMeet r x y (meet x y)) (b k e : P) :
    (∀ x, r (meet x b) k ↔ r x e) ↔ r (meet e b) k ∧ ∀ x, r (meet x b) k → r x e := by
  constructor
  · -- Step 3.
    exact fun test => ⟨(test e).mpr (hr e), fun x => (test x).mp⟩
  · -- Step 2.
    rintro ⟨he, greatest⟩ x
    refine ⟨greatest x, fun hx => ?_⟩
    have below : r (meet x b) (meet e b) :=
      (hm e b).2 _ (ht _ _ _ (hm x b).1.1 hx) (hm x b).1.2
    exact ht _ _ _ below he

/-- cat.exponentials.preorder, the example of subsets. -/
theorem subsets {D : Type u} (B K : Set D) :
    (∀ x y : Set D, IsMeet (· ⊆ ·) x y (x ∩ y)) ∧
    ∀ X : Set D, X ∩ B ⊆ K ↔ X ⊆ Bᶜ ∪ K := by
  refine ⟨fun x y => ⟨⟨fun _ h => h.1, fun _ h => h.2⟩, fun s h k d hd => ⟨h hd, k hd⟩⟩,
    fun X => ⟨fun h d hd => ?_, fun h d hd => ?_⟩⟩
  · by_cases hB : d ∈ B
    · exact Or.inr (h ⟨hd, hB⟩)
    · exact Or.inl hB
  · exact (h hd.1).resolve_left fun no => no hd.2

/-- cat.exponentials.preorder.proof, steps 1–3, and the example. -/
theorem preorder :
    (∀ {P : Type u} {r : P → P → Prop} (hr : ∀ a, r a a) (ht : ∀ a b c, r a b → r b c → r a c)
      {meet : P → P → P} (hm : ∀ x y, IsMeet r x y (meet x y)) (b k e : P),
      ((∃ ev : (show ThinOb hr ht from meet e b) ⟶ (show ThinOb hr ht from k),
          Exponential (C := ThinOb hr ht) (below hr ht (hm e b).1.1) (below hr ht (hm e b).1.2) ev) ↔
        ∀ x, r (meet x b) k ↔ r x e) ∧
      ((∀ x, r (meet x b) k ↔ r x e) ↔ r (meet e b) k ∧ ∀ x, r (meet x b) k → r x e)) ∧
    ∀ {D : Type u} (B K : Set D), ∃ hm : ∀ x y : Set D, IsMeet (· ⊆ ·) x y (x ∩ y),
      let hr : ∀ a : Set D, a ⊆ a := fun _ _ h => h
      let ht : ∀ a b c : Set D, a ⊆ b → b ⊆ c → a ⊆ c := fun _ _ _ h k _ hd => k (h hd)
      ∃ ev : (show ThinOb hr ht from ((Bᶜ ∪ K) ∩ B : Set D)) ⟶ (show ThinOb hr ht from K),
        Exponential (C := ThinOb hr ht) (below hr ht (hm (Bᶜ ∪ K) B).1.1)
          (below hr ht (hm (Bᶜ ∪ K) B).1.2) ev := by
  refine ⟨fun {P r} hr ht {meet} hm b k e => ⟨(preorder_exp hr ht hm b k e).trans (two_way hr ht hm b k e).symm,
    two_way hr ht hm b k e⟩, fun {D} B K => ⟨(subsets B K).1, ?_⟩⟩
  have ht : ∀ a b c : Set D, a ⊆ b → b ⊆ c → a ⊆ c := fun _ _ _ h k _ hd => k (h hd)
  exact (preorder_exp _ _ (subsets B K).1 B K (Bᶜ ∪ K)).mpr
    ((two_way (fun _ _ h => h) ht (subsets B K).1 B K _).mp (subsets B K).2)

/-- cat.exponentials.entailment.proof. `truth m X` says that `X` is true in the structure `m`. -/
theorem entailment {M : Type v} {S : Type u} (truth : M → S → Prop) (conj imp : S → S → S)
    (hc : ∀ X Y m, truth m (conj X Y) ↔ truth m X ∧ truth m Y)
    (hi : ∀ X Y m, truth m (imp X Y) ↔ (¬ truth m X ∨ truth m Y)) :
    (∀ B K : S, (∀ X, Entails truth (conj X B) K ↔ Entails truth X (imp B K)) ∧
      Entails truth (conj (imp B K) B) K ∧
      ∃ (p₁ : (show Sentences truth from conj (imp B K) B) ⟶ (show Sentences truth from imp B K))
        (p₂ : (show Sentences truth from conj (imp B K) B) ⟶ (show Sentences truth from B))
        (ev : (show Sentences truth from conj (imp B K) B) ⟶ (show Sentences truth from K)),
        Exponential p₁ p₂ ev) ∧
    HasExponentials (Sentences truth) := by
  have all (B K : S) : (∀ X, Entails truth (conj X B) K ↔ Entails truth X (imp B K)) ∧
      Entails truth (conj (imp B K) B) K ∧
      ∃ (p₁ : (show Sentences truth from conj (imp B K) B) ⟶ (show Sentences truth from imp B K))
        (p₂ : (show Sentences truth from conj (imp B K) B) ⟶ (show Sentences truth from B))
        (ev : (show Sentences truth from conj (imp B K) B) ⟶ (show Sentences truth from K)),
        Exponential p₁ p₂ ev := by
    have test (X : S) : Entails truth (conj X B) K ↔ Entails truth X (imp B K) := by
      constructor
      · -- Step 2.
        intro h m hX
        by_cases hB : truth m B
        · exact (hi B K m).mpr (Or.inr (h m ((hc X B m).mpr ⟨hX, hB⟩)))
        · exact (hi B K m).mpr (Or.inl hB)
      · -- Step 3.
        intro h m both
        obtain ⟨hX, hB⟩ := (hc X B m).mp both
        exact ((hi B K m).mp (h m hX)).resolve_left fun no => no hB
    -- Step 1.
    have hm (X Y : S) : IsMeet (Entails truth) X Y (conj X Y) := conjunction truth X Y _ (hc X Y)
    have hr := (entails_preorder truth).1
    have ht := (entails_preorder truth).2
    obtain ⟨ev, H⟩ := (preorder_exp hr ht hm B K (imp B K)).mpr ((two_way hr ht hm B K _).mp test)
    exact ⟨test, ev.holds, _, _, ev, H⟩
  exact ⟨all, fun B K => ⟨_, _, (all B K).2.2⟩⟩

end Preorders

/-! ### Two categories without some exponentials -/

/-- cat.exponentials.none, the group with two elements as a category with one object. -/
theorem no_products :
    letI : Category Unit := OneObjectMonoids.ofMonoid Unit (Multiplicative (ZMod 2))
    (∀ {X Y Q : Unit} (p₁ : Q ⟶ X) (p₂ : Q ⟶ Y), ¬ Binary p₁ p₂) ∧
    ∀ {E B K Q : Unit} (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), ¬ Exponential q₁ q₂ ev := by
  let _ : Category Unit := OneObjectMonoids.ofMonoid Unit (Multiplicative (ZMod 2))
  have none {X Y Q : Unit} (p₁ : Q ⟶ X) (p₂ : Q ⟶ Y) : ¬ Binary p₁ p₂ := by
    intro h
    -- An arrow for every pair, and different arrows for different pairs.
    choose u hu _ using fun q : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) => h () q.1 q.2
    have different : Function.Injective
        (u : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) → Multiplicative (ZMod 2)) := by
      intro q q' same
      have same' : u q = u q' := same
      refine Prod.ext ?_ ?_
      · exact (hu q).1.symm.trans ((by rw [same'] : u q ≫ p₁ = u q' ≫ p₁).trans (hu q').1)
      · exact (hu q).2.symm.trans ((by rw [same'] : u q ≫ p₂ = u q' ≫ p₂).trans (hu q').2)
    exact absurd (Fintype.card_le_of_injective (β := Multiplicative (ZMod 2)) u different) (by decide)
  exact ⟨none, fun q₁ q₂ _ h => none q₁ q₂ h.product⟩

/-- cat.exponentials.none, the numbers, and the numbers with one more element above. `⊤` is ∞. -/
theorem numbers :
    (∀ x y : ℕ, IsMeet (· ≤ ·) x y (min x y)) ∧
    (∀ b k : ℕ, k < b → ∀ x, min x b ≤ k ↔ x ≤ k) ∧
    (∀ b k : ℕ, b ≤ k → (∀ x, min x b ≤ k) ∧
      ¬ ∃ e, min e b ≤ k ∧ ∀ x, min x b ≤ k → x ≤ e) ∧
    (¬ ∃ top : ℕ, ∀ x, x ≤ top) ∧
    (∀ x y : WithTop ℕ, IsMeet (· ≤ ·) x y (min x y)) ∧
    ∀ b k : WithTop ℕ, (k < b → ∀ x, min x b ≤ k ↔ x ≤ k) ∧ (b ≤ k → ∀ x, min x b ≤ k ↔ x ≤ ⊤) := by
  have low {L : Type} [LinearOrder L] (b k : L) (h : k < b) (x : L) : min x b ≤ k ↔ x ≤ k :=
    ⟨fun hx => (min_le_iff.mp hx).resolve_right (not_le.mpr h), fun hx => (min_le_left x b).trans hx⟩
  have meets {L : Type} [LinearOrder L] (x y : L) : IsMeet (· ≤ ·) x y (min x y) :=
    ⟨⟨min_le_left x y, min_le_right x y⟩, fun _ h k => le_min h k⟩
  refine ⟨meets, low, fun b k h => ?_, ?_, meets, fun b k => ⟨low b k, fun h x => ?_⟩⟩
  · have all (x : ℕ) : min x b ≤ k := (min_le_right x b).trans h
    refine ⟨all, fun ⟨e, _, greatest⟩ => ?_⟩
    exact absurd (greatest (e + 1) (all _)) (by omega)
  · exact fun ⟨top, h⟩ => absurd (h (top + 1)) (by omega)
  · exact ⟨fun _ => le_top, fun _ => (min_le_right x b).trans h⟩

/-- The natural numbers with `≤` as a category. -/
abbrev Numbers : Type := ThinOb (P := ℕ) (r := (· ≤ ·)) le_refl fun _ _ _ => le_trans

/-- The same with one more element above all numbers. -/
abbrev NumbersAndTop : Type := ThinOb (P := WithTop ℕ) (r := (· ≤ ·)) le_refl fun _ _ _ => le_trans

/-- cat.exponentials.none, all parts. The last three parts are about the categories themselves. -/
theorem missing :
    (letI : Category Unit := OneObjectMonoids.ofMonoid Unit (Multiplicative (ZMod 2))
     (∀ {X Y Q : Unit} (p₁ : Q ⟶ X) (p₂ : Q ⟶ Y), ¬ Binary p₁ p₂) ∧
     ∀ {E B K Q : Unit} (q₁ : Q ⟶ E) (q₂ : Q ⟶ B) (ev : Q ⟶ K), ¬ Exponential q₁ q₂ ev) ∧
    ((∀ b k : Numbers, (∃ (e Q : Numbers) (q₁ : Q ⟶ e) (q₂ : Q ⟶ b) (ev : Q ⟶ k), Exponential q₁ q₂ ev) ↔
        @LT.lt ℕ _ k b) ∧
      (∀ b k : ℕ, k < b → ∃ (Q : Numbers) (q₁ : Q ⟶ (show Numbers from k)) (q₂ : Q ⟶ (show Numbers from b))
        (ev : Q ⟶ (show Numbers from k)), Exponential q₁ q₂ ev) ∧
      ¬ ∃ T : Numbers, Terminal T) ∧
    HasExponentials NumbersAndTop := by
  obtain ⟨meet, low, high, noTop, meet', all⟩ := numbers
  have some (b k : ℕ) (h : k < b) := (preorder_exp le_refl (fun _ _ _ => le_trans) meet b k k).mpr
    ((two_way le_refl (fun _ _ _ => le_trans) meet b k k).mp (low b k h))
  refine ⟨no_products, ⟨fun b k => ⟨?_, fun h => ⟨_, _, _, _, some b k h⟩⟩,
    fun b k h => ⟨_, _, _, some b k h⟩, ?_⟩, fun b k => ?_⟩
  · rintro ⟨e, Q, q₁, q₂, ev, H⟩
    by_contra no
    refine (high b k (not_lt.mp no)).2 ⟨e, ?_, fun x hx => ?_⟩
    · exact (high b k (not_lt.mp no)).1 e
    · obtain ⟨p₁, p₂, hP⟩ := (product_iff le_refl (fun _ _ _ => le_trans) x b (@min ℕ _ x b)).mpr (meet x b)
      obtain ⟨h, _⟩ := H.transpose p₁ p₂ hP ⟨hx⟩
      exact h.holds
  · rintro ⟨T, hT⟩
    exact noTop ⟨T, fun x => (hT x).choose.holds⟩
  · rcases lt_or_ge (show WithTop ℕ from k) (show WithTop ℕ from b) with h | h
    · exact ⟨_, _, _, _, (preorder_exp le_refl (fun _ _ _ => le_trans) meet' b k k).mpr
        ((two_way le_refl (fun _ _ _ => le_trans) meet' b k k).mp ((all b k).1 h))⟩
    · exact ⟨_, _, _, _, (preorder_exp le_refl (fun _ _ _ => le_trans) meet' b k ⊤).mpr
        ((two_way le_refl (fun _ _ _ => le_trans) meet' b k ⊤).mp ((all b k).2 h))⟩

/-! ### Ordered sets -/

section Ordered

/-- cat.exponentials.ordered-sets. The monotone functions with the pointwise order, with step 1 of the
proof. -/
def expPre (B : Pre.{u}) (K : Pre.{v}) : Pre.{max u v} where
  carrier := {h : B.carrier → K.carrier // Mono B.rel K.rel h}
  rel h h' := ∀ b, K.rel (h.1 b) (h'.1 b)
  refl h b := K.refl (h.1 b)
  trans _ _ _ h k b := K.trans _ _ _ (h b) (k b)

/-- cat.exponentials.ordered-sets.proof, step 1, partial orders. -/
theorem expPre_partial (B : Pre.{u}) {K : Pre.{v}} (hK : K.IsPartial) : (expPre B K).IsPartial :=
  fun _ _ h k => Subtype.ext (funext fun b => hK _ _ (h b) (k b))

/-- cat.exponentials.ordered-sets.proof, step 2. -/
theorem ev_mono (B : Pre.{u}) (K : Pre.{v}) :
    Mono (prodPre (expPre B K) B).rel K.rel fun p => p.1.1 p.2 := fun p q h =>
  K.trans _ _ _ (p.1.2 _ _ h.2) (h.1 q.2)

/-- cat.exponentials.ordered-sets.proof, steps 3–5, for preordered sets of any three universes. -/
theorem ordered_transpose (A : Pre.{w}) (B : Pre.{u}) (K : Pre.{v}) (f : A.carrier × B.carrier → K.carrier)
    (hf : Mono (prodPre A B).rel K.rel f) :
    ∃! h : A.carrier → (expPre B K).carrier, Mono A.rel (expPre B K).rel h ∧
      ∀ a b, (h a).1 b = f (a, b) := by
  -- Step 3.
  have rows (a : A.carrier) : Mono B.rel K.rel fun b => f (a, b) := fun _ _ h => hf _ _ ⟨A.refl a, h⟩
  -- Step 4.
  have list : Mono A.rel (expPre B K).rel fun a => ⟨fun b => f (a, b), rows a⟩ :=
    fun _ _ h b => hf _ _ ⟨h, B.refl b⟩
  -- Step 5.
  exact ⟨_, ⟨list, fun _ _ => rfl⟩, fun g hg => funext fun a => Subtype.ext (funext fun b => hg.2 a b)⟩

/-- The chosen products of preordered sets. -/
def preChoice : Choice Pre.{v} where
  prod := prodPre
  fst X Y := (⟨Prod.fst, fst_mono X Y⟩ : Arrow _ (prodPre X Y) X)
  snd X Y := (⟨Prod.snd, snd_mono X Y⟩ : Arrow _ (prodPre X Y) Y)
  binary X Y := ordered_sets.{v, v, v}.2.2.1 X Y

/-- The same for partially ordered sets. -/
def posChoice : Choice Pos.{v} where
  prod X Y := ⟨prodPre X.1 Y.1, prodPre_partial X.2 Y.2⟩
  fst X Y := (⟨Prod.fst, fst_mono X.1 Y.1⟩ :
    Arrow _ (⟨prodPre X.1 Y.1, prodPre_partial X.2 Y.2⟩ : {P : Pre.{v} // P.IsPartial}) X)
  snd X Y := (⟨Prod.snd, snd_mono X.1 Y.1⟩ :
    Arrow _ (⟨prodPre X.1 Y.1, prodPre_partial X.2 Y.2⟩ : {P : Pre.{v} // P.IsPartial}) Y)
  binary X Y := ordered_sets.{v, v, v}.2.2.2.1 X Y

/-- Evaluation in `Preord`. -/
def preEv (B K : Pre.{v}) : prodPre (expPre B K) B ⟶ K :=
  (⟨fun p => p.1.1 p.2, ev_mono B K⟩ : Arrow _ (prodPre (expPre B K) B) K)

/-- The exponential in `Pos`. -/
def expPos (B K : Pos.{v}) : Pos.{v} := ⟨expPre B.1 K.1, expPre_partial B.1 K.2⟩

/-- Evaluation in `Pos`. -/
def posEv (B K : Pos.{v}) : posChoice.prod (expPos B K) B ⟶ K :=
  (⟨fun p => p.1.1 p.2, ev_mono B.1 K.1⟩ :
    Arrow (fun P Q : {P : Pre.{v} // P.IsPartial} => Mono P.1.rel Q.1.rel) (posChoice.prod (expPos B K) B) K)

/-- The function under an arrow of `Pos`. -/
def posFn {A B : Pos.{v}} (h : A ⟶ B) : A.1.carrier → B.1.carrier :=
  Arrow.fn (U := fun P : {P : Pre.{v} // P.IsPartial} => P.1.carrier)
    (Adm := fun P Q => Mono P.1.rel Q.1.rel) h

theorem posFn_mono {A B : Pos.{v}} (h : A ⟶ B) : Mono A.1.rel B.1.rel (posFn h) :=
  Arrow.adm (U := fun P : {P : Pre.{v} // P.IsPartial} => P.1.carrier)
    (Adm := fun P Q => Mono P.1.rel Q.1.rel) h

/-- cat.exponentials.ordered-sets, clause 3. -/
theorem preExp (B K : Pre.{v}) : IsExp preChoice (preEv B K) := by
  intro A f
  have read (h : A ⟶ expPre B K) : cross preChoice h B ≫ preEv B K = f ↔
      ∀ a b, (Arrow.fn h a).1 b = Arrow.fn f (a, b) := by
    have hm : Mono (prodPre A B).rel (prodPre (expPre B K) B).rel fun p => (Arrow.fn h p.1, p.2) :=
      fun _ _ k => ⟨Arrow.adm h _ _ k.1, k.2⟩
    have shape : cross preChoice h B = (⟨_, hm⟩ : Arrow _ (prodPre A B) (prodPre (expPre B K) B)) :=
      cross_eq _ _ _ rfl rfl
    rw [shape]
    exact ⟨fun e a b => congrFun (congrArg Arrow.fn e) (a, b), fun e => Arrow.eq fun p => e p.1 p.2⟩
  obtain ⟨h, ⟨hh, value⟩, only⟩ := ordered_transpose A B K (Arrow.fn f) (Arrow.adm f)
  exact ⟨(⟨h, hh⟩ : Arrow _ A (expPre B K)), (read _).mpr value, fun k hk =>
    Arrow.eq (congrFun (only (Arrow.fn k) ⟨Arrow.adm k, (read k).mp hk⟩))⟩

/-- cat.exponentials.ordered-sets, clause 4. Step 6 of the proof. -/
theorem posExp (B K : Pos.{v}) : IsExp posChoice (posEv B K) := by
  intro A f
  have read (h : A ⟶ expPos B K) : cross posChoice h B ≫ posEv B K = f ↔
      ∀ a b, (posFn h a).1 b = posFn f (a, b) := by
    have hm : Mono (prodPre A.1 B.1).rel (prodPre (expPre B.1 K.1) B.1).rel
        fun p => (posFn h p.1, p.2) := fun _ _ k => ⟨posFn_mono h _ _ k.1, k.2⟩
    have shape : cross posChoice h B = (⟨_, hm⟩ :
        Arrow (fun P Q : {P : Pre.{v} // P.IsPartial} => Mono P.1.rel Q.1.rel) (posChoice.prod A B)
          (posChoice.prod (expPos B K) B)) := cross_eq _ _ _ rfl rfl
    rw [shape]
    exact ⟨fun e a b => congrFun (congrArg Arrow.fn e) (a, b), fun e => Arrow.eq fun p => e p.1 p.2⟩
  obtain ⟨h, ⟨hh, value⟩, only⟩ := ordered_transpose A.1 B.1 K.1 (posFn f) (posFn_mono f)
  exact ⟨(⟨h, hh⟩ : Arrow (fun P Q : {P : Pre.{v} // P.IsPartial} => Mono P.1.rel Q.1.rel) A (expPos B K)),
    (read _).mpr value, fun k hk =>
      Arrow.eq (congrFun (only (posFn k)
        ⟨posFn_mono k, (read k).mp hk⟩))⟩

/-- cat.exponentials.ordered-sets, the example. The three monotone functions form a chain, and `(1, 0)`
would spoil evaluation. -/
theorem three_chain :
    let B : Pre.{0} := ⟨Fin 2, (· ≤ ·), le_refl, fun _ _ _ => le_trans⟩
    (∀ h : Fin 2 → Fin 2, Mono B.rel B.rel h ↔ h = ![0, 0] ∨ h = ![0, 1] ∨ h = ![1, 1]) ∧
    (∀ b, (![0, 0] : Fin 2 → Fin 2) b ≤ ![0, 1] b) ∧ (∀ b, (![0, 1] : Fin 2 → Fin 2) b ≤ ![1, 1] b) ∧
    (![0, 0] : Fin 2 → Fin 2) ≠ ![0, 1] ∧ (![0, 1] : Fin 2 → Fin 2) ≠ ![1, 1] ∧
    ((∀ b, (![1, 0] : Fin 2 → Fin 2) b ≤ ![1, 0] b) ∧ (0 : Fin 2) ≤ 1 ∧
      ¬ (![1, 0] : Fin 2 → Fin 2) 0 ≤ (![1, 0] : Fin 2 → Fin 2) 1) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  intro h
  change (∀ a b : Fin 2, a ≤ b → h a ≤ h b) ↔ _
  revert h
  decide

/-- cat.exponentials.ordered-sets.proof, steps 1–6. -/
theorem orderedSets :
    (∀ (B : Pre.{u}) (K : Pre.{v}), K.IsPartial → (expPre B K).IsPartial) ∧
    (∀ (B : Pre.{u}) (K : Pre.{v}), Mono (prodPre (expPre B K) B).rel K.rel fun p => p.1.1 p.2) ∧
    (∀ (A : Pre.{w}) (B : Pre.{u}) (K : Pre.{v}) (f : A.carrier × B.carrier → K.carrier),
      Mono (prodPre A B).rel K.rel f → ∃! h : A.carrier → (expPre B K).carrier,
        Mono A.rel (expPre B K).rel h ∧ ∀ a b, (h a).1 b = f (a, b)) ∧
    (∀ B K : Pre.{v}, Exponential (preChoice.fst (expPre B K) B) (preChoice.snd (expPre B K) B) (preEv B K)) ∧
    (∀ B K : Pos.{v}, Exponential (posChoice.fst (expPos B K) B) (posChoice.snd (expPos B K) B) (posEv B K)) ∧
    HasExponentials Pre.{v} ∧ HasExponentials Pos.{v} ∧
    ∀ (B : Pre.{u}) (K : Pre.{v}), IsEmpty B.carrier → ∃! _h : (expPre B K).carrier, True := by
  refine ⟨fun B K => expPre_partial B, ev_mono, ordered_transpose,
    fun B K => (exponential_iff _).mpr (preExp B K), fun B K => (exponential_iff _).mpr (posExp B K),
    (hasExponentials_iff _).mpr fun B K => ⟨_, _, preExp B K⟩,
    (hasExponentials_iff _).mpr fun B K => ⟨_, _, posExp B K⟩, fun B K none => ?_⟩
  exact ⟨⟨fun b => none.elim b, fun b => none.elim b⟩, trivial,
    fun _ _ => Subtype.ext (funext fun b => none.elim b)⟩

end Ordered

/-! ### Graphs -/

section Graphs

/-- Homomorphisms with equal components are equal, for graphs of any universes. -/
theorem homEq {G : Graph.{u, w}} {H : Graph.{u', w'}} {f g : Hom G H} (hV : f.onV = g.onV)
    (hE : f.onE = g.onE) : f = g := by
  obtain ⟨fV, fE, _, _⟩ := f
  obtain ⟨gV, gE, _, _⟩ := g
  obtain rfl : fV = gV := hV
  obtain rfl : fE = gE := hE
  rfl

/-- cat.exponentials.graphs. An edge is a triple `(σ, θ, τ)`. -/
def expGraph (G : Graph.{u, w}) (H : Graph.{u', w'}) : Graph.{max u u', max u u' w w'} where
  V := G.V → H.V
  E := {p : (G.V → H.V) × (G.E → H.E) × (G.V → H.V) //
    ∀ e, H.s (p.2.1 e) = p.1 (G.s e) ∧ H.t (p.2.1 e) = p.2.2 (G.t e)}
  s p := p.1.1
  t p := p.1.2.2

/-- cat.exponentials.graphs.proof, step 1. -/
def graphEv (G : Graph.{u, w}) (H : Graph.{u', w'}) : Hom (prodGraph (expGraph G H) G) H where
  onV p := p.1 p.2
  onE p := p.1.1.2.1 p.2
  source := funext fun p => (p.1.2 p.2).1
  target := funext fun p => (p.1.2 p.2).2

/-- cat.exponentials.graphs.proof, steps 2 and 3, for graphs of any universes. -/
theorem graph_transpose (A : Graph.{v, t}) (G : Graph.{u, w}) (H : Graph.{u', w'}) (f : Hom (prodGraph A G) H) :
    ∃! h : Hom A (expGraph G H), (∀ a x, h.onV a x = f.onV (a, x)) ∧
      ∀ d e, (h.onE d).1.2.1 e = f.onE (d, e) := by
  -- Step 3. The triple is an edge.
  have edge (d : A.E) : ∀ e, H.s (f.onE (d, e)) = f.onV (A.s d, G.s e) ∧
      H.t (f.onE (d, e)) = f.onV (A.t d, G.t e) :=
    fun e => ⟨congrFun f.source (d, e), congrFun f.target (d, e)⟩
  refine ⟨⟨fun a x => f.onV (a, x), fun d => ⟨(fun x => f.onV (A.s d, x), fun e => f.onE (d, e),
    fun x => f.onV (A.t d, x)), edge d⟩, rfl, rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  -- Step 2. The only candidate.
  rintro k ⟨onV, onE⟩
  have vertices : k.onV = fun a x => f.onV (a, x) := funext fun a => funext (onV a)
  refine homEq vertices (funext fun d => Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact (congrFun k.source d).trans (congrFun vertices (A.s d))
  · exact funext (onE d)
  · exact (congrFun k.target d).trans (congrFun vertices (A.t d))

/-- The chosen products of graphs. -/
def graphChoice : Choice Graph.{v, v} where
  prod := prodGraph
  fst := graphFst
  snd := graphSnd
  binary := graph_binary

/-- cat.exponentials.graphs, clause 2. -/
theorem graphExp (G H : Graph.{v, v}) :
    IsExp graphChoice (E := expGraph G H) (B := G) (K := H) (graphEv G H) := by
  intro A f
  have read (h : A ⟶ expGraph G H) : cross graphChoice h G ≫ graphEv G H = f ↔
      (∀ a x, Hom.onV h a x = Hom.onV f (a, x)) ∧ ∀ d e, (Hom.onE h d).1.2.1 e = Hom.onE f (d, e) := by
    let m : Hom (prodGraph A G) (prodGraph (expGraph G H) G) :=
      ⟨fun p => (Hom.onV h p.1, p.2), fun p => (Hom.onE h p.1, p.2),
        funext fun p => Prod.ext (congrFun (Hom.source h) p.1) rfl,
        funext fun p => Prod.ext (congrFun (Hom.target h) p.1) rfl⟩
    have shape : cross graphChoice h G = m := cross_eq _ _ _ rfl rfl
    rw [shape]
    exact ⟨fun e => ⟨fun a x => congrFun (congrArg Hom.onV e) (a, x),
      fun d y => congrFun (congrArg Hom.onE e) (d, y)⟩,
      fun e => Hom.eq (funext fun p => e.1 p.1 p.2) (funext fun p => e.2 p.1 p.2)⟩
  obtain ⟨h, value, only⟩ := graph_transpose A G H f
  exact ⟨h, (read h).mpr value, fun k hk => only k ((read k).mp hk)⟩

/-- cat.exponentials.graphs. The loop of a homomorphism. -/
def loop {G : Graph.{u, w}} {H : Graph.{u', w'}} (φ : Hom G H) : (expGraph G H).E :=
  ⟨(φ.onV, φ.onE, φ.onV), fun e => ⟨congrFun φ.source e, congrFun φ.target e⟩⟩

/-- cat.exponentials.graphs.proof, steps 1–3, with the remark on loops and the example. -/
theorem graphs :
    (∀ (A : Graph.{v, t}) (G : Graph.{u, w}) (H : Graph.{u', w'}) (f : Hom (prodGraph A G) H),
      ∃! h : Hom A (expGraph G H), (∀ a x, h.onV a x = f.onV (a, x)) ∧
        ∀ d e, (h.onE d).1.2.1 e = f.onE (d, e)) ∧
    (∀ G H : Graph.{v, v}, Exponential (C := Graph.{v, v}) (E := expGraph G H) (B := G) (K := H)
      (graphFst (expGraph G H) G) (graphSnd (expGraph G H) G) (graphEv G H)) ∧
    HasExponentials Graph.{v, v} ∧
    (∀ (G : Graph.{u, w}) (H : Graph.{u', w'}),
      (∀ φ : Hom G H, (expGraph G H).s (loop φ) = φ.onV ∧ (expGraph G H).t (loop φ) = φ.onV) ∧
      ∀ l : (expGraph G H).E, (expGraph G H).s l = (expGraph G H).t l → ∃! φ : Hom G H, loop φ = l) ∧
    ∀ H : Graph.{u', w'}, let G : Graph.{0, 0} := ⟨Unit, Empty, Empty.elim, Empty.elim⟩
      Function.Bijective (fun σ : (expGraph G H).V => σ ()) ∧
      ∀ σ τ : (expGraph G H).V, ∃! l : (expGraph G H).E, (expGraph G H).s l = σ ∧ (expGraph G H).t l = τ := by
  refine ⟨graph_transpose, fun G H => (exponential_iff (c := graphChoice) _).mpr (graphExp G H),
    (hasExponentials_iff graphChoice).mpr fun G H => ⟨_, _, graphExp G H⟩,
    fun G H => ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩, fun H => ⟨⟨fun σ τ h => funext fun _ => h, fun x => ⟨fun _ => x, rfl⟩⟩, ?_⟩⟩
  · rintro ⟨⟨σ, θ, τ⟩, h⟩ same
    obtain rfl : σ = τ := same
    refine ⟨⟨σ, θ, funext fun e => (h e).1, funext fun e => (h e).2⟩, rfl, fun φ hφ => ?_⟩
    have whole := congrArg Subtype.val hφ
    exact homEq (congrArg Prod.fst whole) (congrArg (fun p => p.2.1) whole)
  · intro σ τ
    refine ⟨⟨(σ, fun e => e.elim, τ), fun e => e.elim⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨⟨σ', θ, τ'⟩, h⟩ ⟨rfl, rfl⟩
    exact Subtype.ext (Prod.ext rfl (Prod.ext (funext fun e => e.elim) rfl))

end Graphs

/-! ### Sets with an idempotent -/

section Idempotents

/-- cat.exponentials.idempotents. The pairs `(p, q)`. -/
def Pairs {X : Type u} {Y : Type v} (e : X → X) (d : Y → Y) : Type (max u v) :=
  {z : (X → Y) × (X → Y) // d ∘ z.1 = z.2 ∘ e ∧ d ∘ z.2 = z.2 ∘ e}

/-- cat.exponentials.idempotents.proof, step 1. The function `ε`. -/
def settle {X : Type u} {Y : Type v} (e : X → X) (d : Y → Y) (z : Pairs e d) : Pairs e d :=
  ⟨(z.1.2, z.1.2), z.2.2, z.2.2⟩

/-- cat.exponentials.idempotents.proof, step 1. `ε` is idempotent and evaluation is a map. -/
theorem settle_laws {X : Type u} {Y : Type v} (e : X → X) (d : Y → Y) :
    settle e d ∘ settle e d = settle e d ∧
    ∀ (z : Pairs e d) (x : X), (settle e d z).1.1 (e x) = d (z.1.1 x) :=
  ⟨rfl, fun z x => (congrFun z.2.1 x).symm⟩

/-- cat.exponentials.idempotents.proof, steps 2–4, for sets of any three universes. -/
theorem idem_transpose {A : Type w} {X : Type u} {Y : Type v} {α : A → A} {e : X → X} {d : Y → Y}
    (hα : α ∘ α = α) (f : A × X → Y) (hf : ∀ a x, f (α a, e x) = d (f (a, x))) :
    ∃! h : A → Pairs e d, h ∘ α = settle e d ∘ h ∧ ∀ a x, (h a).1.1 x = f (a, x) := by
  have twice (a : A) : α (α a) = α a := congrFun hα a
  -- Step 3. The decisive step.
  have member (a : A) : d ∘ (fun x => f (a, x)) = (fun x => f (α a, x)) ∘ e ∧
      d ∘ (fun x => f (α a, x)) = (fun x => f (α a, x)) ∘ e := by
    refine ⟨funext fun x => (hf a x).symm, funext fun x => ?_⟩
    have again := hf (α a) x
    rw [twice] at again
    exact again.symm
  refine ⟨fun a => ⟨(fun x => f (a, x), fun x => f (α a, x)), member a⟩, ⟨?_, fun _ _ => rfl⟩, ?_⟩
  · -- Step 4.
    funext a
    refine Subtype.ext (Prod.ext rfl (funext fun x => ?_))
    exact congrArg (fun b => f (b, x)) (twice a)
  · -- Step 2.
    rintro k ⟨map, value⟩
    funext a
    have first (b : A) : (k b).1.1 = fun x => f (b, x) := funext (value b)
    refine Subtype.ext (Prod.ext (first a) ?_)
    have moved : (k (α a)).1.1 = (k a).1.2 := congrArg (fun z => z.1.1) (congrFun map a)
    exact moved.symm.trans (first (α a))

/-- The chosen products. -/
def idemChoice : Choice IdemSet.{v} where
  prod := prodIdem
  fst := idemFst
  snd := idemSnd
  binary := idem_binary

/-- cat.exponentials.idempotents. The object `(E, ε)`. -/
def expIdem (X Y : IdemSet.{v}) : IdemSet.{v} := ⟨Pairs X.e Y.e, settle X.e Y.e, (settle_laws _ _).1⟩

/-- Evaluation as an arrow. -/
def idemEv (X Y : IdemSet.{v}) : prodIdem (expIdem X Y) X ⟶ Y :=
  (⟨fun p => p.1.1.1 p.2, funext fun p : Pairs X.e Y.e × X.carrier => (settle_laws X.e Y.e).2 p.1 p.2⟩ :
    Arrow _ (prodIdem (expIdem X Y) X) Y)

/-- cat.exponentials.idempotents, clause 2. -/
theorem idemExp (X Y : IdemSet.{v}) : IsExp idemChoice (idemEv X Y) := by
  intro A f
  have read (h : A ⟶ expIdem X Y) : cross idemChoice h X ≫ idemEv X Y = f ↔
      ∀ a x, (Arrow.fn h a).1.1 x = Arrow.fn f (a, x) := by
    let m : prodIdem A X ⟶ prodIdem (expIdem X Y) X :=
      (⟨fun p => (Arrow.fn h p.1, p.2), by
          have law := Arrow.adm h
          exact funext fun p => Prod.ext (congrFun law p.1) rfl⟩ :
        Arrow _ (prodIdem A X) (prodIdem (expIdem X Y) X))
    have shape : cross idemChoice h X = m := cross_eq _ _ _ rfl rfl
    rw [shape]
    exact ⟨fun e a b => congrFun (congrArg Arrow.fn e) (a, b), fun e => Arrow.eq fun p => e p.1 p.2⟩
  obtain ⟨h, ⟨hh, value⟩, only⟩ := idem_transpose (d := Y.e) A.idem (Arrow.fn f)
    fun a x => congrFun (Arrow.adm f) (a, x)
  exact ⟨(⟨h, hh⟩ : Arrow _ A (expIdem X Y)), (read _).mpr value, fun k hk =>
    Arrow.eq (congrFun (only (Arrow.fn k) ⟨Arrow.adm k, (read k).mp hk⟩))⟩

/-- cat.exponentials.idempotents.proof, steps 1–4, with the fixed elements and the example. -/
theorem idempotents :
    (∀ {X : Type u} {Y : Type v} (e : X → X) (d : Y → Y), settle e d ∘ settle e d = settle e d ∧
      ∀ (z : Pairs e d) (x : X), (settle e d z).1.1 (e x) = d (z.1.1 x)) ∧
    (∀ {A : Type w} {X : Type u} {Y : Type v} {α : A → A} {e : X → X} {d : Y → Y}, α ∘ α = α →
      ∀ f : A × X → Y, (∀ a x, f (α a, e x) = d (f (a, x))) →
      ∃! h : A → Pairs e d, h ∘ α = settle e d ∘ h ∧ ∀ a x, (h a).1.1 x = f (a, x)) ∧
    (∀ X Y : IdemSet.{v}, Exponential (idemFst (expIdem X Y) X) (idemSnd (expIdem X Y) X) (idemEv X Y)) ∧
    HasExponentials IdemSet.{v} ∧
    -- The fixed elements are the pairs (q, q), one for every map q.
    (∀ {X : Type u} {Y : Type v} (e : X → X) (d : Y → Y),
      (∀ z : Pairs e d, settle e d z = z ↔ z.1.1 = z.1.2) ∧
      ∀ q : X → Y, Commutes e d q ↔ ∃ z : Pairs e d, settle e d z = z ∧ z.1 = (q, q)) ∧
    -- The exponent with one element.
    ∀ {Y : Type v} (d : Y → Y), d ∘ d = d →
      Function.Bijective (fun z : Pairs (id : Unit → Unit) d => z.1.1 ()) ∧
      (∀ z : Pairs (id : Unit → Unit) d, (settle id d z).1.1 () = d (z.1.1 ())) ∧
      ∀ y, (∃ z : Pairs (id : Unit → Unit) d, settle id d z = z ∧ z.1.1 () = y) ↔ d y = y := by
  refine ⟨settle_laws, idem_transpose, fun X Y => (exponential_iff (c := idemChoice) _).mpr (idemExp X Y),
    (hasExponentials_iff idemChoice).mpr fun X Y => ⟨_, _, idemExp X Y⟩, fun e d => ⟨fun z => ?_, fun q => ?_⟩,
    fun {Y} d hd => ?_⟩
  · exact ⟨fun h => (congrArg (fun z => z.1.1) h).symm, fun h => Subtype.ext (Prod.ext h.symm rfl)⟩
  · exact ⟨fun h => ⟨⟨(q, q), h.symm, h.symm⟩, rfl, rfl⟩, fun ⟨z, _, hz⟩ => by
      have law := z.2.2
      rw [hz] at law
      exact law.symm⟩
  · have second (z : Pairs (id : Unit → Unit) d) : z.1.2 () = d (z.1.1 ()) := (congrFun z.2.1 ()).symm
    have inj : Function.Injective fun z : Pairs (id : Unit → Unit) d => z.1.1 () := by
      intro z z' h
      refine Subtype.ext (Prod.ext (funext fun _ => h) (funext fun _ => ?_))
      exact (second z).trans ((congrArg d h).trans (second z').symm)
    let at' (y : Y) : Pairs (id : Unit → Unit) d :=
      ⟨(fun _ => y, fun _ => d y), rfl, funext fun _ => congrFun hd y⟩
    refine ⟨⟨inj, fun y => ⟨at' y, rfl⟩⟩, second, fun y => ⟨?_, fun h => ⟨at' y, ?_, rfl⟩⟩⟩
    · rintro ⟨z, fixed, rfl⟩
      exact (second z).symm.trans (congrArg (fun z => z.1.1 ()) fixed)
    · exact inj h

end Idempotents

end Arche.Lessons.Category.ExponentialExamples
