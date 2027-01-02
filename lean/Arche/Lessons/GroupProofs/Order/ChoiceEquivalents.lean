import Mathlib.Order.Defs.PartialOrder
import Mathlib.Data.Set.Defs
import Mathlib.Tactic.TypeStar

/-!
# The equivalents of the axiom of choice

The five principles AC, Z, H, W and T are stated for all sets of one universe, and the implications
AC → H → Z → T → AC and Z → W → AC are proved from the premise of each implication alone. In
Lean the axiom of choice is a theorem of the ambient logic, so an equivalence says nothing unless
its proof avoids `Classical.choice`. Everything in this file does: the main theorem depends on
propositional and quotient extensionality only. As Lean obtains the excluded middle from choice, the
excluded middle, which belongs to the logic of ZF, is written as the premise `em`.

A choice function is its graph, a set of pairs, as in the prose. The finite subsets of a set are
those listed by a list.
-/

namespace Arche.Lessons.GroupProofs.Order.ChoiceEquivalents

universe u

/-! ### The five principles -/

/-- A chain: a nonempty subset in which any two elements are comparable. -/
def Chain {P : Type*} [PartialOrder P] (C : Set P) : Prop :=
  (∃ x, x ∈ C) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

/-- A chain that no other chain contains. -/
def MaximalChain {P : Type*} [PartialOrder P] (C : Set P) : Prop :=
  Chain C ∧ ∀ D : Set P, Chain D → C ⊆ D → D = C

/-- `s` is the supremum of `C`. -/
def Supremum {P : Type*} [PartialOrder P] (C : Set P) (s : P) : Prop :=
  (∀ x ∈ C, x ≤ s) ∧ ∀ t, (∀ x ∈ C, x ≤ t) → s ≤ t

/-- `R` is the graph of a choice function for the family `S`: every index `i` is the first entry of
exactly one pair of `R`, and the second entry lies in `S i`. -/
def ChoiceFunction {I X : Type*} (S : I → Set X) (R : Set (I × X)) : Prop :=
  ∀ i, ∃ x, (i, x) ∈ R ∧ x ∈ S i ∧ ∀ y, (i, y) ∈ R → y = x

/-- `r` is a well-ordering of `X`: a total order in which every nonempty subset has a least
element. -/
def WellOrdering {X : Type*} (r : X → X → Prop) : Prop :=
  (∀ x, r x x) ∧ (∀ x y, r x y → r y x → x = y) ∧ (∀ x y z, r x y → r y z → r x z) ∧
    (∀ x y, r x y ∨ r y x) ∧ ∀ S : Set X, (∃ x, x ∈ S) → ∃ m, m ∈ S ∧ ∀ s, s ∈ S → r m s

/-- `F` is the set of the members of a list. -/
def FiniteSet {X : Type*} (F : Set X) : Prop := ∃ l : List X, ∀ x, x ∈ F ↔ x ∈ l

/-- `𝓕` has finite character, for a given notion `fin` of finite subset. -/
def FiniteCharacter {X : Type*} (fin : Set X → Prop) (𝓕 : Set (Set X)) : Prop :=
  ∀ S : Set X, S ∈ 𝓕 ↔ ∀ F : Set X, fin F → F ⊆ S → F ∈ 𝓕

/-- `M` is a member of `𝓕` that no other member contains. -/
def MaximalMember {X : Type*} (𝓕 : Set (Set X)) (M : Set X) : Prop :=
  M ∈ 𝓕 ∧ ∀ B ∈ 𝓕, M ⊆ B → B = M

/-- The axiom of choice: every family of nonempty sets has a choice function. -/
def AC : Prop := ∀ (I X : Type u) (S : I → Set X), (∀ i, ∃ x, x ∈ S i) → ∃ R, ChoiceFunction S R

/-- Zorn's lemma. -/
def Z : Prop := ∀ (P : Type u) [PartialOrder P], (∃ _ : P, True) →
  (∀ C : Set P, Chain C → ∃ b, ∀ x ∈ C, x ≤ b) → ∃ m : P, ∀ x, m ≤ x → x = m

/-- Hausdorff's maximality principle. -/
def H : Prop := ∀ (P : Type u) [PartialOrder P] (C : Set P), Chain C →
  ∃ D, MaximalChain D ∧ C ⊆ D

/-- The well-ordering theorem. -/
def W : Prop := ∀ X : Type u, ∃ r : X → X → Prop, WellOrdering r

/-- Tukey's lemma. -/
def T : Prop := ∀ (X : Type u) (𝓕 : Set (Set X)), (∃ A, A ∈ 𝓕) → FiniteCharacter FiniteSet 𝓕 →
  (∃ M, MaximalMember 𝓕 M) ∧ ∀ A ∈ 𝓕, ∃ M, MaximalMember 𝓕 M ∧ A ⊆ M

/-! ### The fixed-point theorem of Bourbaki and Witt -/

section Tower

variable {P : Type u} [PartialOrder P]

/-- The least tower over `a`: it contains `a`, and it is closed under `f` and under suprema of
chains. -/
inductive Tower (f : P → P) (a : P) : P → Prop
  | base : Tower f a a
  | step (x : P) : Tower f a x → Tower f a (f x)
  | sup (C : Set P) (s : P) : Chain C → (∀ x ∈ C, Tower f a x) → Supremum C s → Tower f a s

theorem tower_above {f : P → P} (hf : ∀ x, x ≤ f x) {a x : P} (h : Tower f a x) : a ≤ x := by
  induction h with
  | base => exact le_refl a
  | step x _ ih => exact le_trans ih (hf x)
  | sup C s hC _ hs ih =>
    obtain ⟨x, hx⟩ := hC.1
    exact le_trans (ih x hx) (hs.1 x hx)

/-- If `c` satisfies `f x ≤ c` for all `x < c` in the tower, then no element of the tower lies
strictly between `c` and `f c`, or is incomparable with them. -/
theorem tower_split (em : ∀ p : Prop, p ∨ ¬p) {f : P → P} (hf : ∀ x, x ≤ f x) {a c : P}
    (hac : a ≤ c) (hc : ∀ x, Tower f a x → x ≤ c → x ≠ c → f x ≤ c) {x : P} (h : Tower f a x) :
    x ≤ c ∨ f c ≤ x := by
  induction h with
  | base => exact Or.inl hac
  | step x hx ih =>
    rcases ih with h | h
    · rcases em (x = c) with e | e
      · exact Or.inr (e ▸ le_refl (f x))
      · exact Or.inl (hc x hx h e)
    · exact Or.inr (le_trans h (hf x))
  | sup C s _ _ hs ih =>
    rcases em (∃ x, x ∈ C ∧ f c ≤ x) with ⟨x, hx, h⟩ | h
    · exact Or.inr (le_trans h (hs.1 x hx))
    · refine Or.inl (hs.2 c fun x hx => ?_)
      rcases ih x hx with h' | h'
      · exact h'
      · exact absurd ⟨x, hx, h'⟩ h

/-- Every element of the tower has the property used in `tower_split`. -/
theorem tower_extreme (em : ∀ p : Prop, p ∨ ¬p) {f : P → P} (hf : ∀ x, x ≤ f x) {a c : P}
    (h : Tower f a c) : ∀ x, Tower f a x → x ≤ c → x ≠ c → f x ≤ c := by
  induction h with
  | base => exact fun x hx hxa hne => absurd (le_antisymm hxa (tower_above hf hx)) hne
  | step c hc ih =>
    intro x hx hxc hne
    rcases tower_split em hf (tower_above hf hc) ih hx with h | h
    · rcases em (x = c) with e | e
      · exact e ▸ le_refl (f x)
      · exact le_trans (ih x hx h e) (hf c)
    · exact absurd (le_antisymm hxc h) hne
  | sup C s hC hCt hs ih =>
    intro x hx hxs hne
    rcases em (∃ c, c ∈ C ∧ ¬ f c ≤ x) with ⟨c, hc, hcx⟩ | h
    · have hac := tower_above hf (hCt c hc)
      have hxc : x ≤ c := (tower_split em hf hac (ih c hc) hx).resolve_right hcx
      rcases em (x = c) with e | e
      · subst e
        rcases tower_split em hf hac (ih x hc) (Tower.sup C s hC hCt hs) with h | h
        · exact absurd (le_antisymm hxs h) hne
        · exact h
      · exact le_trans (ih c hc x hx hxc e) (hs.1 c hc)
    · refine absurd (le_antisymm hxs (hs.2 x fun c hc => ?_)) hne
      rcases em (f c ≤ x) with h' | h'
      · exact le_trans (hf c) h'
      · exact absurd ⟨c, hc, h'⟩ h

/-- The fixed-point theorem of Bourbaki and Witt, without choice: the least tower is a chain, and
its supremum is a fixed point. -/
theorem bourbaki_witt (em : ∀ p : Prop, p ∨ ¬p) (hsup : ∀ C : Set P, Chain C → ∃ s, Supremum C s)
    (f : P → P) (hf : ∀ x, x ≤ f x) (a : P) : ∃ m, a ≤ m ∧ f m = m := by
  have hch : Chain {x | Tower f a x} := by
    refine ⟨⟨a, Tower.base⟩, fun x hx y hy => ?_⟩
    rcases tower_split em hf (tower_above hf hy) (tower_extreme em hf hy) hx with h | h
    · exact Or.inl h
    · exact Or.inr (le_trans (hf y) h)
  obtain ⟨m, hm⟩ := hsup _ hch
  have hmt : Tower f a m := Tower.sup _ m hch (fun _ h => h) hm
  exact ⟨m, hm.1 a Tower.base, le_antisymm (hm.1 _ (Tower.step m hmt)) (hf m)⟩

end Tower

/-! ### AC ⇒ H -/

section Hausdorff

variable {P : Type u} [PartialOrder P]

/-- The poset `𝓒` of chains that contain `C₀`. -/
structure ChainAbove (C₀ : Set P) where
  /-- The underlying set. -/
  carrier : Set P
  chain : Chain carrier
  above : C₀ ⊆ carrier

theorem ChainAbove.ext {C₀ : Set P} {K L : ChainAbove C₀} (h : K.carrier = L.carrier) : K = L := by
  cases K; cases L; cases h; rfl

instance (C₀ : Set P) : PartialOrder (ChainAbove C₀) where
  le K L := ∀ x, x ∈ K.carrier → x ∈ L.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h h' x hx := h' x (h x hx)
  le_antisymm K L h h' := ChainAbove.ext (Set.ext fun x => ⟨h x, h' x⟩)

/-- The union of a chain of chains is its supremum. -/
theorem union_of_chains (C₀ : Set P) (𝓚 : Set (ChainAbove C₀)) (h𝓚 : Chain 𝓚) :
    ∃ L, Supremum 𝓚 L := by
  refine ⟨⟨{x | ∃ K, K ∈ 𝓚 ∧ x ∈ K.carrier}, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨K, hK⟩ := h𝓚.1
    obtain ⟨x, hx⟩ := K.chain.1
    exact ⟨x, K, hK, hx⟩
  · rintro x ⟨K₁, hK₁, hx⟩ y ⟨K₂, hK₂, hy⟩
    rcases h𝓚.2 K₁ hK₁ K₂ hK₂ with h | h
    · exact K₂.chain.2 x (h x hx) y hy
    · exact K₁.chain.2 x hx y (h y hy)
  · intro x hx
    obtain ⟨K, hK⟩ := h𝓚.1
    exact ⟨K, hK, K.above hx⟩
  · exact fun K hK x hx => ⟨K, hK, hx⟩
  · rintro L hL x ⟨K, hK, hx⟩
    exact hL K hK x hx

/-- `K ∪ {x}`. -/
def adjoin {X : Type*} (K : Set X) (x : X) : Set X := {y | y ∈ K ∨ y = x}

/-- `K⁺`: the elements outside `K` that can be added to the chain `K`. -/
def addable (K : Set P) : Set P := {x | x ∉ K ∧ Chain (adjoin K x)}

/-- The enlargement `g`: add to `K` the chosen element of `K⁺`, if there is one. The choice function
is the graph `R`. -/
def enlarge (R : Set ({A : Set P // ∃ x, x ∈ A} × P)) (K : Set P) : Set P :=
  {x | x ∈ K ∨ ∃ h : ∃ y, y ∈ addable K, (⟨addable K, h⟩, x) ∈ R}

/-- AC ⇒ H, through a choice function on the nonempty subsets of `P` and the fixed-point
theorem. -/
theorem hausdorff_of_choice (em : ∀ p : Prop, p ∨ ¬p) (hAC : AC.{u}) : H.{u} := by
  intro P _ C₀ hC₀
  obtain ⟨R, hR⟩ := hAC {A : Set P // ∃ x, x ∈ A} P (fun A => A.1) (fun A => A.2)
  have hmem : ∀ A x, (A, x) ∈ R → x ∈ A.1 := by
    intro A x hx
    obtain ⟨y, -, hyA, huniq⟩ := hR A
    rw [huniq x hx]; exact hyA
  have hchain : ∀ K : Set P, Chain K → Chain (enlarge R K) := by
    intro K hK
    refine ⟨hK.1.elim fun x hx => ⟨x, Or.inl hx⟩, ?_⟩
    rintro x (hx | ⟨h, hx⟩) y (hy | ⟨h', hy⟩)
    · exact hK.2 x hx y hy
    · exact (hmem _ _ hy).2.2 x (Or.inl hx) y (Or.inr rfl)
    · exact (hmem _ _ hx).2.2 x (Or.inr rfl) y (Or.inl hy)
    · obtain ⟨z, -, -, huniq⟩ := hR ⟨addable K, h⟩
      rw [huniq x hx, huniq y hy]
      exact Or.inl (le_refl z)
  let g : ChainAbove C₀ → ChainAbove C₀ := fun K =>
    ⟨enlarge R K.carrier, hchain _ K.chain, fun _ hx => Or.inl (K.above hx)⟩
  obtain ⟨K, -, hK⟩ := bourbaki_witt em (union_of_chains C₀) g (fun K x hx => Or.inl hx)
    ⟨C₀, hC₀, fun _ hx => hx⟩
  have hfix : enlarge R K.carrier = K.carrier := congrArg ChainAbove.carrier hK
  -- at a fixed point nothing can be added
  have hempty : ¬ ∃ y, y ∈ addable K.carrier := by
    intro h
    obtain ⟨x, hxR, hx, -⟩ := hR ⟨addable K.carrier, h⟩
    have : x ∈ enlarge R K.carrier := Or.inr ⟨h, hxR⟩
    rw [hfix] at this
    exact hx.1 this
  refine ⟨K.carrier, ⟨K.chain, fun L hL hKL => ?_⟩, K.above⟩
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => hKL hx⟩
  rcases em (x ∈ K.carrier) with h | h
  · exact h
  · refine absurd ⟨x, h, ⟨x, Or.inr rfl⟩, ?_⟩ hempty
    have hsub : ∀ y, y ∈ adjoin K.carrier x → y ∈ L := by
      rintro y (hy | rfl)
      · exact hKL hy
      · exact hx
    exact fun y hy z hz => hL.2 y (hsub y hy) z (hsub z hz)

/-! ### H ⇒ Z -/

/-- An upper bound of a maximal chain is a maximal element. If `p` lies in the maximal chain, it
lies below that element. This is Proof A of Zorn's lemma, for one poset. -/
theorem maximal_above_of_hausdorff (hH : ∀ C : Set P, Chain C → ∃ D, MaximalChain D ∧ C ⊆ D)
    (hb : ∀ C : Set P, Chain C → ∃ b, ∀ x ∈ C, x ≤ b) (p : P) :
    ∃ m, p ≤ m ∧ ∀ x, m ≤ x → x = m := by
  have hp : Chain {x | x = p} := by
    refine ⟨⟨p, rfl⟩, ?_⟩
    rintro x rfl y rfl
    exact Or.inl (le_refl _)
  obtain ⟨K, ⟨hK, hmax⟩, hpK⟩ := hH _ hp
  obtain ⟨m, hm⟩ := hb K hK
  refine ⟨m, hm p (hpK rfl), fun y hy => ?_⟩
  -- `K ∪ {y}` is a chain, so `y ∈ K`
  have hch : Chain (adjoin K y) := by
    refine ⟨⟨y, Or.inr rfl⟩, ?_⟩
    rintro x (hx | rfl) z (hz | rfl)
    · exact hK.2 x hx z hz
    · exact Or.inl (le_trans (hm x hx) hy)
    · exact Or.inr (le_trans (hm z hz) hy)
    · exact Or.inl (le_refl _)
  have hyK : y ∈ K := by
    rw [← hmax _ hch fun x hx => Or.inl hx]
    exact Or.inr rfl
  exact le_antisymm (hm y hyK) hy

theorem zorn_of_hausdorff (hH : H.{u}) : Z.{u} := by
  intro P _ hP hb
  obtain ⟨p, -⟩ := hP
  obtain ⟨m, -, hm⟩ := maximal_above_of_hausdorff (hH P) hb p
  exact ⟨m, hm⟩

end Hausdorff

/-! ### Z ⇒ T -/

section Families

variable {X : Type u}

/-- A nonempty set of subsets, any two of which are comparable under inclusion. -/
def ChainOfSets (𝓚 : Set (Set X)) : Prop :=
  (∃ A, A ∈ 𝓚) ∧ ∀ A ∈ 𝓚, ∀ B ∈ 𝓚, A ⊆ B ∨ B ⊆ A

/-- The union of a set of subsets. -/
def unionOf (𝓚 : Set (Set X)) : Set X := {x | ∃ A, A ∈ 𝓚 ∧ x ∈ A}

/-- `𝓕` contains the union of each of its chains. -/
def ClosedUnderChainUnions (𝓕 : Set (Set X)) : Prop :=
  ∀ 𝓚 : Set (Set X), ChainOfSets 𝓚 → 𝓚 ⊆ 𝓕 → unionOf 𝓚 ∈ 𝓕

/-- `𝓕_A`: the members of `𝓕` that contain `A`. -/
structure MemberAbove (𝓕 : Set (Set X)) (A : Set X) where
  /-- The underlying set. -/
  carrier : Set X
  mem : carrier ∈ 𝓕
  above : A ⊆ carrier

theorem MemberAbove.ext {𝓕 : Set (Set X)} {A : Set X} {B C : MemberAbove 𝓕 A}
    (h : B.carrier = C.carrier) : B = C := by
  cases B; cases C; cases h; rfl

instance (𝓕 : Set (Set X)) (A : Set X) : PartialOrder (MemberAbove 𝓕 A) where
  le K L := ∀ x, x ∈ K.carrier → x ∈ L.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h h' x hx := h' x (h x hx)
  le_antisymm K L h h' := MemberAbove.ext (Set.ext fun x => ⟨h x, h' x⟩)

/-- Zorn's lemma for families of sets, from Zorn's lemma: apply it to the members that contain `A`;
the union of a chain is an upper bound. -/
theorem families_of_zorn (hZ : Z.{u}) (𝓕 : Set (Set X)) (h𝓕 : ClosedUnderChainUnions 𝓕) (A : Set X)
    (hA : A ∈ 𝓕) : ∃ M, MaximalMember 𝓕 M ∧ A ⊆ M := by
  obtain ⟨M, hM⟩ := hZ (MemberAbove 𝓕 A) ⟨⟨A, hA, fun _ h => h⟩, trivial⟩ (by
    intro 𝓒 h𝓒
    -- the sets underlying the chain form a chain of `𝓕`
    let 𝓚 : Set (Set X) := {B | ∃ K, K ∈ 𝓒 ∧ K.carrier = B}
    have h𝓚 : ChainOfSets 𝓚 := by
      refine ⟨h𝓒.1.elim fun K hK => ⟨K.carrier, K, hK, rfl⟩, ?_⟩
      rintro _ ⟨K, hK, rfl⟩ _ ⟨L, hL, rfl⟩
      rcases h𝓒.2 K hK L hL with h | h
      · exact Or.inl fun x hx => h x hx
      · exact Or.inr fun x hx => h x hx
    have hU : unionOf 𝓚 ∈ 𝓕 := h𝓕 𝓚 h𝓚 (by rintro _ ⟨K, -, rfl⟩; exact K.mem)
    have hAU : A ⊆ unionOf 𝓚 := by
      intro x hx
      obtain ⟨K, hK⟩ := h𝓒.1
      exact ⟨K.carrier, ⟨K, hK, rfl⟩, K.above hx⟩
    exact ⟨⟨unionOf 𝓚, hU, hAU⟩, fun K hK x hx => ⟨K.carrier, ⟨K, hK, rfl⟩, hx⟩⟩)
  refine ⟨M.carrier, ⟨M.mem, fun B hB hMB => ?_⟩, M.above⟩
  exact congrArg MemberAbove.carrier
    (hM ⟨B, hB, fun x hx => hMB (M.above hx)⟩ fun x hx => hMB hx)

/-- Finitely many elements of the union of a chain of sets lie in one member. The list is treated
one element at a time: of two members the larger one is kept. -/
theorem list_in_one_member {𝓚 : Set (Set X)} (h𝓚 : ChainOfSets 𝓚) (l : List X)
    (hl : ∀ x, x ∈ l → x ∈ unionOf 𝓚) : ∃ K, K ∈ 𝓚 ∧ ∀ x, x ∈ l → x ∈ K := by
  induction l with
  | nil =>
    obtain ⟨K, hK⟩ := h𝓚.1
    exact ⟨K, hK, fun x hx => nomatch hx⟩
  | cons y l ih =>
    obtain ⟨K, hK, hlK⟩ := ih fun x hx => hl x (List.Mem.tail y hx)
    obtain ⟨L, hL, hyL⟩ := hl y (List.Mem.head l)
    rcases h𝓚.2 K hK L hL with h | h
    · refine ⟨L, hL, fun x hx => ?_⟩
      cases hx with
      | head => exact hyL
      | tail _ hx => exact h (hlK x hx)
    · refine ⟨K, hK, fun x hx => ?_⟩
      cases hx with
      | head => exact h hyL
      | tail _ hx => exact hlK x hx

/-- A family of finite character contains the union of each of its chains. -/
theorem closed_of_finiteCharacter {𝓕 : Set (Set X)} (h𝓕 : FiniteCharacter FiniteSet 𝓕) :
    ClosedUnderChainUnions 𝓕 := by
  intro 𝓚 h𝓚 hsub
  refine (h𝓕 _).mpr fun F hF hFU => ?_
  obtain ⟨l, hl⟩ := hF
  obtain ⟨K, hK, hlK⟩ := list_in_one_member h𝓚 l fun x hx => hFU ((hl x).mpr hx)
  exact (h𝓕 K).mp (hsub hK) F ⟨l, hl⟩ fun x hx => hlK x ((hl x).mp hx)

theorem tukey_of_zorn (hZ : Z.{u}) : T.{u} := by
  intro X 𝓕 hne hfc
  have h := families_of_zorn hZ 𝓕 (closed_of_finiteCharacter hfc)
  obtain ⟨A, hA⟩ := hne
  obtain ⟨M, hM, -⟩ := h A hA
  exact ⟨⟨M, hM⟩, h⟩

end Families

/-! ### T ⇒ AC -/

/-- `g` is a partial choice function: no two pairs of `g` have the same first entry, and
`(i, x) ∈ g` implies `x ∈ S i`. -/
def PartialChoice {I X : Type*} (S : I → Set X) (g : Set (I × X)) : Prop :=
  (∀ i x y, (i, x) ∈ g → (i, y) ∈ g → x = y) ∧ ∀ i x, (i, x) ∈ g → x ∈ S i

theorem partialChoice_finiteCharacter {I X : Type*} (S : I → Set X) :
    FiniteCharacter FiniteSet {g | PartialChoice S g} := by
  intro g
  constructor
  · intro hg F _ hF
    exact ⟨fun i x y hx hy => hg.1 i x y (hF hx) (hF hy), fun i x hx => hg.2 i x (hF hx)⟩
  · intro h
    -- the set of the members of a list of elements of `g` is a partial choice function
    have key : ∀ l : List (I × X), (∀ a, a ∈ l → a ∈ g) → PartialChoice S {a | a ∈ l} :=
      fun l hl => h {a | a ∈ l} ⟨l, fun _ => Iff.rfl⟩ fun a ha => hl a ha
    constructor
    · intro i x y hx hy
      have hp := key [(i, x), (i, y)] (by
        intro a ha
        cases ha with
        | head => exact hx
        | tail _ ha =>
          cases ha with
          | head => exact hy
          | tail _ ha => exact nomatch ha)
      exact hp.1 i x y (List.Mem.head _) (List.Mem.tail _ (List.Mem.head _))
    · intro i x hx
      have hp := key [(i, x)] (by
        intro a ha
        cases ha with
        | head => exact hx
        | tail _ ha => exact nomatch ha)
      exact hp.2 i x (List.Mem.head _)

/-- T ⇒ AC: a maximal partial choice function is defined at every index. -/
theorem choice_of_tukey (em : ∀ p : Prop, p ∨ ¬p) (hT : T.{u}) : AC.{u} := by
  intro I X S hS
  obtain ⟨⟨g, hg, hmax⟩, -⟩ := hT (I × X) {g | PartialChoice S g}
    ⟨{a | False}, fun _ _ _ h => h.elim, fun _ _ h => h.elim⟩ (partialChoice_finiteCharacter S)
  refine ⟨g, fun i => ?_⟩
  rcases em (∃ x, (i, x) ∈ g) with ⟨x, hx⟩ | hno
  · exact ⟨x, hx, hg.2 i x hx, fun y hy => hg.1 i y x hy hx⟩
  · obtain ⟨x, hx⟩ := hS i
    have hbig : PartialChoice S (adjoin g (i, x)) := by
      constructor
      · rintro j y z (hy | hy) (hz | hz)
        · exact hg.1 j y z hy hz
        · cases hz; exact absurd ⟨y, hy⟩ hno
        · cases hy; exact absurd ⟨z, hz⟩ hno
        · cases hy; cases hz; rfl
      · rintro j y (hy | hy)
        · exact hg.2 j y hy
        · cases hy; exact hx
    have heq := hmax _ hbig fun a ha => Or.inl ha
    have hin : (i, x) ∈ adjoin g (i, x) := Or.inr rfl
    rw [heq] at hin
    exact absurd ⟨x, hin⟩ hno

/-! ### Z ⇒ W -/

section WellOrders

variable {X : Type u}

/-- A pair `(A, ≤_A)` of a subset `A` of `X` and a well-ordering of `A`, given as a set of pairs of
elements of `A`. -/
structure WellOrderedSubset (X : Type u) where
  /-- The subset `A`. -/
  carrier : Set X
  /-- The relation `≤_A`. -/
  rel : X → X → Prop
  sub : ∀ x y, rel x y → x ∈ carrier ∧ y ∈ carrier
  refl : ∀ x, x ∈ carrier → rel x x
  antisymm : ∀ x y, rel x y → rel y x → x = y
  trans : ∀ x y z, rel x y → rel y z → rel x z
  total : ∀ x, x ∈ carrier → ∀ y, y ∈ carrier → rel x y ∨ rel y x
  least : ∀ S : Set X, (∀ x, x ∈ S → x ∈ carrier) → (∃ x, x ∈ S) →
    ∃ m, m ∈ S ∧ ∀ s, s ∈ S → rel m s

theorem WellOrderedSubset.ext {A B : WellOrderedSubset X} (h : A.carrier = B.carrier)
    (h' : A.rel = B.rel) : A = B := by
  cases A; cases B; cases h; cases h'; rfl

/-- `(A, ≤_A) ⪯ (B, ≤_B)`: `A ⊆ B`, the order of `B` restricts to that of `A`, and `A` is an initial
segment of `B`. -/
instance : PartialOrder (WellOrderedSubset X) where
  le A B := (∀ x, x ∈ A.carrier → x ∈ B.carrier) ∧
    (∀ x, x ∈ A.carrier → ∀ y, y ∈ A.carrier → (B.rel x y ↔ A.rel x y)) ∧
    ∀ a, a ∈ A.carrier → ∀ b, B.rel b a → b ∈ A.carrier
  le_refl A := ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl, fun a _ b h => (A.sub b a h).1⟩
  le_trans A B C h h' := by
    refine ⟨fun x hx => h'.1 x (h.1 x hx), fun x hx y hy => ?_, fun a ha c hc => ?_⟩
    · exact (h'.2.1 x (h.1 x hx) y (h.1 y hy)).trans (h.2.1 x hx y hy)
    · have hcB : c ∈ B.carrier := h'.2.2 a (h.1 a ha) c hc
      exact h.2.2 a ha c ((h'.2.1 c hcB a (h.1 a ha)).mp hc)
  le_antisymm A B h h' := by
    refine WellOrderedSubset.ext (Set.ext fun x => ⟨h.1 x, h'.1 x⟩) ?_
    funext x y
    refine propext ⟨fun hxy => ?_, fun hxy => ?_⟩
    · obtain ⟨hx, hy⟩ := A.sub x y hxy
      exact (h.2.1 x hx y hy).mpr hxy
    · obtain ⟨hx, hy⟩ := B.sub x y hxy
      exact (h'.2.1 x hx y hy).mpr hxy

/-- A chain of well-ordered subsets has an upper bound, the union with the union of the orders. -/
theorem union_of_wellOrders (em : ∀ p : Prop, p ∨ ¬p) (𝓚 : Set (WellOrderedSubset X))
    (h𝓚 : Chain 𝓚) : ∃ U, ∀ A ∈ 𝓚, A ≤ U := by
  let U : Set X := {x | ∃ A, A ∈ 𝓚 ∧ x ∈ A.carrier}
  let r : X → X → Prop := fun x y => ∃ A, A ∈ 𝓚 ∧ A.rel x y
  -- the union of the orders restricts to the order of each member
  have hres : ∀ A, A ∈ 𝓚 → ∀ x, x ∈ A.carrier → ∀ y, y ∈ A.carrier → (r x y ↔ A.rel x y) := by
    intro A hA x hx y hy
    refine ⟨?_, fun h => ⟨A, hA, h⟩⟩
    rintro ⟨B, hB, hxy⟩
    rcases h𝓚.2 B hB A hA with h | h
    · obtain ⟨hxB, hyB⟩ := B.sub x y hxy
      exact (h.2.1 x hxB y hyB).mpr hxy
    · exact (h.2.1 x hx y hy).mp hxy
  -- two, and three, elements of the union lie in one member
  have htwo : ∀ x, x ∈ U → ∀ y, y ∈ U → ∃ A, A ∈ 𝓚 ∧ x ∈ A.carrier ∧ y ∈ A.carrier := by
    rintro x ⟨A, hA, hx⟩ y ⟨B, hB, hy⟩
    rcases h𝓚.2 A hA B hB with h | h
    · exact ⟨B, hB, h.1 x hx, hy⟩
    · exact ⟨A, hA, hx, h.1 y hy⟩
  have hthree : ∀ x, x ∈ U → ∀ y, y ∈ U → ∀ z, z ∈ U →
      ∃ A, A ∈ 𝓚 ∧ x ∈ A.carrier ∧ y ∈ A.carrier ∧ z ∈ A.carrier := by
    rintro x hx y hy z ⟨B, hB, hz⟩
    obtain ⟨A, hA, hxA, hyA⟩ := htwo x hx y hy
    rcases h𝓚.2 A hA B hB with h | h
    · exact ⟨B, hB, h.1 x hxA, h.1 y hyA, hz⟩
    · exact ⟨A, hA, hxA, hyA, h.1 z hz⟩
  have hsub : ∀ x y, r x y → x ∈ U ∧ y ∈ U := by
    rintro x y ⟨A, hA, hxy⟩
    exact ⟨⟨A, hA, (A.sub x y hxy).1⟩, ⟨A, hA, (A.sub x y hxy).2⟩⟩
  have htotal : ∀ x, x ∈ U → ∀ y, y ∈ U → r x y ∨ r y x := by
    intro x hx y hy
    obtain ⟨A, hA, hxA, hyA⟩ := htwo x hx y hy
    rcases A.total x hxA y hyA with h | h
    · exact Or.inl ⟨A, hA, h⟩
    · exact Or.inr ⟨A, hA, h⟩
  -- each member is an initial segment of the union
  have hinit : ∀ A, A ∈ 𝓚 → ∀ a, a ∈ A.carrier → ∀ u, r u a → u ∈ A.carrier := by
    rintro A hA a ha u ⟨B, hB, hua⟩
    rcases h𝓚.2 B hB A hA with h | h
    · exact h.1 u (B.sub u a hua).1
    · exact h.2.2 a ha u hua
  refine ⟨⟨U, r, hsub, ?_, ?_, ?_, htotal, ?_⟩, fun A hA =>
    ⟨fun x hx => ⟨A, hA, hx⟩, hres A hA, hinit A hA⟩⟩
  · rintro x ⟨A, hA, hx⟩
    exact ⟨A, hA, A.refl x hx⟩
  · intro x y hxy hyx
    obtain ⟨A, hA, hx, hy⟩ := htwo x (hsub x y hxy).1 y (hsub x y hxy).2
    exact A.antisymm x y ((hres A hA x hx y hy).mp hxy) ((hres A hA y hy x hx).mp hyx)
  · intro x y z hxy hyz
    obtain ⟨A, hA, hx, hy, hz⟩ := hthree x (hsub x y hxy).1 y (hsub x y hxy).2 z (hsub y z hyz).2
    exact ⟨A, hA, A.trans x y z ((hres A hA x hx y hy).mp hxy) ((hres A hA y hy z hz).mp hyz)⟩
  · rintro S hSU ⟨s, hs⟩
    obtain ⟨A, hA, hsA⟩ := hSU s hs
    obtain ⟨m, ⟨hmS, hmA⟩, hm⟩ := A.least {x | x ∈ S ∧ x ∈ A.carrier} (fun x hx => hx.2) ⟨s, hs, hsA⟩
    refine ⟨m, hmS, fun t ht => ?_⟩
    rcases em (t ∈ A.carrier) with htA | htA
    · exact ⟨A, hA, hm t ⟨ht, htA⟩⟩
    · rcases htotal m (hSU m hmS) t (hSU t ht) with h | h
      · exact h
      · exact absurd (hinit A hA m hmA t h) htA

/-- A point outside `A` can be put on top of `A`. -/
theorem put_on_top (em : ∀ p : Prop, p ∨ ¬p) (A : WellOrderedSubset X) {x : X}
    (hx : x ∉ A.carrier) : ∃ B : WellOrderedSubset X, A ≤ B ∧ x ∈ B.carrier := by
  let r : X → X → Prop := fun y z => A.rel y z ∨ (y ∈ adjoin A.carrier x ∧ z = x)
  -- a relation that ends in an element of `A` is a relation in `A`
  have hin : ∀ y z, z ∈ A.carrier → r y z → A.rel y z := by
    rintro y z hz (h | ⟨-, rfl⟩)
    · exact h
    · exact absurd hz hx
  have htop : ∀ z, r x z → z = x := by
    rintro z (h | ⟨-, h⟩)
    · exact absurd (A.sub x z h).1 hx
    · exact h
  refine ⟨⟨adjoin A.carrier x, r, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨fun y hy => Or.inl hy, ?_, ?_⟩,
    Or.inr rfl⟩
  · rintro y z (h | ⟨h, rfl⟩)
    · exact ⟨Or.inl (A.sub y z h).1, Or.inl (A.sub y z h).2⟩
    · exact ⟨h, Or.inr rfl⟩
  · rintro y (hy | rfl)
    · exact Or.inl (A.refl y hy)
    · exact Or.inr ⟨Or.inr rfl, rfl⟩
  · rintro y z (h | ⟨-, rfl⟩) hzy
    · exact A.antisymm y z h (hin z y (A.sub y z h).1 hzy)
    · exact htop y hzy
  · rintro y z w hyz (h | ⟨-, rfl⟩)
    · exact Or.inl (A.trans y z w (hin y z (A.sub z w h).1 hyz) h)
    · refine Or.inr ⟨?_, rfl⟩
      rcases hyz with h | ⟨h, -⟩
      · exact Or.inl (A.sub y z h).1
      · exact h
  · rintro y hy z (hz | rfl)
    · rcases hy with hy | rfl
      · rcases A.total y hy z hz with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨Or.inl hz, rfl⟩)
    · exact Or.inl (Or.inr ⟨hy, rfl⟩)
  · rintro S hS ⟨s, hs⟩
    rcases em (∃ y, y ∈ S ∧ y ∈ A.carrier) with h | h
    · obtain ⟨m, ⟨hmS, hmA⟩, hm⟩ := A.least {y | y ∈ S ∧ y ∈ A.carrier} (fun y hy => hy.2) h
      refine ⟨m, hmS, fun t ht => ?_⟩
      rcases hS t ht with h' | h'
      · exact Or.inl (hm t ⟨ht, h'⟩)
      · exact Or.inr ⟨Or.inl hmA, h'⟩
    · have hall : ∀ t, t ∈ S → t = x := fun t ht =>
        (hS t ht).resolve_left fun h' => h ⟨t, ht, h'⟩
      refine ⟨s, hs, fun t ht => Or.inr ⟨hS s hs, hall t ht⟩⟩
  · exact fun y _ z hz => ⟨hin y z hz, Or.inl⟩
  · exact fun a ha b hb => (A.sub b a (hin b a ha hb)).1

/-- Z ⇒ W: a maximal well-ordered subset is all of `X`. -/
theorem wellOrdering_of_zorn (em : ∀ p : Prop, p ∨ ¬p) (hZ : Z.{u}) : W.{u} := by
  intro X
  -- the empty set with the empty order
  let E : WellOrderedSubset X :=
    ⟨{x | False}, fun _ _ => False, fun _ _ h => h.elim, fun _ h => h.elim, fun _ _ h => h.elim,
      fun _ _ _ h => h.elim, fun _ h => h.elim, fun S hS h => h.elim fun x hx => (hS x hx).elim⟩
  obtain ⟨A, hA⟩ := hZ (WellOrderedSubset X) ⟨E, trivial⟩ (union_of_wellOrders em)
  have hall : ∀ x, x ∈ A.carrier := by
    intro x
    rcases em (x ∈ A.carrier) with h | h
    · exact h
    · obtain ⟨B, hAB, hxB⟩ := put_on_top em A h
      rw [hA B hAB] at hxB
      exact hxB
  exact ⟨A.rel, fun x => A.refl x (hall x), A.antisymm, A.trans,
    fun x y => A.total x (hall x) y (hall y), fun S hS => A.least S (fun x _ => hall x) hS⟩

end WellOrders

/-! ### W ⇒ AC -/

/-- W ⇒ AC: choose the least element of each set, for one well-ordering of the union. -/
theorem choice_of_wellOrdering (hW : W.{u}) : AC.{u} := by
  intro I X S hS
  -- the union of the family, as a type
  obtain ⟨r, -, hanti, -, -, hleast⟩ := hW {x : X // ∃ i, x ∈ S i}
  let R : Set (I × X) := {a | ∃ h : a.2 ∈ S a.1, ∀ y, ∀ hy : y ∈ S a.1, r ⟨a.2, a.1, h⟩ ⟨y, a.1, hy⟩}
  refine ⟨R, fun i => ?_⟩
  obtain ⟨⟨m, hm'⟩, hm, hmin⟩ := hleast {x | x.1 ∈ S i} ((hS i).elim fun x hx => ⟨⟨x, i, hx⟩, hx⟩)
  have hmi : m ∈ S i := hm
  refine ⟨m, ⟨hmi, fun y hy => hmin ⟨y, i, hy⟩ hy⟩, hmi, ?_⟩
  rintro y ⟨hy, hymin⟩
  exact congrArg Subtype.val (hanti ⟨y, i, hy⟩ ⟨m, i, hmi⟩ (hymin m hmi) (hmin ⟨y, i, hy⟩ hy))

/-! ### The round -/

/-- Atom `grp.order.zorn-equivalents.proof-round-of-implications`. The six implications of the round,
each proved from its premise with no further form of choice, and the equivalence of each of the
principles with AC, hence with each other one. The premise `em` is the excluded middle. -/
theorem equivalents_of_choice (em : ∀ p : Prop, p ∨ ¬p) :
    ((AC.{u} → H.{u}) ∧ (H.{u} → Z.{u}) ∧ (Z.{u} → T.{u}) ∧ (T.{u} → AC.{u}) ∧
      (Z.{u} → W.{u}) ∧ (W.{u} → AC.{u})) ∧
    (AC.{u} ↔ Z.{u}) ∧ (AC.{u} ↔ H.{u}) ∧ (AC.{u} ↔ W.{u}) ∧ (AC.{u} ↔ T.{u}) := by
  have h1 := hausdorff_of_choice.{u} em
  have h2 := zorn_of_hausdorff.{u}
  have h3 := tukey_of_zorn.{u}
  have h4 := choice_of_tukey.{u} em
  have h5 := wellOrdering_of_zorn.{u} em
  have h6 := choice_of_wellOrdering.{u}
  exact ⟨⟨h1, h2, h3, h4, h5, h6⟩,
    ⟨fun h => h2 (h1 h), fun h => h4 (h3 h)⟩, ⟨h1, fun h => h4 (h3 (h2 h))⟩,
    ⟨fun h => h5 (h2 (h1 h)), h6⟩, ⟨fun h => h3 (h2 (h1 h)), h4⟩⟩

end Arche.Lessons.GroupProofs.Order.ChoiceEquivalents
