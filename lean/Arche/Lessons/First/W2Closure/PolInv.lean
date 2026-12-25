import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Range
import Arche.Lessons.First.W2Laws.Clone

/-! # Operations that preserve relations

A relation with `k` places on `A` is a set of rows `Fin k → A`. Operations, projections, composites
and clones are those of `alg.laws.clone`. Sets of operations and sets of relations are given by
their members with `n` places, for each `n`. -/

namespace Arche.Lessons.First.W2Closure.PolInv
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Clone
universe s u

variable {A : Type u}

/-! ## Definitions -/

/-- `f` preserves `ρ`: applied to `n` rows of `ρ`, place by place, it gives a row of `ρ`. -/
def Preserves {n k : ℕ} (f : Op A n) (ρ : Set (Fin k → A)) : Prop :=
  ∀ r : Fin n → Fin k → A, (∀ i, r i ∈ ρ) → (fun j => f fun i => r i j) ∈ ρ

/-- `Pol(Γ)`: the operations, with at least one place, that preserve all relations in `Γ`. -/
def Pol (Γ : ∀ k, Set (Set (Fin k → A))) (n : ℕ) : Set (Op A n) :=
  {f | 1 ≤ n ∧ ∀ k, ∀ ρ ∈ Γ k, Preserves f ρ}

/-- `Inv(C)`: the relations, with at least one place, that all operations in `C` preserve. -/
def Inv (C : ∀ n, Set (Op A n)) (k : ℕ) : Set (Set (Fin k → A)) :=
  {ρ | 1 ≤ k ∧ ∀ n, ∀ f ∈ C n, Preserves f ρ}

/-- The operations composed from those in `G` and projections: the members of all clones that
contain `G`. -/
def composed (G : ∀ n, Set (Op A n)) (n : ℕ) : Set (Op A n) :=
  {f | ∀ C, IsClone C → (∀ m, G m ⊆ C m) → f ∈ C n}

/-! ## The claims in the definition -/

/-- The signature with one symbol, which has `n` places. -/
def oneSig (n : ℕ) : Signature := ⟨Unit, fun _ => n⟩

/-- The claims of `alg.closure.invariant`: invariant relations are the subalgebras of the power;
`Pol` and `Inv` form a Galois connection; and the four familiar cases. -/
theorem invariant :
    (∀ (n k : ℕ) (f : Op A n) (ρ : Set (Fin k → A)), Preserves f ρ ↔
      ∃ U : Subalg (prod fun _ : Fin k => (⟨A, fun _ => f⟩ : Alg (oneSig n))), U.set = ρ) ∧
    (∀ (Γ : ∀ k, Set (Set (Fin k → A))) (C : ∀ n, Set (Op A n)),
      (∀ k, (Γ k).Nonempty → 1 ≤ k) → (∀ n, (C n).Nonempty → 1 ≤ n) →
      ((∀ n, C n ⊆ Pol Γ n) ↔ ∀ k, Γ k ⊆ Inv C k)) ∧
    -- a subset
    (∀ (n : ℕ) (f : Op A n) (S : Set A), Preserves f {r : Fin 1 → A | r 0 ∈ S} ↔
      ∀ a, (∀ i, a i ∈ S) → f a ∈ S) ∧
    -- an order
    (∀ [PartialOrder A] (n : ℕ) (f : Op A n), Preserves f {r : Fin 2 → A | r 0 ≤ r 1} ↔
      ∀ a b : Fin n → A, (∀ i, a i ≤ b i) → f a ≤ f b) ∧
    -- an equivalence relation on an algebra
    (∀ (σ : Signature.{s}) (op : ∀ c : σ.Sym, Op A (σ.places c)) (e : A → A → Prop),
      Equivalence e →
      ((∀ c, 1 ≤ σ.places c → Preserves (op c) {r : Fin 2 → A | e (r 0) (r 1)}) ↔
        ∃ α : Cong (⟨A, op⟩ : Alg σ), α.rel = e)) ∧
    -- the graph of a map
    (∀ (σ : Signature.{s}) (op : ∀ c : σ.Sym, Op A (σ.places c)) (h : A → A),
      (∀ c, 1 ≤ σ.places c) →
      ((∀ c, Preserves (op c) {r : Fin 2 → A | ∃ a, r = ![a, h a]}) ↔
        ∃ φ : Hom (⟨A, op⟩ : Alg σ) ⟨A, op⟩, φ.toFun = h)) := by
  refine ⟨fun n k f ρ => ⟨fun h => ⟨⟨ρ, fun _ => h⟩, rfl⟩, ?_⟩, fun Γ C hΓ hC => ⟨?_, ?_⟩,
    fun n f S => ⟨fun h a ha => h (fun i _ => a i) ha, fun h r hr => h _ hr⟩,
    fun n f => ⟨fun h a b hab => h (fun i => ![a i, b i]) hab, fun h r hr => h _ _ hr⟩,
    fun σ op e he => ⟨fun h => ?_, ?_⟩, fun σ op h _ => ⟨fun H => ?_, ?_⟩⟩
  · rintro ⟨U, rfl⟩
    exact U.closed ()
  · exact fun h k ρ hρ => ⟨hΓ k ⟨ρ, hρ⟩, fun n f hf => (h n hf).2 k ρ hρ⟩
  · exact fun h n f hf => ⟨hC n ⟨f, hf⟩, fun k ρ hρ => (h k hρ).2 n f hf⟩
  · refine ⟨⟨e, he, fun c a b hab => ?_⟩, rfl⟩
    rcases Nat.eq_zero_or_pos (σ.places c) with h0 | h1
    · -- a symbol with `0` places
      have : a = b := funext fun i => (h0 ▸ i).elim0
      exact this ▸ he.refl _
    · exact h c h1 (fun i => ![a i, b i]) hab
  · rintro ⟨α, rfl⟩ c - r hr
    exact α.respects c _ _ hr
  · refine ⟨⟨h, fun c a => ?_⟩, rfl⟩
    obtain ⟨b, hb⟩ := H c (fun i => ![a i, h (a i)]) fun i => ⟨a i, rfl⟩
    have h0 : op c a = b := congrFun hb 0
    have h1 : op c (fun i => h (a i)) = h b := congrFun hb 1
    exact (congrArg h h0).trans h1.symm
  · rintro ⟨φ, rfl⟩ c r hr
    choose a ha using hr
    refine ⟨op c a, funext fun j => ?_⟩
    simp only [ha]
    refine Fin.cases rfl (fun j => ?_) j
    rw [Fin.fin_one_eq_zero j]
    exact (φ.map_op c a).symm

/-! ## The operations that preserve relations form a clone -/

/-- Step 1. A projection sends `n` rows of `ρ` to one of them. -/
lemma preserves_proj {n k : ℕ} (i : Fin n) (ρ : Set (Fin k → A)) : Preserves (proj A i) ρ :=
  fun _ hr => hr i

/-- Step 1. The `gᵢ` give `n` rows of `ρ`, and `f` sends them to the row of `f(g₁, …, gₙ)`. -/
lemma preserves_comp {n m k : ℕ} {f : Op A n} {g : Fin n → Op A m} {ρ : Set (Fin k → A)}
    (hf : Preserves f ρ) (hg : ∀ i, Preserves (g i) ρ) : Preserves (comp f g) ρ :=
  fun r hr => hf (fun i j => g i fun l => r l j) fun i => hg i r hr

/-- Step 1. -/
lemma isClone_pol (Γ : ∀ k, Set (Set (Fin k → A))) : IsClone (Pol Γ) where
  pos _ _ h := h.1
  proj_mem _ i := ⟨i.pos, fun _ ρ _ => preserves_proj i ρ⟩
  comp_mem _ _ _ hf _ hg :=
    ⟨(hg ⟨0, hf.1⟩).1, fun k ρ hρ => preserves_comp (hf.2 k ρ hρ) fun i => (hg i).2 k ρ hρ⟩

/-! ## The relation of the tables -/

/-- Step 2. The rows `(g(u₁), …, g(uₖ))` for the `g ∈ C` with `n` places, for a list `u₁, …, uₖ` of
elements of `Aⁿ`. In the proof of (b) the list contains all elements of `Aⁿ`. -/
def table (C : ∀ n, Set (Op A n)) {n k : ℕ} (u : Fin k → Fin n → A) : Set (Fin k → A) :=
  {r | ∃ g ∈ C n, r = fun j => g (u j)}

/-- Step 3. `h` sends the rows of `g₁, …, gₘ` to the row of `h(g₁, …, gₘ)`. -/
lemma preserves_table {C : ∀ n, Set (Op A n)} (hC : IsClone C) {n k m : ℕ} (u : Fin k → Fin n → A)
    {h : Op A m} (hh : h ∈ C m) : Preserves h (table C u) := by
  intro r hr
  choose g hg e using hr
  exact ⟨comp h g, hC.comp_mem m n h hh g hg, by simp only [e]; rfl⟩

/-- Step 4. `f` sends the rows of the projections to `(f(u₁), …, f(uₖ))`; so this is the row of
some `g ∈ C`. -/
lemma agree_of_preserves {C : ∀ n, Set (Op A n)} (hC : IsClone C) {n k : ℕ} (u : Fin k → Fin n → A)
    {f : Op A n} (hf : Preserves f (table C u)) : ∃ g ∈ C n, ∀ j, f (u j) = g (u j) := by
  obtain ⟨g, hg, e⟩ :=
    hf (fun i j => proj A i (u j)) fun i => ⟨proj A i, hC.proj_mem n i, rfl⟩
  exact ⟨g, hg, congrFun e⟩

/-- Steps 2 to 4. The relation with `|A|ⁿ` places for an operation outside `C`. -/
lemma exists_relation [Finite A] [Nonempty A] {C : ∀ n, Set (Op A n)} (hC : IsClone C) {n : ℕ}
    {f : Op A n} (hf : f ∉ C n) : ∃ ρ ∈ Inv C (Nat.card A ^ n), ¬ Preserves f ρ := by
  -- all elements of `Aⁿ` in some order
  let u : Fin (Nat.card A ^ n) ≃ (Fin n → A) :=
    (Finite.equivFinOfCardEq (by simp [Nat.card_fun])).symm
  refine ⟨table C u, ⟨Nat.pow_pos Nat.card_pos, fun m h hh => preserves_table hC u hh⟩, fun h => ?_⟩
  obtain ⟨g, hg, e⟩ := agree_of_preserves hC u h
  have : f = g := funext fun x => by simpa using e (u.symm x)
  exact hf (this ▸ hg)

/-- A clone is contained in `Pol(Inv(C))`. -/
lemma subset_pol_inv {C : ∀ n, Set (Op A n)} (hC : ∀ n, (C n).Nonempty → 1 ≤ n) (n : ℕ) :
    C n ⊆ Pol (Inv C) n :=
  fun f hf => ⟨hC n ⟨f, hf⟩, fun _ _ hρ => hρ.2 n f hf⟩

/-- Composites preserve every relation that the given operations preserve. -/
lemma composed_subset {G : ∀ n, Set (Op A n)} (hG : ∀ n, (G n).Nonempty → 1 ≤ n) (n : ℕ) :
    composed G n ⊆ Pol (Inv G) n :=
  fun _ hf => hf _ (isClone_pol _) (subset_pol_inv hG)

/-- The composites form a clone. -/
lemma isClone_composed {G : ∀ n, Set (Op A n)} (hG : ∀ n, (G n).Nonempty → 1 ≤ n) :
    IsClone (composed G) where
  pos n _ hf := (composed_subset hG n hf).1
  proj_mem n i _ hC _ := hC.proj_mem n i
  comp_mem n m f hf g hg C hC h := hC.comp_mem n m f (hf C hC h) g fun i => hg i C hC h

/-- `alg.closure.pol-inv.proof`. (a) `Pol(Γ)` is a clone. (b) For a clone `C` on a finite nonempty
set, `Pol(Inv(C)) = C`, and each operation with `n` places outside `C` violates a relation with
`|A|ⁿ` places that `C` preserves. Then the last sentence: `f` is a composite of given operations
and projections if and only if it preserves every relation that these preserve. -/
theorem pol_inv :
    (∀ Γ : ∀ k, Set (Set (Fin k → A)), IsClone (Pol Γ)) ∧
    (Finite A → Nonempty A →
      (∀ C : ∀ n, Set (Op A n), IsClone C → Pol (Inv C) = C ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ f : Op A n, f ∉ C n →
          ∃ ρ : Set (Fin (Nat.card A ^ n) → A),
            (∀ m, ∀ h ∈ C m, Preserves h ρ) ∧ ¬ Preserves f ρ) ∧
      ∀ G : ∀ n, Set (Op A n), (∀ n, (G n).Nonempty → 1 ≤ n) → ∀ (n : ℕ), 1 ≤ n → ∀ f : Op A n,
        f ∈ composed G n ↔
          ∀ (k : ℕ), 1 ≤ k → ∀ ρ : Set (Fin k → A), (∀ m, ∀ g ∈ G m, Preserves g ρ) →
            Preserves f ρ) := by
  refine ⟨isClone_pol, fun _ _ => ?_⟩
  have key (C : ∀ n, Set (Op A n)) (hC : IsClone C) : Pol (Inv C) = C := by
    funext n
    refine Set.Subset.antisymm (fun f hf => ?_)
      (subset_pol_inv (fun n ⟨f, hf⟩ => hC.pos n f hf) n)
    by_contra h
    obtain ⟨ρ, hρ, hn⟩ := exists_relation hC h
    exact hn (hf.2 _ ρ hρ)
  refine ⟨fun C hC => ⟨key C hC, fun n _ f hf => ?_⟩, fun G hG n hn f => ⟨fun hf k hk ρ hρ => ?_,
    fun h => ?_⟩⟩
  · obtain ⟨ρ, hρ, h⟩ := exists_relation hC hf
    exact ⟨ρ, hρ.2, h⟩
  · exact (composed_subset hG n hf).2 k ρ ⟨hk, hρ⟩
  · rw [← key _ (isClone_composed hG)]
    exact ⟨hn, fun k ρ hρ => h k hρ.1 ρ fun m g hg => hρ.2 m g fun _ _ hC => hC m hg⟩

/-! ## Infinite sets -/

/-- What is true, for a clone on any set: `f` preserves all relations in `Inv(C)` if and only if on
each finite set of inputs it agrees with a member of `C`. -/
theorem local_closure {C : ∀ n, Set (Op A n)} (hC : IsClone C) {n : ℕ} (hn : 1 ≤ n) (f : Op A n) :
    f ∈ Pol (Inv C) n ↔ ∀ S : Set (Fin n → A), S.Finite → ∃ g ∈ C n, ∀ x ∈ S, f x = g x := by
  constructor
  · intro hf S hS
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨_, hC.proj_mem n ⟨0, hn⟩, fun x hx => hx.elim⟩
    · have := hS.to_subtype
      have := hne.to_subtype
      let u := (Finite.equivFin S).symm
      obtain ⟨g, hg, e⟩ := agree_of_preserves hC (fun j => (u j).1)
        (hf.2 _ _ ⟨Nat.card_pos, fun m h hh => preserves_table hC _ hh⟩)
      refine ⟨g, hg, fun x hx => ?_⟩
      have := e (u.symm ⟨x, hx⟩)
      rwa [Equiv.apply_symm_apply] at this
  · refine fun h => ⟨hn, fun k ρ hρ r hr => ?_⟩
    -- the inputs are the `k` columns
    obtain ⟨g, hg, e⟩ := h (Set.range fun j i => r i j) (Set.finite_range _)
    have : (fun j => f fun i => r i j) = fun j => g fun i => r i j :=
      funext fun j => e _ ⟨j, rfl⟩
    rw [this]
    exact hρ.2 n g hg r hr

/-- The maps `g : ℕ → ℕ` with `g(a) ≠ a` for only finitely many `a`. -/
def M : Set (ℕ → ℕ) := {g | {a | g a ≠ a}.Finite}

/-- The operations `(a₁, …, aₙ) ↦ g(aᵢ)` with `g ∈ M`. -/
def moving (n : ℕ) : Set (Op ℕ n) := {f | ∃ i : Fin n, ∃ g ∈ M, f = fun a => g (a i)}

/-- `gh` moves only numbers that `h` or `g` moves. -/
lemma comp_mem_M {g h : ℕ → ℕ} (hg : g ∈ M) (hh : h ∈ M) : (fun a => g (h a)) ∈ M := by
  refine (Set.Finite.union hh hg).subset fun a ha => ?_
  by_cases e : h a = a
  · refine Or.inr fun e' => ha ?_
    change g (h a) = a
    rw [e, e']
  · exact Or.inl e

lemma isClone_moving : IsClone moving where
  pos := by rintro n _ ⟨i, -⟩; exact i.pos
  proj_mem n i := ⟨i, fun a => a, by simp [M], rfl⟩
  comp_mem := by
    rintro n m _ ⟨i, g, hg, rfl⟩ q hq
    obtain ⟨j, h, hh, e⟩ := hq i
    exact ⟨j, fun a => g (h a), comp_mem_M hg hh, funext fun a => congrArg g (congrFun e a)⟩

/-- The successor map as an operation with one place. -/
def succOp : Op ℕ 1 := fun a => a 0 + 1

/-- The successor map moves every number. -/
lemma succOp_not_mem : succOp ∉ moving 1 := by
  rintro ⟨i, g, hg, e⟩
  change {a | g a ≠ a}.Finite at hg
  have : {a | g a ≠ a} = Set.univ := Set.eq_univ_of_forall fun a => by
    have := congrFun e fun _ => a
    change a + 1 = g a at this
    change g a ≠ a
    omega
  rw [this] at hg
  exact Set.infinite_univ hg

/-- On a row of `ρ` the successor map agrees with a member of `M`. -/
lemma succOp_preserves {k : ℕ} {ρ : Set (Fin k → ℕ)} (hρ : ρ ∈ Inv moving k) :
    Preserves succOp ρ := by
  classical
  intro r hr
  let g : ℕ → ℕ := fun a => if a ∈ Set.range (r 0) then a + 1 else a
  have hg : g ∈ M := (Set.finite_range (r 0)).subset fun a ha => by
    by_contra h
    exact ha (ite_eq_right h)
  have h := hρ.2 1 (fun a => g (a 0)) ⟨0, g, hg, rfl⟩ r hr
  have e : (fun j => succOp fun i => r i j) = fun j => g (r 0 j) :=
    funext fun j => (ite_eq_left ⟨j, rfl⟩).symm
  rw [e]
  exact h

/-- `alg.closure.false-pol-inv.witness`. The operations that move only finitely many numbers in one
place form a clone; the successor map is not in it but preserves all its invariant relations; so
the claim fails. Last, what is true, for this clone and for every clone on any set. -/
theorem false_pol_inv :
    (IsClone moving ∧ succOp ∉ moving 1 ∧
      ∀ (k : ℕ) (ρ : Set (Fin k → ℕ)), 1 ≤ k → (∀ n, ∀ h ∈ moving n, Preserves h ρ) →
        Preserves succOp ρ) ∧
    (¬ ∀ (A : Type) (C : ∀ n, Set (Op A n)), IsClone C → ∀ (n : ℕ), 1 ≤ n → ∀ f : Op A n,
      (∀ (k : ℕ) (ρ : Set (Fin k → A)), 1 ≤ k → (∀ m, ∀ h ∈ C m, Preserves h ρ) →
        Preserves f ρ) → f ∈ C n) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ f : Op ℕ n, (∀ k, ∀ ρ ∈ Inv moving k, Preserves f ρ) ↔
      ∀ S : Set (Fin n → ℕ), S.Finite → ∃ g ∈ moving n, ∀ x ∈ S, f x = g x) ∧
    ∀ (A : Type u) (C : ∀ n, Set (Op A n)), IsClone C → ∀ (n : ℕ), 1 ≤ n → ∀ f : Op A n,
      (∀ k, ∀ ρ ∈ Inv C k, Preserves f ρ) ↔
        ∀ S : Set (Fin n → A), S.Finite → ∃ g ∈ C n, ∀ x ∈ S, f x = g x := by
  have hs (k : ℕ) (ρ : Set (Fin k → ℕ)) (hk : 1 ≤ k) (h : ∀ n, ∀ h ∈ moving n, Preserves h ρ) :
      Preserves succOp ρ := succOp_preserves ⟨hk, h⟩
  refine ⟨⟨isClone_moving, succOp_not_mem, hs⟩,
    fun h => succOp_not_mem (h ℕ moving isClone_moving 1 le_rfl succOp hs),
    fun n hn f => ?_, fun A C hC n hn f => ?_⟩
  · exact (and_iff_right hn).symm.trans (local_closure isClone_moving hn f)
  · exact (and_iff_right hn).symm.trans (local_closure hC hn f)

end Arche.Lessons.First.W2Closure.PolInv
