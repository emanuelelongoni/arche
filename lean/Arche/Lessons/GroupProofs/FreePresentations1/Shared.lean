import Arche.Lessons.GroupProofs.FreePresentations2.Shared
import Arche.Lessons.GroupProofs.FreeWords1.ReducedProduct
import Mathlib.Tactic.TFAE

/-!
# Moves on words, consequences of relators, and recognition of a presented group

Words, their values `val`, the group `Pres R` of a presentation and the value `bar R w` of a word in
it come from `FreePresentations2.Shared`; the reduced form `rho` comes from
`FreeWords1.FreeEquivalence`.
-/

set_option autoImplicit false

namespace Arche.Lessons.GroupProofs.FreePresentations1.Shared

open FreePresentations2.Shared FreeWords1.FreeEquivalence Relation
open FreeGroup (invRev)

universe u

variable {X : Type u}

/-! ### The moves (M1) and (M2) -/

/-- The insertions: of an inverse pair (M1), of a relator or its formal inverse (M2). -/
inductive Ins (R : Set (Word X)) : Word X → Word X → Prop
  | pair (p q : Word X) (y : X × Bool) : Ins R (p ++ q) (p ++ [y, (y.1, !y.2)] ++ q)
  | rel (p q r : Word X) (h : r ∈ R) : Ins R (p ++ q) (p ++ r ++ q)
  | relInv (p q r : Word X) (h : r ∈ R) : Ins R (p ++ q) (p ++ invRev r ++ q)

/-- A move: an insertion or a deletion. -/
def Move (R : Set (Word X)) (u v : Word X) : Prop := Ins R u v ∨ Ins R v u

/-- Finitely many moves carry `u` to `v`. -/
def Moves (R : Set (Word X)) : Word X → Word X → Prop := ReflTransGen (Move R)

/-- `r ^ ε`, with `true` for the sign `1` and `false` for `-1`. -/
def sgn (r : Word X) (ε : Bool) : Word X := cond ε r (invRev r)

/-- The word `u₁ r₁^ε₁ u₁⁻¹ ⋯ uₖ rₖ^εₖ uₖ⁻¹` for the list of the triples `(uᵢ, rᵢ, εᵢ)`. -/
def blocks (L : List (Word X × Word X × Bool)) : Word X :=
  L.flatMap fun t => t.1 ++ sgn t.2.1 t.2.2 ++ invRev t.1

/-- Condition 2: the reduced form of `w` is that of a product of conjugates of relators and their
inverses. -/
def IsProduct (R : Set (Word X)) (w : Word X) : Prop :=
  ∃ L : List (Word X × Word X × Bool), (∀ t ∈ L, t.2.1 ∈ R) ∧ rho w = rho (blocks L)

section
variable {R : Set (Word X)}

lemma move_symm {u v : Word X} (h : Move R u v) : Move R v u := Or.symm h

lemma Moves.symm {u v : Word X} (h : Moves R u v) : Moves R v u := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .head (move_symm s) ih

lemma Moves.trans {u v w : Word X} (h : Moves R u v) (k : Moves R v w) : Moves R u w :=
  ReflTransGen.trans h k

lemma Ins.context {u v : Word X} (h : Ins R u v) (a b : Word X) :
    Ins R (a ++ u ++ b) (a ++ v ++ b) := by
  cases h with
  | pair p q y => simpa using Ins.pair (R := R) (a ++ p) (q ++ b) y
  | rel p q r h => simpa using Ins.rel (a ++ p) (q ++ b) r h
  | relInv p q r h => simpa using Ins.relInv (a ++ p) (q ++ b) r h

/-- Moves on a factor are moves on the whole word. -/
lemma Moves.context {u v : Word X} (h : Moves R u v) (a b : Word X) :
    Moves R (a ++ u ++ b) (a ++ v ++ b) :=
  ReflTransGen.lift (fun w => a ++ w ++ b)
    (fun _ _ s => s.imp (·.context a b) (·.context a b)) _ _ h

/-- Moves (M1) alone join freely equivalent words. -/
lemma moves_of_freeEq {u v : Word X} (h : FreeEq u v) : Moves R u v := by
  have ins {u v : Word X} (s : FreeGroup.Red.Step u v) : Ins R v u := by
    cases s with
    | @not p q x b => simpa using Ins.pair (R := R) p q (x, b)
  exact ReflTransGen.mono (fun _ _ s => s.elim (fun s => .inr (ins s)) fun s => .inl (ins s)) _ _ h

lemma freeEq_iff_mk {u v : Word X} : rho u = rho v ↔ FreeGroup.mk u = FreeGroup.mk v := by
  classical
  constructor
  · intro h
    exact FreeGroup.reduce.exact (by convert h <;> simp [rho])
  · intro h
    have := FreeGroup.reduce.sound h
    unfold rho; convert this

/-- `u u⁻¹` is carried to the empty word by deleting inverse pairs from the middle out. -/
lemma moves_mul_inv (w : Word X) : Moves R (w ++ invRev w) [] := by
  refine moves_of_freeEq (freeEq_iff.2 (freeEq_iff_mk.2 ?_))
  rw [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel]; rfl

lemma moves_inv_mul (w : Word X) : Moves R (invRev w ++ w) [] := by
  simpa using moves_mul_inv (R := R) (invRev w)

/-- Moves do not change the value in the presented group. -/
lemma Ins.bar_eq {u v : Word X} (h : Ins R u v) : bar R u = bar R v := by
  cases h with
  | pair p q y =>
    have : bar R [y, (y.1, !y.2)] = 1 := by
      rcases y with ⟨x, b⟩; cases b <;> simp [bar, val]
    simp only [bar, val_append] at this ⊢
    rw [this, mul_one]
  | rel p q r h =>
    have := bar_relator h
    simp only [bar, val_append] at this ⊢
    rw [this, mul_one]
  | relInv p q r h =>
    have := bar_relator h
    simp only [bar, val_append, val_invRev] at this ⊢
    rw [this, inv_one, mul_one]

lemma Moves.bar_eq {u v : Word X} (h : Moves R u v) : bar R u = bar R v := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans (s.elim (·.bar_eq) fun s => s.bar_eq.symm)

end

/-! ### Relations between two words, as in the definition of normal forms -/

/-- For a set `E` of relations `u = v`, given as pairs: insert an inverse pair, or replace a factor
`u` by `v`. A relator `w` alone is the pair `(w, [])`. -/
inductive Repl (E : Set (Word X × Word X)) : Word X → Word X → Prop
  | pair (p q : Word X) (y : X × Bool) : Repl E (p ++ q) (p ++ [y, (y.1, !y.2)] ++ q)
  | rel (p q u v : Word X) (h : (u, v) ∈ E) : Repl E (p ++ u ++ q) (p ++ v ++ q)

/-- The relation `u = v` is derived from `E`: finitely many moves, each a step `Repl` or its reverse,
carry `u` to `v`. -/
def Derived (E : Set (Word X × Word X)) : Word X → Word X → Prop :=
  ReflTransGen fun u v => Repl E u v ∨ Repl E v u

/-- `W` is a set of normal forms: moves carry every word to a member of `W`. -/
def NormalForms (E : Set (Word X × Word X)) (W : Set (Word X)) : Prop :=
  ∀ w, ∃ w' ∈ W, Derived E w w'

/-- The relators `u v⁻¹` of the relations `u = v`. -/
def relators (E : Set (Word X × Word X)) : Set (Word X) := (fun e => e.1 ++ invRev e.2) '' E

/-- `G` with the assignment `φ` is a group generated by `X` subject to `E`: the images generate, the
relations hold, and `G` maps to every group in which they hold, matching the images. -/
structure SpecifiedBy (E : Set (Word X × Word X)) {G : Type u} [Group G] (φ : X → G) : Prop where
  generate : Subgroup.closure (Set.range φ) = ⊤
  holds : ∀ e ∈ E, val φ e.1 = val φ e.2
  maps : ∀ (H : Type u) [Group H] (ψ : X → H), (∀ e ∈ E, val ψ e.1 = val ψ e.2) →
    ∃ f : G →* H, ∀ x, f (φ x) = ψ x

section
variable {E : Set (Word X × Word X)}

/-- Replacing `u` by `v` is a chain of moves (M1), (M2) for the relators `u v⁻¹`. -/
lemma Repl.moves {u v : Word X} (h : Repl E u v) : Moves (relators E) u v := by
  cases h with
  | pair p q y => exact .single (.inl (.pair p q y))
  | rel p q u v h =>
    -- `p u q → p u v⁻¹ v q → p v q`
    have h₁ : Moves (relators E) (p ++ u ++ q) (p ++ u ++ (invRev v ++ v) ++ q) := by
      simpa using ((moves_inv_mul v).context (R := relators E) (p ++ u) q).symm
    have h₂ : Move (relators E) (p ++ u ++ (invRev v ++ v) ++ q) (p ++ v ++ q) := by
      refine .inr ?_
      simpa using Ins.rel (R := relators E) p (v ++ q) _ ⟨(u, v), h, rfl⟩
    exact h₁.tail h₂

lemma derived_symm {u v : Word X} (h : Derived E u v) : Derived E v u := by
  induction h with
  | refl => exact .refl
  | tail _ s ih => exact .head (Or.symm s) ih

/-- Inverse pairs may be used on whole blocks. -/
lemma derived_of_freeEq {u v : Word X} (h : FreeEq u v) : Derived E u v := by
  have ins {u v : Word X} (s : FreeGroup.Red.Step u v) : Repl E v u := by
    cases s with
    | @not p q x b => simpa using Repl.pair (E := E) p q (x, b)
  exact ReflTransGen.mono (fun _ _ s => s.elim (fun s => .inr (ins s)) fun s => .inl (ins s)) _ _ h

lemma freeEq_insert (p q w : Word X) : FreeEq (p ++ q) (p ++ (w ++ invRev w) ++ q) := by
  refine freeEq_iff.2 (freeEq_iff_mk.2 ?_)
  simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_cancel, mul_one]

/-- Inserting the relator `u v⁻¹`, or its inverse, is a chain of moves for the relations. -/
lemma derived_of_ins {a b : Word X} (h : Ins (relators E) a b) : Derived E a b := by
  have rel (p q u v : Word X) (h : (u, v) ∈ E) :
      Derived E (p ++ q) (p ++ (u ++ invRev v) ++ q) := by
    -- `p q → p v v⁻¹ q → p u v⁻¹ q`
    refine (derived_of_freeEq (freeEq_insert p q v)).tail (.inr ?_)
    simpa using Repl.rel (E := E) p (invRev v ++ q) u v h
  cases h with
  | pair p q y => exact .single (.inl (.pair p q y))
  | rel p q r h =>
    obtain ⟨⟨u, v⟩, h, rfl⟩ := h
    exact rel p q u v h
  | relInv p q r h =>
    -- `p q → p r⁻¹ r q → p r⁻¹ q`
    obtain ⟨⟨u, v⟩, h, rfl⟩ := h
    have h₁ := freeEq_insert p q (invRev (u ++ invRev v))
    rw [FreeGroup.invRev_invRev] at h₁
    refine (derived_of_freeEq h₁).trans (derived_symm ?_)
    simpa using rel (p ++ invRev (u ++ invRev v)) q u v h

/-- The two systems of moves carry the same words to each other. -/
lemma derived_iff_moves {u v : Word X} : Derived E u v ↔ Moves (relators E) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ s ih => exact ih.trans (s.elim (·.moves) fun s => s.moves.symm)
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ s ih => exact ih.trans (s.elim derived_of_ins fun s => derived_symm (derived_of_ins s))

lemma relators_hold {G : Type*} [Group G] (φ : X → G) :
    (∀ r ∈ relators E, val φ r = 1) ↔ ∀ e ∈ E, val φ e.1 = val φ e.2 := by
  simp only [relators, Set.forall_mem_image, val_append, val_invRev, mul_inv_eq_one]

end

/-! ### The theorem on consequences, as a statement -/

/-- The theorem on consequences of relators, for the relators `R`. -/
structure Consequences (R : Set (Word X)) : Prop where
  /-- `w` is a consequence of `R`; it is a product of conjugates of relators and their inverses, up to
  reduction; moves carry it to the empty word. -/
  equivalent : ∀ w, List.TFAE [bar R w = 1, IsProduct R w, Moves R w []]
  /-- (a) The normal closure of `R` in the free group is the set of the reduced forms of the
  products. -/
  normalClosure : ∀ m : Word X, FreeGroup.IsReduced m →
    (FreeGroup.mk m ∈ Subgroup.normalClosure (FreeGroup.mk '' R) ↔
      ∃ L : List (Word X × Word X × Bool), (∀ t ∈ L, t.2.1 ∈ R) ∧ m = rho (blocks L))
  /-- (b) Two words have the same value exactly when moves carry one to the other. -/
  same_value : ∀ u v, bar R u = bar R v ↔ Moves R u v

/-- Consequence (c), for a set `E` of relations read as relators. -/
structure Relations (E : Set (Word X × Word X)) : Prop where
  /-- A relation is derived from `E` exactly when it holds in the presented group. -/
  derived : ∀ u v, Derived E u v ↔ bar (relators E) u = bar (relators E) v
  /-- `W` is a set of normal forms exactly when each element of the presented group is the value of a
  member of `W`. -/
  normalForms : ∀ W : Set (Word X), NormalForms E W ↔ ∀ g, ∃ w ∈ W, bar (relators E) w = g
  /-- The presented group is a group specified by `E`. -/
  specified : SpecifiedBy E (gen (relators E))
  /-- In every group specified by `E` the elements are the values of the words, and two words have the
  same value exactly when moves carry one to the other. -/
  described : ∀ (G : Type u) [Group G] (φ : X → G), SpecifiedBy E φ →
    Function.Surjective (val φ) ∧ ∀ u v, val φ u = val φ v ↔ Derived E u v

lemma surjective_val {G : Type*} [Group G] {φ : X → G}
    (h : Subgroup.closure (Set.range φ) = ⊤) : Function.Surjective (val φ) := by
  intro g
  have hg : g ∈ Subgroup.closure (Set.range φ) := h ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem s hs => obtain ⟨x, rfl⟩ := hs; exact ⟨[(x, true)], by simp [val]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, val_append _ _ _⟩
  | inv x _ hx =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨_, val_invRev _ _⟩

/-- The consequences (a) and (b) follow from the equivalences. -/
theorem consequences_of {R : Set (Word X)}
    (h : ∀ w, List.TFAE [bar R w = 1, IsProduct R w, Moves R w []]) : Consequences R where
  equivalent := h
  normalClosure m hm := by
    have h₁ : bar R m = 1 ↔ IsProduct R m := (h m).out 1 2
    rw [← bar_eq_one, h₁]
    have : rho m = m := (eq_rho FreeGroup.Red.refl hm).symm
    rw [IsProduct, this]
  same_value u v := by
    refine ⟨fun e => ?_, Moves.bar_eq⟩
    have h₁ : Moves R (u ++ invRev v) [] := by
      refine ((h _).out 1 3).1 ?_
      simp only [bar, val_append, val_invRev] at e ⊢
      rw [e, mul_inv_cancel]
    -- `u → u v⁻¹ v → v`
    have h₂ := ((moves_inv_mul (R := R) v).context u []).symm
    have h₃ := h₁.context [] v
    simp only [List.append_assoc, List.append_nil, List.nil_append] at h₂ h₃
    exact h₂.trans h₃

/-- Consequence (c) follows from (b) for the relators of `E`. -/
theorem relations_of {E : Set (Word X × Word X)}
    (h : ∀ u v, bar (relators E) u = bar (relators E) v ↔ Moves (relators E) u v) :
    Relations E := by
  have der (u v : Word X) : Derived E u v ↔ bar (relators E) u = bar (relators E) v :=
    derived_iff_moves.trans (h u v).symm
  have hold : ∀ e ∈ E, bar (relators E) e.1 = bar (relators E) e.2 :=
    (relators_hold _).1 fun _ => bar_relator
  refine ⟨der, fun W => ⟨fun nf g => ?_, fun nf w => ?_⟩, ⟨PresentedGroup.closure_range_of _, hold,
    fun H _ ψ hψ => ⟨dyck ψ ((relators_hold ψ).2 hψ), dyck_gen _ _⟩⟩, fun G _ φ s => ?_⟩
  · obtain ⟨w, rfl⟩ := bar_surjective _ g
    obtain ⟨w', hw', d⟩ := nf w
    exact ⟨w', hw', ((der _ _).1 d).symm⟩
  · obtain ⟨w', hw', e⟩ := nf (bar _ w)
    exact ⟨w', hw', (der _ _).2 e.symm⟩
  · refine ⟨surjective_val s.generate, fun u v => ⟨fun e => (der u v).2 ?_, fun d => ?_⟩⟩
    · obtain ⟨f, hf⟩ := s.maps _ (gen (relators E)) hold
      have := congrArg f e
      simpa only [map_val, hf, bar] using this
    · have := congrArg (dyck φ ((relators_hold φ).2 s.holds)) ((der u v).1 d)
      simpa only [dyck_bar] using this

/-! ### Powers of a letter -/

/-- The word `x ^ k` for an integer `k`. -/
def pow {X : Type*} (x : X) : ℤ → Word X
  | .ofNat n => List.replicate n (x, true)
  | .negSucc n => List.replicate (n + 1) (x, false)

lemma val_pow {X G : Type*} [Group G] (φ : X → G) (x : X) (k : ℤ) :
    val φ (pow x k) = φ x ^ k := by
  cases k with
  | ofNat n => simp [pow, val]
  | negSucc n => simp only [pow, val, List.map_replicate, List.prod_replicate, zpow_negSucc,
      cond, inv_pow]

/-- The relator `aⁿ` brings the exponent into the range `0 ≤ k < n`. -/
lemma reduce_exponent {G : Type*} [Group G] {n : ℕ} (hn : 1 ≤ n) {a : G} (ha : a ^ n = 1) (k : ℤ) :
    ∃ i < n, a ^ k = a ^ i := by
  have h₀ : 0 ≤ k % n := Int.emod_nonneg _ (by omega)
  have h₁ : k % n < n := Int.emod_lt_of_pos _ (by omega)
  refine ⟨(k % n).toNat, by omega, ?_⟩
  rw [← zpow_natCast a (k % n).toNat, Int.toNat_of_nonneg h₀]
  conv_lhs => rw [← Int.emod_add_mul_ediv k n, zpow_add, zpow_mul, zpow_natCast, ha, one_zpow,
    mul_one]

lemma mem_generated {X G : Type*} [Group G] (φ : X → G) (x : X) :
    φ x ∈ Subgroup.closure (Set.range φ) := Subgroup.subset_closure ⟨x, rfl⟩

/-! ### Recognition of the group of a presentation -/

/-- If the images of the symbols in `H` satisfy the relators and generate `H`, if each element of
`⟨X | R⟩` is the value of a word of `W`, and if the words of `W` have different values in `H`, then
`⟨X | R⟩ ≅ H`, and each element of `⟨X | R⟩` is the value of exactly one word of `W`. -/
theorem recognise {R : Set (Word X)} {H : Type*} [Group H] (φ : X → H)
    (rel : ∀ r ∈ R, val φ r = 1) (generate : Subgroup.closure (Set.range φ) = ⊤) (W : Set (Word X))
    (forms : ∀ g : Pres R, ∃ w ∈ W, bar R w = g) (different : Set.InjOn (val φ) W) :
    ∃ e : Pres R ≃* H, (∀ x, e (gen R x) = φ x) ∧ ∀ g, ∃! w, w ∈ W ∧ bar R w = g := by
  have uniq {w w' : Word X} (hw : w ∈ W) (hw' : w' ∈ W)
      (e : dyck φ rel (bar R w) = dyck φ rel (bar R w')) : w = w' :=
    different hw hw' (by simpa only [dyck_bar] using e)
  refine ⟨MulEquiv.ofBijective (dyck φ rel) ⟨fun g h e => ?_, fun h => ?_⟩, dyck_gen φ rel,
    fun g => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := forms g
    obtain ⟨w', hw', rfl⟩ := forms h
    rw [uniq hw hw' e]
  · obtain ⟨w, rfl⟩ := surjective_val generate h
    exact ⟨bar R w, dyck_bar φ rel w⟩
  · obtain ⟨w, hw, rfl⟩ := forms g
    exact ⟨w, ⟨hw, rfl⟩, fun w' h => uniq h.1 hw (by rw [h.2])⟩

end Arche.Lessons.GroupProofs.FreePresentations1.Shared
