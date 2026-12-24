import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
Species of structures (Joyal), as in `comb.species.species` and `comb.species.operations`:
a finite set of structures on each finite type, transported along equivalences.
-/

namespace Arche.Lessons.Species.Shared

/-- A species (Joyal): finite sets of structures on finite sets, and functorial transports. -/
structure Joyal where
  /-- The structures on a finite set. -/
  Str : (U : Type) → [Finite U] → Type
  /-- The transport along a bijection. -/
  map : {U V : Type} → [Finite U] → [Finite V] → (U ≃ V) → Str U → Str V
  fin : ∀ (U : Type) [Finite U], Finite (Str U)
  map_id : ∀ {U : Type} [Finite U] (a : Str U), map (Equiv.refl U) a = a
  map_comp : ∀ {U V W : Type} [Finite U] [Finite V] [Finite W] (σ : U ≃ V) (τ : V ≃ W)
    (a : Str U), map (σ.trans τ) a = map τ (map σ a)

set_option linter.unusedSectionVars false

namespace Joyal

variable {F G H K : Joyal} {U V W : Type} [Finite U] [Finite V] [Finite W]

instance (F : Joyal) (U : Type) [Finite U] : Finite (F.Str U) := F.fin U

lemma map_eq_self (F : Joyal) {σ : U ≃ U} (h : ∀ x, σ x = x) (a : F.Str U) :
    F.map σ a = a := by
  obtain rfl : σ = Equiv.refl U := Equiv.ext h
  exact F.map_id a

lemma map_eq_map (F : Joyal) {σ τ : U ≃ V} (h : ∀ x, σ x = τ x) (a : F.Str U) :
    F.map σ a = F.map τ a := by rw [Equiv.ext h]

lemma map_square (F : Joyal) {V' : Type} [Finite V'] {σ : U ≃ V} {τ : V ≃ W} {σ' : U ≃ V'}
    {τ' : V' ≃ W} (h : ∀ x, τ (σ x) = τ' (σ' x)) (a : F.Str U) :
    F.map τ (F.map σ a) = F.map τ' (F.map σ' a) := by
  rw [← F.map_comp, ← F.map_comp]; exact F.map_eq_map h a

lemma map_map_self (F : Joyal) {σ : U ≃ V} {τ : V ≃ U} (h : ∀ x, τ (σ x) = x) (a : F.Str U) :
    F.map τ (F.map σ a) = a := by
  rw [← F.map_comp]; exact F.map_eq_self h a

lemma map_three (F : Joyal) {σ : U ≃ V} {τ : V ≃ W} {ρ : W ≃ U} (h : ∀ x, ρ (τ (σ x)) = x)
    (a : F.Str U) : F.map ρ (F.map τ (F.map σ a)) = a := by
  rw [← F.map_comp, ← F.map_comp]; exact F.map_eq_self h a

lemma map_four (F : Joyal) {W' : Type} [Finite W'] {σ : U ≃ V} {τ : V ≃ W} {ρ : W ≃ W'}
    {π : W' ≃ U} (h : ∀ x, π (ρ (τ (σ x))) = x) (a : F.Str U) :
    F.map π (F.map ρ (F.map τ (F.map σ a))) = a := by
  rw [← F.map_comp, ← F.map_comp, ← F.map_comp]; exact F.map_eq_self h a

@[simp] lemma map_symm_map (F : Joyal) (σ : U ≃ V) (a : F.Str U) :
    F.map σ.symm (F.map σ a) = a := by
  rw [← F.map_comp, Equiv.self_trans_symm, F.map_id]

@[simp] lemma map_map_symm (F : Joyal) (σ : U ≃ V) (a : F.Str V) :
    F.map σ (F.map σ.symm a) = a := by
  rw [← F.map_comp, Equiv.symm_trans_self, F.map_id]

/-- Each transport is a bijection. -/
def mapEquiv (F : Joyal) (σ : U ≃ V) : F.Str U ≃ F.Str V :=
  ⟨F.map σ, F.map σ.symm, F.map_symm_map σ, F.map_map_symm σ⟩

/-- The number of structures on `n` points. -/
noncomputable def count (F : Joyal) (n : ℕ) : ℕ := Nat.card (F.Str (Fin n))

lemma card_str (F : Joyal) (U : Type) [Finite U] : Nat.card (F.Str U) = F.count (Nat.card U) :=
  Nat.card_congr (F.mapEquiv (Finite.equivFin U))

/-- An isomorphism of species: bijections that commute with the transports. -/
structure Iso (F G : Joyal) where
  /-- The bijection on each finite set. -/
  app : (U : Type) → [Finite U] → F.Str U ≃ G.Str U
  nat : ∀ {U V : Type} [Finite U] [Finite V] (σ : U ≃ V) (a : F.Str U),
    app V (F.map σ a) = G.map σ (app U a)

namespace Iso

/-- The identity. -/
def refl (F : Joyal) : Iso F F := ⟨fun _ _ => Equiv.refl _, fun _ _ => rfl⟩

/-- The inverse isomorphism. -/
def symm (e : Iso F G) : Iso G F :=
  ⟨fun U _ => (e.app U).symm, fun σ a => by
    rw [Equiv.symm_apply_eq, e.nat, Equiv.apply_symm_apply]⟩

/-- The composite isomorphism. -/
def trans (e : Iso F G) (f : Iso G H) : Iso F H :=
  ⟨fun U _ => (e.app U).trans (f.app U), fun σ a => by simp [e.nat, f.nat]⟩

lemma count_eq (e : Iso F G) (n : ℕ) : F.count n = G.count n := Nat.card_congr (e.app (Fin n))

/-- A natural family of bijective maps is an isomorphism. -/
noncomputable def ofBijective (f : (U : Type) → [Finite U] → F.Str U → G.Str U)
    (nat : ∀ {U V : Type} [Finite U] [Finite V] (σ : U ≃ V) (a : F.Str U),
      f V (F.map σ a) = G.map σ (f U a))
    (bij : ∀ (U : Type) [Finite U], Function.Bijective (f U)) : Iso F G :=
  ⟨fun U _ => Equiv.ofBijective (f U) (bij U), nat⟩

end Iso

/-! ### The operations -/

/-- The sum: a structure of one of the two species. -/
def add (F G : Joyal) : Joyal where
  Str U _ := F.Str U ⊕ G.Str U
  map σ := Sum.map (F.map σ) (G.map σ)
  fin U _ := inferInstance
  map_id := by rintro U _ (a | a) <;> simp [F.map_id, G.map_id]
  map_comp := by rintro U V W _ _ _ σ τ (a | a) <;> simp [F.map_comp, G.map_comp]

/-- A bijection carries a part of `U` to the corresponding part of `V`. -/
def restrict (σ : U ≃ V) (A : Set U) : A ≃ (σ.symm ⁻¹' A : Set V) where
  toFun x := ⟨σ x, by simp⟩
  invFun y := ⟨σ.symm y, y.2⟩
  left_inv x := by simp
  right_inv y := by simp

@[simp] lemma restrict_coe (σ : U ≃ V) (A : Set U) (x : A) : (restrict σ A x : V) = σ x := rfl
@[simp] lemma restrict_symm_coe (σ : U ≃ V) (A : Set U) (x) :
    ((restrict σ A).symm x : U) = σ.symm x := rfl

/-- The product: a decomposition `U = A ⊔ Aᶜ`, a structure of `F` on `A` and one of `G`
on `Aᶜ`. -/
def mul (F G : Joyal) : Joyal where
  Str U _ := Σ A : Set U, F.Str A × G.Str (Aᶜ : Set U)
  map σ s := ⟨σ.symm ⁻¹' s.1, F.map (restrict σ s.1) s.2.1, G.map (restrict σ s.1ᶜ) s.2.2⟩
  fin U _ := inferInstance
  map_id := by
    rintro U _ ⟨A, a, b⟩
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (F.map_eq_self (fun _ => rfl) a)
      (G.map_eq_self (fun _ => rfl) b)))
  map_comp := by
    rintro U V W _ _ _ σ τ ⟨A, a, b⟩
    exact Sigma.ext rfl (heq_of_eq (Prod.ext
      ((F.map_eq_map (fun _ => rfl) a).trans (F.map_comp (restrict σ A) (restrict τ (σ.symm ⁻¹' A)) a))
      ((G.map_eq_map (fun _ => rfl) b).trans (G.map_comp (restrict σ Aᶜ) (restrict τ (σ.symm ⁻¹' A)ᶜ) b))))

/-- Equal sets have the same elements. -/
def castSet {A B : Set U} (h : A = B) : A ≃ B :=
  ⟨fun x => ⟨x, h ▸ x.2⟩, fun x => ⟨x, h ▸ x.2⟩, fun _ => rfl, fun _ => rfl⟩

@[simp] lemma castSet_coe {A B : Set U} (h : A = B) (x : A) : (castSet h x : U) = x := rfl

lemma mul_ext {s t : (mul F G).Str U} (h : s.1 = t.1)
    (h₁ : F.map (castSet h) s.2.1 = t.2.1)
    (h₂ : G.map (castSet (congrArg compl h)) s.2.2 = t.2.2) : s = t := by
  obtain ⟨A, a, b⟩ := s
  obtain ⟨B, c, d⟩ := t
  obtain rfl : A = B := h
  exact Sigma.ext rfl (heq_of_eq (Prod.ext ((F.map_eq_self (fun _ => rfl) a).symm.trans h₁)
    ((G.map_eq_self (fun _ => rfl) b).symm.trans h₂)))

/-- The derivative: a structure on `U ⊔ {*}`. -/
def deriv (F : Joyal) : Joyal where
  Str U _ := F.Str (Option U)
  map σ := F.map (Equiv.optionCongr σ)
  fin U _ := inferInstance
  map_id a := by rw [Equiv.optionCongr_refl, F.map_id]
  map_comp σ τ a := by rw [← F.map_comp, Equiv.optionCongr_trans]

/-- The block with the name `q` in the partition `s`. -/
abbrev Block (s : Setoid U) (q : Quotient s) : Type := {x : U // Quotient.mk s x = q}

/-- The partition of `V` that corresponds to the partition `s` of `U`. -/
abbrev moveSetoid (σ : U ≃ V) (s : Setoid U) : Setoid V := s.comap σ.symm

/-- The bijection between the sets of blocks. -/
def blocks (σ : U ≃ V) (s : Setoid U) : Quotient s ≃ Quotient (moveSetoid σ s) :=
  Quotient.congr σ fun x y => by simp [Setoid.comap_rel]

@[simp] lemma blocks_mk (σ : U ≃ V) (s : Setoid U) (x : U) :
    blocks σ s (Quotient.mk s x) = Quotient.mk (moveSetoid σ s) (σ x) := rfl

@[simp] lemma blocks_symm_mk (σ : U ≃ V) (s : Setoid U) (y : V) :
    (blocks σ s).symm (Quotient.mk (moveSetoid σ s) y) = Quotient.mk s (σ.symm y) := rfl

/-- The bijection between corresponding blocks. -/
def onBlock (σ : U ≃ V) (s : Setoid U) (q : Quotient (moveSetoid σ s)) :
    Block s ((blocks σ s).symm q) ≃ Block (moveSetoid σ s) q where
  toFun x := ⟨σ x, by rw [← blocks_mk, x.2, Equiv.apply_symm_apply]⟩
  invFun y := ⟨σ.symm y, by rw [← blocks_symm_mk, y.2]⟩
  left_inv x := by simp
  right_inv y := by simp

@[simp] lemma onBlock_coe (σ : U ≃ V) (s : Setoid U) (q) (x : Block s ((blocks σ s).symm q)) :
    (onBlock σ s q x : V) = σ x := rfl

instance : Finite (Setoid U) := Finite.of_injective (fun s : Setoid U => s.r) fun _ _ h =>
  Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y)

/-- The substitution: a partition of `U`, a structure of `F` on the set of blocks and a
structure of `G` on each block. -/
def comp (F G : Joyal) : Joyal where
  Str U _ := Σ s : Setoid U, F.Str (Quotient s) × ∀ q : Quotient s, G.Str (Block s q)
  map σ t := ⟨moveSetoid σ t.1, F.map (blocks σ t.1) t.2.1,
    fun q => G.map (onBlock σ t.1 q) (t.2.2 ((blocks σ t.1).symm q))⟩
  fin U _ := inferInstance
  map_id := by
    rintro U _ ⟨s, a, b⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext (F.map_eq_self (fun q => ?_) a) (funext fun q => ?_)))
    · induction q using Quotient.inductionOn; rfl
    · induction q using Quotient.inductionOn
      exact G.map_eq_self (fun _ => rfl) _
  map_comp := by
    rintro U V W _ _ _ σ τ ⟨s, a, b⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (funext fun q => ?_)))
    · refine (F.map_eq_map (fun q => ?_) a).trans (F.map_comp _ _ a)
      induction q using Quotient.inductionOn; rfl
    · induction q using Quotient.inductionOn
      rename_i x
      let x' := σ.symm (τ.symm x)
      exact (G.map_eq_map (fun _ => rfl) _).trans
        (G.map_comp (onBlock σ s (Quotient.mk _ (τ.symm x)))
          (onBlock τ (moveSetoid σ s) (Quotient.mk _ x)) (b (Quotient.mk s x')))

lemma comp_ext {s t : (comp F G).Str U} (h : s.1 = t.1)
    (h₁ : F.map (Quotient.congrRight (fun x y => by rw [h])) s.2.1 = t.2.1)
    (h₂ : ∀ x : U, G.map (Equiv.subtypeEquivRight fun y => by
        simp only [Quotient.eq]; rw [h]) (s.2.2 (Quotient.mk _ x)) = t.2.2 (Quotient.mk _ x)) :
    s = t := by
  obtain ⟨A, a, b⟩ := s
  obtain ⟨B, c, d⟩ := t
  obtain rfl : A = B := h
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ (funext fun q => ?_)))
  · refine (F.map_eq_self (fun q => ?_) a).symm.trans h₁
    induction q using Quotient.inductionOn; rfl
  · induction q using Quotient.inductionOn
    exact (G.map_eq_self (fun _ => rfl) _).symm.trans (h₂ _)

/-! ### The first examples -/

/-- `0`, without structures. -/
def zero : Joyal := ⟨fun _ _ => Empty, fun _ a => a, fun _ _ => inferInstance, fun _ => rfl,
  fun _ _ _ => rfl⟩

/-- `1`, with one structure on the empty set only. -/
def one : Joyal := ⟨fun U _ => PLift (IsEmpty U), fun σ a => ⟨σ.symm.isEmpty_congr.mpr a.1⟩,
  fun _ _ => inferInstance, fun _ => rfl, fun _ _ _ => rfl⟩

/-- `E`, with one structure on each set. -/
def sets : Joyal := ⟨fun _ _ => Unit, fun _ a => a, fun _ _ => inferInstance, fun _ => rfl,
  fun _ _ _ => rfl⟩

/-- `X`, with one structure on sets with one element. -/
def point : Joyal := ⟨fun U _ => PLift (Nat.card U = 1),
  fun σ a => ⟨(Nat.card_congr σ.symm).trans a.1⟩,
  fun _ _ => inferInstance, fun _ => rfl, fun _ _ _ => rfl⟩

/-- `F₊`, which agrees with `F` on nonempty sets and has no structure on the empty set. -/
def plus (F : Joyal) : Joyal where
  Str U _ := {_a : F.Str U // Nonempty U}
  map σ a := ⟨F.map σ a.1, a.2.map σ⟩
  fin _ _ := inferInstance
  map_id a := Subtype.ext (F.map_id a.1)
  map_comp σ τ a := Subtype.ext (F.map_comp σ τ a.1)

/-- The powers for the product. -/
def pow (F : Joyal) : ℕ → Joyal
  | 0 => one
  | k + 1 => mul F (pow F k)

/-- The linear orders of `U`, given by the relation `<`. -/
def orders : Joyal where
  Str U _ := {r : U → U → Prop // IsStrictTotalOrder U r}
  map σ r := ⟨fun x y => r.1 (σ.symm x) (σ.symm y), by
    have := r.2
    exact (RelEmbedding.preimage σ.symm.toEmbedding r.1).isStrictTotalOrder⟩
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-- The permutations of `U`; the transport is the conjugation. -/
def perms : Joyal where
  Str U _ := Equiv.Perm U
  map σ π := (σ.symm.trans π).trans σ
  fin _ _ := inferInstance
  map_id _ := rfl
  map_comp _ _ _ := rfl

end Joyal
end Arche.Lessons.Species.Shared
