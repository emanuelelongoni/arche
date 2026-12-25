import Mathlib.Data.Set.Card
import Arche.Lessons.First.W2Laws.Derivation
import Arche.Lessons.First.W2Laws.Preserved
import Arche.Lessons.First.W2Laws.Values

/-! # Laws and models answer each other

The relation "the identity holds in the algebra" gives two maps, `Ident` from classes of algebras to
sets of identities over `X` and `Mod` in the other direction (`alg.closure.models-laws`).

The signature lies in a universe `s`, the set `X` in a universe `x`, and the algebras in any universe
`max s x w` that contains the terms over `X`. Algebras may be empty and classes may be empty. -/

namespace Arche.Lessons.First.W2Closure.Models
open Arche.Lessons.UniversalAlgebra.Free
open Arche.Lessons.First.W2Laws.Derivation (Derives sound complete)
open Arche.Lessons.First.W2Laws.Preserved (holds_sub holds_image holds_prod)
open Arche.Lessons.First.W2Laws.Values (occ occ_finite rename value_rename)
universe s v w x y

variable {σ : Signature.{s}} {X : Type x} {Y : Type y}

/-! ## The definitions -/

/-- `Id(K)`: the identities over `X` that hold in all members of `K`. -/
def Ident (X : Type x) (K : Set (Alg.{s,v} σ)) : Set (Term σ X × Term σ X) :=
  {p | ∀ A ∈ K, Holds A p.1 p.2}

/-- `Mod(E)`: the algebras in which all identities of `E` hold. -/
def Mod (E : Set (Term σ X × Term σ X)) : Set (Alg.{s,v} σ) := {A | ∀ p ∈ E, Holds A p.1 p.2}

/-- A variety is the class of all algebras in which the identities of a set hold. The variables may
form any set `Y` of the universe `y`, which need not be related to `X`. -/
def IsVariety (V : Set (Alg.{s,v} σ)) : Prop :=
  ∃ (Y : Type y) (E : Set (Term σ Y × Term σ Y)), V = Mod E

/-- `E` contains all that is derivable from it. -/
def DerivablyClosed (E : Set (Term σ X × Term σ X)) : Prop := ∀ t t', Derives E t t' → (t, t') ∈ E

/-- `A` is the image of a subalgebra `U` of a product of a family of members of `K`. The family may
be empty. -/
def ImageOfSub (K : Set (Alg.{s,v} σ)) (A : Alg.{s,v} σ) : Prop :=
  ∃ (I : Type v) (B : I → Alg.{s,v} σ), (∀ i, B i ∈ K) ∧
    ∃ (U : Subalg (prod B)) (f : Hom U.alg A), Function.Surjective f

/-! ## Step 1. The connection -/

/-- Step 1, part (a). -/
lemma connection (E : Set (Term σ X × Term σ X)) (K : Set (Alg.{s,v} σ)) :
    E ⊆ Ident X K ↔ K ⊆ Mod E :=
  ⟨fun h _ hA _ hp => h hp _ hA, fun h _ hp _ hA => h hA _ hp⟩

lemma subset_ident_mod (E : Set (Term σ X × Term σ X)) : E ⊆ Ident X (Mod.{s,v} E) :=
  (connection E _).mpr subset_rfl

lemma subset_mod_ident (K : Set (Alg.{s,v} σ)) : K ⊆ Mod (Ident X K) :=
  (connection _ K).mp subset_rfl

/-- `Mod` reverses inclusion, by (a). -/
lemma mod_anti {E E' : Set (Term σ X × Term σ X)} (h : E ⊆ E') : Mod.{s,v} E' ⊆ Mod E :=
  (connection E _).mp (h.trans (subset_ident_mod E'))

/-- `Id` reverses inclusion, by (a). -/
lemma ident_anti {K K' : Set (Alg.{s,v} σ)} (h : K ⊆ K') : Ident X K' ⊆ Ident X K :=
  (connection _ K).mpr (h.trans (subset_mod_ident K'))

/-! ## Step 2. Closed sets of identities -/

/-- A copy of an algebra in a larger universe. -/
def up (A : Alg.{s,v} σ) : Alg.{s, max v w} σ where
  carrier := ULift.{w} A
  op c a := ⟨A.op c fun i => (a i).down⟩

lemma holds_up {A : Alg.{s,v} σ} {t t' : Term σ X} : Holds (up.{s,v,w} A) t t' ↔ Holds A t t' :=
  ⟨fun h => holds_image h ⟨ULift.down, fun _ _ => rfl⟩ fun a => ⟨⟨a⟩, rfl⟩,
    fun h => holds_image h ⟨ULift.up, fun _ _ => rfl⟩ fun a => ⟨a.down, rfl⟩⟩

/-- Step 2, part (b). What holds in all models of `E` is what is derivable from `E`. -/
lemma ident_mod (E : Set (Term σ X × Term σ X)) (t t' : Term σ X) :
    (t, t') ∈ Ident X (Mod.{s, max s x w} E) ↔ Derives E t t' := by
  constructor
  · intro h
    refine complete fun A hA => holds_up.{s, max s x, w}.mp (h (up A) ?_)
    exact fun p hp => holds_up.mpr (hA p.1 p.2 hp)
  · exact fun h A hA => sound h fun p q m => hA (p, q) m

/-! ## Step 3. Images of subalgebras of products -/

/-- Step 3. The identities pass to the product, to `U` and to `A`. -/
lemma mem_mod_of_image {K : Set (Alg.{s,v} σ)} {A : Alg.{s,v} σ} (h : ImageOfSub K A) :
    A ∈ Mod (Ident X K) := by
  obtain ⟨I, B, hB, U, f, hf⟩ := h
  intro p hp
  have h1 : Holds (prod B) p.1 p.2 := holds_prod fun i => hp (B i) (hB i)
  have h2 : Holds U.alg p.1 p.2 := holds_sub h1 U
  exact holds_image h2 f hf

/-! ## Step 4. Other sets of variables -/

/-- The value depends only on the variables that occur. -/
lemma value_congr {A : Alg.{s,v} σ} {a b : X → A} (t : Term σ X) (h : ∀ z ∈ occ t, a z = b z) :
    value a t = value b t := by
  induction t with
  | var z => exact h z rfl
  | app c t ih =>
    exact congrArg (A.op c) (funext fun i => ih i fun z hz => h z (Set.mem_iUnion.mpr ⟨i, hz⟩))

/-- As `X` is infinite, some map `r : Z → X` is injective on the variables of `t` and `t'`. -/
lemma exists_renaming [Infinite X] {Z : Type y} (t t' : Term σ Z) :
    ∃ r : Z → X, Set.InjOn r (occ t ∪ occ t') := by
  obtain ⟨r, -, h⟩ := ((occ_finite t).union (occ_finite t')).exists_injOn_of_encard_le
    (t := (Set.univ : Set X)) (by simp [Set.infinite_univ.encard_eq])
  exact ⟨r, h⟩

/-- An identity survives each renaming: the value of `r(t)` at `b` is that of `t` at `b r`. -/
lemma holds_rename {Z : Type y} {B : Alg.{s,v} σ} (r : Z → X) {t t' : Term σ Z}
    (h : Holds B t t') : Holds B (rename r t) (rename r t') := by
  intro b
  rw [value_rename, value_rename]
  exact h _

/-- If `r` is injective on the variables that occur, `t ≈ t'` follows from `r(t) ≈ r(t')`. -/
lemma holds_of_rename {Z : Type y} {A : Alg.{s,v} σ} {r : Z → X} {t t' : Term σ Z}
    (inj : Set.InjOn r (occ t ∪ occ t')) (h : Holds A (rename r t) (rename r t')) :
    Holds A t t' := by
  rcases isEmpty_or_nonempty A with e | ne
  · -- if `A` is empty, there is no variable, no symbol without places, and so no term
    exact fun a => (e.false (value a t)).elim
  intro a
  classical
  -- choose `a'` with `a'(r(z)) = a(z)` for the variables that occur
  let a' : X → A := fun n =>
    if e : ∃ z ∈ occ t ∪ occ t', r z = n then a e.choose else Classical.choice ne
  have ha' : ∀ z ∈ occ t ∪ occ t', a' (r z) = a z := by
    intro z hz
    have e : ∃ z' ∈ occ t ∪ occ t', r z' = r z := ⟨z, hz, rfl⟩
    have h1 : a' (r z) = a e.choose := by simp only [a', dite_eq_left e]
    exact h1.trans (congrArg a (inj e.choose_spec.1 hz e.choose_spec.2))
  calc value a t = value a' (rename r t) := by
        rw [value_rename]; exact (value_congr t fun z hz => ha' z (.inl hz)).symm
    _ = value a' (rename r t') := h a'
    _ = value a t' := by
        rw [value_rename]; exact value_congr t' fun z hz => ha' z (.inr hz)

/-- Step 4. If the identities of `K` over `X` hold in `A`, so do those over any set `Z`. -/
lemma other_variables [Infinite X] {K : Set (Alg.{s,v} σ)} {A : Alg.{s,v} σ}
    (hA : A ∈ Mod (Ident X K)) (Z : Type y) : Models (· ∈ K) Z A := by
  intro t t' h
  obtain ⟨r, inj⟩ := exists_renaming (X := X) t t'
  exact holds_of_rename inj (hA (rename r t, rename r t') fun B hB => holds_rename r (h B hB))

/-! ## Step 5. The converse -/

/-- Step 5. `A` is the image of the free algebra of `K` on the set `A`, and this is isomorphic to a
subalgebra of a product of members of `K`. -/
lemma image_of_mem_mod [Infinite X] {K : Set (Alg.{s, max s v} σ)} {A : Alg.{s, max s v} σ}
    (hA : A ∈ Mod (Ident X K)) : ImageOfSub K A := by
  -- the homomorphism `F_K(A) → A` that sends the generator of `a` to `a`
  let f : Hom (F (· ∈ K) A) A := lift (other_variables hA A) id
  have hf : Function.Surjective f := fun a => ⟨cls _ (.var a), rfl⟩
  obtain ⟨I, B, hB, U, j, inj, sur⟩ := embeds (· ∈ K) (A : Type (max s v))
  -- the inverse of the isomorphism `j` of `F_K(A)` with `U`
  choose g hg using sur
  let g' : Hom U.alg (F (· ∈ K) A) := ⟨g, fun c u => inj (by rw [hg, j.map_op]; simp only [hg])⟩
  refine ⟨I, B, hB, U, f.comp g', fun a => ?_⟩
  obtain ⟨z, rfl⟩ := hf a
  exact ⟨j z, congrArg f (inj (hg (j z)))⟩

/-! ## Step 6. The bijections -/

/-- By the renaming of Step 4 each infinite set `X` serves as the set of variables. -/
lemma change_variables (X : Type x) [Infinite X] (E : Set (Term σ Y × Term σ Y)) :
    ∃ E' : Set (Term σ X × Term σ X), Mod.{s,v} E = Mod E' := by
  choose r inj using fun p : Term σ Y × Term σ Y => exists_renaming (X := X) p.1 p.2
  refine ⟨(fun p => (rename (r p) p.1, rename (r p) p.2)) '' E, Set.Subset.antisymm ?_ ?_⟩
  · rintro A hA _ ⟨p, hp, rfl⟩
    exact holds_rename (r p) (hA p hp)
  · exact fun A hA p hp => holds_of_rename (inj p) (hA _ ⟨p, hp, rfl⟩)

/-- The classes `Mod(E)` with `E` over `X` are varieties, whatever the universe of the variables in
the definition of a variety. -/
lemma mod_isVariety (E : Set (Term σ X × Term σ X)) : IsVariety.{s,v,y} (Mod E) :=
  ⟨ULift.{y} ℕ, change_variables _ E⟩

/-- `Id(Mod(E)) = E` if `E` contains all that is derivable from it. -/
lemma ident_mod_eq {E : Set (Term σ X × Term σ X)} (h : DerivablyClosed E) :
    Ident X (Mod.{s, max s x w} E) = E :=
  Set.Subset.antisymm (fun p hp => h p.1 p.2 ((ident_mod.{s,w,x} E p.1 p.2).mp hp))
    (subset_ident_mod E)

/-- `Mod(Id(V)) = V` for a variety. -/
lemma mod_ident_eq [Infinite X] {V : Set (Alg.{s,v} σ)} (h : IsVariety.{s,v,y} V) :
    Mod (Ident X V) = V := by
  obtain ⟨Y, E₀, h₀⟩ := h
  obtain ⟨E, hE⟩ := change_variables.{s,v} X E₀
  have e : V = Mod E := h₀.trans hE
  refine Set.Subset.antisymm ?_ (subset_mod_ident V)
  have h1 : E ⊆ Ident X V := (connection E V).mpr e.subset
  exact (mod_anti h1).trans e.symm.subset

/-- `Id(V)` contains what is derivable from it, for this holds in all members of `V`. -/
lemma ident_closed (V : Set (Alg.{s,v} σ)) : DerivablyClosed (Ident X V) :=
  fun _ _ d _ hA => sound d fun p q m => subset_mod_ident V hA (p, q) m

/-- `alg.closure.models-laws.proof`. For an infinite set `X` of variables: (a) the connection;
(b) `Id(Mod(E))` is the set of the identities derivable from `E`; (c) `Mod(Id(K))` consists of the
images of subalgebras of products of members of `K`; (d) `Mod` and `Id` are bijections, inverse to
each other, between the sets of identities over `X` that contain all that is derivable from them and
the varieties, and they reverse inclusion. -/
theorem models_laws (σ : Signature.{s}) (X : Type x) [Infinite X] :
    (∀ (E : Set (Term σ X × Term σ X)) (K : Set (Alg.{s, max s x w} σ)),
      E ⊆ Ident X K ↔ K ⊆ Mod E) ∧
    (∀ E : Set (Term σ X × Term σ X),
      Ident X (Mod.{s, max s x w} E) = {p | Derives E p.1 p.2}) ∧
    (∀ K : Set (Alg.{s, max s x w} σ), Mod (Ident X K) = {A | ImageOfSub K A}) ∧
    (Set.BijOn (Mod.{s, max s x w} (σ := σ) (X := X)) {E | DerivablyClosed E}
        {V | IsVariety.{s, max s x w, y} V} ∧
      Set.BijOn (Ident X) {V : Set (Alg.{s, max s x w} σ) | IsVariety.{s, max s x w, y} V}
        {E | DerivablyClosed E} ∧
      (∀ E : Set (Term σ X × Term σ X), DerivablyClosed E → Ident X (Mod.{s, max s x w} E) = E) ∧
      (∀ V : Set (Alg.{s, max s x w} σ), IsVariety.{s, max s x w, y} V → Mod (Ident X V) = V) ∧
      (∀ E E' : Set (Term σ X × Term σ X), E ⊆ E' → Mod.{s, max s x w} E' ⊆ Mod E) ∧
      ∀ V V' : Set (Alg.{s, max s x w} σ), V ⊆ V' → Ident X V' ⊆ Ident X V) := by
  have left : ∀ E : Set (Term σ X × Term σ X), DerivablyClosed E →
      Ident X (Mod.{s, max s x w} E) = E := fun _ => ident_mod_eq.{s,w,x}
  have right : ∀ V : Set (Alg.{s, max s x w} σ), IsVariety.{s, max s x w, y} V →
      Mod (Ident X V) = V := fun _ => mod_ident_eq
  refine ⟨connection, fun E => Set.ext fun p => ident_mod.{s,w,x} E p.1 p.2, fun K => ?_,
    ?_, ?_, left, right, fun _ _ => mod_anti, fun _ _ => ident_anti⟩
  · exact Set.Subset.antisymm (fun _ => image_of_mem_mod.{s, max x w, x}) fun _ => mem_mod_of_image
  · exact Set.InvOn.bijOn ⟨left, right⟩ (fun E _ => mod_isVariety E) fun V _ => ident_closed V
  · exact Set.InvOn.bijOn ⟨right, left⟩ (fun V _ => ident_closed V) fun E _ => mod_isVariety E

end Arche.Lessons.First.W2Closure.Models
