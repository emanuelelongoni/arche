import Mathlib

open SimpleGraph

noncomputable section
namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Trees

set_option autoImplicit false
universe u

variable {V : Type u} {X Y : Type*}

abbrev Rest (v : V) := ↥({v}ᶜ : Set V)
abbrev trim (T : SimpleGraph V) (v : V) : SimpleGraph (Rest v) := T.induce {v}ᶜ

lemma rest_size [Finite V] (v : V) : Nat.card (Rest v) + 1 = Nat.card V := by
  classical
  let _ := Fintype.ofFinite V
  haveI : Nonempty V := ⟨v⟩
  have h := Fintype.card_pos (α := V)
  simp only [Rest,Nat.card_eq_fintype_card,Fintype.card_compl_set,Fintype.card_unique]
  omega

lemma induction_tree (P : ∀ {V : Type u}, SimpleGraph V → Prop)
    (base : ∀ {V : Type u} [Subsingleton V] (T : SimpleGraph V) (v : V), P T)
    (step : ∀ {V : Type u} [Finite V] (T : SimpleGraph V) (v : V) (w : Rest v),
      (∀ a, T.Adj v a ↔ a = w.val) →
      (trim T v).edgeSet.ncard + 1 = T.edgeSet.ncard → P (trim T v) → P T)
    [Finite V] (T : SimpleGraph V) (ht : T.IsTree) : P T := by
  classical
  generalize he : Nat.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    cases subsingleton_or_nontrivial V with
    | inl hs => exact base T ht.connected.nonempty.some
    | inr hn =>
      let _ := Fintype.ofFinite V
      obtain ⟨v,hv⟩ := ht.exists_vert_degree_one_of_nontrivial
      obtain ⟨w,hw,hu⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
      have ht' : (trim T v).IsTree :=
        ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,ht.isAcyclic.induce _⟩
      have hs := rest_size v
      refine step T v ⟨w,hw.ne.symm⟩ (fun a => ⟨hu a,fun e => e.symm ▸ hw⟩) ?_
        (ih (Nat.card (Rest v)) (by omega) _ ht' rfl)
      have := ht'.ncard_edgeSet_add_one
      have := ht.ncard_edgeSet_add_one
      omega

def single [Subsingleton V] (T : SimpleGraph V) (v : V) (G : SimpleGraph X) :
    (T →g G) ≃ X where
  toFun f := f v
  invFun x := ⟨fun _ => x,fun {a b} h => False.elim (h.ne (Subsingleton.elim a b))⟩
  left_inv f := by ext a; exact congrArg f (Subsingleton.elim _ _)
  right_inv _ := rfl

variable {T : SimpleGraph V} {v : V} {w : Rest v} {G : SimpleGraph X}

def restrict (v : V) (f : T →g G) : trim T v →g G :=
  ⟨fun a => f a.val,fun h => f.map_adj h⟩

open Classical in
def extend (hw : ∀ a, T.Adj v a ↔ a = w.val) (f : trim T v →g G)
    (x : G.neighborSet (f w)) : T →g G where
  toFun a := if h : a = v then x.val else f ⟨a,h⟩
  map_rel' := by
    intro a b hab
    by_cases ha : a = v
    · subst a
      have hb := hab.ne.symm
      rw [dif_pos rfl,dif_neg hb,show (⟨b,hb⟩ : Rest v) = w from Subtype.ext ((hw b).mp hab)]
      exact G.symm x.property
    by_cases hb : b = v
    · subst b
      rw [dif_neg ha,dif_pos rfl,show (⟨a,ha⟩ : Rest v) = w from Subtype.ext ((hw a).mp hab.symm)]
      exact x.property
    rw [dif_neg ha,dif_neg hb]
    exact f.map_adj hab

def splitLeaf (G : SimpleGraph X) (hw : ∀ a, T.Adj v a ↔ a = w.val) :
    (T →g G) ≃ Σ f : trim T v →g G, G.neighborSet (f w) where
  toFun f := ⟨restrict v f, f v, f.map_adj ((hw _).mpr rfl).symm⟩
  invFun z := extend hw z.1 z.2
  left_inv f := by
    ext a
    by_cases h : a = v <;> simp [extend,restrict,h]
  right_inv := by
    rintro ⟨f,x⟩
    have h : restrict v (extend hw f x) = f := by
      ext a
      simp [restrict,extend,show a.val ≠ v from a.property]
    apply Sigma.ext h
    generalize hy : (⟨extend hw f x v, _⟩ : G.neighborSet (restrict v (extend hw f x) w)) = y
    have e : y.val = x.val := by rw [← hy]; simp [extend]
    exact Subtype.heq_of_eq e
#check Subtype.heq_of_eq
#check Fintype.card_congr
#check Fintype.card_eq.mp
#check Fintype.card_compl_set
#check Finite.of_injective
#check RelHom.ext

