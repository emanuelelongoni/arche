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
  have : Nonempty V := ⟨v⟩
  have h := Fintype.card_pos (α := V)
  simp only [Rest,Nat.card_eq_fintype_card,Fintype.card_compl_set,Fintype.card_unique]
  omega

lemma induction_tree (P : ∀ {V : Type u}, SimpleGraph V → Prop)
    (base : ∀ {V : Type u} [Subsingleton V] (T : SimpleGraph V) (_v : V), P T)
    (step : ∀ {V : Type u} [Finite V] (T : SimpleGraph V) (v : V) (w : Rest v),
      (∀ a, T.Adj v a ↔ a = w.val) →
      (trim T v).edgeSet.ncard + 1 = T.edgeSet.ncard → P (trim T v) → P T)
    [Finite V] (T : SimpleGraph V) (ht : T.IsTree) : P T := by
  classical
  generalize he : Nat.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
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
      rw [dite_eq_left rfl,dite_eq_right hb,show (⟨b,hb⟩ : Rest v) = w from Subtype.ext ((hw b).mp hab)]
      exact Adj.symm x.property
    by_cases hb : b = v
    · subst b
      rw [dite_eq_right ha,dite_eq_left rfl,show (⟨a,ha⟩ : Rest v) = w from Subtype.ext ((hw a).mp hab.symm)]
      exact x.property
    rw [dite_eq_right ha,dite_eq_right hb]
    exact f.map_adj hab

lemma sub_heq {A : Type*} {B : Type*} {q : A → Set B} {a b : A} (h : a = b)
    {x : q a} {y : q b} (e : x.val = y.val) : HEq x y := by
  subst a
  exact heq_of_eq (Subtype.ext e)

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
    apply sub_heq (q := fun f : trim T v →g G => G.neighborSet (f w)) h
    change extend hw f x v = x.val
    simp [extend]


lemma hom_finite [Finite V] [Finite X] (T : SimpleGraph V) (G : SimpleGraph X) :
    Finite (T →g G) :=
  Finite.of_injective (fun f : T →g G => (f : V → X)) (fun _ _ h => RelHom.ext (congrFun h))

lemma regular [Finite X] (G : SimpleGraph X) (d : ℕ)
    (hd : ∀ x, Nat.card (G.neighborSet x) = d)
    [Finite V] (T : SimpleGraph V) (ht : T.IsTree) :
    Nat.card (T →g G) = Nat.card X * d ^ T.edgeSet.ncard := by
  classical
  refine induction_tree (fun {V} T => Nat.card (T →g G) = Nat.card X * d ^ T.edgeSet.ncard) ?_ ?_ T ht
  · intro V _ T v
    have e : T.edgeSet = ∅ := by
      ext z
      induction z using Sym2.inductionOn with
      | _ a b => simp [Subsingleton.elim a b]
    rw [Nat.card_congr (single T v G),e,Set.ncard_empty,pow_zero,mul_one]
  · intro V _ T v w hw h ih
    let _ := @Fintype.ofFinite _ (hom_finite (trim T v) G)
    rw [Nat.card_congr (splitLeaf G hw),Nat.card_sigma]
    simp only [hd,Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
      ih,← h,pow_succ,mul_assoc]

abbrev triangles := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))

theorem blind [Finite V] (T : SimpleGraph V) (ht : T.IsTree) :
    Nat.card (T →g cycleGraph 6) = 6 * 2 ^ T.edgeSet.ncard ∧
    Nat.card (T →g triangles) = 6 * 2 ^ T.edgeSet.ncard := by
  have hc : ∀ x, Nat.card ((cycleGraph 6).neighborSet x) = 2 := by
    intro x
    rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
    revert x
    decide
  have ht' : ∀ x, Nat.card (triangles.neighborSet x) = 2 := by
    have h : ∀ a : Fin 3, Nat.card ((⊤ : SimpleGraph (Fin 3)).neighborSet a) = 2 := by
      intro a
      rw [Nat.card_eq_fintype_card,card_neighborSet_eq_degree]
      revert a
      decide
    rintro (a|a)
    · rw [triangles,neighborSet_sum_inl,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ Sum.inl_injective,← Nat.card_coe_set_eq,h]
    · rw [triangles,neighborSet_sum_inr,Nat.card_coe_set_eq,Set.ncard_image_of_injective _ Sum.inr_injective,← Nat.card_coe_set_eq,h]
  rw [regular _ 2 hc T ht,regular _ 2 ht' T ht]
  simp

end Arche.Lessons.Astra.ClaimsArrowsFirst1.Trees
