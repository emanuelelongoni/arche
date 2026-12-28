import Mathlib

set_option autoImplicit false
namespace Arche.Lessons.Astra.ClaimsArrowsFirst1.Graphs
noncomputable section

universe u
open Function
variable {X Y Z : Type u}

local instance finiteHom [Finite X] [Finite Y] (T : X → X → Prop) (G : Y → Y → Prop) :
    Finite (T →r G) :=
  Finite.of_injective (fun f : T →r G => f.toFun) (fun _ _ h => RelHom.ext (congrFun h))

local instance finitePart [Finite X] : Finite (Setoid X) :=
  Finite.of_injective (fun s : Setoid X => s.r)
    (fun _ _ h => Setoid.ext fun x y => iff_of_eq (congrFun (congrFun h x) y))

abbrev Inj (T : X → X → Prop) (G : Y → Y → Prop) := {f : T →r G // Injective f}

def collapsed (T : X → X → Prop) (s : Setoid X) (a b : Quotient s) :=
  ∃ x y, Quotient.mk s x = a ∧ Quotient.mk s y = b ∧ T x y

def independent (T : X → X → Prop) (s : Setoid X) := ∀ x y, T x y → ¬ s.r x y

abbrev Fiber (T : X → X → Prop) (G : Y → Y → Prop) (s : Setoid X) :=
  {f : T →r G // Setoid.ker f = s}

def back (T : X → X → Prop) (G : Y → Y → Prop) (s : Setoid X)
    (f : Inj (collapsed T s) G) : Fiber T G s :=
  ⟨⟨fun x => f.val (Quotient.mk s x),fun {x y} h => f.val.map_rel' ⟨x,y,rfl,rfl,h⟩⟩,
    Setoid.ext fun _ _ => f.property.eq_iff.trans Quotient.eq⟩

lemma factor (T : X → X → Prop) (G : Y → Y → Prop) (s : Setoid X) :
    Bijective (back T G s) := by
  constructor
  · intro f g h
    apply Subtype.ext
    apply RelHom.ext
    intro x
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective x
    exact congrArg (fun z : Fiber T G s => z.val a) h
  · rintro ⟨f,rfl⟩
    refine ⟨⟨⟨Setoid.kerLift f,?_⟩,Setoid.kerLift_injective f⟩,Subtype.ext (RelHom.ext fun _ => rfl)⟩
    rintro _ _ ⟨a,b,rfl,rfl,h⟩
    exact f.map_rel' h

lemma partition [Finite X] [Finite Y] (T : X → X → Prop) (G : Y → Y → Prop)
    [Fintype (Setoid X)] :
    Nat.card (T →r G) = ∑ s : Setoid X, Nat.card (Fiber T G s) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : T →r G => Setoid.ker f)).symm

open scoped Classical in
theorem split [Finite X] [Finite Y] (T : SimpleGraph X) (G : SimpleGraph Y) :
    let _ := Fintype.ofFinite (Setoid X)
    Nat.card (T →g G) = ∑ s : Setoid X with independent T.Adj s,
      Nat.card (Inj (collapsed T.Adj s) G.Adj) := by
  let := Fintype.ofFinite (Setoid X)
  rw [partition]
  refine (Finset.sum_subset (Finset.filter_subset (independent T.Adj) Finset.univ) ?_).symm.trans ?_
  · intro s _ h
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨?_⟩
    rintro ⟨f,rfl⟩
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x y e (eq : f x = f y) =>
      G.ne_of_adj (f.map_rel' e) eq⟩)
  · exact Finset.sum_congr rfl fun s _ =>
      Nat.card_congr (Equiv.ofBijective _ (factor T.Adj G.Adj s)).symm


lemma smaller [Finite X] [Finite Y] (f : X → Y) (hf : Surjective f) (hn : ¬ Injective f) :
    Nat.card Y < Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective f hf) fun h => ?_
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  exact hn ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf,h.symm⟩).1

lemma smallerQ [Finite X] (s : Setoid X) (h : s ≠ ⊥) : Nat.card (Quotient s) < Nat.card X := by
  apply smaller (Quotient.mk s) Quotient.mk_surjective
  intro hi
  exact h (Setoid.ext fun x y => ⟨fun a => hi (Quotient.sound a),fun e => by
    change x = y at e
    subst y
    exact s.refl _⟩)

def bottomEquiv (T : X → X → Prop) (G : Y → Y → Prop) : Fiber T G ⊥ ≃ Inj T G where
  toFun f := ⟨f.val,Setoid.ker_eq_bot_iff.mp f.property⟩
  invFun f := ⟨f.val,Setoid.ker_eq_bot_iff.mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def Undirected (T : X → X → Prop) := ∀ ⦃x y⦄, T x y → T y x

lemma unmix [Finite Y] [Finite Z] (G : Y → Y → Prop) (H : Z → Z → Prop) (n : ℕ)
    (test : ∀ (V : Type u) [Finite V] (T : V → V → Prop), Undirected T → Nat.card V ≤ n →
      Nat.card (T →r G) = Nat.card (T →r H))
    {X : Type u} [Finite X] (T : X → X → Prop) (hs : Undirected T) (bound : Nat.card X ≤ n) :
    Nat.card (Inj T G) = Nat.card (Inj T H) := by
  classical
  let := Fintype.ofFinite (Setoid X)
  have e := test X T hs bound
  rw [partition,partition,← Finset.sum_erase_add _ _ (Finset.mem_univ (⊥ : Setoid X)),
    ← Finset.sum_erase_add _ (fun s => Nat.card (Fiber T H s)) (Finset.mem_univ (⊥ : Setoid X)),
    Nat.card_congr (bottomEquiv T G),Nat.card_congr (bottomEquiv T H)] at e
  have sm : ∑ s ∈ Finset.univ.erase (⊥ : Setoid X), Nat.card (Fiber T G s) =
      ∑ s ∈ Finset.univ.erase (⊥ : Setoid X), Nat.card (Fiber T H s) := by
    refine Finset.sum_congr rfl fun s mem => ?_
    have lt := smallerQ s (Finset.mem_erase.mp mem).1
    have sym : Undirected (collapsed T s) := by
      rintro _ _ ⟨a,b,rfl,rfl,h⟩
      exact ⟨b,a,rfl,rfl,hs h⟩
    rw [← Nat.card_congr (Equiv.ofBijective _ (factor T G s)),
      ← Nat.card_congr (Equiv.ofBijective _ (factor T H s))]
    exact unmix G H n test (collapsed T s) sym (lt.le.trans bound)
  omega
termination_by Nat.card X
decreasing_by exact lt

lemma ontoOfMutual [Finite X] (f : X → Y) (g : Y → X) (hf : Injective f) (hg : Injective g) :
    Surjective f := by
  intro y
  obtain ⟨x,h⟩ := (Finite.injective_iff_surjective.mp (hg.comp hf)) (g y)
  exact ⟨x,hg h⟩

abbrev Edges (G : X → X → Prop) := {e : X × X // G e.1 e.2}

def edgeMap {G : X → X → Prop} {H : Y → Y → Prop} (f : Inj G H) :
    Edges G → Edges H := fun e => ⟨(f.val e.val.1,f.val e.val.2),f.val.map_rel' e.property⟩

lemma edgeInj {G : X → X → Prop} {H : Y → Y → Prop} (f : Inj G H) :
    Injective (edgeMap f) := fun _ _ h => Subtype.ext (Prod.ext
      (f.property (congrArg (fun z : Edges H => z.val.1) h))
      (f.property (congrArg (fun z : Edges H => z.val.2) h)))

lemma mutualIso [Finite X] {G : X → X → Prop} {H : Y → Y → Prop} (f : Inj G H) (g : Inj H G) :
    Nonempty (G ≃r H) := by
  refine ⟨⟨Equiv.ofBijective f.val ⟨f.property,ontoOfMutual _ _ f.property g.property⟩,?_⟩⟩
  intro x y
  refine ⟨fun h => ?_,f.val.map_rel'⟩
  obtain ⟨⟨⟨a,b⟩,hab⟩,he⟩ := ontoOfMutual _ _ (edgeInj f) (edgeInj g) ⟨(f.val x,f.val y),h⟩
  have eq : (f.val a,f.val b) = (f.val x,f.val y) := congrArg Subtype.val he
  rw [← f.property (Prod.mk.inj eq).1,← f.property (Prod.mk.inj eq).2]
  exact hab

def onePoint (G : Y → Y → Prop) :
    ((fun _ _ : PUnit.{u+1} => False) →r G) ≃ Y where
  toFun f := f PUnit.unit
  invFun y := ⟨fun _ => y, fun h => h.elim⟩
  left_inv f := RelHom.ext fun x => by cases x; rfl
  right_inv _ := rfl

lemma selfPos [Finite X] (G : X → X → Prop) : 0 < Nat.card (Inj G G) :=
  Nat.card_pos_iff.mpr ⟨⟨RelHom.id G,injective_id⟩,inferInstance⟩

lemma identify [Finite X] [Finite Y] {G : X → X → Prop} {H : Y → Y → Prop}
    (sg : Undirected G) (sh : Undirected H) (n : ℕ)
    (test : ∀ (V : Type u) [Finite V] (T : V → V → Prop), Undirected T → Nat.card V ≤ n →
      Nat.card (T →r G) = Nat.card (T →r H))
    (gx : Nat.card X ≤ n) (hy : Nat.card Y ≤ n) : Nonempty (G ≃r H) := by
  have a := selfPos G
  have b := selfPos H
  rw [unmix G H n test G sg gx] at a
  rw [← unmix G H n test H sh hy] at b
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp a).1
  obtain ⟨g⟩ := (Nat.card_pos_iff.mp b).1
  exact mutualIso f g

theorem loops [Finite X] [Finite Y] {G : X → X → Prop} {H : Y → Y → Prop}
    (sg : Undirected G) (sh : Undirected H)
    (test : ∀ (V : Type u) [Finite V] (T : V → V → Prop), Undirected T →
      Nat.card (T →r G) = Nat.card (T →r H)) : Nonempty (G ≃r H) :=
  identify sg sh (max (Nat.card X) (Nat.card Y)) (fun V _ T s _ => test V T s)
    (le_max_left _ _) (le_max_right _ _)

lemma simple [Finite X] [Finite Y] (G : SimpleGraph X) (H : SimpleGraph Y) (n : ℕ)
    (test : ∀ (V : Type u) [Finite V] (T : SimpleGraph V), Nat.card V ≤ n →
      Nat.card (T →g G) = Nat.card (T →g H))
    (gx : Nat.card X ≤ n) (hy : Nat.card Y ≤ n) : Nonempty (G ≃g H) := by
  refine identify (G := G.Adj) (H := H.Adj) (fun _ _ e => e.symm) (fun _ _ e => e.symm)
    n ?_ gx hy
  intro V _ T hs h
  by_cases irr : ∀ x, ¬ T x x
  · exact test V ⟨T,⟨fun _ _ e => hs e⟩,⟨irr⟩⟩ h
  push Not at irr
  obtain ⟨x,hx⟩ := irr
  have z {W : Type u} (A : SimpleGraph W) : Nat.card (T →r A.Adj) = 0 :=
    Nat.card_eq_zero.mpr (.inl ⟨fun f => (f.map_rel' hx).ne rfl⟩)
  rw [z G,z H]

theorem lovasz [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (G : SimpleGraph X) (H : SimpleGraph Y)
    (test : ∀ (V : Type u) [Finite V] [Nonempty V] (T : SimpleGraph V), Nat.card V ≤ Nat.card X →
      Nat.card (T →g G) = Nat.card (T →g H)) : Nonempty (G ≃g H) := by
  have p := test PUnit.{u+1} ⊥ (by simp only [Nat.card_eq_fintype_card,Fintype.card_punit]; exact Nat.card_pos)
  have eq := (Nat.card_congr (onePoint G.Adj)).symm.trans (p.trans (Nat.card_congr (onePoint H.Adj)))
  refine simple G H (Nat.card X) ?_ le_rfl eq.ge
  intro V _ T h
  cases isEmpty_or_nonempty V with
  | inr ne => exact test V T h
  | inl em =>
    have z {W : Type u} (A : SimpleGraph W) : Nat.card (T →g A) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f g => RelHom.ext fun x => isEmptyElim x⟩,
        ⟨⟨isEmptyElim, fun {x} _ => isEmptyElim x⟩⟩⟩
    rw [z G,z H]

lemma allTests [Finite X] [Finite Y] {G : SimpleGraph X} {H : SimpleGraph Y}
    (h : ∀ (V : Type u) [Finite V] (T : SimpleGraph V), Nat.card (T →g G) = Nat.card (T →g H)) :
    Nonempty (G ≃g H) :=
  simple G H (max (Nat.card X) (Nat.card Y)) (fun V _ T _ => h V T)
    (le_max_left _ _) (le_max_right _ _)

section Products

variable {A B C : Type*}

def tensor (G : SimpleGraph A) (H : SimpleGraph B) : SimpleGraph (A × B) where
  Adj x y := G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

def coordinates (T : SimpleGraph C) (G : SimpleGraph A) (H : SimpleGraph B) :
    (T →g tensor G H) ≃ (T →g G) × (T →g H) where
  toFun f := (⟨fun x => (f x).1,fun h => (f.map_rel' h).1⟩,
    ⟨fun x => (f x).2,fun h => (f.map_rel' h).2⟩)
  invFun p := ⟨fun x => (p.1 x,p.2 x),fun h => ⟨p.1.map_rel' h,p.2.map_rel' h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma tensorCount (T : SimpleGraph C) (G : SimpleGraph A) (H : SimpleGraph B) :
    Nat.card (T →g tensor G H) = Nat.card (T →g G) * Nat.card (T →g H) := by
  rw [Nat.card_congr (coordinates T G H),Nat.card_prod]

def transport (T : SimpleGraph C) {G : SimpleGraph A} {H : SimpleGraph B} (e : G ≃g H) :
    (T →g G) ≃ (T →g H) where
  toFun f := ⟨fun x => e (f x),fun h => e.map_rel_iff.mpr (f.map_rel' h)⟩
  invFun f := ⟨fun x => e.symm (f x),fun h => e.symm.map_rel_iff.mpr (f.map_rel' h)⟩
  left_inv f := RelHom.ext fun x => e.symm_apply_apply (f x)
  right_inv f := RelHom.ext fun x => e.apply_symm_apply (f x)

end Products

theorem square [Finite X] [Finite Y] (G : SimpleGraph X) (H : SimpleGraph Y)
    (e : tensor G G ≃g tensor H H) : Nonempty (G ≃g H) := by
  apply allTests
  intro V _ T
  have h := Nat.card_congr (transport T e)
  rw [tensorCount,tensorCount] at h
  nlinarith

abbrev line := SimpleGraph.completeGraph (Fin 2)

theorem half [Finite X] [Finite Y] (G : SimpleGraph X) (H : SimpleGraph Y) :
    Nonempty (tensor G line ≃g tensor H line) ↔
      ∀ (V : Type u) [Finite V] (T : SimpleGraph V), T.IsBipartite →
        Nat.card (T →g G) = Nat.card (T →g H) := by
  constructor
  · rintro ⟨e⟩ V _ T bip
    have h := Nat.card_congr (transport T e)
    rw [tensorCount,tensorCount] at h
    have fin : Finite (T →g line) :=
      Finite.of_injective (fun f : T →g line => f.toFun) (fun _ _ eq => RelHom.ext (congrFun eq))
    exact Nat.eq_of_mul_eq_mul_right (Nat.card_pos_iff.mpr ⟨bip,fin⟩) h
  · intro test
    apply allTests
    intro V _ T
    rw [tensorCount,tensorCount]
    by_cases h : T.IsBipartite
    · rw [test V T h]
    · have z : Nat.card (T →g line) = 0 := Nat.card_eq_zero.mpr (.inl (not_nonempty_iff.mp h))
      rw [z,mul_zero,mul_zero]

abbrev Onto (G : SimpleGraph X) (T : SimpleGraph Y) := {f : G →g T // Surjective f}

abbrev ImageFiber (G : SimpleGraph X) (T : SimpleGraph Y) (s : Set Y) :=
  {f : G →g T // Set.range f = s}

def restrictImage (G : SimpleGraph X) (T : SimpleGraph Y) (s : Set Y)
    (f : ImageFiber G T s) : Onto G (T.induce s) :=
  ⟨⟨fun x => ⟨f.val x, f.property.le (Set.mem_range_self x)⟩,
    fun h => f.val.map_rel' h⟩,by
      intro y
      obtain ⟨x,h⟩ := (show y.val ∈ Set.range f.val by rw [f.property]; exact y.property)
      exact ⟨x,Subtype.ext h⟩⟩

lemma rangeCount (G : SimpleGraph X) (T : SimpleGraph Y) (s : Set Y) :
    Nat.card (ImageFiber G T s) = Nat.card (Onto G (T.induce s)) := by
  apply Nat.card_congr
  refine Equiv.ofBijective (restrictImage G T s) ⟨?_,?_⟩
  · intro f g e
    exact Subtype.ext (RelHom.ext fun x => congrArg (fun z : Onto G (T.induce s) => (z.val x).val) e)
  · rintro ⟨f,h⟩
    refine ⟨⟨⟨fun x => (f x).val,fun e => f.map_rel' e⟩,?_⟩,rfl⟩
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (f x).property
    · intro hy
      obtain ⟨x,hx⟩ := h ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val hx⟩

def full (G : SimpleGraph X) (T : SimpleGraph Y) : ImageFiber G T Set.univ ≃ Onto G T where
  toFun f := ⟨f.val,Set.range_eq_univ.mp f.property⟩
  invFun f := ⟨f.val,Set.range_eq_univ.mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma smallerSet [Finite X] (s : Set X) (hs : s ≠ Set.univ) : Nat.card s < Nat.card X := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite s
  refine lt_of_le_of_ne (Nat.card_le_card_of_injective (Subtype.val : s → X) Subtype.val_injective) fun h => ?_
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  have b := (Fintype.bijective_iff_injective_and_card (Subtype.val : s → X)).mpr
    ⟨Subtype.val_injective,h⟩
  apply hs
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨y,rfl⟩ := b.2 x
  exact y.property

lemma byImage [Finite X] [Finite Y] (G : SimpleGraph X) (T : SimpleGraph Y)
    [Fintype (Set Y)] :
    Nat.card (G →g T) = ∑ s : Set Y, Nat.card (ImageFiber G T s) := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr (Equiv.sigmaFiberEquiv (fun f : G →g T => Set.range f)).symm

lemma ontoCount [Finite X] [Finite Y] (G : SimpleGraph X) (H : SimpleGraph Y)
    (test : ∀ (V : Type u) [Finite V] (T : SimpleGraph V), Nat.card (G →g T) = Nat.card (H →g T))
    {V : Type u} [Finite V] (T : SimpleGraph V) :
    Nat.card (Onto G T) = Nat.card (Onto H T) := by
  classical
  let := Fintype.ofFinite (Set V)
  have e := test V T
  rw [byImage,byImage,← Finset.sum_erase_add _ _ (Finset.mem_univ (Set.univ : Set V)),
    ← Finset.sum_erase_add _ (fun s => Nat.card (ImageFiber H T s)) (Finset.mem_univ (Set.univ : Set V)),
    Nat.card_congr (full G T),Nat.card_congr (full H T)] at e
  have sm : ∑ s ∈ Finset.univ.erase (Set.univ : Set V), Nat.card (ImageFiber G T s) =
      ∑ s ∈ Finset.univ.erase (Set.univ : Set V), Nat.card (ImageFiber H T s) := by
    refine Finset.sum_congr rfl fun s mem => ?_
    have lt := smallerSet s (Finset.mem_erase.mp mem).1
    rw [rangeCount,rangeCount]
    exact ontoCount G H test (T.induce s)
  omega
termination_by Nat.card V
decreasing_by exact lt

theorem outwards [Finite X] [Finite Y] (G : SimpleGraph X) (H : SimpleGraph Y)
    (test : ∀ (V : Type u) [Finite V] (T : SimpleGraph V), Nat.card (G →g T) = Nat.card (H →g T)) :
    Nonempty (G ≃g H) := by
  have pos {V : Type u} [Finite V] (T : SimpleGraph V) : 0 < Nat.card (Onto T T) :=
    Nat.card_pos_iff.mpr ⟨⟨RelHom.id T.Adj,surjective_id⟩,inferInstance⟩
  have a := pos G
  have b := pos H
  rw [ontoCount G H test] at a
  rw [← ontoCount G H test] at b
  obtain ⟨g⟩ := (Nat.card_pos_iff.mp a).1
  obtain ⟨f⟩ := (Nat.card_pos_iff.mp b).1
  have i : Injective f.val := by
    by_contra h
    exact (smaller f.val f.property h).not_ge (Nat.card_le_card_of_surjective g.val g.property)
  have j : Injective g.val := by
    by_contra h
    exact (smaller g.val g.property h).not_ge (Nat.card_le_card_of_surjective f.val f.property)
  exact mutualIso (G := G.Adj) (H := H.Adj) ⟨f.val,i⟩ ⟨g.val,j⟩

end
end Arche.Lessons.Astra.ClaimsArrowsFirst1.Graphs
