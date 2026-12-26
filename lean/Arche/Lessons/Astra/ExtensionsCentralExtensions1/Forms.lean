import Arche.Lessons.Next.N9Extensions.EgEight
import Mathlib.Tactic
import Arche.Lessons.Astra.ExtensionsCentralExtensions1.Enumeration


namespace Arche.Lessons.Astra.ExtensionsCentralExtensions1.Forms


open Function Multiplicative Arche.Sections Arche.Lessons.LowDegree.BaerSum
open Arche.Lessons.Next.N9Extensions SharedGroups AmongGroups EgEight
open scoped BigOperators

abbrev F := ZMod 2
abbrev C := H V F
abbrev Extension (G : Type*) [Group G] := GroupExtension (Multiplicative F) G (Up V)

variable {G : Type*} [Group G] (T : Extension G) [Acts T]

theorem zeroAt (c : C) : form c 0 = 0 := by
  obtain ⟨f,rfl⟩ := QuotientAddGroup.mk_surjective c
  exact (f.2.1 1).1

def coefficients (t : F × F × F) := quad t.1 t.2.1 t.2.2

theorem uniqueForm (q : V → F) (h : q 0 = 0) : ∃! t, q = coefficients t := by
  refine ⟨(q (1,0),q (0,1),q (1,1) - q (1,0) - q (0,1)), ?_, ?_⟩
  · funext x
    obtain rfl|rfl|rfl|rfl := (by decide : ∀ x : V, x = 0 ∨ x = (1,0) ∨ x = (0,1) ∨ x = (1,1)) x
    all_goals simp [coefficients,quad,h]
  · rintro ⟨a,b,c⟩ rfl
    simp [coefficients,quad]
    abel

noncomputable def weight (q : V → F) := (Finset.univ.filter fun x => q x = 1).card

-- The four rows are indexed by the number of nonsingular vectors.
theorem weights : ∀ a b c : F,
    (weight (quad a b c) = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0) ∧
    (weight (quad a b c) = 2 ↔ ¬ (a = 0 ∧ b = 0) ∧ c = 0) ∧
    (weight (quad a b c) = 1 ↔ ¬ (a = 1 ∧ b = 1) ∧ c = 1) ∧
    (weight (quad a b c) = 3 ↔ a = 1 ∧ b = 1 ∧ c = 1) := by decide

theorem orderFour (g : G) (x : V) (hg : T.rightHom g = up x) :
    orderOf g = 4 ↔ x ≠ 0 ∧ form (cls T) x = 1 := by
  have two : g ^ 2 = inc T (form (cls T) x) := by rw [pow_two, square T g x hg]
  have e : g ^ 2 = 1 ↔ form (cls T) x = 0 := by
    rw [two, ← inc_zero (S := T), inj.eq_iff]
  have fourth : g ^ 4 = 1 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, two, pow_two, ← inc_add,
      CharTwo.add_self_eq_zero, inc_zero]
  have ord : orderOf g = 4 ↔ form (cls T) x ≠ 0 := by
    rw [ne_eq, ← e]
    exact ⟨fun h t => by have d := orderOf_dvd_of_pow_eq_one t; rw [h] at d; norm_num at d,
      fun h => orderOf_eq_prime_pow (p:=2) (n:=1) h fourth⟩
  rw [ord]
  constructor
  · intro hn
    exact ⟨fun h => hn (by rw [h,zeroAt]), (by decide : ∀ v : F, v ≠ 0 → v = 1) _ hn⟩
  · rintro ⟨-,h⟩
    rw [h]
    exact one_ne_zero

omit [Acts T] in
include T in
theorem size : Nat.card G = 8 := by
  have hk : Nat.card T.inl.range = 2 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective T.inl_injective).toEquiv]
    change Nat.card (Multiplicative (ZMod 2)) = 2
    simp
  have hi : T.inl.range.index = 4 := by
    rw [Subgroup.index_eq_card, Nat.card_congr T.quotientRangeInlEquivRight.toEquiv]
    rw [Nat.card_eq_fintype_card]
    decide
  rw [← T.inl.range.card_mul_index, hk, hi]

def Middle (G : Type*) [Group G] (q : V → F) : Prop :=
  (weight q = 0 → Nonempty (G ≃* Multiplicative (F × F × F))) ∧
  (weight q = 2 → Nonempty (G ≃* Multiplicative (ZMod 4 × F))) ∧
  (weight q = 1 → Nonempty (G ≃* DihedralGroup 4)) ∧
  (weight q = 3 → Nonempty (G ≃* QuaternionGroup 2))

theorem identify (hi : Injective form) : Middle G (form (cls T)) := by
  obtain ⟨⟨a,b,c⟩,e,-⟩ := uniqueForm _ (zeroAt (cls T))
  change form (cls T) = quad a b c at e
  have t := hi (e.trans (form_cl a b c).symm)
  rw [e]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨rfl,rfl,rfl⟩ := (weights a b c).1.mp h
    obtain ⟨S,_,hs⟩ := elementary
    exact middle_unique (t.trans hs.symm)
  · obtain ⟨ne,rfl⟩ := (weights a b c).2.1.mp h
    obtain ⟨S,_,hs⟩ := mixed_forms a b ne
    exact middle_unique (t.trans hs.symm)
  · obtain ⟨ne,rfl⟩ := (weights a b c).2.2.1.mp h
    obtain ⟨S,_,hs⟩ := dihedral_forms a b ne
    exact middle_unique (t.trans hs.symm)
  · obtain ⟨rfl,rfl,rfl⟩ := (weights a b c).2.2.2.mp h
    obtain ⟨S,_,hs⟩ := quaternion_form
    exact middle_unique (t.trans hs.symm)

theorem polarLifts (x y : V) :
    form (cls T) (x+y) - form (cls T) x - form (cls T) y = (skew (cls T)).1 x y := by
  obtain ⟨g,hg⟩ := T.rightHom_surjective (up x)
  obtain ⟨h,hh⟩ := T.rightHom_surjective (up y)
  have ex := SharedGroups.commutator T h g y x hh hg
  rw [Alt.swap, show ∀ a : F, -a = a by decide] at ex
  have prod : g*h*(g*h) = inc T ((skew (cls T)).1 x y) * (g*g) * (h*h) := by
    rw [← mul_assoc, mul_assoc g h g, ex, ← mul_assoc g, central, mul_assoc]
    simp only [mul_assoc]
  rw [square T (g*h) (x+y) (by rw [map_mul,hg,hh,up_add]),
      square T g x hg, square T h y hh, ← inc_add, ← inc_add] at prod
  rw [inj prod]
  abel

def bit (g : G) (a : F) : G := if a = 0 then 1 else g

theorem carry (g : G) (x : V) (hg : T.rightHom g = up x) (a b : F) :
    bit g a * bit g b = inc T (form (cls T) x * (a*b)) * bit g (a+b) := by
  have two : ∀ a : F, a = 0 ∨ a = 1 := by decide
  obtain rfl|rfl := two a <;> obtain rfl|rfl := two b <;>
    simp [bit,inc_zero,show (1:F)+1 = 0 by decide,square T g x hg]

abbrev a : V := (1,0)
abbrev b : V := (0,1)

def reduced (q : V → F) (x y : V) : F :=
  q a * (x.1*y.1) + q b * (x.2*y.2) + (q (a+b)-q a-q b) * (x.2*y.1)

theorem canonical :
    ∃ f : Z2 (Up V) F, cls T = QuotientAddGroup.mk f ∧
      ∀ x y : V, f.val (up x) (up y) = reduced (form (cls T)) x y := by
  obtain ⟨u,hu⟩ := T.rightHom_surjective (up a)
  obtain ⟨v,hv⟩ := T.rightHom_surjective (up b)
  let s : T.Section := ⟨fun x => bit u (toAdd x).1 * bit v (toAdd x).2, by
    intro x
    simp only [bit, map_mul, apply_ite T.rightHom, map_one, hu, hv]
    revert x
    decide⟩
  have norm : s 1 = 1 := by
    change bit u 0 * bit v 0 = 1
    simp [bit]
  refine ⟨cocyc s norm, anySection s norm, fun x y => ?_⟩
  let c := (skew (cls T)).1 a b
  have exchange : bit v x.2 * bit u y.1 =
      inc T (c * (x.2*y.1)) * (bit u y.1 * bit v x.2) := by
    have e := SharedGroups.commutator T v u b a hv hu
    rw [Alt.swap, show ∀ d : F, -d = d by decide] at e
    have two : ∀ t : F, t = 0 ∨ t = 1 := by decide
    rcases two x.2 with h|h <;> rcases two y.1 with k|k <;> simp [h,k,bit,inc_zero]
    exact e
  apply inj (S := T)
  change inc T (factor s (up x) (up y)) = _
  apply mul_right_cancel (b := s (up x * up y))
  rw [← pair, reduced, polarLifts T a b, add_comm (_ + _), inc_add, inc_add]
  change bit u x.1 * bit v x.2 * (bit u y.1 * bit v y.2) =
    inc T (c * (x.2*y.1)) * (inc T _ * inc T _) *
      (bit u (x.1+y.1) * bit v (x.2+y.2))
  rw [mul_assoc, ← mul_assoc (bit v x.2), exchange]
  simp only [mul_assoc]
  rw [← mul_assoc (bit u x.1) (inc T _), central, mul_assoc,
      ← mul_assoc (bit u x.1) (bit u y.1), carry T u a hu, carry T v b hv]
  simp only [mul_assoc]
  rw [← mul_assoc (bit u _), central, mul_assoc]

theorem injectiveLifts : Injective form := by
  intro c d h
  obtain ⟨G,_,S,_,rfl⟩ := realised c
  obtain ⟨G',_,U,_,rfl⟩ := realised d
  obtain ⟨f,hf,ef⟩ := canonical S
  obtain ⟨g,hg,eg⟩ := canonical U
  have e : f = g := by
    apply Subtype.ext
    funext x y
    exact (ef x y).trans (by rw [h]; exact (eg x y).symm)
  exact hf.trans (e ▸ hg.symm : QuotientAddGroup.mk f = _)


def Results : Prop :=
  (∀ g x, T.rightHom g = up x → g*g = inc T (form (cls T) x)) ∧
  (∀ x y, form (cls T) (x+y) - form (cls T) x - form (cls T) y = (skew (cls T)).1 x y) ∧
  (∀ g h x y, T.rightHom g = up x → T.rightHom h = up y →
    g*h = inc T ((skew (cls T)).1 x y) * (h*g)) ∧
  (∀ q : V → F, q 0 = 0 ↔ ∃! t, q = coefficients t) ∧
  (∀ c : C, form c 0 = 0) ∧
  (∀ q : V → F, q 0 = 0 → ∃! c, form c = q) ∧
  (∀ c : C, ∃ (L : Type) (_ : Group L) (S : Extension L) (_ : Acts S), cls S = c) ∧
  (∀ {L : Type*} [Group L] (S : Extension L) [Acts S],
    Nonempty (T.Equiv S) ↔ form (cls T) = form (cls S)) ∧
  Nat.card C = 8 ∧
  (∀ f : Z2 (Up V) F, ∀ x, form (QuotientAddGroup.mk f) x = f.val (up x) (up x)) ∧
  Nat.card G = 8 ∧
  (∀ g x, T.rightHom g = up x → (orderOf g = 4 ↔ x ≠ 0 ∧ form (cls T) x = 1)) ∧
  Middle G (form (cls T)) ∧
  (∀ i j k : F, form (cls T) = quad i j k → ((∀ g h : G, g*h = h*g) ↔ k = 0)) ∧
  (∀ n : Fin 4, (Finset.univ.filter (fun t : F × F × F =>
      weight (coefficients t) = n.val)).card = ![1,3,3,1] n)

theorem conclude (hi : Injective form)
    (hp : ∀ x y, form (cls T) (x+y) - form (cls T) x - form (cls T) y = (skew (cls T)).1 x y) :
    Results T := by
  have one (q : V → F) (h : q 0 = 0) : ∃! c, form c = q := by
    obtain ⟨⟨i,j,k⟩,rfl,-⟩ := uniqueForm q h
    exact ⟨cl i j k,form_cl _ _ _,fun _ e => hi (e.trans (form_cl i j k).symm)⟩
  have bij : Bijective (fun t : F × F × F => cl t.1 t.2.1 t.2.2) := by
    constructor
    · rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ e
      have u := uniqueForm _ (zeroAt (cl i j k))
      exact u.unique (form_cl i j k : form (cl i j k) = coefficients (i,j,k))
        ((congrArg form e).trans (form_cl i' j' k') : form (cl i j k) = coefficients (i',j',k'))
    · intro c
      obtain ⟨⟨i,j,k⟩,e,-⟩ := uniqueForm _ (zeroAt c)
      exact ⟨(i,j,k), hi ((form_cl i j k).trans e.symm)⟩
  refine ⟨square T,hp,SharedGroups.commutator T,fun q => ⟨uniqueForm q,?_⟩,zeroAt,one,
    realised,?_,?_,form_mk,size T,orderFour T,identify T hi,?_,?_⟩
  · rintro ⟨⟨i,j,k⟩,rfl,-⟩
    simp [coefficients,quad]
  · intro L _ S _
    exact (classes T S).2.1.trans hi.eq_iff.symm
  · rw [← Nat.card_congr (Equiv.ofBijective _ bij)]
    simp [F]
  · intro i j k he
    exact commutative_iff T (hi (he.trans (form_cl _ _ _).symm))
  · decide

theorem bySquares : Results T ∧ (type_of% weights) := ⟨conclude T injectiveLifts (polarLifts T), weights⟩

theorem byTables : Enumeration.Result ∧ (type_of% weights) ∧ Results T := by
  refine ⟨Enumeration.enumeration, weights, conclude T Enumeration.injective ?_⟩
  intro x y
  obtain ⟨f,hf⟩ := QuotientAddGroup.mk_surjective (cls T)
  obtain ⟨m,hm⟩ := Enumeration.tables.symm.surjective f
  change Enumeration.build m = f at hm
  rw [← hf, ← hm, form_mk, form_mk, form_mk, skew_mk]
  let w := Enumeration.matrix m
  change w (x+y) (x+y) - w x x - w y y = w x y - w y x
  rw [map_add w, AddMonoidHom.add_apply, map_add, map_add, CharTwo.sub_eq_add,
    CharTwo.sub_eq_add, CharTwo.sub_eq_add]
  have z := CharTwo.add_self_eq_zero (w x x + w y y)
  linear_combination z


end Arche.Lessons.Astra.ExtensionsCentralExtensions1.Forms
