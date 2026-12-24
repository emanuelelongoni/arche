import Mathlib
namespace Arche.Lessons.Characters.FalsePermutation

abbrev K := Bool × Bool
abbrev X := Fin 3 × Bool
abbrev Y := K ⊕ Bool

def mul (g h : K) : K := (g.1 ^^ h.1, g.2 ^^ h.2)

def flips (g : K) (i : Fin 3) : Bool :=
  if i = 0 then g.2 else if i = 1 then g.1 else g.1 ^^ g.2

def actX (g : K) (x : X) : X := (x.1, flips g x.1 ^^ x.2)
def actY (g : K) : Y → Y := Sum.map (mul g) id

def e : K := (false,false)
def a : K := (true,false)
def b : K := (false,true)
def c : K := (true,true)

theorem klein : (∀ g h k, mul (mul g h) k = mul g (mul h k)) ∧
    (∀ g, mul g g = e ∧ mul g e = g ∧ mul e g = g) ∧ mul a b = c := by decide

theorem actions : (∀ x, actX e x = x) ∧ (∀ y, actY e y = y) ∧
    (∀ g h x, actX (mul g h) x = actX g (actX h x)) ∧
    (∀ g h y, actY (mul g h) y = actY g (actY h y)) := by decide

def count {A : Type} [Fintype A] [DecidableEq A] (f : A → A) :=
  (Finset.univ.filter fun x => f x = x).card

theorem counts : ∀ g, count (actX g) = (if g = e then 6 else 2) ∧
    count (actY g) = (if g = e then 6 else 2) := by decide

theorem global : (∃ y, ∀ g, actY g y = y) ∧ ¬ ∃ x, ∀ g, actX g x = x := by decide

/-- grp.chars.false-permutation.witness -/
theorem witness : (∀ g, count (actX g) = count (actY g)) ∧
    ¬ ∃ f : X ≃ Y, ∀ g x, f (actX g x) = actY g (f x) := by
  refine ⟨fun g => (counts g).1.trans (counts g).2.symm, ?_⟩
  rintro ⟨f,h⟩
  obtain ⟨y,hy⟩ := global.1
  obtain ⟨x,rfl⟩ := f.surjective y
  exact global.2 ⟨x, fun g => f.injective ((h g x).trans (hy g))⟩

noncomputable section

def transform : (X → ℂ) →ₗ[ℂ] (Y → ℂ) where
  toFun f y := match y with
    | .inl g => f (0,flips g 0) + f (1,flips g 1) + f (2,flips g 2)
    | .inr u => let i : Fin 3 := if u then 1 else 0; f (i,false) + f (i,true)
  map_add' f g := by funext y; cases y <;> simp <;> ring
  map_smul' t f := by funext y; cases y <;> simp [mul_add]

lemma faithful : Function.Injective transform := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have he := congrFun hf (.inl e)
  have ha := congrFun hf (.inl a)
  have hb := congrFun hf (.inl b)
  have hc := congrFun hf (.inl c)
  have hu := congrFun hf (.inr false)
  have hv := congrFun hf (.inr true)
  norm_num [transform,flips,e,a,b,c] at he ha hb hc hu hv
  funext ⟨i,u⟩
  change f (i,u) = 0
  fin_cases i <;> cases u <;> norm_num
  · linear_combination (he + ha - hb - hc + 2*hu)/4
  · linear_combination (-he - ha + hb + hc + 2*hu)/4
  · linear_combination (he - ha + hb - hc + 2*hv)/4
  · linear_combination (-he + ha - hb + hc + 2*hv)/4
  · linear_combination (he + hc - hu - hv)/2
  · linear_combination (ha + hb - hu - hv)/2

/-- grp.chars.false-permutation.witness, linear representations. -/
theorem linearIso : ∃ T : (X → ℂ) ≃ₗ[ℂ] (Y → ℂ),
    ∀ g f, T (f ∘ actX g) = (T f) ∘ actY g := by
  have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := transform) (by simp)).mp faithful
  refine ⟨LinearEquiv.ofBijective transform ⟨faithful,bij⟩, ?_⟩
  intro g f
  funext y
  change transform (f ∘ actX g) y = transform f (actY g y)
  have law : ∀ g h i, (flips g i ^^ flips h i) = flips (mul g h) i := by decide
  rcases y with h|u
  · simp [transform, actX, actY, law]
  · cases u <;> simp [transform, actX, actY] <;> rcases g with ⟨_|_,_|_⟩ <;> simp [flips,add_comm]

open MulAction
open scoped Classical
variable {G A B : Type*} [Group G] [MulAction G A] [MulAction G B]

def Rest (G : Type*) [Group G] [MulAction G A] (x : A) := {y : A // y ∉ orbit G x}

instance restFinite [Finite A] (x : A) : Finite (Rest G x) := by unfold Rest; infer_instance

instance restAction (x : A) : MulAction G (Rest G x) where
  smul g y := ⟨g • y.val, fun h => y.property (by
    obtain ⟨t,ht⟩ := h
    exact ⟨g⁻¹*t, by change (g⁻¹*t) • x = y.val; change t • x = g • y.val at ht; rw [mul_smul,ht,inv_smul_smul]⟩)⟩
  one_smul y := Subtype.ext (one_smul G y.val)
  mul_smul g h y := Subtype.ext (mul_smul g h y.val)

def mark (H : Subgroup G) (A : Type*) [MulAction G A] :=
  Nat.card {x : A // H ≤ stabilizer G x}

def Matches (G : Type*) [Group G] [MulAction G A] [MulAction G B] (f : A ≃ B) :=
  ∀ (g : G) x, f (g • x) = g • f x

lemma preserve (f : A ≃ B) (hf : Matches G f) (H : Subgroup G) :
    mark H A = mark H B := by
  apply Nat.card_congr
  apply Equiv.subtypeEquiv f
  intro x
  have he : stabilizer G (f x) = stabilizer G x := by
    ext g
    simp only [mem_stabilizer_iff, ← hf g x, f.injective.eq_iff]
  rw [he]

def joinOrbit (x : A) : orbit G x ⊕ Rest G x ≃ A := Equiv.sumCompl (· ∈ orbit G x)

lemma joined (x : A) : Matches G (joinOrbit (G := G) x) := by
  rintro g (y|y) <;> rfl

lemma markSplit [Finite A] (x : A) (H : Subgroup G) :
    mark H A = mark H (orbit G x) + mark H (Rest G x) := by
  rw [← preserve _ (joined x) H]
  unfold mark
  rw [← Nat.card_sum]
  apply Nat.card_congr
  refine Equiv.subtypeSum.trans (Equiv.sumCongr (Equiv.subtypeEquivRight ?_) (Equiv.subtypeEquivRight ?_))
  all_goals intro z; simp [IsMemLE.le_iff_mem_imp_mem,mem_stabilizer_iff]

lemma orbitMatch (x : A) (y : B) (h : stabilizer G x = stabilizer G y) :
    ∃ f : orbit G x ≃ orbit G y, Matches G f := by
  let f := (orbitEquivQuotientStabilizer G x).trans
    ((Equiv.cast (congrArg (fun H : Subgroup G => G ⧸ H) h)).trans
      (orbitEquivQuotientStabilizer G y).symm)
  have he (g : G) : (f ⟨g • x, g, rfl⟩).val = g • y := by
    have hc : Equiv.cast (congrArg (fun H : Subgroup G => G ⧸ H) h)
        (g : G ⧸ stabilizer G x) = (g : G ⧸ stabilizer G y) := by
      clear f
      generalize stabilizer G y = L at h ⊢
      subst L; rfl
    have hx : (⟨g • x,g,rfl⟩ : orbit G x) =
        (orbitEquivQuotientStabilizer G x).symm g :=
      Subtype.ext (orbitEquivQuotientStabilizer_symm_apply G x g).symm
    simp only [f, Equiv.trans_apply,hx,Equiv.apply_symm_apply,hc]
    exact orbitEquivQuotientStabilizer_symm_apply G y g
  refine ⟨f, ?_⟩
  rintro g ⟨_,t,rfl⟩
  apply Subtype.ext
  change (f ⟨g • t • x,_⟩).val = g • (f ⟨t • x,_⟩).val
  simp only [← mul_smul,he]

lemma fixedSome [Finite A] [Finite B] (h : ∀ H : Subgroup G, mark H A = mark H B)
    (x : A) : ∃ y : B, stabilizer G x ≤ stabilizer G y := by
  have hp : 0 < mark (stabilizer G x) A :=
    Nat.card_pos_iff.mpr ⟨⟨⟨x,le_rfl⟩⟩,inferInstance⟩
  rw [h] at hp
  obtain ⟨y,hy⟩ := (Nat.card_pos_iff.mp hp).1.some
  exact ⟨y,hy⟩

/-- grp.chars.false-permutation.witness, subgroup fixed counts recover the action. -/
theorem marks [Finite A] [Finite B] (h : ∀ H : Subgroup G, mark H A = mark H B) :
    ∃ f : A ≃ B, Matches G f := by
  induction d : Nat.card A using Nat.strong_induction_on generalizing A B with
  | ind size ih =>
    cases isEmpty_or_nonempty A with
    | inl ha =>
      have : IsEmpty B := ⟨fun y => by
        obtain ⟨x,_⟩ := fixedSome (fun H => (h H).symm) y
        exact ha.false x⟩
      exact ⟨Equiv.equivOfIsEmpty A B, fun _ x => isEmptyElim x⟩
    | inr ha =>
      obtain ⟨x,_,hx⟩ := (Set.finite_univ (α := A)).exists_maximalFor
        (stabilizer G) Set.univ Set.univ_nonempty
      obtain ⟨y,hy⟩ := fixedSome h x
      obtain ⟨z,hz⟩ := fixedSome (fun H => (h H).symm) y
      obtain ⟨f,hf⟩ := orbitMatch x y (le_antisymm hy
        (hz.trans (hx (Set.mem_univ z) (hy.trans hz))))
      have rest (H : Subgroup G) : mark H (Rest G x) = mark H (Rest G y) := by
        have eq := h H
        rw [markSplit x,markSplit y,preserve f hf H] at eq
        exact Nat.add_left_cancel eq
      have small : Nat.card (Rest G x) < size := by
        have hc := Nat.card_congr (joinOrbit (G := G) x)
        rw [Nat.card_sum] at hc
        have : Nonempty (orbit G x) := ⟨⟨x,mem_orbit_self x⟩⟩
        have := Nat.card_pos (α := orbit G x)
        omega
      obtain ⟨u,hu⟩ := ih _ small rest rfl
      refine ⟨(joinOrbit x).symm.trans ((Equiv.sumCongr f u).trans (joinOrbit y)), ?_⟩
      intro g a
      obtain ⟨b,rfl⟩ := (joinOrbit (G := G) x).surjective a
      rw [← joined x g b]
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      cases b with
      | inl b => exact congrArg Subtype.val (hf g b)
      | inr b => exact congrArg Subtype.val (hu g b)

/-- grp.chars.false-permutation.witness, cyclic specialization. -/
theorem cyclic [IsCyclic G] [Finite A] [Finite B]
    (h : ∀ g : G, Nat.card {x : A // g • x = x} = Nat.card {y : B // g • y = y}) :
    ∃ f : A ≃ B, Matches G f := by
  apply marks
  intro H
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := H)
  have he (K : Subgroup G) : H ≤ K ↔ g.val ∈ K := by
    refine ⟨fun p => p g.property, fun p x hx => ?_⟩
    obtain ⟨n,hn⟩ := hg ⟨x,hx⟩
    exact (show (g ^ n).val = x from congrArg Subtype.val hn) ▸ K.zpow_mem p n
  unfold mark
  simp_rw [he,mem_stabilizer_iff]
  exact h _
