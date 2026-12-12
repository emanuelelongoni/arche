import Mathlib
import Arche.Lessons.Linear.AffineTwoTransitive

namespace Arche.Lessons.Linear.AffinePrimitive
open Arche.Lessons.Linear.AffineTwoTransitive

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (H : Subgroup (V ≃ₗ[F] V))

/-- The equality-or-disjointness test in implication form: a common point forces equality. -/
def Block (B : Set V) : Prop :=
  B.Nonempty ∧ ∀ f ∈ affineGroup H, ∀ x ∈ B, f x ∈ B → f '' B = B

def Primitive : Prop :=
  Nontrivial V ∧ (∀ x y : V, ∃ f ∈ affineGroup H, f x = y) ∧
  ∀ B, Block H B → B.Subsingleton ∨ B = Set.univ

def Invariant (W : AddSubgroup V) : Prop := ∀ h ∈ H, ∀ w ∈ W, h w ∈ W

def shift (B : Set V) (p : V) := (fun x => x + p) '' B

-- subgroup-is-block: h(W) = W by invariance under h and its inverse.
private lemma subgroupIsBlock {W : AddSubgroup V} (hi : Invariant H W) :
    Block H (W : Set V) := by
  refine ⟨⟨0,W.zero_mem⟩, ?_⟩
  intro f hf
  obtain ⟨h,hh,b,he⟩ := (mem_affineGroup_iff _ _).mp hf
  have image : f '' (W : Set V) = shift W b := by
    ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨h w,hi h hh w hw,(he w).symm⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨h.symm w,hi h⁻¹ (H.inv_mem hh) w hw,by rw [he, h.apply_symm_apply]⟩
  intro x hx hfx
  -- In the disjoint case a common point would force b back into W.
  have hb : b ∈ W := by
    rw [he] at hfx
    simpa using W.sub_mem hfx (hi h hh x hx)
  rw [image]
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact W.add_mem hv hb
  · intro hw
    exact ⟨w-b,W.sub_mem hw hb,sub_add_cancel w b⟩

private lemma translation (p : V) :
    ∃ t ∈ affineGroup H, ∀ x, t x = x + p :=
  ⟨throughZero 1 0 p, throughZero_mem H H.one_mem _ _, by simp [throughZero_apply]⟩

-- block-is-subgroup (core): both images meet B, first at 0 and then at b.
private lemma blockIsSubgroup {B : Set V} (hb : Block H B) (hz : 0 ∈ B) :
    ∃ W : AddSubgroup V, Invariant H W ∧ B = W := by
  have inv (h : V ≃ₗ[F] V) (hh : h ∈ H) : h '' B = B := by
    have hm := (stabiliserOfZero H h.toAffineEquiv).mpr ⟨h,hh,fun _ => rfl⟩
    exact hb.2 _ hm.1 0 hz (hm.2.symm ▸ hz)
  have fixed (b : V) (h : b ∈ B) : shift B b = B := by
    obtain ⟨t,ht,he⟩ := translation H b
    have eq := hb.2 t ht 0 hz (by simpa [he] using h)
    exact (congrArg (fun g : V → V => g '' B) (funext he)).symm.trans eq
  have add : ∀ {a b}, a ∈ B → b ∈ B → a + b ∈ B := by
    intro a b ha h
    exact (fixed b h) ▸ (show a + b ∈ shift B b from ⟨a,ha,rfl⟩)
  have neg : ∀ {b}, b ∈ B → -b ∈ B := by
    intro b h
    have z : 0 ∈ shift B b := by rw [fixed b h]; exact hz
    obtain ⟨a,ha,e⟩ := z
    rwa [← eq_neg_of_add_eq_zero_left e]
  refine ⟨⟨⟨⟨B,add⟩,hz⟩,neg⟩,?_,rfl⟩
  intro h hh w hw
  change h w ∈ B
  rw [← inv h hh]
  exact ⟨w,hw,rfl⟩

-- translate-to-zero: conjugate f by the translation, then translate its image back.
private lemma translated {B : Set V} (hb : Block H B) (p : V) : Block H (shift B p) := by
  obtain ⟨t,ht,he⟩ := translation H p
  have eq : shift B p = t '' B := (congrArg (fun g : V → V => g '' B) (funext he)).symm
  rw [eq]
  refine ⟨hb.1.image _, ?_⟩
  rintro f hf _ ⟨x,hx,rfl⟩ ⟨y,hy,ey⟩
  let g := t⁻¹ * f * t
  have hg : g ∈ affineGroup H :=
    (affineGroup H).mul_mem ((affineGroup H).mul_mem ((affineGroup H).inv_mem ht) hf) ht
  have eg (z : V) : t (g z) = f (t z) := t.apply_symm_apply _
  have gx : g x = y := t.injective ((eg x).trans ey.symm)
  have gb := hb.2 g hg x hx (gx.symm ▸ hy)
  calc
    _ = t '' (g '' B) := by rw [Set.image_image, Set.image_image]; simp only [eg]
    _ = _ := by rw [gb]

private lemma cosets (B : Set V) :
    Block H B ↔ ∃ W : AddSubgroup V, Invariant H W ∧ ∃ p, B = shift W p := by
  constructor
  · intro hb
    obtain ⟨p,hp⟩ := hb.1
    obtain ⟨W,hi,hw⟩ := blockIsSubgroup H (translated H hb (-p)) ⟨p,hp,add_neg_cancel p⟩
    refine ⟨W,hi,p,?_⟩
    rw [← hw]
    simp only [shift, Set.image_image, neg_add_cancel_right, Set.image_id']
  · rintro ⟨W,hi,p,rfl⟩
    exact translated H (subgroupIsBlock H hi) p

-- primitive: translations give transitivity. For necessity take the coset at zero.
private lemma primitive [Nontrivial V] :
    Primitive H ↔ ∀ W, Invariant H W → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro hp W hi
    rcases hp.2.2 W (subgroupIsBlock H hi) with hs | hall
    · exact Or.inl (eq_bot_iff.mpr (fun x hx => hs hx W.zero_mem))
    · right
      apply top_unique
      intro x _
      change x ∈ (W : Set V)
      rw [hall]
      trivial
  · intro h
    refine ⟨inferInstance, ?_, ?_⟩
    · intro x y
      obtain ⟨t,ht,he⟩ := translation H (y-x)
      exact ⟨t,ht,by rw [he]; abel⟩
    · intro B hb
      obtain ⟨W,hi,p,rfl⟩ := (cosets H B).mp hb
      rcases h W hi with rfl | rfl
      · left
        rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
        rw [show x = 0 from hx, show y = 0 from hy]
      · right
        exact Set.eq_univ_of_forall (fun x => ⟨x-p,AddSubgroup.mem_top _,sub_add_cancel x p⟩)

def General : Prop :=
  (∀ B : Set V, 0 ∈ B → (Block H B ↔ ∃ W : AddSubgroup V, Invariant H W ∧ B = W)) ∧
  (∀ B, Block H B ↔ ∃ W : AddSubgroup V, Invariant H W ∧ ∃ p, B = shift W p) ∧
  (Primitive H ↔ ∀ W, Invariant H W → W = ⊥ ∨ W = ⊤)

def PrimeCase {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X] [Module (ZMod p) X]
    (G : Subgroup (X ≃ₗ[ZMod p] X)) : Prop :=
  (∀ W : AddSubgroup X, ∃ U : Submodule (ZMod p) X, U.toAddSubgroup = W) ∧
  (Primitive G ↔ ∀ U : Submodule (ZMod p) X, Invariant G U.toAddSubgroup → U = ⊥ ∨ U = ⊤)

-- prime-field: ZMod.natCast_zmod_val and Nat.cast_smul_eq_nsmul express each
-- scalar action as repeated addition. AddSubgroup.nsmul_mem supplies closure.
private lemma primeField {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X]
    [Module (ZMod p) X] [Nontrivial X] (G : Subgroup (X ≃ₗ[ZMod p] X)) : PrimeCase G := by
  have lift (W : AddSubgroup X) : ∃ U : Submodule (ZMod p) X, U.toAddSubgroup = W := by
    refine ⟨{ W with smul_mem' := ?_ },rfl⟩
    intro c w hw
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact W.nsmul_mem hw _
  refine ⟨lift, ?_⟩
  rw [primitive G]
  constructor
  · intro h U hi
    rcases h U.toAddSubgroup hi with e | e
    · left
      exact eq_bot_iff.mpr (fun x hx => (le_of_eq e) hx)
    · right
      exact top_unique (fun x hx => (ge_of_eq e) hx)
  · intro h W hi
    obtain ⟨U,rfl⟩ := lift W
    rcases h U hi with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Source: grp.linear.affine-primitive-criterion.proof-blocks-through-zero-are-invariant-subgroups. -/
theorem blocksThroughZero [Nontrivial V] :
    General H ∧ ∀ {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X]
      [Module (ZMod p) X] [Nontrivial X] (G : Subgroup (X ≃ₗ[ZMod p] X)), PrimeCase G := by
  refine ⟨⟨?_,cosets H,primitive H⟩,fun G => primeField G⟩
  intro B hz
  constructor
  · exact fun hb => blockIsSubgroup H hb hz
  · rintro ⟨W,hi,rfl⟩
    exact subgroupIsBlock H hi

/-- Source: grp.linear.affine-primitive-criterion. -/
theorem criterion [Nontrivial V] :
    General H ∧ ∀ {p : ℕ} [Fact p.Prime] {X : Type*} [AddCommGroup X]
      [Module (ZMod p) X] [Nontrivial X] (G : Subgroup (X ≃ₗ[ZMod p] X)), PrimeCase G :=
  blocksThroughZero H

/-- Source: grp.linear.false-affine-primitive-iff-no-invariant-subspace.witness. -/
theorem lineWitness (K : Type*) [Field K] [Fintype K] (hK : Fintype.card K = 4) :
    (∀ U : Submodule K K, U = ⊥ ∨ U = ⊤) ∧
    (∃ W : AddSubgroup K, (W : Set K) = {0,1} ∧
      Invariant (⊥ : Subgroup (K ≃ₗ[K] K)) W ∧ W ≠ ⊥ ∧ W ≠ ⊤) ∧
    ¬ Primitive (⊥ : Subgroup (K ≃ₗ[K] K)) := by
  classical
  constructor
  · intro U
    by_cases h : ∃ v ∈ U, v ≠ 0
    · obtain ⟨v,hv,hn⟩ := h
      right
      apply top_unique
      intro x _
      simpa [smul_eq_mul,hn] using U.smul_mem (x/v) hv
    · push Not at h
      exact Or.inl (eq_bot_iff.mpr (fun x hx => h x hx))
  -- FiniteField.cast_card_eq_zero gives characteristic two since 2² = 0.
  have h4 := FiniteField.cast_card_eq_zero K
  rw [hK] at h4
  have h2 : (1 : K) + 1 = 0 := by
    apply mul_self_eq_zero.mp
    norm_num at h4 ⊢
    convert h4 using 1
  let W : AddSubgroup K := {
    carrier := {0,1}
    zero_mem' := Or.inl rfl
    add_mem' := by
      intro a b ha hb
      change a = 0 ∨ a = 1 at ha
      change b = 0 ∨ b = 1 at hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [h2]
    neg_mem' := by
      intro a ha
      change a = 0 ∨ a = 1 at ha
      rcases ha with rfl | rfl
      · exact Or.inl neg_zero
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2).symm }
  have hi : Invariant (⊥ : Subgroup (K ≃ₗ[K] K)) W := by
    intro h hh w hw
    rw [Subgroup.mem_bot.mp hh]
    exact hw
  have nb : W ≠ ⊥ := by
    intro e
    have h : (1 : K) ∈ W := Or.inr rfl
    rw [e] at h
    exact one_ne_zero h
  have nt : W ≠ ⊤ := by
    have lt : ({0,1} : Finset K).card < (Finset.univ : Finset K).card := by
      rw [Finset.card_univ, hK]
      exact lt_of_le_of_lt Finset.card_le_two (by norm_num)
    obtain ⟨ω,_,hω⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
    intro e
    have h : ω ∈ W := e.symm ▸ AddSubgroup.mem_top ω
    change ω = 0 ∨ ω = 1 at h
    exact hω (by simpa using h)
  refine ⟨⟨W,rfl,hi,nb,nt⟩,fun hp => ?_⟩
  exact ((primitive _).mp hp W hi).elim nb nt

end Arche.Lessons.Linear.AffinePrimitive
