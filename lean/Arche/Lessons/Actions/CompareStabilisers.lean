import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Basic

namespace Arche.Lessons.Actions.CompareStabilisers
open MulAction
universe u v
variable {G : Type u} [Group G]

-- Membership form of K = a⁻¹Ha.
def Conj (H K : Subgroup G) (a : G) : Prop :=
  ∀ x, x ∈ H ↔ a⁻¹ * x * a ∈ K

def Iso (G : Type u) [Group G] (X Y : Type*) [MulAction G X] [MulAction G Y] :=
  ∃ e : X ≃ Y, ∀ (g : G) x, e (g • x) = g • e x

variable {H K : Subgroup G} {a : G}

theorem s1 (e : (G ⧸ H) ≃ (G ⧸ K)) (he : ∀ (g : G) x, e (g • x) = g • e x)
    (ha : e ↑(1 : G) = ↑a) : Conj H K a := by
  intro x
  have keep : x • (↑(1 : G) : G ⧸ H) = ↑(1 : G) ↔ x • (↑a : G ⧸ K) = ↑a := by
    rw [← e.injective.eq_iff, he, ha]
  rw [eq_comm, @eq_comm _ (x • (↑a : G ⧸ K))] at keep
  change (↑(1 : G) : G ⧸ H) = ↑(x * 1) ↔ (↑a : G ⧸ K) = ↑(x * a) at keep
  simpa only [QuotientGroup.eq, inv_one, one_mul, mul_one, mul_assoc] using keep

def s2 (h : Conj H K a) (q : G ⧸ H) : G ⧸ K :=
  Quotient.liftOn' q (fun g => (↑(g * a) : G ⧸ K)) (by
    intro x y hxy
    apply QuotientGroup.eq.mpr
    rw [mul_inv_rev, mul_assoc, ← mul_assoc x⁻¹, ← mul_assoc]
    exact (h _).mp (QuotientGroup.eq.mp (Quotient.sound' hxy)))

theorem equivariant (h : Conj H K a) (g : G) (q : G ⧸ H) :
    s2 h (g • q) = g • s2 h q := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact congrArg (fun z : G => (↑z : G ⧸ K)) (mul_assoc g x a)

theorem reverseConj (h : Conj H K a) : Conj K H a⁻¹ := by
  intro x
  simpa [mul_assoc] using (h (a * x * a⁻¹)).symm

def s3 (h : Conj H K a) : (G ⧸ H) ≃ (G ⧸ K) where
  toFun := s2 h
  invFun := s2 (reverseConj h)
  left_inv q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (fun z : G => (↑z : G ⧸ H)) (mul_inv_cancel_right x a)
  right_inv q := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact congrArg (fun z : G => (↑z : G ⧸ K)) (inv_mul_cancel_right x a)

theorem criterion (H K : Subgroup G) :
    Iso G (G ⧸ H) (G ⧸ K) ↔ ∃ a, Conj H K a := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e ↑(1 : G))
    exact ⟨a, s1 e he ha.symm⟩
  · rintro ⟨a,h⟩
    exact ⟨s3 h, equivariant h⟩

structure Action (G : Type u) [Group G] where
  space : Type v
  act : MulAction G space
  inhabited : Nonempty space
  transitive : MulAction.IsPretransitive G space

attribute [instance] Action.act Action.inhabited Action.transitive

def cosets (H : Subgroup G) : Action.{u,u} G :=
  ⟨G ⧸ H, inferInstance, inferInstance, inferInstance⟩

variable {X Y Z : Action.{u,v} G}

def Same (X Y : Action.{u,v} G) := Iso G X.space Y.space

theorem flipIso (h : Same X Y) : Same Y X := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm, fun g y => e.injective (by simp [he])⟩

theorem chain (h : Same X Y) (k : Same Y Z) : Same X Z := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  exact ⟨e.trans f, fun g x => by simp [he,hf]⟩

variable {A B : Action.{u,u} G}

theorem model (x : A.space) : Same (cosets (stabilizer G x)) A := by
  have surj : Function.Surjective (ofQuotientStabilizer G x) := by
    intro y
    obtain ⟨g,rfl⟩ := exists_smul_eq G x y
    exact ⟨↑g,rfl⟩
  exact ⟨Equiv.ofBijective _ ⟨injective_ofQuotientStabilizer G x,surj⟩,
    ofQuotientStabilizer_smul G x⟩

theorem s4 (x : A.space) (y : B.space) :
    Same A B ↔ ∃ a, Conj (stabilizer G x) (stabilizer G y) a := by
  rw [← criterion]
  exact ⟨fun h => chain (chain (model x) h) (flipIso (model y)),
    fun h => chain (chain (Z := cosets (stabilizer G y)) (flipIso (model x)) h) (model y)⟩

def actions (G : Type u) [Group G] : Setoid (Action.{u,u} G) where
  r := Same
  iseqv := ⟨fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩, flipIso, chain⟩

def subgroups (G : Type u) [Group G] : Setoid (Subgroup G) where
  r H K := ∃ a, Conj H K a
  iseqv := by
    have eq : (fun H K : Subgroup G => ∃ a, Conj H K a) =
        (fun H K => Same (cosets H) (cosets K)) :=
      funext fun H => funext fun K => propext (criterion H K).symm
    rw [eq]
    exact ⟨fun H => (actions G).refl (cosets H), fun h => flipIso h, fun h k => chain h k⟩

def classify (G : Type u) [Group G] : Quotient (subgroups G) → Quotient (actions G) :=
  Quotient.lift (fun H => Quotient.mk (actions G) (cosets H))
    (fun H K h => Quotient.sound ((criterion H K).mpr h))

-- s4, last sentence. Moving either point keeps the conjugacy class.
theorem movePoint (x y : A.space) :
    (subgroups G).r (stabilizer G x) (stabilizer G y) := by
  obtain ⟨g,rfl⟩ := exists_smul_eq G x y
  refine ⟨g⁻¹, fun t => ?_⟩
  rw [mem_stabilizer_iff, mem_stabilizer_iff, inv_inv, mul_smul, mul_smul,
    inv_smul_smul]
  exact (MulAction.injective g).eq_iff.symm

theorem allPoints (x : A.space) (y : B.space)
    (h : Same A B) (x' : A.space) (y' : B.space) :
    ∃ a, Conj (stabilizer G x') (stabilizer G y') a :=
  (subgroups G).trans (movePoint x' x)
    ((subgroups G).trans ((s4 x y).mp h) (movePoint y y'))

theorem s5 : Function.Bijective (classify G) := by
  constructor
  · intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro H K h
    apply Quotient.sound
    exact (criterion H K).mp (Quotient.exact (s := actions G) h)
  · intro q
    refine Quotient.inductionOn q ?_
    intro X
    obtain ⟨x⟩ := X.inhabited
    exact ⟨Quotient.mk _ (stabilizer G x), Quotient.sound (model x)⟩

theorem s6 (H : Subgroup G) (X : Action.{u,u} G)
    (h : classify G (Quotient.mk _ H) = Quotient.mk _ X) (n : Cardinal.{u}) :
    Cardinal.mk X.space = n ↔ Cardinal.mk (G ⧸ H) = n := by
  obtain ⟨e,_⟩ : Same (cosets H) X := Quotient.exact h
  rw [← Cardinal.mk_congr e]
  rfl

theorem certificate (H K : Subgroup G) (A B : Action.{u,u} G) :
    (Iso G (G ⧸ H) (G ⧸ K) ↔ ∃ a, Conj H K a) ∧
    (∀ a, Conj H K a → ∃ e : (G ⧸ H) ≃ (G ⧸ K),
      (∀ g : G, e ↑g = ↑(g*a)) ∧ (∀ g : G, e.symm ↑g = ↑(g*a⁻¹)) ∧
      ∀ (g : G) x, e (g • x) = g • e x) ∧
    (∀ (x : A.space) (y : B.space), Same A B ↔
      ∃ a, Conj (stabilizer G x) (stabilizer G y) a) ∧
    (Same A B → ∀ (x : A.space) (y : B.space),
      ∃ a, Conj (stabilizer G x) (stabilizer G y) a) ∧
    Function.Bijective (classify G) ∧
    (∀ X : Action.{u,u} G, classify G (Quotient.mk _ H) = Quotient.mk _ X →
      ∀ n : Cardinal.{u}, Cardinal.mk X.space = n ↔ Cardinal.mk (G ⧸ H) = n) :=
  ⟨criterion H K, fun _ h => ⟨s3 h,fun _ => rfl,fun _ => rfl,equivariant h⟩,
    s4,allPoints (Classical.choice A.inhabited) (Classical.choice B.inhabited),s5,s6 H⟩
#print axioms certificate

end Arche.Lessons.Actions.CompareStabilisers
