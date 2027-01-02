import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

namespace Arche.Lessons.Nilpotent.CentralAutomorphisms

open Subgroup

variable {G : Type*} [Group G]

/-- An automorphism `a` is central if `g⁻¹ a(g)` lies in the centre for every `g`. -/
def IsCentral (a : MulAut G) : Prop := ∀ g : G, g⁻¹ * a g ∈ center G

/-- The identity `a c_g a⁻¹ = c_{a(g)}`. -/
theorem conj_conj (a : MulAut G) (g : G) :
    a * MulAut.conj g * a⁻¹ = MulAut.conj (a g) := by
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply]

theorem conj_eq_one_iff (g : G) : MulAut.conj g = 1 ↔ g ∈ center G := by
  rw [mem_center_iff, DFunLike.ext_iff]
  refine forall_congr' fun x => ?_
  rw [MulAut.conj_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
  exact eq_comm

theorem commute_conj_iff (a : MulAut G) (g : G) :
    a * MulAut.conj g = MulAut.conj g * a ↔ g⁻¹ * a g ∈ center G := by
  rw [← mul_inv_eq_iff_eq_mul, conj_conj, ← conj_eq_one_iff, map_mul, map_inv, inv_mul_eq_one,
    eq_comm]

theorem isCentral_iff (a : MulAut G) :
    IsCentral a ↔ ∀ g : G, a * MulAut.conj g = MulAut.conj g * a :=
  forall_congr' fun g => (commute_conj_iff a g).symm

/-- `Inn(G)` is normal in `Aut(G)`. -/
theorem inn_normal : (MulAut.conj : G →* MulAut G).range.Normal := by
  refine ⟨?_⟩
  rintro _ ⟨g, rfl⟩ a
  exact ⟨a g, (conj_conj a g).symm⟩

/-- The homomorphism `f_a(g) = g⁻¹ a(g)` into the centre. -/
def toHom (a : {a : MulAut G // IsCentral a}) : G →* center G where
  toFun g := ⟨g⁻¹ * a.1 g, a.2 g⟩
  map_one' := by simp
  map_mul' g h := by
    ext
    have c := mem_center_iff.1 (a.2 g) h⁻¹
    change (g * h)⁻¹ * a.1 (g * h) = g⁻¹ * a.1 g * (h⁻¹ * a.1 h)
    calc _ = h⁻¹ * (g⁻¹ * a.1 g) * a.1 h := by rw [map_mul]; group
      _ = _ := by rw [c]; group

theorem toHom_apply (a : {a : MulAut G // IsCentral a}) (g : G) :
    (toHom a g : G) = g⁻¹ * a.1 g := rfl

/-- The homomorphism `a_f(g) = g f(g)`. -/
def ofHom (f : G →* center G) : G →* G where
  toFun g := g * f g
  map_one' := by simp
  map_mul' g h := by
    have c := mem_center_iff.1 (f g).2 h
    calc g * h * (f (g * h) : G) = g * (h * f g) * f h := by rw [map_mul]; push_cast; group
      _ = _ := by rw [c]; group

theorem ofHom_apply (f : G →* center G) (g : G) : ofHom f g = g * f g := rfl

theorem toHom_injective : Function.Injective (toHom (G := G)) := by
  intro a b h
  ext g
  have := congrArg (fun f : G →* center G => g * (f g : G)) h
  simpa [toHom_apply] using this

theorem range_toHom :
    Set.range (toHom (G := G)) = {f | Function.Bijective fun g : G => g * (f g : G)} := by
  ext f
  constructor
  · rintro ⟨a, rfl⟩
    have : (fun g : G => g * (toHom a g : G)) = a.1 := by ext g; simp [toHom_apply]
    change Function.Bijective _
    rw [this]
    exact a.1.bijective
  · intro hf
    refine ⟨⟨MulEquiv.ofBijective (ofHom f) hf, fun g => ?_⟩, ?_⟩
    · change g⁻¹ * (g * (f g : G)) ∈ center G
      rw [inv_mul_cancel_left]
      exact (f g).2
    · ext g
      change g⁻¹ * (g * (f g : G)) = f g
      rw [inv_mul_cancel_left]

/-- For finite `G`, the map `g ↦ g f(g)` is bijective exactly when its kernel is trivial. -/
theorem bijective_iff [Finite G] (f : G →* center G) :
    (Function.Bijective fun g : G => g * (f g : G)) ↔
      ∀ z ∈ center G, z ≠ 1 → (f z : G) ≠ z⁻¹ := by
  change Function.Bijective (ofHom f) ↔ _
  rw [← Finite.injective_iff_bijective, injective_iff_map_eq_one]
  constructor
  · intro h z _ hz e
    exact hz (h z (by rw [ofHom_apply, e, mul_inv_cancel]))
  · intro h g hg
    have e : g = (f g : G)⁻¹ := eq_inv_of_mul_eq_one_left hg
    by_contra hne
    refine h g ?_ hne (eq_inv_of_mul_eq_one_right hg)
    rw [e]
    exact inv_mem (f g).2

/-- Certificate for `grp.nilpotent.central-automorphisms.proof-commuting-with-conjugation`. -/
theorem centralAutomorphisms (G : Type*) [Group G] :
    (∀ a : MulAut G, IsCentral a ↔ ∀ g : G, (a g : G ⧸ center G) = g) ∧
    (∀ a : MulAut G, IsCentral a ↔ ∀ c ∈ (MulAut.conj : G →* MulAut G).range, a * c = c * a) ∧
    {a : MulAut G | IsCentral a} =
      (centralizer ((MulAut.conj : G →* MulAut G).range : Set (MulAut G)) : Set (MulAut G)) ∧
    (centralizer ((MulAut.conj : G →* MulAut G).range : Set (MulAut G))).Normal ∧
    ∃ F : {a : MulAut G // IsCentral a} → (G →* center G),
      (∀ a g, (F a g : G) = g⁻¹ * a.1 g) ∧ Function.Injective F ∧
      Set.range F = {f | Function.Bijective fun g : G => g * (f g : G)} ∧
      (Finite G →
        (∀ f : G →* center G, (Function.Bijective fun g : G => g * (f g : G)) ↔
          ∀ z ∈ center G, z ≠ 1 → (f z : G) ≠ z⁻¹) ∧
        Nat.card {a : MulAut G // IsCentral a} ≤ Nat.card (G ⧸ commutator G →* center G)) := by
  have one (a : MulAut G) :
      IsCentral a ↔ ∀ c ∈ (MulAut.conj : G →* MulAut G).range, a * c = c * a := by
    rw [isCentral_iff]
    constructor
    · rintro h _ ⟨g, rfl⟩
      exact h g
    · exact fun h g => h _ ⟨g, rfl⟩
  refine ⟨fun a => forall_congr' fun g => ?_, one, ?_, ?_, toHom, toHom_apply, toHom_injective,
    range_toHom, fun _ => ⟨bijective_iff, ?_⟩⟩
  · rw [eq_comm, QuotientGroup.eq]
  · ext a
    rw [Set.mem_ofPred_eq, one, SetLike.mem_coe, mem_centralizer_iff]
    exact forall₂_congr fun c _ => eq_comm
  · refine ⟨fun a ha b => mem_centralizer_iff.2 fun c hc => ?_⟩
    have hc' : b⁻¹ * c * b ∈ (MulAut.conj : G →* MulAut G).range := by
      simpa using inn_normal.conj_mem c hc b⁻¹
    have := mem_centralizer_iff.1 ha _ hc'
    calc c * (b * a * b⁻¹) = b * (b⁻¹ * c * b * a) * b⁻¹ := by group
      _ = b * (a * (b⁻¹ * c * b)) * b⁻¹ := by rw [this]
      _ = _ := by group
  · -- a homomorphism into the abelian group `Z(G)` factors through `G/G'`
    have hk (f : G →* center G) : commutator G ≤ f.ker := Group.Abelianization.commutator_le_ker f
    have inj : Function.Injective fun a : {a : MulAut G // IsCentral a} =>
        QuotientGroup.lift (commutator G) (toHom a) (hk _) := by
      intro a b h
      refine toHom_injective (MonoidHom.ext fun g => ?_)
      exact DFunLike.congr_fun h (g : G ⧸ commutator G)
    have : Finite (G ⧸ commutator G →* center G) := Finite.of_injective _ DFunLike.coe_injective
    exact Nat.card_le_card_of_injective _ inj

end Arche.Lessons.Nilpotent.CentralAutomorphisms
