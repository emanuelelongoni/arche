import Arche.Lessons.Astra.FreeVonDyck1.Homs
namespace Arche.Lessons.Astra.FreeTietze1.Invariants

open Arche.Lessons.GroupProofs.FreePresentations2.Shared
open Arche.Lessons.Astra.FreeVonDyck1
open Module

noncomputable section

variable {G J H X : Type*} [Group G] [Group J] [Group H]

def pull (θ : G ≃* J) (H : Type*) [Group H] : (J →* H) ≃ (G →* H) where
  toFun f := f.comp θ.toMonoidHom
  invFun g := g.comp θ.symm.toMonoidHom
  left_inv f := by ext x; simp
  right_inv g := by ext x; simp

def Transport (θ : G ≃* J) (H : Type*) [Group H] : Prop :=
    (Function.Bijective (fun f : J →* H => f.comp θ.toMonoidHom)) ∧
    (∀ f : J →* H, Function.Surjective (f.comp θ.toMonoidHom) ↔ Function.Surjective f) ∧
    (commutator G).map θ.toMonoidHom = commutator J ∧
    ∃ e : (G ⧸ commutator G) ≃* (J ⧸ commutator J), ∀ g : G, e g = ↑(θ g)

lemma transport (θ : G ≃* J) (H : Type*) [Group H] : Transport θ H := by
  have mapped := map_commutator_of_surjective (f := θ.toMonoidHom) θ.surjective
  refine ⟨(pull θ H).bijective,fun f => Function.Surjective.of_comp_iff f θ.surjective,
    mapped,?_⟩
  let π := (QuotientGroup.mk' (commutator J)).comp θ.toMonoidHom
  have onto : Function.Surjective π :=
    (QuotientGroup.mk'_surjective _).comp θ.surjective
  have ker : π.ker = commutator G := by
    ext x
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← mapped]
    constructor
    · rintro ⟨y,hy,h⟩
      exact θ.injective h ▸ hy
    · exact fun h => ⟨x,h,rfl⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π onto), fun _ => rfl⟩

lemma distinguish (G J H : Type*) [Group G] [Group J] [Group H]
    (h : Nat.card (G →* H) ≠ Nat.card (J →* H) ∨
      ¬ Nonempty ((G ⧸ commutator G) ≃* (J ⧸ commutator J))) : ¬ Nonempty (G ≃* J) := by
  rintro ⟨θ⟩
  obtain ⟨e,_⟩ := (transport θ H).2.2.2
  exact h.elim (fun ne => ne (Nat.card_congr (pull θ H).symm)) (fun ne => ne ⟨e⟩)

def Search (R : Set (Word X)) (H : Type*) [Group H] : Prop :=
    Nat.card (X → H) = Nat.card H ^ Nat.card X ∧
    Nat.card (Pres R →* H) = Nat.card {φ : X → H // ∀ r ∈ R, val φ r = 1} ∧
    ∃ e : (Pres R ⧸ commutator (Pres R)) ≃* Pres (R ∪ Homs.commWords X),
      ∀ x, e (gen R x) = gen (R ∪ Homs.commWords X) x

lemma search [Finite X] (R : Set (Word X)) (H : Type*) [Group H] : Search R H := by
  obtain ⟨_,proj,_,_,e,he⟩ := Homs.quotient R
  exact ⟨Nat.card_fun, Nat.card_congr (Equiv.ofBijective _ (Homs.bijection R H)),
    e,fun x => (he (gen R x)).trans (proj x)⟩

variable [Fintype X] [DecidableEq X] (p : ℕ) [Fact p.Prime]

def row (w : Word X) : X → ZMod p := fun i => Homs.exponent w i

def rows (R : Set (Word X)) := Submodule.span (ZMod p) (row p '' R)

def pairing (X : Type*) [Fintype X] : LinearMap.BilinForm (ZMod p) (X → ZMod p) :=
  dotProductBilin (ZMod p) (ZMod p)

lemma orthogonal (R : Set (Word X)) (φ : X → ZMod p) :
    (∀ r ∈ R, val (fun x => Multiplicative.ofAdd (φ x)) r = 1) ↔
      φ ∈ (pairing p X).orthogonal (rows p R) := by
  rw [Homs.linear_system,LinearMap.BilinForm.mem_orthogonal_iff]
  simp_rw [zsmul_eq_mul]
  constructor
  · intro h
    have le : rows p R ≤ LinearMap.ker ((pairing p X).flip φ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨r,hr,rfl⟩
      exact h r hr
    exact fun x hx => le hx
  · intro h r hr
    exact h (row p r) (Submodule.subset_span (Set.mem_image_of_mem _ hr))

lemma number (R : Set (Word X)) :
    Nat.card (Pres R →* Multiplicative (ZMod p)) =
      p ^ (Fintype.card X - finrank (ZMod p) (rows p R)) := by
  have nd : (pairing p X).Nondegenerate := by
    constructor
    · exact fun _ h => dotProduct_eq_zero_iff.mp h
    · intro x h
      apply dotProduct_eq_zero_iff.mp
      intro y
      rw [dotProduct_comm]
      exact h y
  rw [(search R (Multiplicative (ZMod p))).2.1]
  have e : {φ : X → Multiplicative (ZMod p) // ∀ r ∈ R, val φ r = 1} ≃
      ↥((pairing p X).orthogonal (rows p R)) :=
    { toFun := fun φ => ⟨fun x => (φ.val x).toAdd, (orthogonal p R _).mp φ.property⟩
      invFun := fun y => ⟨fun x => Multiplicative.ofAdd (y.val x), (orthogonal p R _).mpr y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Module.natCard_eq_pow_finrank (K := ZMod p),
    LinearMap.BilinForm.finrank_orthogonal nd,Module.finrank_pi,Nat.card_zmod]

lemma finite_rows (R : Set (Word X)) :
    ∃ S ⊆ R, S.Finite ∧ rows p S = rows p R := by
  obtain ⟨S,sub,fin,eq⟩ := (row p '' R).toFinite.exists_subset_finite_image_eq
    (Set.Subset.refl (row p '' R))
  exact ⟨S,sub,fin,by rw [rows,rows,eq]⟩

def E (R : Set (Word X)) : Matrix R X (ZMod p) := Matrix.of fun r => row p r.val

lemma rank (R : Set (Word X)) [Finite R] :
    (E p R).rank = finrank (ZMod p) (rows p R) := by
  have e : Set.range (E p R).row = row p '' R := by
    ext v
    exact ⟨fun ⟨r,h⟩ => ⟨r.val,r.property,h⟩,fun ⟨r,hr,h⟩ => ⟨⟨r,hr⟩,h⟩⟩
  rw [← Matrix.finrank_span_range_row,e]
  rfl

theorem certificate (G J H : Type*) [Group G] [Group J] [Group H] (R : Set (Word X)) :
    (∀ θ : G ≃* J, Transport θ H) ∧
    Search R H ∧
    (∀ φ : X → ZMod p, (∀ r ∈ R, val (fun i => Multiplicative.ofAdd (φ i)) r = 1) ↔
      φ ∈ (pairing p X).orthogonal (rows p R)) ∧
    (∃ S ⊆ R, S.Finite ∧ rows p S = rows p R) ∧
    Nat.card (Pres R →* Multiplicative (ZMod p)) =
      p ^ (Fintype.card X - finrank (ZMod p) (rows p R)) ∧
    (∀ [Finite R], (E p R).rank = finrank (ZMod p) (rows p R)) ∧
    ((Nat.card (G →* H) ≠ Nat.card (J →* H) ∨
      ¬ Nonempty ((G ⧸ commutator G) ≃* (J ⧸ commutator J))) → ¬ Nonempty (G ≃* J)) :=
  ⟨fun θ => transport θ H, search R H, orthogonal p R, finite_rows p R, number p R,
    rank p R, distinguish G J H⟩

end
end Arche.Lessons.Astra.FreeTietze1.Invariants
