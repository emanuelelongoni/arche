import Arche.Drills.Relation
import Arche.Drills.Items.Lagrange
import Arche.Drills.Claims.Cosets
import Arche.Drills.Claims.Counting
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card

set_option autoImplicit false

namespace Arche.Drills.Claims.Remarks

open Pointwise

/-!
Certificates for remarks that the pages of `docs/proposals/mastery/prototype/pages.js` make in
passing, mostly in their tables. The left coset `gH` is `g • H`, and the right coset `Hg` is the
image of `H` under `h ↦ hg`.
-/

/-- The remark `not-a-subgroup-no-relation`: if `a⁻¹b ∈ S` is an equivalence relation, then `S` is a
subgroup. So for a subset that is not a subgroup one of the three properties fails. -/
theorem not_a_subgroup_no_relation (G : Type*) [Group G] (S : Set G) :
    (Equivalence (fun a b : G => a⁻¹ * b ∈ S) → ∃ H : Subgroup G, (H : Set G) = S) ∧
    ((¬ ∃ H : Subgroup G, (H : Set G) = S) →
      (¬ ∀ a : G, a⁻¹ * a ∈ S) ∨ (¬ ∀ a b : G, a⁻¹ * b ∈ S → b⁻¹ * a ∈ S) ∨
      ¬ ∀ a b c : G, a⁻¹ * b ∈ S → b⁻¹ * c ∈ S → a⁻¹ * c ∈ S) := by
  have main (h1 : ∀ a : G, a⁻¹ * a ∈ S) (h2 : ∀ a b : G, a⁻¹ * b ∈ S → b⁻¹ * a ∈ S)
      (h3 : ∀ a b c : G, a⁻¹ * b ∈ S → b⁻¹ * c ∈ S → a⁻¹ * c ∈ S) :
      ∃ H : Subgroup G, (H : Set G) = S := by
    obtain ⟨H, hH, -⟩ := Relation.subgroup_of_all S ((Relation.refl_iff S).1 h1)
      ((Relation.symm_iff S).1 h2) ((Relation.trans_iff S).1 h3)
    exact ⟨H, hH⟩
  refine ⟨fun e => main e.refl (fun _ _ => e.symm) (fun _ _ _ => e.trans), fun no => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨H, hH⟩ := main h.1 h.2.1 h.2.2
  exact no ⟨H, hH⟩

/-- The remark `two-sided`: if multiplication on both sides respects an equivalence relation, the
class of `e` is a normal subgroup (and the classes are its cosets). -/
theorem two_sided (G : Type*) [Group G] (r : G → G → Prop) (eqv : Equivalence r)
    (left : ∀ a b g : G, r a b → r (g * a) (g * b))
    (right : ∀ a b g : G, r a b → r (a * g) (b * g)) :
    ∃ N : Subgroup G, N.Normal ∧ (N : Set G) = {x | r x 1} ∧
      ∀ a : G, {b | r b a} = a • (N : Set G) := by
  obtain ⟨N, hN, classes⟩ := (Cosets.only_cosets G).1 r eqv left
  have mem (x : G) : x ∈ N ↔ r x 1 := by rw [← SetLike.mem_coe, hN]; rfl
  refine ⟨N, ⟨fun n hn g => ?_⟩, hN, classes⟩
  rw [mem] at hn ⊢
  simpa using right _ _ g⁻¹ (left _ _ g hn)

/-- The remark `infinite-fibres`: if every non-empty fibre of `f` is in bijection with `F`, then `X`
is in bijection with `f(X) × F`, and `x` has the first coordinate `f(x)`. Nothing is finite here. -/
theorem infinite_fibres {X Y F : Type*} (f : X → Y)
    (h : ∀ y ∈ Set.range f, Nonempty ({x // f x = y} ≃ F)) :
    ∃ e : X ≃ Set.range f × F, ∀ x, ((e x).1 : Y) = f x := by
  let φ (y : Set.range f) : {x // f x = y.1} ≃ F := (h y.1 y.2).some
  refine ⟨{
    toFun := fun x => (⟨f x, x, rfl⟩, φ ⟨f x, x, rfl⟩ ⟨x, rfl⟩)
    invFun := fun p => ((φ p.1).symm p.2).1
    left_inv := fun x => by simp
    right_inv := ?_ }, fun _ => rfl⟩
  rintro ⟨y, t⟩
  have key : ∀ (z : Set.range f) (e : f ((φ y).symm t).1 = z.1), z = y →
      ((z, φ z ⟨((φ y).symm t).1, e⟩) : Set.range f × F) = (y, t) := by
    rintro z e rfl
    exact Prod.ext rfl ((φ z).apply_symm_apply t)
  exact key _ rfl (Subtype.ext ((φ y).symm t).2)

/-- The remark `left-right-pairing`: `gH ↦ Hg⁻¹` does not depend on the name `g` of the coset, and
it is a bijection from the left cosets to the right cosets. -/
theorem left_right_pairing (G : Type*) [Group G] (H : Subgroup G) :
    (∀ a b : G, a • (H : Set G) = b • (H : Set G) →
      (fun h => h * a⁻¹) '' (H : Set G) = (fun h => h * b⁻¹) '' (H : Set G)) ∧
    ∃ e : Set.range (fun g : G => g • (H : Set G)) ≃
        Set.range (fun g : G => (fun h => h * g) '' (H : Set G)),
      ∀ g : G, (e ⟨g • (H : Set G), g, rfl⟩ : Set G) = (fun h => h * g⁻¹) '' (H : Set G) := by
  have flip (g : G) : (g • (H : Set G))⁻¹ = (fun h => h * g⁻¹) '' (H : Set G) := by
    ext x
    rw [Set.mem_inv]
    constructor
    · rintro ⟨h, hh, e⟩
      exact ⟨h⁻¹, H.inv_mem hh, by
        rw [← inv_inv x, ← e]; simp⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨h⁻¹, H.inv_mem hh, by simp⟩
  refine ⟨fun a b e => by rw [← flip, ← flip, e], {
    toFun := fun S => ⟨S.1⁻¹, by
      obtain ⟨_, g, rfl⟩ := S
      exact ⟨g⁻¹, (flip g).symm⟩⟩
    invFun := fun S => ⟨S.1⁻¹, by
      obtain ⟨_, g, rfl⟩ := S
      refine ⟨g⁻¹, ?_⟩
      have := flip g⁻¹
      rw [inv_inv] at this
      exact inv_eq_iff_eq_inv.1 this⟩
    left_inv := fun S => Subtype.ext (inv_inv S.1)
    right_inv := fun S => Subtype.ext (inv_inv S.1) }, flip⟩

/-- The remark `image-and-kernel`: the fibres of a homomorphism `f` are cosets of the kernel, so each
non-empty one has `|ker f|` elements, and counting by fibres gives `|G| = |ker f| · |f(G)|`. -/
theorem image_and_kernel (G K : Type*) [Group G] [Finite G] [Group K] (f : G →* K) :
    (∀ y ∈ Set.range f, Nat.card {x // f x = y} = Nat.card f.ker) ∧
    Nat.card G = Nat.card f.ker * Nat.card (Set.range f) := by
  have size : ∀ y ∈ Set.range f, Nat.card {x // f x = y} = Nat.card f.ker := by
    rintro _ ⟨a, rfl⟩
    change (f ⁻¹' {f a}).ncard = (f.ker : Set G).ncard
    rw [Cosets.fibre, Set.ncard_smul_set]
  refine ⟨size, Counting.count (Set.rangeFactorization f) Set.rangeFactorization_surjective _
    fun y => ?_⟩
  rw [← size y.1 y.2]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Subtype.ext_iff)

/-- The set of the first `k` things in an ordering `s` of `n` things: `s i` is the thing in place
`i`. -/
def first {X : Type*} {n : ℕ} (k : ℕ) (s : Fin n ≃ X) : Set X := s '' {i | i.val < k}

/-- Two sets with `m` elements have `m!` bijections between them. -/
theorem orderings {A B : Type*} [Finite A] [Finite B] (m : ℕ) (hA : Nat.card A = m)
    (hB : Nat.card B = m) : Nat.card (A ≃ B) = m.factorial := by
  obtain ⟨a⟩ := Finite.card_eq.1 (hA.trans (Nat.card_fin m).symm)
  obtain ⟨b⟩ := Finite.card_eq.1 (hB.trans (Nat.card_fin m).symm)
  rw [Nat.card_congr (Equiv.equivCongr a b), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_fin]

/-- The remark `subsets`: the first `k` things of an ordering form a set with `k` elements, and each
set with `k` elements comes from exactly `k!(n - k)!` orderings. -/
theorem subsets (X : Type*) [Finite X] (n k : ℕ) (hX : Nat.card X = n) (hk : k ≤ n) :
    (∀ s : Fin n ≃ X, (first k s).ncard = k) ∧
    ∀ T : Set X, T.ncard = k →
      Nat.card {s : Fin n ≃ X // first k s = T} = k.factorial * (n - k).factorial := by
  classical
  have places : Nat.card {i : Fin n // i.val < k} = k := by
    rw [Nat.card_congr (Fin.castLEquiv hk).symm]; simp
  have others : Nat.card {i : Fin n // ¬ i.val < k} = n - k := by
    have := Nat.card_congr (Equiv.sumCompl fun i : Fin n => i.val < k)
    rw [Nat.card_sum, places, Nat.card_fin] at this
    omega
  refine ⟨fun s => ?_, fun T hT => ?_⟩
  · rw [first, Set.ncard_image_of_injective _ s.injective]
    exact places
  have out : Nat.card {x : X // ¬ x ∈ T} = n - k := by
    have := Nat.card_congr (Equiv.sumCompl fun x : X => x ∈ T)
    have hT' : Nat.card {x // x ∈ T} = k := hT
    rw [Nat.card_sum, hT', hX] at this
    omega
  have mem (s : Fin n ≃ X) : first k s = T ↔ ∀ i, i.val < k ↔ s i ∈ T := by
    constructor
    · rintro rfl i
      exact (s.injective.mem_set_image (s := {i : Fin n | i.val < k})).symm
    · intro h
      ext x
      obtain ⟨i, rfl⟩ := s.surjective x
      rw [← h i]
      exact s.injective.mem_set_image (s := {i : Fin n | i.val < k})
  -- such an ordering is an ordering of `T` on the first places and one of the rest on the others
  have E : {s : Fin n ≃ X // first k s = T} ≃
      ({i : Fin n // i.val < k} ≃ {x // x ∈ T}) × ({i : Fin n // ¬ i.val < k} ≃ {x // ¬ x ∈ T}) := {
    toFun := fun s => (s.1.subtypeEquiv ((mem s.1).1 s.2),
      s.1.subtypeEquiv fun i => not_congr ((mem s.1).1 s.2 i))
    invFun := fun p => ⟨(Equiv.sumCompl _).symm.trans
        ((Equiv.sumCongr p.1 p.2).trans (Equiv.sumCompl _)), by
      rw [mem]
      intro i
      by_cases h : i.val < k
      · simp [h, Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin n => i.val < k) h]
      · simpa [h, Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin n => i.val < k) h]
          using (p.2 ⟨i, h⟩).2⟩
    left_inv := fun s => by
      apply Subtype.ext
      ext i
      by_cases h : i.val < k
      · simp [Equiv.sumCompl_symm_apply_of_pos (p := fun i : Fin n => i.val < k) h]
      · simp [Equiv.sumCompl_symm_apply_of_neg (p := fun i : Fin n => i.val < k) h]
    right_inv := fun p => by
      refine Prod.ext (Equiv.ext fun i => Subtype.ext ?_) (Equiv.ext fun i => Subtype.ext ?_)
      · simp
      · simp }
  rw [Nat.card_congr E, Nat.card_prod, orderings k places hT, orderings (n - k) others out]

/-- The remark `hexagon`, proved for the drill `grp.cosets.lagrange/twelve-and-six`: the dihedral
group of the hexagon has 12 elements and exactly three subgroups with 6. -/
theorem hexagon : Nat.card (DihedralGroup 6) = 12 ∧
    Nat.card {H : Subgroup (DihedralGroup 6) // Nat.card H = 6} = 3 :=
  Items.Lagrange.d6_three

/-- The remark `product-map`: over `ab`, with `a` in `H` and `b` in `K`, the map `(h, k) ↦ hk` has
exactly the pairs `(ax, x⁻¹b)` with `x` in `H ∩ K`, a different one for each `x`. Every non-empty
fibre is the one over some `ab`. The map is a homomorphism exactly when each element of `H` commutes
with each element of `K`. -/
theorem product_map (G : Type*) [Group G] (H K : Subgroup G) :
    (∀ (a : H) (b : K),
      (∀ p : H × K, (p.1 : G) * p.2 = a * b ↔
        ∃ x ∈ H ⊓ K, (p.1 : G) = a * x ∧ (p.2 : G) = x⁻¹ * b) ∧
      ∃ e : (H ⊓ K : Subgroup G) ≃ {p : H × K // (p.1 : G) * p.2 = a * b},
        ∀ x, ((e x).1.1 : G) = a * x ∧ ((e x).1.2 : G) = (x : G)⁻¹ * b) ∧
    ((∃ f : H × K →* G, ∀ p, f p = p.1 * p.2) ↔ ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) := by
  refine ⟨fun a b => ?_, ?_, fun comm => ?_⟩
  · have fibre (p : H × K) : (p.1 : G) * p.2 = a * b ↔
        ∃ x ∈ H ⊓ K, (p.1 : G) = a * x ∧ (p.2 : G) = x⁻¹ * b := by
      constructor
      · intro e
        have e' : (a : G)⁻¹ * p.1 = b * (p.2 : G)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq, mul_assoc, e, inv_mul_cancel_left]
        refine ⟨(a : G)⁻¹ * p.1, ⟨H.mul_mem (H.inv_mem a.2) p.1.2, ?_⟩,
          (mul_inv_cancel_left _ _).symm, ?_⟩
        · rw [e']
          exact K.mul_mem b.2 (K.inv_mem p.2.2)
        · rw [e', mul_inv_rev, inv_inv, inv_mul_cancel_right]
      · rintro ⟨x, -, e, e'⟩
        rw [e, e', mul_assoc, mul_inv_cancel_left]
    refine ⟨fibre, Equiv.ofBijective (fun x => ⟨(⟨a * x, H.mul_mem a.2 x.2.1⟩,
      ⟨(x : G)⁻¹ * b, K.mul_mem (K.inv_mem x.2.2) b.2⟩),
        (fibre _).2 ⟨x, x.2, rfl, rfl⟩⟩) ⟨fun x y e => ?_, ?_⟩, fun x => ⟨rfl, rfl⟩⟩
    · have : (a : G) * x = a * y := congrArg (fun q => (q.1.1 : G)) e
      exact Subtype.ext (mul_left_cancel this)
    · rintro ⟨p, hp⟩
      obtain ⟨x, hx, e, e'⟩ := (fibre p).1 hp
      exact ⟨⟨x, hx⟩, Subtype.ext (Prod.ext (Subtype.ext e.symm) (Subtype.ext e'.symm))⟩
  · rintro ⟨f, hf⟩ h hh k hk
    -- `(h, k) = (e, k)(h, e)`
    have := f.map_mul (1, ⟨k, hk⟩) (⟨h, hh⟩, 1)
    rw [hf, hf, hf] at this
    simpa using this
  · exact ⟨{
      toFun := fun p => p.1 * p.2
      map_one' := mul_one 1
      map_mul' := fun p q => by
        show (p.1 : G) * q.1 * (p.2 * q.2) = p.1 * p.2 * (q.1 * q.2)
        rw [mul_assoc, ← mul_assoc (q.1 : G), comm q.1 q.1.2 p.2 p.2.2]
        simp only [mul_assoc] }, fun _ => rfl⟩

#print axioms not_a_subgroup_no_relation
#print axioms two_sided
#print axioms infinite_fibres
#print axioms left_right_pairing
#print axioms image_and_kernel
#print axioms subsets
#print axioms hexagon
#print axioms product_map

end Arche.Drills.Claims.Remarks
