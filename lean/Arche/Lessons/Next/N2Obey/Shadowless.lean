import Arche.Lessons.Next.N2Obey.TriangleCounts
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# A group without a shadow that is larger than `A₅`

The theorem grp.obey.shadowless. The matrices are those of `ThreeOrders.lean`.
-/

namespace Arche.Lessons.Next.N2Obey.Shadowless
open ThreeOrders TriangleCounts Matrix

/-- The relators of `(a b)² = a³ = b⁵`. -/
def rels : Set (FreeGroup (Fin 2)) :=
  {(.of 0 * .of 1) ^ 2 * (.of 0 ^ 3)⁻¹, .of 0 ^ 3 * (.of 1 ^ 5)⁻¹}

/-- The group `G = ⟨a, b | (a b)² = a³ = b⁵⟩`. -/
abbrev G := PresentedGroup rels
/-- The generator `a`. -/
def x : G := PresentedGroup.of 0
/-- The generator `b`. -/
def y : G := PresentedGroup.of 1

lemma rel1 : (x * y) ^ 2 = x ^ 3 := mul_inv_eq_one.1
  (PresentedGroup.one_of_mem (rels := rels) (x := (.of 0 * .of 1) ^ 2 * (.of 0 ^ 3)⁻¹) (by simp [rels]))
lemma rel2 : x ^ 3 = y ^ 5 := mul_inv_eq_one.1
  (PresentedGroup.one_of_mem (rels := rels) (x := .of 0 ^ 3 * (.of 1 ^ 5)⁻¹) (by simp [rels]))

/-- Von Dyck's theorem for `G`. -/
def hom {H : Type*} [Group H] (u v : H) (h1 : (u * v) ^ 2 = u ^ 3) (h2 : u ^ 3 = v ^ 5) : G →* H :=
  PresentedGroup.toGroup (f := ![u, v]) (by
    rintro r (rfl | rfl)
    · simp [h1]
    · simp [h2])

section
variable {H : Type*} [Group H] (u v : H) (h1 : (u * v) ^ 2 = u ^ 3) (h2 : u ^ 3 = v ^ 5)
@[simp] lemma hom_x : hom u v h1 h2 x = u := PresentedGroup.toGroup.of _
@[simp] lemma hom_y : hom u v h1 h2 y = v := PresentedGroup.toGroup.of _
end

lemma all (S : Subgroup G) (hx : x ∈ S) (hy : y ∈ S) (g : G) : g ∈ S := by
  have : Subgroup.closure (Set.range (PresentedGroup.of (rels := rels))) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    revert i
    exact Fin.forall_fin_two.2 ⟨hx, hy⟩
  exact this (PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top g)

/-- Step 1. In a commutative group the relations give `a = b²`, then `b⁶ = b⁵`. -/
theorem no_shadow {H : Type*} [CommGroup H] (f : G →* H) (g : G) : f g = 1 := by
  have r1 := congrArg f rel1
  have r2 := congrArg f rel2
  simp only [map_pow, map_mul] at r1 r2
  have e : f x = f y ^ 2 := by
    have : f x ^ 2 * f y ^ 2 = f x ^ 2 * f x := by rw [← mul_pow, r1, pow_succ]
    exact (mul_left_cancel this).symm
  have hy : f y = 1 := by
    rw [e, ← pow_mul] at r2
    have : f y ^ 5 * f y = f y ^ 5 * 1 := by rw [← pow_succ, mul_one]; exact r2
    exact mul_left_cancel this
  have hx : f x = 1 := by rw [e, hy, one_pow]
  exact all f.ker hx hy g

/-! ### Step 2: the five points -/

/-- The group `A₅`, on the points `0, …, 4` instead of `1, …, 5`. -/
abbrev A5 := alternatingGroup (Fin 5)

/-- The cycle `(1 2 3)`. -/
def three : A5 := ⟨c[0, 1, 2], Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
/-- The cycle `(1 3 5 2 4)`. -/
def five : A5 := ⟨c[0, 2, 4, 1, 3], Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

/-- The product, right factor first, is `(2 4)(3 5)`. -/
lemma product : ((three * five : A5) : Equiv.Perm (Fin 5)) = c[1, 3] * c[2, 4] := by decide

lemma three_pow : three ^ 3 = 1 := by decide
lemma five_pow : five ^ 5 = 1 := by decide
lemma two_pow : (three * five) ^ 2 = 1 := by decide

lemma card_A5 : Nat.card A5 = 60 := by
  rw [nat_card_alternatingGroup]; simp; decide

/-- Elements of the orders `3`, `5` whose product has the order `2` generate `A₅`: the order of the
subgroup is a multiple of `30`, a subgroup of index two is normal, and `A₅` is simple. -/
lemma generate (S : Subgroup A5) (h3 : three ∈ S) (h5 : five ∈ S) : S = ⊤ := by
  have d3 : 3 ∣ Nat.card S := by
    have := S.orderOf_dvd_natCard h3
    rwa [orderOf_eq_prime three_pow (by decide)] at this
  have d5 : 5 ∣ Nat.card S := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have := S.orderOf_dvd_natCard h5
    rwa [orderOf_eq_prime five_pow (by decide)] at this
  have d2 : 2 ∣ Nat.card S := by
    have := S.orderOf_dvd_natCard (S.mul_mem h3 h5)
    rwa [orderOf_eq_prime two_pow (by decide)] at this
  have c := S.card_mul_index
  rw [card_A5] at c
  obtain ⟨q, hq⟩ : 30 ∣ Nat.card S := by omega
  have i2 : S.index ∣ 2 := ⟨q, by rw [hq] at c; nlinarith⟩
  rcases (Nat.dvd_prime Nat.prime_two).1 i2 with i | i
  · exact Subgroup.index_eq_one.1 i
  · have := Subgroup.normal_of_index_eq_two i
    rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top (N := S) (by simp) with b | t
    · rw [b, Subgroup.mem_bot] at h3
      exact absurd h3 (by decide)
    · exact t

/-- The homomorphism onto `A₅`. -/
def toA5 : G →* A5 := hom three five (by rw [two_pow, three_pow]) (by rw [three_pow, five_pow])

lemma toA5_surjective : Function.Surjective toA5 := by
  rw [← MonoidHom.range_eq_top]
  exact generate _ ⟨x, hom_x ..⟩ ⟨y, hom_y ..⟩

/-! ### Step 3: the central element -/

/-- `z = a³ = b⁵` commutes with both generators. -/
theorem central (g : G) : x ^ 3 * g = g * x ^ 3 := by
  have : g ∈ Subgroup.centralizer {x ^ 3} := by
    apply all
    · rw [Subgroup.mem_centralizer_singleton_iff]; exact (Commute.refl x).pow_right 3
    · rw [Subgroup.mem_centralizer_singleton_iff, rel2]; exact (Commute.refl y).pow_right 5
  exact (Subgroup.mem_centralizer_singleton_iff.1 this).symm

instance normal : (Subgroup.zpowers (x ^ 3)).Normal where
  conj_mem := by
    intro h hh g
    have : h ∈ Subgroup.center G := by
      have : Subgroup.zpowers (x ^ 3) ≤ Subgroup.center G := by
        rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
        exact fun g => (central g).symm
      exact this hh
    rwa [Subgroup.mem_center_iff.1 this g, mul_inv_cancel_right]

/-- The group `G / ⟨z⟩`. -/
abbrev Z := G ⧸ Subgroup.zpowers (x ^ 3)

/-- The homomorphism from `G` to `⟨a, b | a³, b⁵, (a b)²⟩`. -/
def down : G →* T 3 5 2 :=
  hom (a 3 5 2) (b 3 5 2) ((ab_pow 3 5 2).trans (a_pow 3 5 2).symm)
    ((a_pow 3 5 2).trans (b_pow 3 5 2).symm)

lemma down_x : down x = a 3 5 2 := hom_x ..
lemma down_y : down y = b 3 5 2 := hom_y ..

/-- It sends `z` to `1`, so it is defined on `G / ⟨z⟩`. -/
def left : Z →* T 3 5 2 := QuotientGroup.lift _ down (by
  rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, down_x]
  exact a_pow 3 5 2)

/-- The projection to `G / ⟨z⟩`. -/
def pr : G →* Z := QuotientGroup.mk' _

lemma pr_z : pr (x ^ 3) = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_zpowers _)

/-- In the other direction, `G / ⟨z⟩` satisfies the three relations. -/
def right : T 3 5 2 →* Z :=
  toGroup (pr x) (pr y) (by rw [← map_pow, pr_z]) (by rw [← map_pow, ← rel2, pr_z])
    (by rw [← map_mul, ← map_pow, rel1, pr_z])

lemma left_pr (g : G) : left (pr g) = down g := rfl
lemma right_a : right (a 3 5 2) = pr x := toGroup_a ..
lemma right_b : right (b 3 5 2) = pr y := toGroup_b ..

/-- `G / ⟨z⟩` is the group `⟨a, b | a³, b⁵, (a b)²⟩`. -/
def quotient : Z ≃* T 3 5 2 :=
  MonoidHom.toMulEquiv left right
    (by
      apply QuotientGroup.monoidHom_ext
      refine PresentedGroup.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · exact (congrArg right down_x).trans right_a
      · exact (congrArg right down_y).trans right_b)
    (by
      apply hom_ext
      · exact (congrArg left right_a).trans ((left_pr x).trans down_x)
      · exact (congrArg left right_b).trans ((left_pr y).trans down_y))

/-- By the symmetry of the exponents the group `⟨a, b | a³, b⁵, (a b)²⟩` has as many elements as
`⟨a, b | a², b³, (a b)⁵⟩`, so the homomorphism onto `A₅` is bijective. -/
theorem triangle_A5 : Nonempty (T 3 5 2 ≃* A5) := by
  have c : Nat.card (T 3 5 2) = 60 := by
    rw [← Nat.card_congr (rotate 2 3 5).toEquiv, count235]
  let f : T 3 5 2 →* A5 := toGroup three five three_pow five_pow two_pow
  have sur : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    exact generate _ ⟨a 3 5 2, toGroup_a ..⟩ ⟨b 3 5 2, toGroup_b ..⟩
  have : Finite (T 3 5 2) := Nat.finite_of_card_ne_zero (by rw [c]; norm_num)
  exact ⟨MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).2
    ⟨sur, by rw [c, card_A5]⟩)⟩

lemma inv_root_pow {l : ℕ} {μ : ℂ} (h : μ ^ l = -1) : μ⁻¹ ^ l = -1 := by
  rw [inv_pow, h]; norm_num

/-- The matrices for `l = 3`, `m = 5`, `n = 2` satisfy `A³ = B⁵ = (AB)² = -1`. -/
theorem minus_one : A 3 ^ 3 = -1 ∧ B 5 2 ^ 5 = -1 ∧ (A 3 * B 5 2) ^ 2 = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Subtype.ext <;> rw [SpecialLinearGroup.coe_pow] <;>
    refine Eq.trans ?_ (neg_one_smul ℂ (1 : M))
  · obtain ⟨P, hP, h⟩ := A_similar (l := 3) (by norm_num)
    have r := root_pow (l := 3) (by norm_num)
    exact (similar_scalar hP h 3 (-1)).2 ⟨r, inv_root_pow r⟩
  · obtain ⟨P, hP, h⟩ := B_similar (m := 5) 2 (by norm_num)
    have r := root_pow (l := 5) (by norm_num)
    exact (similar_scalar hP h 5 (-1)).2 ⟨r, inv_root_pow r⟩
  · obtain ⟨P, hP, h⟩ := AB_similar 3 5 (n := 2) le_rfl
    have r : w 2 ^ 2 = -1 := by rw [w, neg_sq]; exact root_pow le_rfl
    exact (similar_scalar hP h 2 (-1)).2 ⟨r, inv_root_pow r⟩

/-- `z ≠ e`, because `z` goes to the matrix `-1`. -/
theorem z_ne : x ^ 3 ≠ 1 := by
  obtain ⟨h1, h2, h3⟩ := minus_one
  let f := hom (A 3) (B 5 2) (by rw [h3, h1]) (by rw [h1, h2])
  intro e
  have q := congrArg f e
  rw [map_pow, map_one, hom_x, h1] at q
  have := congrFun (congrFun (congrArg Subtype.val q) 0) 0
  norm_num at this

/-- grp.obey.shadowless.proof. For `G = ⟨a, b | (a b)² = a³ = b⁵⟩`:
(a) every homomorphism to a commutative group sends everything to `1`;
(b) there is a homomorphism from `G` onto `A₅` with `a ↦ (1 2 3)` and `b ↦ (1 3 5 2 4)`, here on the
points `0, …, 4`;
(c) `z = a³` commutes with every element, `G / ⟨z⟩ ≅ A₅`, but `z ≠ 1`, so `G` has more than `60`
elements. -/
theorem shadowless :
    (∀ (H : Type*) [CommGroup H] (f : G →* H) (g : G), f g = 1) ∧
    (∃ f : G →* A5, Function.Surjective f ∧
      (f x : Equiv.Perm (Fin 5)) = c[0, 1, 2] ∧ (f y : Equiv.Perm (Fin 5)) = c[0, 2, 4, 1, 3]) ∧
    ((∀ g : G, x ^ 3 * g = g * x ^ 3) ∧ Nonempty (G ⧸ Subgroup.zpowers (x ^ 3) ≃* A5) ∧
      x ^ 3 ≠ 1 ∧ (Infinite G ∨ 60 < Nat.card G)) := by
  obtain ⟨e⟩ := triangle_A5
  let e' := quotient.trans e
  refine ⟨fun H _ f g => no_shadow f g, ⟨toA5, toA5_surjective, ?_, ?_⟩, central, ⟨e'⟩, z_ne, ?_⟩
  · exact congrArg Subtype.val (hom_x ..)
  · exact congrArg Subtype.val (hom_y ..)
  · rcases finite_or_infinite G with fin | inf
    · right
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers (x ^ 3)),
        Nat.card_congr e'.toEquiv, card_A5]
      have : Nontrivial (Subgroup.zpowers (x ^ 3)) :=
        (Subgroup.nontrivial_iff_ne_bot _).2 (by simpa using z_ne)
      have := Finite.one_lt_card (α := Subgroup.zpowers (x ^ 3))
      omega
    · exact .inl inf

end Arche.Lessons.Next.N2Obey.Shadowless
