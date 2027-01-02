import Arche.Lessons.PGroups.ElementaryAbelianAutomorphisms
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

/-!
# Complements in elementary abelian groups, twice

Every subgroup of a finite elementary abelian group is a direct factor: extend a basis, or take a
largest subgroup that avoids the given one. And no subgroup is characteristic except the two
trivial ones.
-/

namespace Arche.Lessons.PGroups.ComplementsInElementaryAbelian

open Subgroup ElementaryAbelianClassification ElementaryAbelianAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_product {E : Type*} [CommGroup E] {W U : Subgroup E} (meet : W ⊓ U = ⊥)
    (join : W ⊔ U = ⊤) : ∃ e : W × U ≃* E, ∀ x, e x = (x.1 : E) * x.2 :=
  ⟨internalProduct W U meet join, fun _ => rfl⟩

/-! ### Proof A -/

/-- The subgroup of `C_p^n` with the elements of a subspace. -/
def ofSubspace {n : ℕ} (S : Submodule (ZMod p) (Vec p n)) : Subgroup (Power p n) where
  carrier := {a | (vec a).toAdd ∈ S}
  one_mem' := S.zero_mem
  mul_mem' ha hb := S.add_mem ha hb
  inv_mem' ha := S.neg_mem ha

/-- In `C_p^n`: a basis of `W` is extended to a basis, and the added vectors span a complement. -/
theorem exists_complement_power {n : ℕ} (W : Subgroup (Power p n)) :
    ∃ U : Subgroup (Power p n), W ⊓ U = ⊥ ∧ W ⊔ U = ⊤ := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).1
    (card_power (p := p) n ▸ card_subgroup_dvd_card W)
  obtain ⟨hkn, s, s1, s2⟩ := exists_basis_subspace hk
  obtain ⟨u, ind, span, ext⟩ := exists_extension hkn s s1
  let A : Set (Fin n) := {j | (j : ℕ) < k}
  have hA : Submodule.span (ZMod p) (u '' A) = subspace W := by
    rw [← s2]
    congr 1
    ext v
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, (ext ⟨j, hj⟩).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.castLE hkn i, i.2, ext i⟩
  refine ⟨ofSubspace (Submodule.span (ZMod p) (u '' Aᶜ)), ?_, ?_⟩
  · have dis := ind.disjoint_span_image (disjoint_compl_right (a := A))
    rw [hA] at dis
    refine (eq_bot_iff_forall _).2 fun a ha => ?_
    exact vec.injective (Multiplicative.toAdd.injective
      ((Submodule.mem_bot _).1 (dis.le_bot (show (vec a).toAdd ∈ _ from ⟨ha.1, ha.2⟩))))
  · refine (eq_top_iff' _).2 fun a => ?_
    have m : (vec a).toAdd ∈ subspace W ⊔ Submodule.span (ZMod p) (u '' Aᶜ) := by
      rw [← hA, ← Submodule.span_union, ← Set.image_union, Set.union_compl_self, Set.image_univ,
        span]
      trivial
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 m
    refine mem_sup.2 ⟨vec.symm (Multiplicative.ofAdd x), hx, vec.symm (Multiplicative.ofAdd y), hy,
      vec.injective (Multiplicative.toAdd.injective e)⟩

/-- grp.pgroups.elementary-abelian-complements.proof-extend-a-basis. In a finite abelian group with
`x ^ p = 1` for all `x`, every subgroup `W` has a complement `U`, and multiplication is an
isomorphism from `W × U` to the group. If `W` is neither trivial nor everything, an automorphism
moves it; so exactly the two trivial subgroups are characteristic. -/
theorem extend_a_basis {E : Type*} [CommGroup E] [Finite E] (h : ∀ x : E, x ^ p = 1) :
    (∀ W : Subgroup E, ∃ U : Subgroup E, W ⊓ U = ⊥ ∧ W ⊔ U = ⊤ ∧
      ∃ e : W × U ≃* E, ∀ x, e x = (x.1 : E) * x.2) ∧
    (∀ W : Subgroup E, W ≠ ⊥ → W ≠ ⊤ → ∃ α : MulAut E, W.map α.toMonoidHom ≠ W) ∧
    ∀ W : Subgroup E, W.Characteristic ↔ W = ⊥ ∨ W = ⊤ := by
  obtain ⟨n, ⟨f⟩⟩ := exists_equiv_of_basis h
  have moved (W : Subgroup E) (h1 : W ≠ ⊥) (h2 : W ≠ ⊤) :
      ∃ α : MulAut E, W.map α.toMonoidHom ≠ W := by
    obtain ⟨w, hw, w1⟩ : ∃ w ∈ W, w ≠ 1 := by
      by_contra! all
      exact h1 ((eq_bot_iff_forall _).2 all)
    obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
      by_contra! all
      exact h2 ((eq_top_iff' _).2 all)
    have v1 : v ≠ 1 := fun e => hv (e ▸ W.one_mem)
    obtain ⟨α, hα⟩ := (columns_form_a_basis p n).2.2.2.1 (f w) (f v)
      (fun e => w1 (f.injective (e.trans f.map_one.symm)))
      (fun e => v1 (f.injective (e.trans f.map_one.symm)))
    refine ⟨(f.trans α).trans f.symm, fun e => hv ?_⟩
    rw [← e]
    exact ⟨w, hw, by simp [hα]⟩
  refine ⟨fun W => ?_, moved, fun W => ⟨fun c => ?_, ?_⟩⟩
  · obtain ⟨U, meet, join⟩ := exists_complement_power (W.map f.toMonoidHom)
    have inj : Function.Injective f.toMonoidHom := f.injective
    have back : (W.map f.toMonoidHom).comap f.toMonoidHom = W :=
      comap_map_eq_self_of_injective inj W
    have meet' : W ⊓ U.comap f.toMonoidHom = ⊥ := by
      refine (eq_bot_iff_forall _).2 fun x hx => f.injective ?_
      rw [map_one]
      exact (eq_bot_iff_forall _).1 meet _ ⟨mem_map_of_mem _ hx.1, hx.2⟩
    have join' : W ⊔ U.comap f.toMonoidHom = ⊤ := by
      refine (eq_top_iff' _).2 fun x => ?_
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩ := mem_sup.1 (join ▸ mem_top (f x))
      refine mem_sup.2 ⟨a, ha, f.symm b, by simpa using hb, f.injective ?_⟩
      rw [map_mul, f.apply_symm_apply]
      exact e
    exact ⟨_, meet', join', exists_product meet' join'⟩
  · by_contra! hW
    obtain ⟨α, hα⟩ := moved W hW.1 hW.2
    exact hα (characteristic_iff_map_eq.1 c α)
  · rintro (rfl | rfl) <;> infer_instance

/-! ### Proof B -/

/-- grp.pgroups.elementary-abelian-complements.proof-largest-subgroup-avoiding-w. Every subgroup `W`
of a finite abelian group with `x ^ p = 1` for all `x` has a complement: a subgroup of largest order
among those that meet `W` trivially. -/
theorem largest_subgroup_avoiding_w {E : Type*} [CommGroup E] [Finite E] (h : ∀ x : E, x ^ p = 1)
    (W : Subgroup E) : ∃ U : Subgroup E, W ⊓ U = ⊥ ∧ W ⊔ U = ⊤ ∧
      ∃ e : W × U ≃* E, ∀ x, e x = (x.1 : E) * x.2 := by
  classical
  have : Nonempty {U : Subgroup E // U ⊓ W = ⊥} := ⟨⟨⊥, bot_inf_eq _⟩⟩
  obtain ⟨⟨U, meet⟩, largest⟩ := Finite.exists_max
    fun U : {U : Subgroup E // U ⊓ W = ⊥} => Nat.card U.1
  have join : W ⊔ U = ⊤ := by
    by_contra ne
    obtain ⟨y, hy⟩ : ∃ y, y ∉ W ⊔ U := by
      by_contra! all
      exact ne ((eq_top_iff' _).2 all)
    have hyU : y ∉ U := fun m => hy (mem_sup_right m)
    -- `U' = U⟨y⟩` is larger than `U`, so it meets `W`
    have lt : U < U ⊔ zpowers y := lt_of_le_of_ne le_sup_left fun e =>
      hyU (e ▸ mem_sup_right (mem_zpowers y))
    have card : Nat.card U < Nat.card ↥(U ⊔ zpowers y) :=
      Set.Finite.card_lt_card (Set.toFinite _) lt
    have big : (U ⊔ zpowers y) ⊓ W ≠ ⊥ := fun e => (largest ⟨_, e⟩).not_gt card
    obtain ⟨w, hw, w1⟩ : ∃ w ∈ (U ⊔ zpowers y) ⊓ W, w ≠ 1 := by
      by_contra! all
      exact big ((eq_bot_iff_forall _).2 all)
    -- `w = u y ^ b` with `0 ≤ b < p`
    obtain ⟨u, hu, z, hz, rfl⟩ := mem_sup.1 hw.1
    have fin : IsOfFinOrder y := isOfFinOrder_of_finite y
    obtain ⟨b, hb, rfl⟩ := fin.mem_zpowers_iff_mem_range_orderOf.1 hz |> Finset.mem_image.1
    have bp : b < p := (Finset.mem_range.1 hb).trans_le
      (Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one (h y)))
    rcases Nat.eq_zero_or_pos b with rfl | b0
    · rw [pow_zero, mul_one] at hw w1
      exact w1 ((eq_bot_iff_forall _).1 meet u ⟨hu, hw.2⟩)
    · -- `b` has an inverse `c` modulo `p`, and `y = (y ^ b) ^ c`
      obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime
        (Nat.coprime_of_lt_prime b0.ne' bp hp.out).symm hp.out.one_lt
      apply hy
      have yb : y ^ b ∈ W ⊔ U := by
        have e : y ^ b = u⁻¹ * (u * y ^ b) := by group
        rw [e]
        exact mul_mem (inv_mem (mem_sup_right hu)) (mem_sup_left hw.2)
      have e : y = (y ^ b) ^ c := by
        rw [← pow_mul, ← Nat.mod_add_div (b * c) p, hc, pow_add, pow_mul, h, one_pow, pow_one,
          mul_one]
      rw [e]
      exact pow_mem yb c
  exact ⟨U, inf_comm W U ▸ meet, join, exists_product (inf_comm W U ▸ meet) join⟩

end Arche.Lessons.PGroups.ComplementsInElementaryAbelian
