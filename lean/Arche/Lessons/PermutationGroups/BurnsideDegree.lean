import Arche.Lessons.PermutationGroups.Defs
import Arche.Lessons.PermutationGroups.BurnsideOperator
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Solvable
import Mathlib.RingTheory.IntegralDomain

/-! Burnside's theorem on transitive groups of prime degree, by P. Müller's argument with an
averaging operator on polynomials over the field with `p` elements (`BurnsideOperator.lean`).
This file has Steps 1 and 5. -/

namespace Arche.Lessons.PermutationGroups.BurnsideDegree

open MulAction Equiv Arche.Lessons.PermutationGroups.Defs
open Arche.Lessons.PermutationGroups.BurnsideOperator

variable {p : ℕ} [hp : Fact p.Prime]

section Group
variable {X : Type*}

/-- Step 1. The points can be numbered by `ZMod p` so that `G` contains all translations: an
element of order `p` is a cycle of length `p`. -/
lemma numbering (hX : Nat.card X = p) (G : Subgroup (Perm X)) [IsPretransitive G X] :
    ∃ e : X ≃ ZMod p, ∀ b, ∃ σ ∈ G, ∀ x, e (σ x) = e x + b := by
  classical
  have : Finite X := Nat.finite_of_card_ne_zero (hX ▸ hp.out.ne_zero)
  have := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card] at hX
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.1 (hX ▸ hp.out.pos)
  have dvd : p ∣ Nat.card G := by
    rw [← hX, ← Nat.card_eq_fintype_card, ← index_stabilizer_of_transitive G x₀]
    exact Subgroup.index_dvd_card _
  obtain ⟨⟨t, htG⟩, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) p dvd
  rw [Subgroup.orderOf_mk] at ht
  have cyc : t.IsCycle := Perm.isCycle_of_prime_order'' (hX ▸ hp.out) (ht.trans hX.symm)
  have moved : ∀ x, t x ≠ x := by
    have : t.supportFinset = Finset.univ := by
      rw [← Finset.card_eq_iff_eq_univ, ← cyc.orderOf, ht, hX]
    intro x
    exact Perm.mem_supportFinset_iff.1 (this ▸ Finset.mem_univ x)
  let f : ZMod p → X := fun k => (t ^ k.val) x₀
  have cast : ∀ n : ℕ, f n = (t ^ n) x₀ := fun n => by
    change (t ^ (n : ZMod p).val) x₀ = _
    rw [ZMod.val_natCast, ← ht, pow_mod_orderOf]
  have sur : Function.Surjective f := fun y => by
    obtain ⟨i, hi⟩ := cyc.exists_pow_eq (moved x₀) (moved y)
    exact ⟨i, (cast i).trans hi⟩
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).2 ⟨sur, by rw [ZMod.card, hX]⟩
  let e := (Equiv.ofBijective f bij).symm
  refine ⟨e, fun b => ⟨t ^ b.val, G.pow_mem htG _, fun x => ?_⟩⟩
  obtain ⟨k, rfl⟩ := e.symm.surjective x
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  change (t ^ b.val) ((t ^ k.val) x₀) = f (k + b)
  rw [← Perm.mul_apply, ← pow_add, ← cast]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_comm]

/-- The permutation `σ` in the numbering `e`. -/
def hat (e : X ≃ ZMod p) (σ : Perm X) : Perm (ZMod p) := (e.symm.trans σ).trans e

omit hp in
lemma hat_apply (e : X ≃ ZMod p) (σ : Perm X) (x : ZMod p) : hat e σ x = e (σ (e.symm x)) := rfl

/-- If all differences `π (x + u) - π x` lie in `U`, they are all of `U`, since `U` is finite. -/
lemma keeps_of {U : Finset (ZMod p)} {π : Perm (ZMod p)}
    (h : ∀ x, ∀ u ∈ U, π (x + u) - π x ∈ U) : Keeps U π := by
  intro x
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_image.2 ⟨_, h x u hu, by ring⟩
  · rw [Finset.card_image_of_injective _ (add_right_injective _),
      Finset.card_image_of_injective _ fun u v h => add_left_cancel (π.injective h)]

/-- Step 1. The set `U` of differences of an orbital, or of all other nontrivial orbitals. -/
lemma differences (G : Subgroup (Perm X)) (e : X ≃ ZMod p)
    (shift : ∀ b, ∃ σ ∈ G, ∀ x, e (σ x) = e x + b) (h2 : ¬ IsMultiplyPretransitive G X 2) :
    ∃ U : Finset (ZMod p), U.Nonempty ∧ 0 ∉ U ∧ 2 * U.card ≤ p - 1 ∧
      ∀ σ ∈ G, Keeps U (hat e σ) := by
  classical
  rw [is_two_pretransitive_iff] at h2
  push Not at h2
  obtain ⟨a, b, c, d, hab, hcd, hno⟩ := h2
  set O := orbit G (a, b) with hO
  have orb : IsOrbital G O := isOrbital_orbit _
  have habO : (a, b) ∈ O := mem_orbit_self _
  have hcdO : (c, d) ∉ O := fun h => by
    obtain ⟨g, h1, h2⟩ := orb.exists_smul habO h
    exact hno g h1 h2
  let U : Finset (ZMod p) := {u | (e.symm 0, e.symm u) ∈ O}
  -- `O` is invariant under translations, so `(x, y) ∈ O` depends only on the difference
  have diff : ∀ x y, (x, y) ∈ O ↔ e y - e x ∈ U := by
    intro x y
    obtain ⟨σ, hσ, hs⟩ := shift (-e x)
    rw [← orb.smul_mem_iff ⟨σ, hσ⟩]
    have h1 : σ x = e.symm 0 := by rw [Equiv.eq_symm_apply, hs]; ring
    have h3 : σ y = e.symm (e y - e x) := by rw [Equiv.eq_symm_apply, hs]; ring
    change (σ x, σ y) ∈ O ↔ _
    rw [h1, h3]
    simp [U]
  have diag : ∀ x, (x, x) ∉ O := by
    rintro x ⟨g, hg⟩
    exact hab (MulAction.injective g ((congrArg Prod.fst hg).trans (congrArg Prod.snd hg).symm))
  have h0 : (0 : ZMod p) ∉ U := fun h => diag a ((diff a a).2 (by rwa [sub_self]))
  let V : Finset (ZMod p) := {u | u ≠ 0 ∧ u ∉ U}
  have inv : ∀ σ ∈ G, ∀ x u, hat e σ (x + u) - hat e σ x ∈ U ↔ u ∈ U := by
    intro σ hσ x u
    rw [hat_apply, hat_apply, ← diff]
    have := orb.smul_mem_iff ⟨σ, hσ⟩ (x := e.symm x) (y := e.symm (x + u))
    exact this.trans ((diff _ _).trans (by simp))
  have keepU : ∀ σ ∈ G, Keeps U (hat e σ) := fun σ hσ =>
    keeps_of fun x u hu => (inv σ hσ x u).2 hu
  have keepV : ∀ σ ∈ G, Keeps V (hat e σ) := fun σ hσ => keeps_of fun x u hu => by
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨fun h => hu.1 ?_, fun h => hu.2 ((inv σ hσ x u).1 h)⟩
    simpa using (hat e σ).injective (sub_eq_zero.1 h)
  have hUV : U.card + V.card = p - 1 := by
    have hd : Disjoint U V := Finset.disjoint_left.2 fun u h1 h2 => by
      simp only [V, Finset.mem_filter] at h2; exact h2.2.2 h1
    rw [← Finset.card_union_of_disjoint hd]
    have : U ∪ V = Finset.univ.erase 0 := by
      ext u
      simp only [V, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      constructor
      · rintro (h | h)
        · rintro rfl; exact h0 h
        · exact h.1
      · intro h; by_cases hu : u ∈ U
        · exact Or.inl hu
        · exact Or.inr ⟨h, hu⟩
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rcases Nat.le_total U.card V.card with h | h
  · exact ⟨U, ⟨_, (diff a b).1 habO⟩, h0, by omega, keepU⟩
  · refine ⟨V, ⟨e d - e c, ?_⟩, by simp [V], by omega, keepV⟩
    simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hcd (e.injective (sub_eq_zero.1 h)).symm, fun h => hcdO ((diff c d).2 h)⟩

/-- grp.permutation-groups.burnside-degree.proof. Let `X` have `p` elements, and let `G` be a
transitive group of permutations of `X` that is not 2-transitive. In a numbering `e` of the
points by the field with `p` elements, `G` is the group of all maps `x ↦ a x + b` with `a` in a
proper subgroup `D` of the units. Hence `|G| = p |D|`, where `|D|` divides `p - 1` and is
smaller, only `1` fixes two points, the translations form a normal subgroup with a cyclic
quotient, and `G` is solvable. -/
theorem burnside_degree (hX : Nat.card X = p) (G : Subgroup (Perm X)) [IsPretransitive G X]
    (h2 : ¬ IsMultiplyPretransitive G X 2) :
    ∃ (e : X ≃ ZMod p) (D : Subgroup (ZMod p)ˣ), D ≠ ⊤ ∧
      (∀ σ : Perm X, σ ∈ G ↔ ∃ a ∈ D, ∃ b : ZMod p, ∀ x, e (σ x) = a * e x + b) ∧
      Nat.card G = p * Nat.card D ∧ Nat.card D ∣ p - 1 ∧ Nat.card D < p - 1 ∧
      (∀ σ ∈ G, σ ≠ 1 → ∀ x y, σ x = x → σ y = y → x = y) ∧
      (∃ (N : Subgroup G) (_ : N.Normal),
        (∀ σ : G, σ ∈ N ↔ ∃ b, ∀ x, e ((σ : Perm X) x) = e x + b) ∧ IsCyclic (G ⧸ N)) ∧
      Group.IsSolvable G := by
  classical
  obtain ⟨e, shift⟩ := numbering hX G
  obtain ⟨U, hU, h0, hc, keeps⟩ := differences G e shift h2
  have aff : ∀ σ ∈ G, ∃ a b : ZMod p, a ≠ 0 ∧ ∀ x, e (σ x) = a * e x + b := by
    intro σ hσ
    obtain ⟨a, b, ha, h⟩ := affine hU h0 hc (keeps σ hσ)
    exact ⟨a, b, ha, fun x => by have := h (e x); rwa [hat_apply, e.symm_apply_apply] at this⟩
  -- Step 5. The factor `a` depends multiplicatively on the element
  choose! A B hA hAB using aff
  have factor : ∀ σ ∈ G, ∀ a b : ZMod p, (∀ x, e (σ x) = a * e x + b) → A σ = a := by
    intro σ hσ a b h
    have h0 := (hAB σ hσ (e.symm 0)).symm.trans (h _)
    have h1 := (hAB σ hσ (e.symm 1)).symm.trans (h _)
    simp only [e.apply_symm_apply] at h0 h1
    linear_combination h1 - h0
  let φ : G →* (ZMod p)ˣ := MonoidHom.mk' (fun σ => Units.mk0 (A σ) (hA σ σ.2)) fun σ τ =>
    Units.ext (factor _ (σ * τ).2 _ (A σ * B τ + B σ) fun x => by
      change e ((σ : Perm X) ((τ : Perm X) x)) = A σ * A τ * e x + _
      rw [hAB σ σ.2, hAB τ τ.2]; ring)
  have mem : ∀ σ : Perm X, σ ∈ G ↔ ∃ a ∈ φ.range, ∃ b : ZMod p, ∀ x, e (σ x) = a * e x + b := by
    intro σ
    constructor
    · exact fun hσ => ⟨φ ⟨σ, hσ⟩, ⟨_, rfl⟩, B σ, hAB σ hσ⟩
    · rintro ⟨_, ⟨τ, rfl⟩, b, h⟩
      -- `G` contains all translations
      obtain ⟨t, ht, hs⟩ := shift (b - B τ)
      have : σ = t * τ := Equiv.ext fun x => e.injective (by
        rw [Perm.mul_apply, hs, hAB τ τ.2, h]
        change A τ * e x + b = _
        ring)
      rw [this]; exact G.mul_mem ht τ.2
  have ker : ∀ σ : G, σ ∈ φ.ker ↔ ∃ b, ∀ x, e ((σ : Perm X) x) = e x + b := by
    intro σ
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change A σ = 1 ↔ _
    constructor
    · exact fun h => ⟨B σ, fun x => by rw [hAB σ σ.2, h, one_mul]⟩
    · rintro ⟨b, h⟩; exact factor σ σ.2 1 b fun x => by rw [h, one_mul]
  have proper : φ.range ≠ ⊤ := by
    intro htop
    -- otherwise `x ↦ a (x - y) + y'` with `a = (z' - y') / (z - y)` shows 2-transitivity
    refine h2 (is_two_pretransitive_iff.2 fun {y z y' z'} hyz hyz' => ?_)
    have n1 : e z - e y ≠ 0 := sub_ne_zero.2 (e.injective.ne hyz.symm)
    have n2 : e z' - e y' ≠ 0 := sub_ne_zero.2 (e.injective.ne hyz'.symm)
    have ha : (e z' - e y') / (e z - e y) ≠ 0 := div_ne_zero n2 n1
    let a := Units.mk0 _ ha
    let π : Perm X := (e.trans ((Units.mulLeft a).trans
      (Equiv.addRight (e y' - a * e y)))).trans e.symm
    have hπ : ∀ x, e (π x) = a * e x + (e y' - a * e y) := fun x => e.apply_symm_apply _
    refine ⟨⟨π, (mem π).2 ⟨a, htop ▸ Subgroup.mem_top a, _, hπ⟩⟩, e.injective ?_, e.injective ?_⟩
    · change e (π y) = _
      rw [hπ]; ring
    · change e (π z) = _
      rw [hπ]
      change (e z' - e y') / (e z - e y) * e z + (e y' - (e z' - e y') / (e z - e y) * e y) = _
      field_simp
      ring
  have units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have dvd : Nat.card φ.range ∣ p - 1 := units ▸ Subgroup.card_subgroup_dvd_card _
  have hpos : 0 < p - 1 := by have := hp.out.two_le; omega
  -- the kernel consists of the `p` translations
  have cardker : Nat.card φ.ker = p := by
    have x₀ := e.symm 0
    have : Function.Bijective fun σ : φ.ker => e (((σ : G) : Perm X) x₀) - e x₀ := by
      constructor
      · intro σ τ h
        obtain ⟨b, hb⟩ := (ker σ).1 σ.2
        obtain ⟨c, hc⟩ := (ker τ).1 τ.2
        have hbc : b = c := by simpa [hb, hc] using h
        exact Subtype.ext (Subtype.ext (Equiv.ext fun x => e.injective (by rw [hb, hc, hbc])))
      · intro b
        obtain ⟨t, ht, hs⟩ := shift b
        exact ⟨⟨⟨t, ht⟩, (ker _).2 ⟨b, hs⟩⟩, by simp [hs]⟩
    rw [Nat.card_congr (Equiv.ofBijective _ this), Nat.card_zmod]
  have cyc : IsCyclic (G ⧸ φ.ker) :=
    isCyclic_of_surjective _ (QuotientGroup.quotientKerEquivRange φ).symm.surjective
  refine ⟨e, φ.range, proper, mem, ?_, dvd, ?_, ?_, ⟨φ.ker, inferInstance, ker, cyc⟩, ?_⟩
  · have := Subgroup.card_mul_index φ.ker
    rw [cardker, Subgroup.index_ker] at this
    exact this.symm
  · refine lt_of_le_of_ne (Nat.le_of_dvd hpos dvd) fun h => proper ?_
    exact Subgroup.eq_top_of_card_eq _ (h.trans units.symm)
  · intro σ hσ hne x y hx hy
    by_contra hxy
    have h1 := hAB σ hσ x
    have h3 := hAB σ hσ y
    rw [hx] at h1
    rw [hy] at h3
    have ha : A σ = 1 := by
      have : (A σ - 1) * (e x - e y) = 0 := by linear_combination h3 - h1
      rcases mul_eq_zero.1 this with h | h
      · exact sub_eq_zero.1 h
      · exact absurd (e.injective (sub_eq_zero.1 h)) hxy
    have hb : B σ = 0 := by rw [ha] at h1; linear_combination -h1
    exact hne (Equiv.ext fun z => e.injective (by
      rw [hAB σ hσ, ha, hb, one_mul, add_zero]; rfl))
  · -- the translations commute, and the quotient is cyclic
    have : Group.IsSolvable φ.ker := by
      refine Group.isSolvable_of_comm fun σ τ => ?_
      obtain ⟨b, hb⟩ := (ker σ).1 σ.2
      obtain ⟨c, hc⟩ := (ker τ).1 τ.2
      refine Subtype.ext (Subtype.ext (Equiv.ext fun x => e.injective ?_))
      change e (((σ : G) : Perm X) (((τ : G) : Perm X) x)) =
        e (((τ : G) : Perm X) (((σ : G) : Perm X) x))
      rw [hb, hc, hc, hb]; ring
    exact Group.isSolvable_of_ker_le_range φ.ker.subtype φ (by rw [Subgroup.range_subtype])

end Group
end Arche.Lessons.PermutationGroups.BurnsideDegree
