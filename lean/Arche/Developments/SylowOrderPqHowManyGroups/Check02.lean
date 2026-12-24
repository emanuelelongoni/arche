import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace Arche.Developments.SylowOrderPqHowManyGroups.Check02

open Subgroup Equiv

variable (q n : ℕ) [Fact q.Prime]

/-- The group of the maps `x ↦ c x + d` on `ℤ/q` with `c ^ n = 1`, as permutations of `ℤ/q`. -/
def aff : Subgroup (Perm (ZMod q)) where
  carrier := {g | ∃ c d : ZMod q, c ^ n = 1 ∧ ∀ x, g x = c * x + d}
  one_mem' := ⟨1, 0, one_pow n, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨c, d, hc, hg⟩ ⟨c', d', hc', hh⟩
    exact ⟨c * c', c * d' + d, by rw [mul_pow, hc, hc', one_mul],
      fun x => by rw [Perm.mul_apply, hg, hh]; ring⟩
  inv_mem' := by
    rintro g ⟨c, d, hc, hg⟩
    have h0 : c ≠ 0 := by
      rintro rfl
      exact zero_ne_one (g.injective (by rw [hg, hg]; ring) : (0 : ZMod q) = 1)
    refine ⟨c⁻¹, -(c⁻¹ * d), by rw [inv_pow, hc, inv_one], fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq, hg]
    field_simp
    ring

/-- The map `x ↦ c x + d` as an element of the group. -/
def mk [NeZero n] (c d : ZMod q) (hc : c ^ n = 1) : aff q n :=
  have h0 : c ≠ 0 := by rintro rfl; simp [NeZero.ne n] at hc
  ⟨⟨fun x => c * x + d, fun x => c⁻¹ * (x - d),
    fun x => by simp [h0], fun x => by simp [h0]⟩, c, d, hc, fun _ => rfl⟩

/-- An element is determined by `c` and `d`, so the order is `q` times the number of the `c`. -/
theorem card_aff [NeZero n] : Nat.card (aff q n) = Nat.card {c : ZMod q // c ^ n = 1} * q := by
  have h : Function.Bijective
      (fun x : {c : ZMod q // c ^ n = 1} × ZMod q => mk q n x.1 x.2 x.1.2) := by
    constructor
    · rintro ⟨⟨c, hc⟩, d⟩ ⟨⟨c', hc'⟩, d'⟩ h
      have h1 (x : ZMod q) : c * x + d = c' * x + d' :=
        DFunLike.congr_fun (congrArg Subtype.val h) x
      have hd : d = d' := by simpa using h1 0
      have hcc : c = c' := by simpa [hd] using h1 1
      subst hd hcc
      rfl
    · rintro ⟨g, c, d, hc, hg⟩
      exact ⟨⟨⟨c, hc⟩, d⟩, Subtype.ext (Equiv.ext fun x => (hg x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h), Nat.card_prod, Nat.card_zmod]

/-- If some `c ≠ 1` has `c ^ n = 1`, the group is not abelian. -/
theorem not_comm_aff [NeZero n] (c : ZMod q) (hc : c ^ n = 1) (h1 : c ≠ 1) :
    ∃ a b : aff q n, a * b ≠ b * a := by
  refine ⟨mk q n c 0 hc, mk q n 1 1 (one_pow n), fun h => h1 ?_⟩
  have h2 : c * (1 * 0 + 1) + 0 = 1 * (c * 0 + 0) + 1 :=
    DFunLike.congr_fun (congrArg Subtype.val h) (0 : ZMod q)
  simpa using h2

instance fact_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The stabiliser of each point has `3` elements, because the group of order `21` moves any point
to any other. -/
lemma card_stab (t : ZMod 7) : Nat.card (MulAction.stabilizer (aff 7 3) t) = 3 := by
  have : MulAction.IsPretransitive (aff 7 3) (ZMod 7) :=
    ⟨fun x y => ⟨mk 7 3 1 (y - x) (one_pow 3), by
      change 1 * x + (y - x) = y; ring⟩⟩
  have h1 := (MulAction.stabilizer (aff 7 3) t).card_mul_index
  rw [MulAction.index_stabilizer_of_transitive, Nat.card_zmod, card_aff] at h1
  have h2 : Nat.card {c : ZMod 7 // c ^ 3 = 1} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [h2] at h1
  omega

/-- An element of order dividing `3` other than the identity keeps exactly one point. -/
lemma fixed (g : aff 7 3) (h3 : g ^ 3 = 1) (h1 : g ≠ 1) : ∃! t : ZMod 7, g • t = t := by
  obtain ⟨g, c, d, hc, hg⟩ := g
  have key (x : ZMod 7) : c * (c * (c * x + d) + d) + d = x := by
    have := DFunLike.congr_fun (congrArg Subtype.val h3) x
    simpa [pow_succ, hg] using this
  have hc1 : c ≠ 1 := by
    rintro rfl
    have z : ∀ d : ZMod 7, 1 * (1 * (1 * 0 + d) + d) + d = 0 → d = 0 := by decide
    have hd : d = 0 := z d (key 0)
    exact h1 (Subtype.ext (Equiv.ext fun x => by simp [hg, hd]))
  have hs (t : ZMod 7) : (⟨g, c, d, hc, hg⟩ : aff 7 3) • t = c * t + d := hg t
  simp only [hs]
  have h0 : 1 - c ≠ 0 := sub_ne_zero.mpr hc1.symm
  refine ⟨d / (1 - c), by field_simp; ring, fun t ht => ?_⟩
  rw [eq_div_iff h0]
  linear_combination -ht

/-- A subgroup of order `3` is the stabiliser of `t` as soon as it has an element other than the
identity that keeps `t`. -/
lemma eq_stab (H : Subgroup (aff 7 3)) (hH : Nat.card H = 3) (g : aff 7 3) (hg : g ∈ H)
    (h1 : g ≠ 1) (t : ZMod 7) (ht : g • t = t) : H = MulAction.stabilizer (aff 7 3) t := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have gen (K : Subgroup (aff 7 3)) (hK : Nat.card K = 3) (hk : g ∈ K) : zpowers g = K := by
    have := zpowers_eq_top_of_prime_card hK (g := (⟨g, hk⟩ : K)) (by simpa using h1)
    have h2 := congrArg (Subgroup.map K.subtype) this
    simpa [MonoidHom.map_zpowers, ← MonoidHom.range_eq_map] using h2
  rw [← gen H hH hg, gen _ (card_stab t) ht]

/-- The maps `x ↦ c x + d` on `ℤ/7` with `c ^ 3 = 1`, that is `c ∈ {1, 2, 4}`, form a group of order
`21`. Its subgroups of order `3` are the stabilisers of the points of `ℤ/7`, a different one for
each point, so there are seven. The map `x ↦ 4 x + 3` belongs to the group, has order `3`, and lies
in exactly one of them, the stabiliser of the point `6`. -/
theorem certificate :
    (∀ c : ZMod 7, c ^ 3 = 1 ↔ c = 1 ∨ c = 2 ∨ c = 4) ∧ Nat.card (aff 7 3) = 21 ∧
    Set.BijOn (fun t : ZMod 7 => MulAction.stabilizer (aff 7 3) t) Set.univ
      {H | Nat.card H = 3} ∧
    Nat.card {H : Subgroup (aff 7 3) // Nat.card H = 3} = 7 ∧
    ∃ f : aff 7 3, (∀ x, (f : Perm (ZMod 7)) x = 4 * x + 3) ∧ orderOf f = 3 ∧
      (∀ t : ZMod 7, f ∈ MulAction.stabilizer (aff 7 3) t ↔ t = 6) ∧
      ∀ H : Subgroup (aff 7 3), Nat.card H = 3 → f ∈ H → H = MulAction.stabilizer (aff 7 3) (6 : ZMod 7) := by
  have cube (H : Subgroup (aff 7 3)) (hH : Nat.card H = 3) (g : aff 7 3) (hg : g ∈ H) :
      g ^ 3 = 1 := by
    have := pow_card_eq_one' (x := (⟨g, hg⟩ : H))
    rw [hH] at this
    exact congrArg Subtype.val this
  have non (H : Subgroup (aff 7 3)) (hH : Nat.card H = 3) : ∃ g ∈ H, g ≠ 1 := by
    by_contra h
    push Not at h
    rw [(eq_bot_iff_forall H).mpr h, card_bot] at hH
    omega
  have bij : Set.BijOn (fun t : ZMod 7 => MulAction.stabilizer (aff 7 3) t) Set.univ
      {H | Nat.card H = 3} := by
    refine ⟨fun t _ => card_stab t, fun t _ u _ h => ?_, fun H hH => ?_⟩
    · obtain ⟨g, hg, h1⟩ := non _ (card_stab t)
      exact (fixed g (cube _ (card_stab t) g hg) h1).unique hg
        (show g ∈ MulAction.stabilizer (aff 7 3) u by
          have h' : MulAction.stabilizer (aff 7 3) t = MulAction.stabilizer (aff 7 3) u := h
          rwa [← h'])
    · obtain ⟨g, hg, h1⟩ := non H hH
      obtain ⟨t, ht, -⟩ := fixed g (cube H hH g hg) h1
      exact ⟨t, trivial, (eq_stab H hH g hg h1 t ht).symm⟩
  let f : aff 7 3 := mk 7 3 4 3 (by decide)
  have hf (x : ZMod 7) : f • x = 4 * x + 3 := rfl
  have h1 : f ≠ 1 := by
    intro h
    have := hf 0
    rw [h] at this
    revert this; simp; decide
  refine ⟨by decide, ?_, bij, ?_, f, fun x => rfl, ?_, ?_, ?_⟩
  · rw [card_aff, Nat.card_eq_fintype_card]; decide
  · have := Nat.card_congr (bij.equiv _)
    rw [Nat.card_congr (Equiv.Set.univ _), Nat.card_zmod] at this
    exact this.symm
  · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    refine orderOf_eq_prime (Subtype.ext (Equiv.ext fun x => ?_)) h1
    change 4 * (4 * (4 * x + 3) + 3) + 3 = x
    revert x; decide
  · intro t
    rw [MulAction.mem_stabilizer_iff, hf]
    revert t; decide
  · exact fun H hH hfH => eq_stab H hH f hfH h1 6 (by rw [hf]; decide)

end Arche.Developments.SylowOrderPqHowManyGroups.Check02
