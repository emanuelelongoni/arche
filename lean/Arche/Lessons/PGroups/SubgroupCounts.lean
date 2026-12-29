import Arche.Lessons.PGroups.ElementsOfOrderP
import Arche.Lessons.PGroups.PCentre
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic

/-!
# Counting subgroups of a group of order `p ^ n` modulo `p`
-/

namespace Arche.Lessons.PGroups.SubgroupCounts

open Subgroup

universe u

/-! ### Counting pairs -/

/-- Pairs counted in two ways modulo `p`: if each `x` is related to `1` modulo `p` elements `y`, and
each `y` to `1` modulo `p` elements `x`, then there are as many `x` as `y` modulo `p`. -/
theorem double_count {X Y : Type*} [Finite X] [Finite Y] (r : X → Y → Prop) {p : ℕ}
    (hX : ∀ x, Nat.card {y // r x y} ≡ 1 [MOD p]) (hY : ∀ y, Nat.card {x // r x y} ≡ 1 [MOD p]) :
    Nat.card X ≡ Nat.card Y [MOD p] := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  let e : (Σ x, {y // r x y}) ≃ Σ y, {x // r x y} :=
    { toFun := fun z => ⟨z.2.1, z.1, z.2.2⟩
      invFun := fun z => ⟨z.2.1, z.1, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_sigma] at h
  have h1 : ∑ x, Nat.card {y // r x y} ≡ Nat.card X [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [Finset.sum_congr rfl fun x _ => (ZMod.natCast_eq_natCast_iff _ _ _).2 (hX x)]
    simp
  have h2 : ∑ y, Nat.card {x // r x y} ≡ Nat.card Y [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [Finset.sum_congr rfl fun y _ => (ZMod.natCast_eq_natCast_iff _ _ _).2 (hY y)]
    simp
  exact h1.symm.trans (h ▸ h2)

/-- The count that comes first: a non-trivial finite abelian `p`-group has `1` modulo `p` subgroups
of order `p`. If `|Ω₁(A)| = p ^ a` and `t` is their number, `(p - 1) t + 1 = p ^ a`. -/
theorem abelian_count {p : ℕ} (hp : p.Prime) {A : Type*} [Group A] [Finite A]
    (hc : ∀ x y : A, x * y = y * x) (hA : IsPGroup p A) (h1 : Nontrivial A) :
    (∃ a, 1 ≤ a ∧ (p - 1) * Nat.card {Z : Subgroup A // Nat.card Z = p} + 1 = p ^ a) ∧
    Nat.card {Z : Subgroup A // Nat.card Z = p} ≡ 1 [MOD p] := by
  have := Fact.mk hp
  let _ : CommGroup A := { ‹Group A› with mul_comm := hc }
  let Ω : Subgroup A := (powMonoidHom p : A →* A).ker
  have hΩ : Nat.card Ω = Nat.card {x : A // x ^ p = 1} := rfl
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (hA.to_subgroup Ω)
  have pos : 1 ≤ a := by
    -- by Cauchy's theorem there is an element of order `p`
    obtain ⟨m, hm, e⟩ := hA.nontrivial_iff_card.1 h1
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := A) p (e ▸ dvd_pow_self p hm.ne')
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    rw [h0, pow_zero, card_eq_one] at ha
    have : x ∈ Ω := orderOf_dvd_iff_pow_eq_one.1 hx.dvd
    rw [ha, mem_bot] at this
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have e : (p - 1) * Nat.card {Z : Subgroup A // Nat.card Z = p} + 1 = p ^ a := by
    rw [← ElementsOfOrderP.card_order_p hp, ← ElementsOfOrderP.card_solutions hp, ← hΩ, ha]
  exact ⟨⟨a, pos, e⟩, ElementsOfOrderP.subgroups_modEq hp
    (hΩ ▸ ha ▸ dvd_pow_self p (Nat.one_le_iff_ne_zero.1 pos))⟩

/-! ### The maximal subgroups that contain a given subgroup -/

section Maximal

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [Finite G]

/-- The homomorphisms from `G` to the cyclic group of order `p` that kill `H`. -/
def forms (p : ℕ) (H : Subgroup G) : Subgroup (G →* Multiplicative (ZMod p)) where
  carrier := {f | H ≤ f.ker}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun ha hb x hx => by
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.mem_ker.1 (ha hx),
      MonoidHom.mem_ker.1 (hb hx), one_mul]
  inv_mem' := fun ha x hx => by
    rw [MonoidHom.mem_ker, MonoidHom.inv_apply, MonoidHom.mem_ker.1 (ha hx), inv_one]

omit [Finite G] in
theorem mem_forms {H : Subgroup G} {f : G →* Multiplicative (ZMod p)} :
    f ∈ forms p H ↔ H ≤ f.ker := Iff.rfl

omit [Finite G] in
theorem pow_eq_one (f : G →* Multiplicative (ZMod p)) : f ^ p = 1 := by
  ext x
  change (f x) ^ p = 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rfl

instance finite_forms : Finite (G →* Multiplicative (ZMod p)) :=
  Finite.of_injective (fun f : G →* Multiplicative (ZMod p) => (f : G → _)) DFunLike.coe_injective

omit [Finite G] in
/-- The kernel of a non-trivial homomorphism to the group of order `p` has index `p`. -/
theorem index_ker {f : G →* Multiplicative (ZMod p)} (hf : f ≠ 1) : f.ker.index = p := by
  have h : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [Subgroup.index_ker]
  have hd := card_subgroup_dvd_card f.range
  rw [h] at hd
  refine (hp.out.eq_one_or_self_of_dvd _ hd).resolve_left fun h1 => hf ?_
  exact MonoidHom.range_eq_bot_iff.1 (card_eq_one.1 h1)

omit [Finite G] in
theorem isCoatom_ker {f : G →* Multiplicative (ZMod p)} (hf : f ≠ 1) : IsCoatom f.ker :=
  isCoatom_of_index_prime ((index_ker hf).symm ▸ hp.out)

/-- A maximal subgroup of a finite `p`-group is the kernel of such a homomorphism. -/
theorem exists_ker (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCoatom M) :
    ∃ f : G →* Multiplicative (ZMod p), f ≠ 1 ∧ f.ker = M := by
  have hn : Group.IsNilpotent G := hG.isNilpotent
  have hi := hG.isCoatom_iff_index_eq_prime.1 hM
  have : M.Normal := NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have h : Nat.card (G ⧸ M) = Nat.card (Multiplicative (ZMod p)) := by
    rw [← index_eq_card, hi, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have c1 : IsCyclic (G ⧸ M) := isCyclic_of_prime_card (p := p) (by rw [← index_eq_card, hi])
  let e : G ⧸ M ≃* Multiplicative (ZMod p) := mulEquivOfCyclicCardEq h
  have hk : (e.toMonoidHom.comp (QuotientGroup.mk' M)).ker = M := by
    ext x
    rw [MonoidHom.mem_ker]
    change e (x : G ⧸ M) = 1 ↔ _
    rw [map_eq_one_iff e e.injective, QuotientGroup.eq_one_iff]
  refine ⟨_, fun h1 => hM.1 ?_, hk⟩
  rw [← hk, h1, MonoidHom.ker_one]

omit [Finite G] in
/-- The homomorphisms that kill the kernel of `f ≠ 1` are the powers of `f`. -/
theorem forms_ker {f : G →* Multiplicative (ZMod p)} (hf : f ≠ 1) :
    forms p f.ker = zpowers f := by
  refine le_antisymm (fun h hh => ?_) (zpowers_le.2 (mem_forms.2 le_rfl))
  obtain ⟨g, hg⟩ : ∃ g, f g ≠ 1 := by
    by_contra H; push Not at H; exact hf (MonoidHom.ext H)
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (mem_zpowers_of_prime_card hcard hg (g' := h g))
  refine mem_zpowers_iff.2 ⟨k, ?_⟩
  -- `h` and `f ^ k` agree on the maximal subgroup `ker f` and at `g`
  have le : f.ker < (f ^ k).eqLocus h := by
    refine lt_of_le_of_ne (fun x hx => ?_) fun e => hg ?_
    · change (f x) ^ k = h x
      rw [MonoidHom.mem_ker.1 hx, MonoidHom.mem_ker.1 (hh hx), one_zpow]
    · exact MonoidHom.mem_ker.1 (e ▸ hk : g ∈ f.ker)
  have top := (isCoatom_ker hf).2 _ le
  exact MonoidHom.ext fun x => (top ▸ mem_top x : x ∈ (f ^ k).eqLocus h)

/-- The maximal subgroups that contain `H` correspond to the subgroups of order `p` of the group of
homomorphisms that kill `H`. -/
theorem card_maximal (hG : IsPGroup p G) (H : Subgroup G) :
    Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M} =
      Nat.card {Z : Subgroup (forms p H) // Nat.card Z = p} := by
  have ord {f : G →* Multiplicative (ZMod p)} (hf : f ≠ 1) : orderOf f = p :=
    orderOf_eq_prime (pow_eq_one f) hf
  let F (M : {M : Subgroup G // IsCoatom M ∧ H ≤ M}) :
      {Z : Subgroup (forms p H) // Nat.card Z = p} :=
    ⟨(forms p M.1).subgroupOf (forms p H), by
      obtain ⟨f, hf, e⟩ := exists_ker hG M.2.1
      have le : forms p M.1 ≤ forms p H := fun h hh => M.2.2.trans hh
      rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, ← e, forms_ker hf, Nat.card_zpowers,
        ord hf]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩)
  · intro M N h
    have h1 : (forms p M.1).subgroupOf (forms p H) = (forms p N.1).subgroupOf (forms p H) :=
      congrArg Subtype.val h
    obtain ⟨f, hf, e⟩ := exists_ker hG M.2.1
    have fM : f ∈ forms p M.1 := e.ge
    have fN : f ∈ forms p N.1 := by
      have : (⟨f, M.2.2.trans fM⟩ : forms p H) ∈ (forms p N.1).subgroupOf (forms p H) :=
        h1 ▸ mem_subgroupOf.2 fM
      exact mem_subgroupOf.1 this
    have le : N.1 ≤ M.1 := e ▸ fN
    exact Subtype.ext ((N.2.1.le_iff_eq M.2.1.1).1 le)
  · rintro ⟨Z, hZ⟩
    obtain ⟨⟨f, hfZ⟩, hf⟩ : ∃ f : Z, f ≠ 1 := by
      have : Nontrivial Z := Finite.one_lt_card_iff_nontrivial.1 (by rw [hZ]; exact hp.out.one_lt)
      exact exists_ne 1
    have hf1 : f.1 ≠ 1 := fun h => hf (Subtype.ext (Subtype.ext h))
    refine ⟨⟨f.1.ker, isCoatom_ker hf1, f.2⟩, Subtype.ext ?_⟩
    change (forms p f.1.ker).subgroupOf (forms p H) = Z
    refine (eq_of_le_of_card_ge (H := Z) ?_ ?_).symm <;> rw [forms_ker hf1]
    · have : zpowers f = Z := eq_of_le_of_card_ge (zpowers_le.2 hfZ)
        (by rw [hZ, Nat.card_zpowers, ← orderOf_coe, ord hf1])
      rw [← this]
      exact zpowers_le.2 (mem_subgroupOf.2 (mem_zpowers _))
    · have le : zpowers f.1 ≤ forms p H := zpowers_le.2 f.2
      rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, Nat.card_zpowers, ord hf1, hZ]

/-- `grp.pgroups.maximal-subgroups-containing-a-subgroup`, its residue: a proper subgroup of a finite
`p`-group lies in `1` modulo `p` maximal subgroups. -/
theorem maximal_containing (hG : IsPGroup p G) {H : Subgroup G} (hH : H ≠ ⊤) :
    Nat.card {M : Subgroup G // IsCoatom M ∧ H ≤ M} ≡ 1 [MOD p] := by
  rw [card_maximal hG H]
  refine (abelian_count hp.out (fun x y => mul_comm x y)
    (fun f => ⟨1, Subtype.ext (by rw [pow_one]; exact pow_eq_one f.1)⟩) ?_).2
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  obtain ⟨f, hf, e⟩ := exists_ker hG hM
  exact ⟨⟨f, hHM.trans e.ge⟩, 1, fun h => hf (congrArg Subtype.val h)⟩

end Maximal

/-- A maximal subgroup of a group of order `p ^ (n + 1)` has order `p ^ n`. -/
theorem card_maximal_subgroup {p n : ℕ} (hp : p.Prime) {G : Type u} [Group G] [Finite G]
    (hG : Nat.card G = p ^ (n + 1)) {M : Subgroup G} (hM : IsCoatom M) : Nat.card M = p ^ n := by
  have := Fact.mk hp
  have hP := IsPGroup.of_card hG
  have hn : Group.IsNilpotent G := hP.isNilpotent
  have h := M.card_mul_index
  rw [hP.isCoatom_iff_index_eq_prime.1 hM, hG, pow_succ] at h
  exact Nat.eq_of_mul_eq_mul_right hp.pos h

/-! ### Subgroups containing a given subgroup -/

/-- `grp.pgroups.counting-subgroups-containing.proof-pairs-with-maximal-subgroups-containing-h`. -/
theorem pairs_above {p : ℕ} (hp : p.Prime) (n : ℕ) (G : Type u) [Group G] [Finite G]
    (hG : Nat.card G = p ^ n) (H : Subgroup G) (j : ℕ) (hH : Nat.card H = p ^ j) (k : ℕ)
    (hjk : j ≤ k) (hk : k ≤ n) :
    Nat.card {K : Subgroup G // H ≤ K ∧ Nat.card K = p ^ k} ≡ 1 [MOD p] := by
  have := Fact.mk hp
  induction n generalizing G with
  | zero | succ n ih => ?_
  all_goals
    rcases hk.eq_or_lt with rfl | hlt
    · -- the only candidate is `G`
      have : Unique {K : Subgroup G // H ≤ K ∧ Nat.card K = p ^ _} :=
        { default := ⟨⊤, le_top, by rw [card_top, hG]⟩
          uniq := fun K => Subtype.ext (eq_top_of_card_eq _ (by rw [K.2.2, hG])) }
      rw [Nat.card_unique]
  · omega
  have proper {K : Subgroup G} (e : Nat.card K = p ^ k) : K ≠ ⊤ := by
    rintro rfl
    rw [card_top, hG] at e
    exact hlt.ne' (Nat.pow_right_injective hp.two_le e)
  have hH' : H ≠ ⊤ := by
    rintro rfl
    rw [card_top, hG] at hH
    have := Nat.pow_right_injective hp.two_le hH
    omega
  have hP := IsPGroup.of_card hG
  -- the pairs `(K, M)` with `H ≤ K ≤ M`
  refine (double_count (X := {K : Subgroup G // H ≤ K ∧ Nat.card K = p ^ k})
    (Y := {M : Subgroup G // IsCoatom M ∧ H ≤ M}) (fun K M => K.1 ≤ M.1) (fun K => ?_)
    fun M => ?_).trans (maximal_containing hP hH')
  · -- counted by `K`
    let e : {M : {M : Subgroup G // IsCoatom M ∧ H ≤ M} // K.1 ≤ M.1} ≃
        {M : Subgroup G // IsCoatom M ∧ K.1 ≤ M} :=
      { toFun := fun M => ⟨M.1.1, M.1.2.1, M.2⟩
        invFun := fun M => ⟨⟨M.1, M.2.1, K.2.1.trans M.2.2⟩, M.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact maximal_containing hP (proper K.2.2)
  · -- counted by `M`
    let e : {K : {K : Subgroup G // H ≤ K ∧ Nat.card K = p ^ k} // K.1 ≤ M.1} ≃
        {K : Subgroup M.1 // H.subgroupOf M.1 ≤ K ∧ Nat.card K = p ^ k} :=
      { toFun := fun K => ⟨K.1.1.subgroupOf M.1, fun _ hx => K.1.2.1 hx,
          (Nat.card_congr (subgroupOfEquivOfLe K.2).toEquiv).trans K.1.2.2⟩
        invFun := fun K => ⟨⟨K.1.map M.1.subtype, fun x hx => ⟨⟨x, M.2.2 hx⟩, K.2.1 hx, rfl⟩,
          (card_map_of_injective M.1.subtype_injective).trans K.2.2⟩, map_subtype_le _⟩
        left_inv := fun K => Subtype.ext (Subtype.ext (map_subgroupOf_eq_of_le K.2))
        right_inv := fun K => Subtype.ext (comap_map_eq_self_of_injective M.1.subtype_injective _) }
    rw [Nat.card_congr e]
    exact ih M.1 (card_maximal_subgroup hp hG M.2.1) (H.subgroupOf M.1)
      ((Nat.card_congr (subgroupOfEquivOfLe M.2.2).toEquiv).trans hH) (by omega)

/-! ### All subgroups of a given order -/

/-- The statement `grp.pgroups.counting-subgroups`: `s_k(G) ≡ 1` modulo `p`, and so there is a
subgroup of every order that divides `|G|`. -/
structure Claim (p n : ℕ) (G : Type*) [Group G] : Prop where
  modEq (k : ℕ) (hk : k ≤ n) : Nat.card {H : Subgroup G // Nat.card H = p ^ k} ≡ 1 [MOD p]
  one_le (k : ℕ) (hk : k ≤ n) : 1 ≤ Nat.card {H : Subgroup G // Nat.card H = p ^ k}
  every_order (m : ℕ) (hm : m ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = m

theorem claim_of_modEq {p n : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = p ^ n)
    (h : ∀ k ≤ n, Nat.card {H : Subgroup G // Nat.card H = p ^ k} ≡ 1 [MOD p]) : Claim p n G := by
  have pos (k : ℕ) (hk : k ≤ n) : 1 ≤ Nat.card {H : Subgroup G // Nat.card H = p ^ k} := by
    refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
    have := h k hk
    rw [h0] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 this.symm))
  refine ⟨h, pos, fun m hm => ?_⟩
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).1 (hG ▸ hm)
  obtain ⟨⟨H, hH⟩⟩ := (Nat.card_pos_iff.1 (pos k hk)).1
  exact ⟨H, hH⟩

/-- `grp.pgroups.counting-subgroups.proof-count-pairs-with-maximal-subgroups`. -/
theorem pairs_with_maximal_subgroups {p : ℕ} (hp : p.Prime) (n : ℕ) (G : Type u) [Group G]
    [Finite G] (hG : Nat.card G = p ^ n) : Claim p n G := by
  refine claim_of_modEq hp hG fun k hk => ?_
  have := Fact.mk hp
  induction n generalizing G with
  | zero | succ n ih => ?_
  all_goals
    rcases hk.eq_or_lt with rfl | hlt
    · -- the only subgroup of order `|G|` is `G`
      have : Unique {K : Subgroup G // Nat.card K = p ^ _} :=
        { default := ⟨⊤, by rw [card_top, hG]⟩
          uniq := fun K => Subtype.ext (eq_top_of_card_eq _ (by rw [K.2, hG])) }
      rw [Nat.card_unique]
  · omega
  have hP := IsPGroup.of_card hG
  have proper {K : Subgroup G} {i : ℕ} (hi : i < n + 1) (e : Nat.card K = p ^ i) : K ≠ ⊤ := by
    rintro rfl
    rw [card_top, hG] at e
    exact hi.ne' (Nat.pow_right_injective hp.two_le e)
  -- the number of maximal subgroups
  have all : Nat.card {M : Subgroup G // IsCoatom M} ≡ 1 [MOD p] := by
    have := maximal_containing hP (proper (K := ⊥) (i := 0) (by omega) (by rw [card_bot, pow_zero]))
    simpa using this
  -- the pairs `(H, M)` with `H ≤ M`
  refine (double_count (X := {H : Subgroup G // Nat.card H = p ^ k})
    (Y := {M : Subgroup G // IsCoatom M}) (fun H M => H.1 ≤ M.1) (fun H => ?_)
    fun M => ?_).trans all
  · -- counted by `H`
    rw [Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter IsCoatom fun M => H.1 ≤ M)]
    exact maximal_containing hP (proper hlt H.2)
  · -- counted by `M`
    let e : {H : {H : Subgroup G // Nat.card H = p ^ k} // H.1 ≤ M.1} ≃
        {H : Subgroup M.1 // Nat.card H = p ^ k} :=
      { toFun := fun K => ⟨K.1.1.subgroupOf M.1,
          (Nat.card_congr (subgroupOfEquivOfLe K.2).toEquiv).trans K.1.2⟩
        invFun := fun K => ⟨⟨K.1.map M.1.subtype,
          (card_map_of_injective M.1.subtype_injective).trans K.2⟩, map_subtype_le _⟩
        left_inv := fun K => Subtype.ext (Subtype.ext (map_subgroupOf_eq_of_le K.2))
        right_inv := fun K => Subtype.ext (comap_map_eq_self_of_injective M.1.subtype_injective _) }
    rw [Nat.card_congr e]
    exact ih M.1 (card_maximal_subgroup hp hG M.2) (by omega)

/-! ### Normal subgroups -/

/-- `grp.pgroups.counting-normal-subgroups.proof-pairs-with-central-subgroups-of-order-p`. -/
theorem pairs_with_central_subgroups {p : ℕ} (hp : p.Prime) (n : ℕ) (G : Type u) [Group G]
    [Finite G] (hG : Nat.card G = p ^ n) (k : ℕ) (hk : k ≤ n) :
    Nat.card {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ k} ≡ 1 [MOD p] := by
  have := Fact.mk hp
  induction n generalizing G k with
  | zero | succ n ih => ?_
  all_goals
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · -- the only subgroup of order `1` is trivial
      have : Unique {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ 0} :=
        { default := ⟨⊥, inferInstance, by rw [card_bot, pow_zero]⟩
          uniq := fun K => Subtype.ext (card_eq_one.1 (K.2.2.trans (pow_zero p))) }
      rw [Nat.card_unique]
  · omega
  have hP := IsPGroup.of_card hG
  -- the subgroups of order `p` of a non-trivial subgroup `A` of the centre
  have inside (A : Subgroup G) (hA : A ≤ center G) (h1 : A ≠ ⊥) :
      Nat.card {Z : Subgroup G // Nat.card Z = p ∧ Z ≤ A} ≡ 1 [MOD p] := by
    let e : {Z : Subgroup G // Nat.card Z = p ∧ Z ≤ A} ≃ {Z : Subgroup A // Nat.card Z = p} :=
      { toFun := fun Z => ⟨Z.1.subgroupOf A,
          (Nat.card_congr (subgroupOfEquivOfLe Z.2.2).toEquiv).trans Z.2.1⟩
        invFun := fun Z => ⟨Z.1.map A.subtype,
          (card_map_of_injective A.subtype_injective).trans Z.2, map_subtype_le _⟩
        left_inv := fun Z => Subtype.ext (map_subgroupOf_eq_of_le Z.2.2)
        right_inv := fun Z => Subtype.ext (comap_map_eq_self_of_injective A.subtype_injective _) }
    rw [Nat.card_congr e]
    exact (abelian_count hp (fun x y => Subtype.ext (mem_center_iff.1 (hA y.2) x))
      (hP.to_subgroup A) ((nontrivial_iff_ne_bot A).2 h1)).2
  have centre : center G ≠ ⊥ := by
    have h := (PCentre.centreFixed hG (Nat.succ_pos n)).2.1
    intro e
    rw [e, card_bot] at h
    exact absurd hp.one_lt (by omega)
  -- the pairs `(N, Z)` with `Z ≤ N`
  refine (double_count (X := {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ k})
    (Y := {Z : Subgroup G // Nat.card Z = p ∧ Z ≤ center G}) (fun N Z => Z.1 ≤ N.1) (fun N => ?_)
    fun Z => ?_).trans (inside _ le_rfl centre)
  · -- counted by `N`: the subgroups of order `p` of `N ∩ Z(G)`
    have := N.2.1
    have hN : N.1 ≠ ⊥ := by
      intro e
      have := N.2.2
      rw [e, card_bot] at this
      exact (Nat.one_lt_pow hpos.ne' hp.one_lt).ne this
    let e : {Z : {Z : Subgroup G // Nat.card Z = p ∧ Z ≤ center G} // Z.1 ≤ N.1} ≃
        {Z : Subgroup G // Nat.card Z = p ∧ Z ≤ N.1 ⊓ center G} :=
      { toFun := fun Z => ⟨Z.1.1, Z.1.2.1, le_inf Z.2 Z.1.2.2⟩
        invFun := fun Z => ⟨⟨Z.1, Z.2.1, Z.2.2.trans inf_le_right⟩, Z.2.2.trans inf_le_left⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e]
    exact inside _ inf_le_right (PCentre.normalFixed hG N.1 hN).2.2
  · -- counted by `Z`: the normal subgroups of `G/Z`
    obtain ⟨Z, hZ, hc⟩ := Z
    have : Z.Normal := ⟨fun z hz g => by
      rw [mem_center_iff.1 (hc hz) g, mul_inv_cancel_right]; exact hz⟩
    have hQ : Nat.card (G ⧸ Z) = p ^ n := by
      have h := Z.card_mul_index
      rw [hZ, hG, pow_succ', index_eq_card] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    let π := QuotientGroup.mk' Z
    have sur : Function.Surjective π := QuotientGroup.mk'_surjective Z
    have card (L : Subgroup (G ⧸ Z)) : Nat.card (L.comap π) = p * Nat.card L := by
      have h1 := (L.comap π).card_mul_index
      rw [index_comap_of_surjective L sur, hG, pow_succ', ← hQ, ← L.card_mul_index,
        ← mul_assoc] at h1
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero L.index_ne_zero_of_finite) h1
    have hk1 : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hpos]
    have back {N : Subgroup G} (h : Z ≤ N) : (N.map π).comap π = N := by
      rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 h]
    let e : {N : {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ k} // Z ≤ N.1} ≃
        {L : Subgroup (G ⧸ Z) // L.Normal ∧ Nat.card L = p ^ (k - 1)} :=
      { toFun := fun N => ⟨N.1.1.map π, N.1.2.1.map π sur, by
          refine Nat.eq_of_mul_eq_mul_left hp.pos ?_
          rw [← card, back N.2, N.1.2.2, hk1]⟩
        invFun := fun L => ⟨⟨L.1.comap π, L.2.1.comap π, by rw [card, L.2.2, hk1]⟩, fun z hz => by
          change (z : G ⧸ Z) ∈ L.1
          rw [(QuotientGroup.eq_one_iff z).2 hz]; exact one_mem _⟩
        left_inv := fun N => Subtype.ext (Subtype.ext (back N.2))
        right_inv := fun L => Subtype.ext (map_comap_eq_self_of_surjective sur L.1) }
    rw [Nat.card_congr e]
    exact ih (G ⧸ Z) hQ (k - 1) (by omega)

/-! ### Conjugation -/

/-- `grp.pgroups.counting-subgroups.proof-conjugation-then-induct-through-the-centre`. -/
theorem conjugation {p : ℕ} (hp : p.Prime) (n : ℕ) (G : Type u) [Group G] [Finite G]
    (hG : Nat.card G = p ^ n) : Claim p n G := by
  refine claim_of_modEq hp hG fun k hk => ?_
  have := Fact.mk hp
  let conj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom
  have mem {g x : G} {H : Subgroup G} : x ∈ conj g H ↔ g⁻¹ * x * g ∈ H := by
    constructor
    · rintro ⟨h, hh, rfl⟩
      change g⁻¹ * (g * h * g⁻¹) * g ∈ H
      simpa [mul_assoc] using hh
    · intro h
      refine ⟨_, h, ?_⟩
      change g * (g⁻¹ * x * g) * g⁻¹ = x
      group
  -- `G` acts by conjugation on its subgroups of order `p ^ k`
  let S := {H : Subgroup G // Nat.card H = p ^ k}
  let _ : MulAction G S :=
    { smul := fun g H => ⟨conj g H.1,
        (card_map_of_injective (MulAut.conj g).injective).trans H.2⟩
      one_smul := fun H => Subtype.ext (Subgroup.ext fun x => by
        change x ∈ conj 1 H.1 ↔ _
        rw [mem]; simp)
      mul_smul := fun a b H => Subtype.ext (Subgroup.ext fun x => by
        change x ∈ conj (a * b) H.1 ↔ x ∈ conj a (conj b H.1)
        rw [mem, mem, mem]
        simp [mul_assoc]) }
  -- the fixed points are the normal subgroups
  have fixed (H : S) : H ∈ MulAction.fixedPoints G S ↔ H.1.Normal := by
    constructor
    · intro h
      refine ⟨fun x hx g => ?_⟩
      have e : conj g H.1 = H.1 := congrArg Subtype.val (h g)
      rw [← e, mem]
      simpa [mul_assoc] using hx
    · intro h g
      refine Subtype.ext (Subgroup.ext fun x => ?_)
      change x ∈ conj g H.1 ↔ _
      rw [mem]
      simpa using (h.mem_comm_iff (a := g⁻¹ * x) (b := g))
  have cong := (IsPGroup.of_card hG).card_modEq_card_fixedPoints S
  let e : MulAction.fixedPoints G S ≃ {N : Subgroup G // N.Normal ∧ Nat.card N = p ^ k} :=
    { toFun := fun H => ⟨H.1.1, (fixed H.1).1 H.2, H.1.2⟩
      invFun := fun N => ⟨⟨N.1, N.2.2⟩, (fixed _).2 N.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e] at cong
  exact cong.trans (pairs_with_central_subgroups hp n G hG k hk)

end Arche.Lessons.PGroups.SubgroupCounts
