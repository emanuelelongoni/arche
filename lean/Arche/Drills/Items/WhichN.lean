import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.WhichN

/-!
Certificates for the drills of
`library/drills/dev.grp.products.point-stabiliser-normal-complement.which-n.yaml`.

The points `1, …, n` of the drills are the elements `0, …, n - 1` of `Fin n`, so the point `n` is the
last one. Products of permutations are read from right to left, as in the drills.
-/

open Equiv Equiv.Perm Pointwise

/-! ### Subgroups with one element for each place -/

/-- The subgroup `H` contains, for each point `y`, exactly one permutation that sends `x` to `y`. -/
def OneEach {X : Type*} (x : X) (H : Subgroup (Perm X)) : Prop :=
  ∀ y, ∃! k, k ∈ H ∧ k x = y

section
variable {X : Type*} {x : X} {H : Subgroup (Perm X)}

theorem OneEach.eq (h : OneEach x H) {k l : Perm X} (hk : k ∈ H) (hl : l ∈ H) (e : k x = l x) :
    k = l :=
  (h (l x)).unique ⟨hk, e⟩ ⟨hl, rfl⟩

/-- The elements of such a subgroup correspond to the points. -/
noncomputable def OneEach.equiv (h : OneEach x H) : H ≃ X :=
  Equiv.ofBijective (fun k => k.1 x)
    ⟨fun k l e => Subtype.ext (h.eq k.2 l.2 e), fun y => by
      obtain ⟨k, ⟨hk, e⟩, -⟩ := h y
      exact ⟨⟨k, hk⟩, e⟩⟩

theorem OneEach.equiv_apply (h : OneEach x H) (k : H) : h.equiv k = k.1 x := rfl

theorem OneEach.fixes (h : OneEach x H) {k : Perm X} (hk : k ∈ H) (e : k x = x) : k = 1 :=
  h.eq hk H.one_mem e

/-- For finitely many points: such a subgroup is one with as many elements as points, in which only
the identity fixes `x`. -/
theorem oneEach_iff [Finite X] :
    OneEach x H ↔ Nat.card H = Nat.card X ∧ ∀ k ∈ H, k x = x → k = 1 := by
  refine ⟨fun h => ⟨Nat.card_congr h.equiv, fun k hk => h.fixes hk⟩, fun ⟨hc, hf⟩ => ?_⟩
  have inj : Function.Injective (fun k : H => k.1 x) := by
    intro k l e
    refine Subtype.ext (inv_mul_eq_one.1 (hf _ (H.mul_mem (H.inv_mem k.2) l.2) ?_))
    rw [Perm.mul_apply, Perm.inv_eq_iff_eq]
    exact e.symm
  have bij := (Nat.bijective_iff_injective_and_card _).2 ⟨inj, hc⟩
  intro y
  obtain ⟨k, hk⟩ := bij.2 y
  refine ⟨k, ⟨k.2, hk⟩, fun l ⟨hl, e⟩ => ?_⟩
  exact congrArg Subtype.val (inj (a₁ := ⟨l, hl⟩) (a₂ := k) (e.trans hk.symm))

/-- The powers of `g` form such a subgroup as soon as they send `x` to every point. -/
theorem oneEach_zpowers {g : Perm X} (hs : ∀ y, ∃ j : ℕ, (g ^ j) x = y) :
    OneEach x (Subgroup.zpowers g) := by
  intro y
  obtain ⟨j, hj⟩ := hs y
  refine ⟨g ^ j, ⟨Subgroup.npow_mem_zpowers g j, hj⟩, ?_⟩
  rintro _ ⟨⟨i, rfl⟩, e⟩
  refine Equiv.ext fun z => ?_
  obtain ⟨m, rfl⟩ := hs z
  have c : ∀ f : Perm X, Commute f (g ^ m) → f ((g ^ m) x) = (g ^ m) (f x) := fun f hf => by
    rw [← Perm.mul_apply, hf.eq, Perm.mul_apply]
  have h1 : Commute (g ^ i) (g ^ m) := ((Commute.refl g).zpow_left i).pow_right m
  have h2 : Commute (g ^ j) (g ^ m) := ((Commute.refl g).pow_left j).pow_right m
  change (g ^ i) _ = _
  rw [c _ h1, c _ h2, hj]
  exact congrArg _ e

end

/-- The subgroup of `e`, `(1 2)(3 4)`, `(1 3)(2 4)` and `(1 4)(2 3)`. -/
def klein : Subgroup (Perm (Fin 4)) where
  carrier := {g | g = 1 ∨ g = c[0, 1] * c[2, 3] ∨ g = c[0, 2] * c[1, 3] ∨ g = c[0, 3] * c[1, 2]}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;>
      decide
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide

theorem oneEach_klein : OneEach 3 klein := by
  have key : ∀ y : Fin 4, ∃ k : Perm (Fin 4),
      ((k = 1 ∨ k = c[0, 1] * c[2, 3] ∨ k = c[0, 2] * c[1, 3] ∨ k = c[0, 3] * c[1, 2]) ∧ k 3 = y) ∧
      ∀ l : Perm (Fin 4),
        ((l = 1 ∨ l = c[0, 1] * c[2, 3] ∨ l = c[0, 2] * c[1, 3] ∨ l = c[0, 3] * c[1, 2]) ∧
          l 3 = y) → l = k := by
    decide +kernel
  exact key

theorem oneEach_two : {H : Subgroup (Perm (Fin 2)) | OneEach 1 H} = {⊤} := by
  have f : ∀ k : Perm (Fin 2), k 1 = 1 → k = 1 := by decide
  ext H
  rw [Set.mem_ofPred_eq, oneEach_iff, Set.mem_singleton_iff, Nat.card_fin]
  constructor
  · rintro ⟨h, -⟩
    exact Subgroup.eq_top_of_card_eq H (by rw [h, Nat.card_perm, Nat.card_fin]; rfl)
  · rintro rfl
    exact ⟨by rw [Subgroup.card_top, Nat.card_perm, Nat.card_fin]; rfl, fun k _ => f k⟩

theorem three_of_card (H : Subgroup (Perm (Fin 3))) (h : Nat.card H = 3) :
    H = alternatingGroup (Fin 3) := by
  refine eq_alternatingGroup_of_index_eq_two ?_
  have := H.card_mul_index
  rw [h, Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 6 from rfl] at this
  omega

theorem oneEach_three : {H : Subgroup (Perm (Fin 3)) | OneEach 2 H} = {alternatingGroup (Fin 3)} := by
  have f : ∀ k : Perm (Fin 3), sign k = 1 → k 2 = 2 → k = 1 := by decide
  ext H
  rw [Set.mem_ofPred_eq, oneEach_iff, Set.mem_singleton_iff, Nat.card_fin]
  constructor
  · exact fun h => three_of_card H h.1
  · rintro rfl
    refine ⟨?_, fun k hk => f k hk⟩
    have := two_mul_nat_card_alternatingGroup (α := Fin 3)
    rw [Nat.card_perm, Nat.card_fin, show Nat.factorial 3 = 6 from rfl] at this
    omega

/-- The four permutations form a set that is closed under products. -/
def Closed (a b c : Perm (Fin 4)) : Prop :=
  ∀ u ∈ [1, a, b, c], ∀ v ∈ [1, a, b, c], u * v ∈ [1, a, b, c]

instance (a b c : Perm (Fin 4)) : Decidable (Closed a b c) := by
  unfold Closed
  infer_instance

/-- The four permutations are those of `klein`, or a cycle of length four is among them. -/
def Named (a b c : Perm (Fin 4)) : Prop :=
  (c = c[0, 1] * c[2, 3] ∧ b = c[0, 2] * c[1, 3] ∧ a = c[0, 3] * c[1, 2]) ∨
    c[0, 1, 2, 3] ∈ [1, a, b, c] ∨ c[0, 1, 3, 2] ∈ [1, a, b, c] ∨ c[0, 2, 1, 3] ∈ [1, a, b, c]

instance (a b c : Perm (Fin 4)) : Decidable (Named a b c) := by
  unfold Named
  infer_instance

theorem four_closed : ∀ a : Perm (Fin 4), a 3 = 0 → ∀ b : Perm (Fin 4), b 3 = 1 →
    ∀ c : Perm (Fin 4), c 3 = 2 → Closed a b c → Named a b c := by
  decide +kernel

theorem oneEach_four : {H : Subgroup (Perm (Fin 4)) | OneEach 3 H} =
    {klein, Subgroup.zpowers c[0, 1, 2, 3], Subgroup.zpowers c[0, 1, 3, 2],
      Subgroup.zpowers c[0, 2, 1, 3]} := by
  have g1 : OneEach 3 (Subgroup.zpowers (c[0, 1, 2, 3] : Perm (Fin 4))) :=
    oneEach_zpowers fun y => (by decide : ∀ y : Fin 4, ∃ j : Fin 4,
      ((c[0, 1, 2, 3] : Perm (Fin 4)) ^ (j : ℕ)) 3 = y) y |>.imp' _ fun _ h => h
  have g2 : OneEach 3 (Subgroup.zpowers (c[0, 1, 3, 2] : Perm (Fin 4))) :=
    oneEach_zpowers fun y => (by decide : ∀ y : Fin 4, ∃ j : Fin 4,
      ((c[0, 1, 3, 2] : Perm (Fin 4)) ^ (j : ℕ)) 3 = y) y |>.imp' _ fun _ h => h
  have g3 : OneEach 3 (Subgroup.zpowers (c[0, 2, 1, 3] : Perm (Fin 4))) :=
    oneEach_zpowers fun y => (by decide : ∀ y : Fin 4, ∃ j : Fin 4,
      ((c[0, 2, 1, 3] : Perm (Fin 4)) ^ (j : ℕ)) 3 = y) y |>.imp' _ fun _ h => h
  ext H
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have same : ∀ T : Subgroup (Perm (Fin 4)), OneEach 3 T → T ≤ H → H = T := fun T hT hle =>
      (Subgroup.eq_of_le_of_card_ge hle
        (by rw [(oneEach_iff.1 h).1, (oneEach_iff.1 hT).1])).symm
    obtain ⟨a, ⟨ha, a0⟩, -⟩ := h 0
    obtain ⟨b, ⟨hb, b1⟩, -⟩ := h 1
    obtain ⟨c, ⟨hc, c2⟩, -⟩ := h 2
    have sub : ∀ u ∈ [1, a, b, c], u ∈ H := by
      simp [ha, hb, hc, H.one_mem]
    have all : ∀ u ∈ H, u ∈ [1, a, b, c] := by
      intro u hu
      have : ∀ i : Fin 4, i = 3 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases this (u 3) with e | e | e | e
      · simp [h.fixes hu e]
      · simp [h.eq hu ha (e.trans a0.symm)]
      · simp [h.eq hu hb (e.trans b1.symm)]
      · simp [h.eq hu hc (e.trans c2.symm)]
    rcases four_closed a a0 b b1 c c2 (fun u hu v hv => all _ (H.mul_mem (sub u hu) (sub v hv)))
      with ⟨rfl, rfl, rfl⟩ | m | m | m
    · refine Or.inl (same _ oneEach_klein ?_)
      rintro _ (rfl | rfl | rfl | rfl)
      exacts [H.one_mem, hc, hb, ha]
    · exact Or.inr (Or.inl (same _ g1 (Subgroup.zpowers_le.2 (sub _ m))))
    · exact Or.inr (Or.inr (Or.inl (same _ g2 (Subgroup.zpowers_le.2 (sub _ m)))))
    · exact Or.inr (Or.inr (Or.inr (same _ g3 (Subgroup.zpowers_le.2 (sub _ m)))))
  · rintro (rfl | rfl | rfl | rfl)
    exacts [oneEach_klein, g1, g2, g3]

theorem commute_of_mem_zpowers {G : Type*} [Group G] {g h : G} (m : h ∈ Subgroup.zpowers g) :
    h * g = g * h := by
  obtain ⟨i, rfl⟩ := m
  exact ((Commute.refl g).zpow_left i).eq

theorem ncard_four : {H : Subgroup (Perm (Fin 4)) | OneEach 3 H}.ncard = 4 := by
  have ne : ∀ g h : Perm (Fin 4), h * g ≠ g * h → Subgroup.zpowers g ≠ Subgroup.zpowers h :=
    fun g h hn e => hn (commute_of_mem_zpowers (e ▸ Subgroup.mem_zpowers h))
  have nk : ∀ g : Perm (Fin 4), ¬(g = 1 ∨ g = c[0, 1] * c[2, 3] ∨ g = c[0, 2] * c[1, 3] ∨
      g = c[0, 3] * c[1, 2]) → klein ≠ Subgroup.zpowers g :=
    fun g hn e => hn (show g ∈ klein from e ▸ Subgroup.mem_zpowers g)
  rw [oneEach_four, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair]
  · exact ne _ _ (by decide)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne _ _ (by decide), ne _ _ (by decide)⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨nk _ (by decide), nk _ (by decide), nk _ (by decide)⟩

theorem five_moves : ∀ g : Perm (Fin 5), g ^ 5 = 1 → g ≠ 1 →
    ∀ y, ∃ j : Fin 5, (g ^ (j : ℕ)) 4 = y := by
  decide +kernel

theorem oneEach_of_five {g : Perm (Fin 5)} (h : g ^ 5 = 1) (h1 : g ≠ 1) :
    OneEach 4 (Subgroup.zpowers g) :=
  oneEach_zpowers fun y => (five_moves g h h1 y).imp' _ fun _ h => h

theorem five_pow {H : Subgroup (Perm (Fin 5))} (h : OneEach 4 H) {g : Perm (Fin 5)} (hg : g ∈ H) :
    g ^ 5 = 1 := by
  have c := (oneEach_iff.1 h).1
  rw [Nat.card_fin] at c
  have := pow_card_eq_one' (x := (⟨g, hg⟩ : H))
  rw [c] at this
  exact congrArg Subtype.val this

theorem five_gen {H : Subgroup (Perm (Fin 5))} (h : OneEach 4 H) {g : Perm (Fin 5)} (hg : g ∈ H)
    (h1 : g ≠ 1) : H = Subgroup.zpowers g :=
  (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.2 hg)
    (by rw [(oneEach_iff.1 h).1, (oneEach_iff.1 (oneEach_of_five (five_pow h hg) h1)).1])).symm

theorem ncard_five : {H : Subgroup (Perm (Fin 5)) | OneEach 4 H}.ncard = 6 := by
  have e : {H : Subgroup (Perm (Fin 5)) | OneEach 4 H} =
      Subgroup.zpowers '' {g : Perm (Fin 5) | g ^ 5 = 1 ∧ g 4 = 0} := by
    ext H
    constructor
    · intro h
      obtain ⟨g, ⟨hg, g0⟩, -⟩ := h 0
      refine ⟨g, ⟨five_pow h hg, g0⟩, (five_gen h hg ?_).symm⟩
      rintro rfl
      exact absurd g0 (by decide)
    · rintro ⟨g, ⟨h5, g0⟩, rfl⟩
      refine oneEach_of_five h5 ?_
      rintro rfl
      exact absurd g0 (by decide)
  rw [e, Set.InjOn.ncard_image]
  · have : {g : Perm (Fin 5) | g ^ 5 = 1 ∧ g 4 = 0} =
        ((Finset.univ.filter fun g : Perm (Fin 5) => g ^ 5 = 1 ∧ g 4 = 0 : Finset _) :
          Set (Perm (Fin 5))) := by
      ext; simp
    rw [this, Set.ncard_coe_finset]
    decide +kernel
  · rintro g ⟨h5, g0⟩ h ⟨-, h0⟩ e
    have hg : g ≠ 1 := by
      rintro rfl
      exact absurd g0 (by decide)
    exact (oneEach_of_five h5 hg).eq (Subgroup.mem_zpowers g)
      (e ▸ Subgroup.mem_zpowers h) (g0.trans h0.symm)

/-- The permutations of five points with `g⁵ = e` and `g ≠ e` are the cycles of length five. -/
theorem five_cycle_iff (g : Perm (Fin 5)) : g.cycleType = {5} ↔ g ^ 5 = 1 ∧ g ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  constructor
  · intro h
    have o : orderOf g = 5 := by rw [← lcm_cycleType, h]; rfl
    refine ⟨orderOf_dvd_iff_pow_eq_one.1 o.dvd, ?_⟩
    rintro rfl
    simp at o
  · rintro ⟨h, h1⟩
    have o : orderOf g = 5 := orderOf_eq_prime h h1
    obtain ⟨n, hn⟩ := cycleType_prime_order (σ := g) (by rw [o]; norm_num)
    have s := g.sum_cycleType_le
    rw [hn, o, Multiset.sum_replicate, Fintype.card_fin, smul_eq_mul] at s
    obtain rfl : n = 0 := by omega
    rw [hn, o]
    rfl

/-- `…/one-for-each-place`: for `n = 2, 3, 4, 5` there are `1`, `1`, `4`, `6` subgroups of `S_n` that
contain, for each point `i`, exactly one permutation that sends the point `n` to `i`. The steps of the
explanation: for every `n` such a subgroup is one with `n` elements in which only the identity fixes
the point `n`. For `n = 2` and `n = 3` there is only one subgroup with `n` elements. For `n = 4` the
four are named, and every other subgroup with four elements contains a transposition that fixes `4`.
For `n = 5` they are the subgroups generated by a cycle of length five; there are `24` such cycles, and
four in each subgroup. -/
theorem one_for_each_place :
    ({H : Subgroup (Perm (Fin 2)) | OneEach 1 H}.ncard = 1 ∧
      {H : Subgroup (Perm (Fin 3)) | OneEach 2 H}.ncard = 1 ∧
      {H : Subgroup (Perm (Fin 4)) | OneEach 3 H}.ncard = 4 ∧
      {H : Subgroup (Perm (Fin 5)) | OneEach 4 H}.ncard = 6) ∧
    (∀ (n : ℕ) (H : Subgroup (Perm (Fin (n + 1)))), OneEach (Fin.last n) H ↔
      Nat.card H = n + 1 ∧ ∀ k ∈ H, k (Fin.last n) = Fin.last n → k = 1) ∧
    ((∃! H : Subgroup (Perm (Fin 2)), Nat.card H = 2) ∧
      ∃! H : Subgroup (Perm (Fin 3)), Nat.card H = 3) ∧
    ({H : Subgroup (Perm (Fin 4)) | OneEach 3 H} =
        {klein, Subgroup.zpowers c[0, 1, 2, 3], Subgroup.zpowers c[0, 1, 3, 2],
          Subgroup.zpowers c[0, 2, 1, 3]} ∧
      ∀ H : Subgroup (Perm (Fin 4)), Nat.card H = 4 → ¬OneEach 3 H →
        ∃ t ∈ H, t.IsSwap ∧ t 3 = 3) ∧
    ({H : Subgroup (Perm (Fin 5)) | OneEach 4 H} =
        {H | ∃ g : Perm (Fin 5), g.cycleType = {5} ∧ H = Subgroup.zpowers g} ∧
      {g : Perm (Fin 5) | g.cycleType = {5}}.ncard = 24 ∧
      ∀ H : Subgroup (Perm (Fin 5)), OneEach 4 H →
        {g | g ∈ H ∧ g.cycleType = {5}}.ncard = 4) := by
  refine ⟨⟨?_, ?_, ncard_four, ncard_five⟩, ?_, ⟨?_, ?_⟩, ⟨oneEach_four, ?_⟩, ?_, ?_, ?_⟩
  · rw [oneEach_two, Set.ncard_singleton]
  · rw [oneEach_three, Set.ncard_singleton]
  · intro n H
    rw [oneEach_iff, Nat.card_fin]
  · refine ⟨⊤, ?_, fun H h => Subgroup.eq_top_of_card_eq H ?_⟩
    · simp only [Subgroup.card_top, Nat.card_perm, Nat.card_fin]; rfl
    · rw [show Nat.card H = 2 from h, Nat.card_perm, Nat.card_fin]; rfl
  · have : alternatingGroup (Fin 3) ∈ {H : Subgroup (Perm (Fin 3)) | OneEach 2 H} := by
      rw [oneEach_three]
      exact Set.mem_singleton _
    replace this : OneEach 2 (alternatingGroup (Fin 3)) := this
    exact ⟨_, (oneEach_iff.1 this).1.trans (Nat.card_fin 3), three_of_card⟩
  · intro H hc hn
    have : ∃ t ∈ H, t 3 = 3 ∧ t ≠ 1 := by
      by_contra hno
      push Not at hno
      exact hn (oneEach_iff.2 ⟨by rw [hc, Nat.card_fin], hno⟩)
    obtain ⟨t, ht, t3, t1⟩ := this
    have p : t ^ 4 = 1 := by
      have := pow_card_eq_one' (x := (⟨t, ht⟩ : H))
      rw [hc] at this
      exact congrArg Subtype.val this
    have key : ∀ t : Perm (Fin 4), t 3 = 3 → t ≠ 1 → t ^ 4 = 1 →
        ∃ x y, x ≠ y ∧ t = swap x y := by decide +kernel
    exact ⟨t, ht, key t t3 t1 p, t3⟩
  · ext H
    constructor
    · intro h
      obtain ⟨g, ⟨hg, g0⟩, -⟩ := h 0
      have h1 : g ≠ 1 := by
        rintro rfl
        exact absurd g0 (by decide)
      exact ⟨g, (five_cycle_iff g).2 ⟨five_pow h hg, h1⟩, five_gen h hg h1⟩
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨a, b⟩ := (five_cycle_iff g).1 hg
      exact oneEach_of_five a b
  · have : {g : Perm (Fin 5) | g.cycleType = {5}} =
        ((Finset.univ.filter fun g : Perm (Fin 5) => g ^ 5 = 1 ∧ g ≠ 1 : Finset _) :
          Set (Perm (Fin 5))) := by
      ext g
      rw [Set.mem_ofPred_eq, five_cycle_iff]
      simp
    rw [this, Set.ncard_coe_finset]
    decide +kernel
  · intro H h
    have e : {g | g ∈ H ∧ g.cycleType = {5}} = (H : Set (Perm (Fin 5))) \ {1} := by
      ext g
      rw [Set.mem_ofPred_eq, five_cycle_iff]
      exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, five_pow h k.1, k.2⟩⟩
    rw [e, Set.ncard_sdiff_singleton_of_mem H.one_mem, ← Nat.card_coe_set_eq]
    have := (oneEach_iff.1 h).1
    rw [Nat.card_fin] at this
    exact congrArg (· - 1) this

/-! ### Conjugation and names -/

/-- `…/name-after-conjugation`: for `k = (1 4)(2 3)` the conjugates by `(1 2 3)`, `(1 3)`, `(2 3)` send
the point `4` to `2`, `3`, `1`. They are `(2 4)(1 3)`, `(3 4)(1 2)` and `(1 4)(2 3)`. The reason holds
for permutations of every set: if `σ` fixes `x`, then `σkσ⁻¹` sends `x` to `σ(k(x))`. -/
theorem name_after_conjugation :
    (∀ k : Perm (Fin 4), k = c[0, 3] * c[1, 2] →
      ((c[0, 1, 2] * k * c[0, 1, 2]⁻¹ : Perm (Fin 4)) 3 = 1 ∧ (c[0, 2] * k * c[0, 2]⁻¹ : Perm (Fin 4)) 3 = 2 ∧
        (c[1, 2] * k * c[1, 2]⁻¹ : Perm (Fin 4)) 3 = 0) ∧
      (c[0, 1, 2] * k * c[0, 1, 2]⁻¹ = c[1, 3] * c[0, 2] ∧
        c[0, 2] * k * c[0, 2]⁻¹ = c[2, 3] * c[0, 1] ∧
        c[1, 2] * k * c[1, 2]⁻¹ = c[0, 3] * c[1, 2]) ∧
      k 3 = 0 ∧ (c[0, 1, 2] : Perm (Fin 4)) 3 = 3 ∧ (c[0, 2] : Perm (Fin 4)) 3 = 3 ∧
      (c[1, 2] : Perm (Fin 4)) 3 = 3) ∧
    ∀ (X : Type*) (x : X) (σ k : Perm X), σ x = x → (σ * k * σ⁻¹) x = σ (k x) := by
  refine ⟨by rintro _ rfl; decide, fun X x σ k h => ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.2 h.symm]

/-- The cycle `c = (1 2 3 4 5)`. -/
def c5 : Perm (Fin 5) := c[0, 1, 2, 3, 4]

/-- The powers of `c` add the same number to every point modulo `5`. -/
theorem c5_zpow (k : ℤ) : ∃ b : Fin 5, ∀ i, (c5 ^ k) i = i + b := by
  have one : ∀ i, c5 i = i + 1 := by decide
  have inv : ∀ i, c5⁻¹ i = i + 4 := by decide
  induction k using Int.induction_on with
  | zero => exact ⟨0, fun i => by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨1 + b, fun i => by rw [zpow_add_one, Perm.mul_apply, one, hb, add_assoc]⟩
  | pred n ih =>
    obtain ⟨b, hb⟩ := ih
    exact ⟨4 + b, fun i => by rw [zpow_sub_one, Perm.mul_apply, inv, hb, add_assoc]⟩

/-- `…/which-keep-the-cycle`: let `K` be the subgroup of the five powers of `c = (1 2 3 4 5)`. Then
`σKσ⁻¹ = K` holds for `(1 4)(2 3)` and `(1 2 4 3)` and fails for `(1 2)` and `(1 2 3)`. The steps of
the explanation: `σKσ⁻¹` is generated by `σcσ⁻¹`, for every `σ`; the four conjugates of `c` are the
cycles named there; each power of `c` adds one number to every point modulo `5`; the conjugate by
`(1 2)` adds `4` to the point `2` and `2` to the point `1`, and the conjugate by `(1 2 3)` adds `1` to
`2` and `3` to `3`. -/
theorem which_keep_the_cycle :
    ((Subgroup.zpowers c5).map (MulAut.conj c[0, 1]).toMonoidHom ≠ Subgroup.zpowers c5 ∧
      (Subgroup.zpowers c5).map (MulAut.conj (c[0, 3] * c[1, 2])).toMonoidHom =
        Subgroup.zpowers c5 ∧
      (Subgroup.zpowers c5).map (MulAut.conj c[0, 1, 3, 2]).toMonoidHom = Subgroup.zpowers c5 ∧
      (Subgroup.zpowers c5).map (MulAut.conj c[0, 1, 2]).toMonoidHom ≠ Subgroup.zpowers c5) ∧
    Nat.card (Subgroup.zpowers c5) = 5 ∧
    (∀ σ : Perm (Fin 5), (Subgroup.zpowers c5).map (MulAut.conj σ).toMonoidHom =
      Subgroup.zpowers (σ * c5 * σ⁻¹)) ∧
    (c[0, 1] * c5 * c[0, 1]⁻¹ = c[1, 0, 2, 3, 4] ∧
      c[0, 3] * c[1, 2] * c5 * (c[0, 3] * c[1, 2])⁻¹ = c[3, 2, 1, 0, 4] ∧
      c[3, 2, 1, 0, 4] = c5⁻¹ ∧
      c[0, 1, 3, 2] * c5 * c[0, 1, 3, 2]⁻¹ = c[1, 3, 0, 2, 4] ∧
      c[1, 3, 0, 2, 4] = c5 ^ 2 ∧
      c[0, 1, 2] * c5 * c[0, 1, 2]⁻¹ = c[1, 2, 0, 3, 4]) ∧
    (∀ g ∈ Subgroup.zpowers c5, ∃ b : Fin 5, ∀ i, g i = i + b) ∧
    ((c[1, 0, 2, 3, 4] : Perm (Fin 5)) 1 = 1 + 4 ∧ (c[1, 0, 2, 3, 4] : Perm (Fin 5)) 0 = 0 + 2 ∧
      (c[1, 2, 0, 3, 4] : Perm (Fin 5)) 1 = 1 + 1 ∧
      (c[1, 2, 0, 3, 4] : Perm (Fin 5)) 2 = 2 + 3) := by
  have m : ∀ σ : Perm (Fin 5), (Subgroup.zpowers c5).map (MulAut.conj σ).toMonoidHom =
      Subgroup.zpowers (σ * c5 * σ⁻¹) := fun σ => by
    rw [MonoidHom.map_zpowers]
    rfl
  have no : ∀ σ : Perm (Fin 5), σ * c5 * σ⁻¹ * c5 ≠ c5 * (σ * c5 * σ⁻¹) →
      (Subgroup.zpowers c5).map (MulAut.conj σ).toMonoidHom ≠ Subgroup.zpowers c5 := by
    intro σ h e
    rw [m] at e
    exact h (commute_of_mem_zpowers (e ▸ Subgroup.mem_zpowers _))
  refine ⟨⟨no _ (by decide), ?_, ?_, no _ (by decide)⟩, ?_, m, by decide, ?_, by decide⟩
  · rw [m, show c[0, 3] * c[1, 2] * c5 * (c[0, 3] * c[1, 2])⁻¹ = c5⁻¹ by decide,
      Subgroup.zpowers_inv]
  · rw [m, show c[0, 1, 3, 2] * c5 * c[0, 1, 3, 2]⁻¹ = c5 ^ 2 by decide]
    refine le_antisymm (Subgroup.zpowers_le.2 (Subgroup.npow_mem_zpowers _ _))
      (Subgroup.zpowers_le.2 ?_)
    have := Subgroup.npow_mem_zpowers (c5 ^ 2) 3
    rwa [show (c5 ^ 2) ^ 3 = c5 by decide] at this
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  · rintro _ ⟨k, rfl⟩
    exact c5_zpow k

/-! ### Permutations that are automorphisms -/

section
variable {G : Type*} [Group G]

/-- The permutations of the elements of `G` that leave the identity in its place. -/
def fixingOne (G : Type*) [Group G] : Set (Perm G) := {f | f 1 = 1}

/-- Those among them that are automorphisms, that is, that respect products. -/
def automorphisms (G : Type*) [Group G] : Set (Perm G) :=
  {f | f ∈ fixingOne G ∧ ∀ x y, f (x * y) = f x * f y}

theorem ncard_automorphisms : (automorphisms G).ncard = Nat.card (MulAut G) := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr
    { toFun := fun f => { f.1 with map_mul' := f.2.2 }
      invFun := fun φ => ⟨φ.toEquiv, map_one φ, map_mul φ⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem ncard_fixingOne [Finite G] : (fixingOne G).ncard = (Nat.card G - 1).factorial := by
  classical
  have e : Perm {x : G // x ≠ 1} ≃ fixingOne G :=
    (Perm.subtypeEquivSubtypePerm (fun x : G => x ≠ 1)).trans
      (Equiv.subtypeEquivRight fun f => by simp [fixingOne])
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_perm]
  congr 1
  have := Set.ncard_sdiff_singleton_of_mem (Set.mem_univ (1 : G))
  rw [Set.ncard_univ, ← Nat.card_coe_set_eq] at this
  rw [← this]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)

/-- If the numbers agree, every permutation that fixes the identity is an automorphism. -/
theorem all_of_ncard [Finite G] (h : (automorphisms G).ncard = (fixingOne G).ncard) :
    automorphisms G = fixingOne G :=
  Set.eq_of_subset_of_ncard_le (fun _ hf => hf.1) h.ge (Set.toFinite _)

end

/-- `…/permutations-that-respect-products`: in every cyclic group with `3`, `4`, `5` elements, `2`,
`2`, `4` of the permutations that fix the identity are automorphisms, and in every group of four
different elements `e, a, b, ab` with `a² = b² = e` and `ab = ba` there are `6`. The numbers of all
permutations that fix the identity are `2`, `6`, `24`, `6`, so in the first and in the last group each
of them is an automorphism. In a cyclic group an automorphism sends a generator to a generator and is
known from its value there, and for `3`, `4`, `5` elements there are `2`, `2`, `4` generators. -/
theorem permutations_that_respect_products :
    (∀ (G : Type*) [Group G] [IsCyclic G],
      (Nat.card G = 3 → (automorphisms G).ncard = 2 ∧ (fixingOne G).ncard = 2 ∧
        automorphisms G = fixingOne G ∧ {g : G | Subgroup.zpowers g = ⊤}.ncard = 2) ∧
      (Nat.card G = 4 → (automorphisms G).ncard = 2 ∧ (fixingOne G).ncard = 6 ∧
        {g : G | Subgroup.zpowers g = ⊤}.ncard = 2) ∧
      (Nat.card G = 5 → (automorphisms G).ncard = 4 ∧ (fixingOne G).ncard = 24 ∧
        {g : G | Subgroup.zpowers g = ⊤}.ncard = 4) ∧
      ∀ g : G, Subgroup.zpowers g = ⊤ → ∀ f ∈ automorphisms G, Subgroup.zpowers (f g) = ⊤ ∧
        ∀ f' ∈ automorphisms G, f g = f' g → f = f') ∧
    ∀ (G : Type*) [Group G] (a b : G), [1, a, b, a * b].Nodup → (∀ g : G, g ∈ [1, a, b, a * b]) →
      a ^ 2 = 1 → b ^ 2 = 1 → a * b = b * a →
      (automorphisms G).ncard = 6 ∧ (fixingOne G).ncard = 6 ∧ automorphisms G = fixingOne G := by
  constructor
  · intro G _ _
    have gens : ∀ [Finite G], {g : G | Subgroup.zpowers g = ⊤}.ncard = (Nat.card G).totient := by
      intro _
      classical
      have := Fintype.ofFinite G
      have := IsCyclic.card_orderOf_eq_totient (α := G) (dvd_refl (Fintype.card G))
      rw [Nat.card_eq_fintype_card, ← this, ← Set.ncard_coe_finset]
      congr 1
      ext g
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      rw [← Nat.card_zpowers, ← Nat.card_eq_fintype_card]
      exact ⟨fun h => by rw [h, Subgroup.card_top], Subgroup.eq_top_of_card_eq _⟩
    have fin : ∀ n, Nat.card G = n + 1 → Finite G := fun n h =>
      Nat.finite_of_card_ne_zero (by omega)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun g hg f hf => ?_⟩
    · have := fin _ h
      have h1 : (automorphisms G).ncard = 2 := by
        rw [ncard_automorphisms, IsCyclic.card_mulAut, h]; decide
      have h2 : (fixingOne G).ncard = 2 := by rw [ncard_fixingOne, h]; rfl
      exact ⟨h1, h2, all_of_ncard (h1.trans h2.symm), by rw [gens, h]; decide⟩
    · have := fin _ h
      exact ⟨by rw [ncard_automorphisms, IsCyclic.card_mulAut, h]; decide,
        by rw [ncard_fixingOne, h]; rfl, by rw [gens, h]; decide⟩
    · have := fin _ h
      exact ⟨by rw [ncard_automorphisms, IsCyclic.card_mulAut, h]; decide,
        by rw [ncard_fixingOne, h]; rfl, by rw [gens, h]; decide⟩
    · let φ : G →* G := { toFun := f, map_one' := hf.1, map_mul' := hf.2 }
      have gen : ∀ x, ∃ i : ℤ, g ^ i = x := fun x =>
        Subgroup.mem_zpowers_iff.1 (hg ▸ Subgroup.mem_top x)
      constructor
      · refine (Subgroup.eq_top_iff' _).2 fun x => ?_
        obtain ⟨i, hi⟩ := gen (f.symm x)
        refine ⟨i, ?_⟩
        change φ g ^ i = x
        rw [← map_zpow, hi]
        exact f.apply_symm_apply x
      · intro f' hf' e
        let ψ : G →* G := { toFun := f', map_one' := hf'.1, map_mul' := hf'.2 }
        refine Equiv.ext fun x => ?_
        obtain ⟨i, rfl⟩ := gen x
        change φ (g ^ i) = ψ (g ^ i)
        rw [map_zpow, map_zpow]
        exact congrArg (· ^ i) e
  · intro G _ a b nd all ha hb hab
    classical
    have card : Nat.card G = 4 := by
      rw [← Set.ncard_univ, show (Set.univ : Set G) = ([1, a, b, a * b].toFinset : Finset G) from
        (Set.eq_univ_of_forall fun g => List.mem_toFinset.2 (all g)).symm, Set.ncard_coe_finset]
      exact List.toFinset_card_of_nodup nd
    have sq : ∀ g : G, g ^ 2 = 1 := by
      intro g
      have := all g
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl
      · exact one_pow 2
      · exact ha
      · exact hb
      · rw [(show Commute a b from hab).mul_pow, ha, hb, one_mul]
    have a1 : a ≠ 1 := by
      rintro rfl
      simp at nd
    have : IsKleinFour G := ⟨card, by
      rcases (Nat.dvd_prime Nat.prime_two).1 (Monoid.exponent_dvd_of_forall_pow_eq_one sq) with h | h
      · have := Monoid.pow_exponent_eq_one a
        rw [h, pow_one] at this
        exact absurd this a1
      · exact h⟩
    have e : automorphisms G = fixingOne G := Set.Subset.antisymm (fun _ h => h.1) fun f hf =>
      ⟨hf, map_mul (IsKleinFour.mulEquiv' f hf IsKleinFour.exponent_two)⟩
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have h2 : (fixingOne G).ncard = 6 := by rw [ncard_fixingOne, card]; rfl
    exact ⟨e ▸ h2, h2, e⟩

/-! ### In a smaller group -/

/-- `K` is a normal subgroup of the group `G` of permutations, and contains, for each point `y`,
exactly one element that sends `x` to `y`. -/
def Setting {X : Type*} (x : X) (G K : Subgroup (Perm X)) : Prop :=
  K ≤ G ∧ (∀ σ ∈ G, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) ∧ OneEach x K

/-- The maps `z ↦ cz + b` of the integers modulo `5` with `c ≠ 0`. -/
def affine : Subgroup (Perm (ZMod 5)) where
  carrier := {g | ∃ c : ZMod 5, c ≠ 0 ∧ ∃ b, ∀ z, g z = c * z + b}
  one_mem' := ⟨1, by decide, 0, fun z => by simp⟩
  mul_mem' := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rintro g h ⟨c, hc, b, hg⟩ ⟨c', hc', b', hh⟩
    exact ⟨c * c', mul_ne_zero hc hc', c * b' + b, fun z => by
      rw [Perm.mul_apply, hh, hg]; ring⟩
  inv_mem' := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rintro g ⟨c, hc, b, hg⟩
    refine ⟨c⁻¹, inv_ne_zero hc, -(c⁻¹ * b), fun z => ?_⟩
    rw [Perm.inv_eq_iff_eq, hg]
    field_simp
    ring

/-- The translations `z ↦ z + b` of the integers modulo `5`. -/
def translations : Subgroup (Perm (ZMod 5)) where
  carrier := {g | ∃ b, ∀ z, g z = z + b}
  one_mem' := ⟨0, fun z => by simp⟩
  mul_mem' := by
    rintro g h ⟨b, hg⟩ ⟨b', hh⟩
    exact ⟨b' + b, fun z => by rw [Perm.mul_apply, hh, hg, add_assoc]⟩
  inv_mem' := by
    rintro g ⟨b, hg⟩
    exact ⟨-b, fun z => by rw [Perm.inv_eq_iff_eq, hg]; ring⟩

theorem affine_setting : Setting 0 affine translations := by
  refine ⟨?_, ?_, ?_⟩
  · rintro g ⟨b, hg⟩
    exact ⟨1, by decide, b, fun z => by rw [hg, one_mul]⟩
  · rintro σ ⟨c, hc, b, hs⟩ k ⟨d, hk⟩
    refine ⟨c * d, fun z => ?_⟩
    obtain ⟨w, rfl⟩ := σ.surjective z
    rw [Perm.mul_apply, Perm.mul_apply, show σ⁻¹ (σ w) = w by simp, hk, hs, hs]
    ring
  · intro y
    refine ⟨Equiv.addRight y, ⟨⟨y, fun z => rfl⟩, by simp⟩, ?_⟩
    rintro g ⟨⟨b, hg⟩, h0⟩
    rw [hg, zero_add] at h0
    subst h0
    exact Equiv.ext hg

/-- If every permutation of the elements of a finite group that fixes the identity is an automorphism,
the group has at most four elements. -/
theorem card_le_four {K : Type*} [Group K] [Finite K] (h : automorphisms K = fixingOne K) :
    Nat.card K ≤ 4 := by
  classical
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  by_contra hc
  have pick : ∀ s : Finset K, s.card ≤ 4 → ∃ d, d ∉ s := fun s hs => by
    by_contra hno
    push Not at hno
    have : s = Finset.univ := Finset.eq_univ_iff_forall.2 hno
    rw [this, Finset.card_univ] at hs
    exact hc hs
  obtain ⟨a, ha⟩ := pick {1} (by simp)
  obtain ⟨b, hb⟩ := pick {1, a, a⁻¹} (Finset.card_le_three.trans (by norm_num))
  obtain ⟨d, hd⟩ := pick {1, a, b, a * b} Finset.card_le_four
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb hd
  have ab1 : a * b ≠ 1 := fun e => hb.2.2 (eq_inv_of_mul_eq_one_right e)
  have aba : a * b ≠ a := fun e => hb.1 (mul_eq_left.1 e)
  have abb : a * b ≠ b := fun e => ha (mul_eq_right.1 e)
  have hf : swap (a * b) d ∈ automorphisms K := by
    rw [h]
    exact swap_apply_of_ne_of_ne ab1.symm (Ne.symm hd.1)
  have := hf.2 a b
  rw [swap_apply_left, swap_apply_of_ne_of_ne aba.symm (Ne.symm hd.2.1),
    swap_apply_of_ne_of_ne abb.symm (Ne.symm hd.2.2.1)] at this
  exact hd.2.2.2 this

/-- `…/in-a-smaller-group`: let `K` be a normal subgroup of a group `G` of permutations, with exactly
one element `k_y` for each point `y` that sends `x` to `y`. For `σ` in `G` with `σ(x) = x` the map
`k ↦ σkσ⁻¹` is an automorphism of `K`, and `σ k_y σ⁻¹ = k_σ(y)`. The other two statements can fail: in
the group of the maps `z ↦ cz + b` modulo `5` with `x = 0`, the translations form such a `K` with five
elements, and `4` of the `24` permutations of its elements that fix `e` are automorphisms. If `G`
consists of all permutations of a finite set, the other two hold as well. -/
theorem in_a_smaller_group :
    (∀ (X : Type*) (x : X) (G K : Subgroup (Perm X)), Setting x G K →
      ∀ σ ∈ G, σ x = x →
        (∃ φ : MulAut K, ∀ k : K, ((φ k : K) : Perm X) = σ * k * σ⁻¹) ∧
        ∀ k : X → Perm X, (∀ y, k y ∈ K ∧ k y x = y) → ∀ y, σ * k y * σ⁻¹ = k (σ y)) ∧
    (Setting 0 affine translations ∧ Nat.card translations = 5 ∧ ¬Nat.card translations ≤ 4 ∧
      (automorphisms translations).ncard = 4 ∧ (fixingOne translations).ncard = 24 ∧
      ¬∀ f ∈ fixingOne translations, f ∈ automorphisms translations) ∧
    ∀ (X : Type*) [Finite X] (x : X) (K : Subgroup (Perm X)), Setting x ⊤ K →
      (∀ f ∈ fixingOne K, f ∈ automorphisms K) ∧ Nat.card K ≤ 4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro X x G K ⟨hle, hn, h1⟩ σ hs hx
    constructor
    · refine ⟨{ toFun := fun k => ⟨σ * k * σ⁻¹, hn σ hs k k.2⟩
                invFun := fun k => ⟨σ⁻¹ * k * σ, by
                  simpa using hn σ⁻¹ (G.inv_mem hs) k k.2⟩
                left_inv := fun k => Subtype.ext (by simp [mul_assoc])
                right_inv := fun k => Subtype.ext (by simp [mul_assoc])
                map_mul' := fun k l => Subtype.ext (by simp [mul_assoc]) }, fun k => rfl⟩
    · intro k hk y
      refine h1.eq (hn σ hs _ (hk y).1) (hk _).1 ?_
      rw [(hk _).2, Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.2 hx.symm, (hk y).2]
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have c : Nat.card translations = 5 := by
      rw [Nat.card_congr affine_setting.2.2.equiv, Nat.card_zmod]
    have : Finite translations := Nat.finite_of_card_ne_zero (by omega)
    have : IsCyclic translations := isCyclic_of_prime_card c
    have h1 : (automorphisms translations).ncard = 4 := by
      rw [ncard_automorphisms, IsCyclic.card_mulAut, c]; decide
    have h2 : (fixingOne translations).ncard = 24 := by rw [ncard_fixingOne, c]; rfl
    refine ⟨affine_setting, c, by omega, h1, h2, fun h => ?_⟩
    have := Set.ncard_le_ncard h (Set.toFinite _)
    omega
  · rintro X _ x K ⟨-, hn, h1⟩
    have all : ∀ f ∈ fixingOne K, f ∈ automorphisms K := by
      intro f hf
      let σ : Perm X := (h1.equiv.symm.trans f).trans h1.equiv
      have hs : ∀ k : K, σ (k.1 x) = (f k).1 x := fun k => by
        change h1.equiv (f (h1.equiv.symm (h1.equiv k))) = _
        rw [Equiv.symm_apply_apply]
        rfl
      have hx : σ x = x := by
        have := hs 1
        rwa [show f 1 = 1 from hf] at this
      have conj : ∀ k : K, (f k).1 = σ * k.1 * σ⁻¹ := fun k => by
        refine h1.eq (f k).2 (hn σ (Subgroup.mem_top _) k k.2) ?_
        rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.2 hx.symm, hs]
      refine ⟨hf, fun k l => Subtype.ext ?_⟩
      rw [conj, Subgroup.coe_mul, Subgroup.coe_mul, conj, conj]
      simp [mul_assoc]
    exact ⟨all, card_le_four (Set.Subset.antisymm (fun _ h => h.1) all)⟩

/-! ### Complements of the alternating group -/

/-- The set `{e, t}` is a subgroup, and it is a complement of the subgroup `N`: every element is a
product `nh`, and only `e` lies in both. -/
def PairIsComplement {G : Type*} [Group G] (N : Subgroup G) (t : G) : Prop :=
  ∃ H : Subgroup G, (H : Set G) = {1, t} ∧ (N : Set G) * (H : Set G) = Set.univ ∧ N ⊓ H = ⊥

/-- For at least two points, `{e, t}` is a complement of the even permutations exactly when `t² = e`
and `t` is odd. -/
theorem pair_iff {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] (t : Perm α) :
    PairIsComplement (alternatingGroup α) t ↔ t ^ 2 = 1 ∧ sign t = -1 := by
  constructor
  · rintro ⟨H, hH, hp, hi⟩
    have ht : t ∈ H := by
      change t ∈ (H : Set (Perm α))
      rw [hH]
      exact Or.inr rfl
    constructor
    · have : t * t ∈ (H : Set (Perm α)) := H.mul_mem ht ht
      rw [hH] at this
      rcases this with h | h
      · rw [sq, h]
      · rw [show t = 1 from mul_eq_left.1 h, one_pow]
    · rcases Int.units_eq_one_or (sign t) with h | h
      · exfalso
        have t1 : t = 1 := by
          have : t ∈ alternatingGroup α ⊓ H := ⟨h, ht⟩
          rwa [hi, Subgroup.mem_bot] at this
        obtain ⟨x, y, hxy⟩ := exists_pair_ne α
        obtain ⟨n, hn, k, hk, e⟩ : swap x y ∈ (alternatingGroup α : Set (Perm α)) * (H : Set _) :=
          hp ▸ Set.mem_univ _
        rw [hH, t1] at hk
        have k1 : k = 1 := by simpa using hk
        have : sign (swap x y) = 1 := by
          rw [← e]
          change sign (n * k) = 1
          rw [k1, mul_one]
          exact hn
        rw [sign_swap hxy] at this
        exact absurd this (by decide)
      · exact h
  · rintro ⟨h, hs⟩
    have tt : t * t = 1 := by rw [← sq, h]
    refine ⟨{ carrier := {1, t}
              one_mem' := Or.inl rfl
              mul_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [tt]
              inv_mem' := by
                rintro a (rfl | rfl) <;> simp [inv_eq_of_mul_eq_one_left tt] }, rfl, ?_, ?_⟩
    · refine Set.eq_univ_of_forall fun g => ?_
      rcases Int.units_eq_one_or (sign g) with hg | hg
      · exact ⟨g, hg, 1, Or.inl rfl, mul_one g⟩
      · refine ⟨g * t, ?_, t, Or.inr rfl, by simp [mul_assoc, tt]⟩
        change sign (g * t) = 1
        rw [Perm.sign_mul, hg, hs]
        rfl
    · refine (Subgroup.eq_bot_iff_forall _).2 ?_
      rintro x ⟨hx, rfl | rfl⟩
      · rfl
      · have hx : sign x = 1 := hx
        rw [hs] at hx
        exact absurd hx (by decide)

/-- `…/complements-of-a-six`: the set `{e, t}` is a complement of `A_6` in `S_6` for `t = (1 2)` and
`t = (1 2)(3 4)(5 6)`, and not for `(1 2)(3 4)`, `(1 2 3 4)`, `(1 2 3)(4 5)`. The reasons: for every
`n ≥ 2` it is a complement of `A_n` exactly when `t² = e` and `t` is odd; `(1 2)(3 4)` is even, and
the last two are odd but `{e, t}` is not a subgroup. -/
theorem complements_of_a_six :
    (PairIsComplement (alternatingGroup (Fin 6)) c[0, 1] ∧
      ¬PairIsComplement (alternatingGroup (Fin 6)) (c[0, 1] * c[2, 3]) ∧
      PairIsComplement (alternatingGroup (Fin 6)) (c[0, 1] * c[2, 3] * c[4, 5]) ∧
      ¬PairIsComplement (alternatingGroup (Fin 6)) c[0, 1, 2, 3] ∧
      ¬PairIsComplement (alternatingGroup (Fin 6)) (c[0, 1, 2] * c[3, 4])) ∧
    (∀ n, 2 ≤ n → ∀ t : Perm (Fin n), PairIsComplement (alternatingGroup (Fin n)) t ↔
      t ^ 2 = 1 ∧ sign t = -1) ∧
    sign (c[0, 1] * c[2, 3] : Perm (Fin 6)) = 1 ∧
    (sign (c[0, 1, 2, 3] : Perm (Fin 6)) = -1 ∧
      ¬∃ H : Subgroup (Perm (Fin 6)), (H : Set (Perm (Fin 6))) = {1, c[0, 1, 2, 3]}) ∧
    sign (c[0, 1, 2] * c[3, 4] : Perm (Fin 6)) = -1 ∧
      ¬∃ H : Subgroup (Perm (Fin 6)), (H : Set (Perm (Fin 6))) = {1, c[0, 1, 2] * c[3, 4]} := by
  have no : ∀ t : Perm (Fin 6), t * t ≠ 1 → t * t ≠ t →
      ¬∃ H : Subgroup (Perm (Fin 6)), (H : Set (Perm (Fin 6))) = {1, t} := by
    rintro t h1 h2 ⟨H, hH⟩
    have ht : t ∈ (H : Set (Perm (Fin 6))) := hH ▸ Or.inr rfl
    have : t * t ∈ (H : Set (Perm (Fin 6))) := H.mul_mem ht ht
    rw [hH] at this
    exact this.elim h1 h2
  refine ⟨?_, fun n hn t => ?_, by decide, ⟨by decide, no _ (by decide) (by decide)⟩, by decide,
    no _ (by decide) (by decide)⟩
  · simp only [pair_iff]
    decide
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    exact pair_iff t

end Arche.Drills.Items.WhichN
