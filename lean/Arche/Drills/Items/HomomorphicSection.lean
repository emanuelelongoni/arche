import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Certificates for the fixed drills of `dev.grp.products.complement.homomorphic-section`. The
letters `1, 2, 3` of `S₃` are `0, 1, 2`. -/

set_option autoImplicit false

namespace Arche.Drills.Items.HomomorphicSection

/-! ### Complements and the order test -/

/-- `H` has exactly one element in each coset of `N`. For a normal subgroup `N` this says that the
subgroup `H` is a complement of `N`. -/
@[to_additive AddOneInEachCoset /-- `H` has exactly one element in each coset of `N`. For a normal subgroup `N` this
says that the subgroup `H` is a complement of `N`. -/]
def OneInEachCoset {G : Type*} [Group G] (H N : Subgroup G) : Prop :=
  ∀ x : G ⧸ N, ∃! h : G, h ∈ H ∧ (h : G ⧸ N) = x

/-- Some coset of `N` contains no element of the order that the coset has in `G/N`. -/
@[to_additive AddFailsOrderTest /-- Some coset of `N` contains no element of the order that the coset has in
`G/N`. -/]
def FailsOrderTest {G : Type*} [Group G] (N : Subgroup G) [N.Normal] : Prop :=
  ∃ x : G ⧸ N, ∀ g : G, (g : G ⧸ N) = x → orderOf g ≠ orderOf x

/-- If `N` has a complement, then every coset contains an element of its own order. -/
@[to_additive add_not_fails_of_complement /-- If `N` has a complement, then every coset contains an element of its own
order. -/]
theorem not_fails_of_complement {G : Type*} [Group G] {H N : Subgroup G} [N.Normal]
    (hH : OneInEachCoset H N) : ¬ FailsOrderTest N := by
  rintro ⟨x, hx⟩
  obtain ⟨h, ⟨hh, e⟩, -⟩ := hH x
  refine hx h e ?_
  have inj : Function.Injective ((QuotientGroup.mk' N).comp H.subtype) := by
    intro a b hab
    exact Subtype.ext ((hH (a : G ⧸ N)).unique ⟨a.2, rfl⟩ ⟨b.2, hab.symm⟩)
  have := orderOf_injective _ inj ⟨h, hh⟩
  rw [← e, ← Subgroup.orderOf_mk h hh, ← this]
  rfl

/-- If the coset of `g` generates `G/N` and has finite order `m`, then `g` generates a complement
exactly when `m g = 0`. -/
theorem zmultiples_complement_iff {G : Type*} [AddCommGroup G] {N : AddSubgroup G} {g : G} {m : ℕ}
    (gen : ∀ x : G ⧸ N, x ∈ AddSubgroup.zmultiples (g : G ⧸ N))
    (hm : addOrderOf (g : G ⧸ N) = m) :
    AddOneInEachCoset (AddSubgroup.zmultiples g) N ↔ m • g = 0 := by
  constructor
  · intro h
    refine (h 0).unique ⟨AddSubgroup.nsmul_mem_zmultiples g m, ?_⟩
      ⟨AddSubgroup.zero_mem _, QuotientAddGroup.mk_zero N⟩
    rw [QuotientAddGroup.mk_nsmul, ← hm, addOrderOf_nsmul_eq_zero]
  · intro h x
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (gen x)
    refine ⟨k • g, ⟨AddSubgroup.zsmul_mem_zmultiples g k, by rw [QuotientAddGroup.mk_zsmul, hk]⟩, ?_⟩
    rintro y ⟨hy, e⟩
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    have : (j - k) • (g : G ⧸ N) = 0 := by
      rw [sub_smul, ← QuotientAddGroup.mk_zsmul, e, hk, sub_self]
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hm] at this
    obtain ⟨c, hc⟩ := this
    rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_zsmul, natCast_zsmul, h, zsmul_zero]

/-- The order of a coset, read off from multiples of a representative. -/
theorem order_coset {G : Type*} [AddCommGroup G] (N : AddSubgroup G) (g : G) (n : ℕ) (hn : 0 < n)
    (h : n • g ∈ N) (h' : ∀ m < n, 0 < m → m • g ∉ N) : addOrderOf (g : G ⧸ N) = n := by
  rw [addOrderOf_eq_iff hn]
  refine ⟨?_, fun m hm h0 => ?_⟩
  · rw [← QuotientAddGroup.mk_nsmul]; exact (QuotientAddGroup.eq_zero_iff _).2 h
  · rw [← QuotientAddGroup.mk_nsmul, Ne, QuotientAddGroup.eq_zero_iff]; exact h' m hm h0

/-! ### Count the choices -/

/-- The subgroup `{0, 3}` of `ℤ/6`. -/
def N6 : AddSubgroup (ZMod 6) where
  carrier := {x | x = 0 ∨ x = 3}
  zero_mem' := by decide
  add_mem' {a b} := by revert a b; decide
  neg_mem' {a} := by revert a; decide

instance : DecidablePred (· ∈ N6) := fun x => inferInstanceAs (Decidable (x = 0 ∨ x = 3))

/-- A map from the quotient is additive exactly when it is so on representatives. -/
theorem additive_iff (s : ZMod 6 ⧸ N6 → ZMod 6) : (∀ x y, s (x + y) = s x + s y) ↔
    ∀ a b : ZMod 6, s ((a + b : ZMod 6) : ZMod 6 ⧸ N6) = s (a : ZMod 6 ⧸ N6) + s (b : ZMod 6 ⧸ N6) := by
  constructor
  · exact fun h a b => h a b
  · rintro h ⟨a⟩ ⟨b⟩
    exact h a b

/-- The value on `a` of the map that takes the values `p.1`, `p.2.1`, `p.2.2` on the cosets of
`0`, `1`, `2`. -/
def value (p : ZMod 6 × ZMod 6 × ZMod 6) (a : ZMod 6) : ZMod 6 :=
  if a ∈ N6 then p.1 else if -1 + a ∈ N6 then p.2.1 else p.2.2

/-- The map on the quotient with these three values. -/
def ofTriple (p : ZMod 6 × ZMod 6 × ZMod 6) (x : ZMod 6 ⧸ N6) : ZMod 6 :=
  Quotient.liftOn' x (value p) fun a b h => by
    rw [QuotientAddGroup.leftRel_apply] at h
    have : ∀ a b : ZMod 6, -a + b ∈ N6 →
        (a ∈ N6 ↔ b ∈ N6) ∧ (-1 + a ∈ N6 ↔ -1 + b ∈ N6) := by decide +kernel
    simp only [value, (this a b h).1, (this a b h).2]

/-- The three values of a map on the quotient. -/
def triple (s : ZMod 6 ⧸ N6 → ZMod 6) : ZMod 6 × ZMod 6 × ZMod 6 :=
  (s ((0 : ZMod 6) : ZMod 6 ⧸ N6), s ((1 : ZMod 6) : ZMod 6 ⧸ N6),
    s ((2 : ZMod 6) : ZMod 6 ⧸ N6))

theorem value_triple (s : ZMod 6 ⧸ N6 → ZMod 6) (a : ZMod 6) :
    s (a : ZMod 6 ⧸ N6) = value (triple s) a := by
  have : ∀ a : ZMod 6, a ∉ N6 → -1 + a ∉ N6 → -2 + a ∈ N6 := by decide +kernel
  unfold value
  split_ifs with h1 h2
  · exact congrArg s (QuotientAddGroup.eq.2 (by simpa using h1)).symm
  · exact congrArg s (QuotientAddGroup.eq.2 h2).symm
  · exact congrArg s (QuotientAddGroup.eq.2 (this a h1 h2)).symm

/-- Each of the three values lies in its coset. -/
def Good (p : ZMod 6 × ZMod 6 × ZMod 6) : Prop :=
  -p.1 + 0 ∈ N6 ∧ -p.2.1 + 1 ∈ N6 ∧ -p.2.2 + 2 ∈ N6

instance : DecidablePred Good := fun _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem section_iff (s : ZMod 6 ⧸ N6 → ZMod 6) :
    (∀ x, (s x : ZMod 6 ⧸ N6) = x) ↔ Good (triple s) := by
  constructor
  · exact fun h => ⟨QuotientAddGroup.eq.1 (h _), QuotientAddGroup.eq.1 (h _),
      QuotientAddGroup.eq.1 (h _)⟩
  · rintro h ⟨a⟩
    have key : ∀ p, Good p → ∀ a, -value p a + a ∈ N6 := by decide +kernel
    refine Eq.trans (congrArg _ (value_triple s a)) (QuotientAddGroup.eq.2 (key _ h a))

/-- To count sections with a property, count the triples of their values. -/
theorem card_sections (P : (ZMod 6 ⧸ N6 → ZMod 6) → Prop)
    (Q : ZMod 6 × ZMod 6 × ZMod 6 → Prop) (h : ∀ s, P s ↔ Q (triple s)) :
    Nat.card {s : ZMod 6 ⧸ N6 → ZMod 6 // (∀ x, (s x : ZMod 6 ⧸ N6) = x) ∧ P s} =
      Nat.card {p // Good p ∧ Q p} := by
  have t : ∀ p, triple (ofTriple p) = p := by
    have : ∀ p, (value p 0, value p 1, value p 2) = p := by decide +kernel
    exact this
  refine Nat.card_congr
    { toFun := fun s => ⟨triple s.1, (section_iff _).1 s.2.1, (h _).1 s.2.2⟩
      invFun := fun p => ⟨ofTriple p.1, (section_iff _).2 ((t p.1).symm ▸ p.2.1),
        (h _).2 ((t p.1).symm ▸ p.2.2)⟩
      left_inv := fun s => Subtype.ext (funext ?_)
      right_inv := fun p => Subtype.ext (t p.1) }
  rintro ⟨a⟩
  exact (value_triple s.1 a).symm

/-- `dev.grp.products.complement.homomorphic-section/count-the-choices`: among the maps from the
quotient of `ℤ/6` by `{0, 3}` that choose an element of each coset, there are eight in all, four
that choose `0` in `N`, and one homomorphism, which chooses `0, 4, 2`. -/
theorem count_the_choices :
    Nat.card {s : ZMod 6 ⧸ N6 → ZMod 6 // ∀ x, (s x : ZMod 6 ⧸ N6) = x} = 8 ∧
    Nat.card {s : ZMod 6 ⧸ N6 → ZMod 6 // (∀ x, (s x : ZMod 6 ⧸ N6) = x) ∧ s 0 = 0} = 4 ∧
    Nat.card {s : ZMod 6 ⧸ N6 → ZMod 6 // (∀ x, (s x : ZMod 6 ⧸ N6) = x) ∧
      ∀ x y, s (x + y) = s x + s y} = 1 ∧
    ∀ s : ZMod 6 ⧸ N6 → ZMod 6, (∀ x, (s x : ZMod 6 ⧸ N6) = x) →
      ((∀ x y, s (x + y) = s x + s y) ↔
        s 0 = 0 ∧ s ((1 : ZMod 6) : ZMod 6 ⧸ N6) = 4 ∧ s ((2 : ZMod 6) : ZMod 6 ⧸ N6) = 2) := by
  have add : ∀ s : ZMod 6 ⧸ N6 → ZMod 6, (∀ x y, s (x + y) = s x + s y) ↔
      ∀ a b, value (triple s) (a + b) = value (triple s) a + value (triple s) b := fun s => by
    simp only [additive_iff, value_triple]
  refine ⟨?_, ?_, ?_, fun s hs => ?_⟩
  · have := card_sections (fun _ => True) (fun _ => True) fun _ => Iff.rfl
    simp only [and_true] at this
    rw [this, Nat.card_eq_fintype_card]
    decide +kernel
  · rw [card_sections (fun s => s 0 = 0) (fun p => p.1 = 0) fun _ => Iff.rfl,
      Nat.card_eq_fintype_card]
    decide +kernel
  · rw [card_sections _
      (fun p => ∀ a b, value p (a + b) = value p a + value p b) add, Nat.card_eq_fintype_card]
    decide +kernel
  · have key : ∀ p, Good p → ((∀ a b, value p (a + b) = value p a + value p b) ↔
        p.1 = 0 ∧ p.2.1 = 4 ∧ p.2.2 = 2) := by decide +kernel
    exact (add s).trans (key _ ((section_iff s).1 hs))

/-! ### Choose the lift -/

/-- In `ℤ/n` the coset of `1` generates each quotient, and so does each element of that coset. -/
theorem gen_one {n : ℕ} [NeZero n] (N : AddSubgroup (ZMod n)) (g : ZMod n)
    (hg : (g : ZMod n ⧸ N) = ((1 : ZMod n) : ZMod n ⧸ N)) (x : ZMod n ⧸ N) :
    x ∈ AddSubgroup.zmultiples (g : ZMod n ⧸ N) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine AddSubgroup.mem_zmultiples_iff.2 ⟨(a.val : ℤ), ?_⟩
  rw [hg, ← QuotientAddGroup.mk_zsmul]
  congr 1
  simp

/-- The finite check behind each row. -/
theorem row {n m : ℕ} [NeZero n] (N : AddSubgroup (ZMod n)) (r : ZMod n) (hm : 0 < m)
    (h : m • (1 : ZMod n) ∈ N) (h' : ∀ k < m, 0 < k → k • (1 : ZMod n) ∉ N)
    (key : ∀ g : ZMod n, -g + 1 ∈ N → (m • g = 0 ↔ g = r)) (hr : -r + 1 ∈ N) :
    addOrderOf ((1 : ZMod n) : ZMod n ⧸ N) = m ∧
    (∀ x : ZMod n ⧸ N, x ∈ AddSubgroup.zmultiples ((1 : ZMod n) : ZMod n ⧸ N)) ∧
    ∀ g : ZMod n, ((g : ZMod n ⧸ N) = ((1 : ZMod n) : ZMod n ⧸ N) ∧
      AddOneInEachCoset (AddSubgroup.zmultiples g) N) ↔ g = r := by
  have o := order_coset N 1 m hm h h'
  refine ⟨o, gen_one N 1 rfl, fun g => ⟨fun ⟨hg, c⟩ => ?_, ?_⟩⟩
  · exact (key g (QuotientAddGroup.eq.1 hg)).1
      ((zmultiples_complement_iff (gen_one N g hg) (hg ▸ o)).1 c)
  · rintro rfl
    have hg := QuotientAddGroup.eq.2 hr
    exact ⟨hg, (zmultiples_complement_iff (gen_one N g hg) (hg ▸ o)).2 ((key g hr).2 rfl)⟩

/-- The subgroup `{0, 5, 10, 15}` of `ℤ/20`. -/
def N20 : AddSubgroup (ZMod 20) where
  carrier := {x | x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15}
  zero_mem' := by decide
  add_mem' {a b} := by revert a b; decide
  neg_mem' {a} := by revert a; decide

instance : DecidablePred (· ∈ N20) := fun x =>
  inferInstanceAs (Decidable (x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 15))

/-- The subgroup `{0, 5, 10}` of `ℤ/15`. -/
def N15 : AddSubgroup (ZMod 15) where
  carrier := {x | x = 0 ∨ x = 5 ∨ x = 10}
  zero_mem' := by decide
  add_mem' {a b} := by revert a b; decide
  neg_mem' {a} := by revert a; decide

instance : DecidablePred (· ∈ N15) := fun x =>
  inferInstanceAs (Decidable (x = 0 ∨ x = 5 ∨ x = 10))

/-- The subgroup `{0, 7}` of `ℤ/14`. -/
def N14 : AddSubgroup (ZMod 14) where
  carrier := {x | x = 0 ∨ x = 7}
  zero_mem' := by decide
  add_mem' {a b} := by revert a b; decide
  neg_mem' {a} := by revert a; decide

instance : DecidablePred (· ∈ N14) := fun x => inferInstanceAs (Decidable (x = 0 ∨ x = 7))

/-- `dev.grp.products.complement.homomorphic-section/choose-the-lift`: in each row `1 + N` generates
`G/N`, which is cyclic of order `5`, `5`, `7`, and exactly one element of `1 + N` generates a
complement of `N`: `16`, `6`, `8`. For every abelian `G` with `G/N` cyclic of order `m`, generated
by the coset of `g`, the element `g` generates a complement exactly when `m g = 0`. The multiples
in the explanation are listed. -/
theorem choose_the_lift :
    (addOrderOf ((1 : ZMod 20) : ZMod 20 ⧸ N20) = 5 ∧
      (∀ x : ZMod 20 ⧸ N20, x ∈ AddSubgroup.zmultiples ((1 : ZMod 20) : ZMod 20 ⧸ N20)) ∧
      ∀ g : ZMod 20, ((g : ZMod 20 ⧸ N20) = ((1 : ZMod 20) : ZMod 20 ⧸ N20) ∧
        AddOneInEachCoset (AddSubgroup.zmultiples g) N20) ↔ g = 16) ∧
    (addOrderOf ((1 : ZMod 15) : ZMod 15 ⧸ N15) = 5 ∧
      (∀ x : ZMod 15 ⧸ N15, x ∈ AddSubgroup.zmultiples ((1 : ZMod 15) : ZMod 15 ⧸ N15)) ∧
      ∀ g : ZMod 15, ((g : ZMod 15 ⧸ N15) = ((1 : ZMod 15) : ZMod 15 ⧸ N15) ∧
        AddOneInEachCoset (AddSubgroup.zmultiples g) N15) ↔ g = 6) ∧
    (addOrderOf ((1 : ZMod 14) : ZMod 14 ⧸ N14) = 7 ∧
      (∀ x : ZMod 14 ⧸ N14, x ∈ AddSubgroup.zmultiples ((1 : ZMod 14) : ZMod 14 ⧸ N14)) ∧
      ∀ g : ZMod 14, ((g : ZMod 14 ⧸ N14) = ((1 : ZMod 14) : ZMod 14 ⧸ N14) ∧
        AddOneInEachCoset (AddSubgroup.zmultiples g) N14) ↔ g = 8) ∧
    (∀ (G : Type*) [AddCommGroup G] (N : AddSubgroup G) (g : G) (m : ℕ),
      (∀ x : G ⧸ N, x ∈ AddSubgroup.zmultiples (g : G ⧸ N)) → addOrderOf (g : G ⧸ N) = m →
      (AddOneInEachCoset (AddSubgroup.zmultiples g) N ↔ m • g = 0)) ∧
    ([1, 6, 11, 16].map (fun g : ZMod 20 => 5 • g) = [5, 10, 15, 0] ∧
      [1, 6, 11].map (fun g : ZMod 15 => 5 • g) = [5, 0, 10] ∧
      [1, 8].map (fun g : ZMod 14 => 7 • g) = [7, 0]) := by
  refine ⟨row N20 16 ?_ ?_ ?_ ?_ ?_, row N15 6 ?_ ?_ ?_ ?_ ?_, row N14 8 ?_ ?_ ?_ ?_ ?_,
    fun G _ N g m gen hm => zmultiples_complement_iff gen hm, ?_⟩ <;> decide +kernel

/-! ### Which fail the test -/

/-- The subgroup `{0, 3, 6}` of `ℤ/9`. -/
def N9 : AddSubgroup (ZMod 9) where
  carrier := {x | x = 0 ∨ x = 3 ∨ x = 6}
  zero_mem' := by decide
  add_mem' {a b} := by revert a b; decide
  neg_mem' {a} := by revert a; decide

instance : DecidablePred (· ∈ N9) := fun x => inferInstanceAs (Decidable (x = 0 ∨ x = 3 ∨ x = 6))

/-- The subgroup `{(0, 0), (0, 2)}` of `ℤ/2 × ℤ/4`. -/
def N24 : AddSubgroup (ZMod 2 × ZMod 4) where
  carrier := {x | x = (0, 0) ∨ x = (0, 2)}
  zero_mem' := by decide
  add_mem' {a b} := by revert a b; decide
  neg_mem' {a} := by revert a; decide

instance : DecidablePred (· ∈ N24) := fun x =>
  inferInstanceAs (Decidable (x = (0, 0) ∨ x = (0, 2)))

/-- The subgroup `{0, 2, 4}` of `ℤ/6`. -/
def H6 : AddSubgroup (ZMod 6) where
  carrier := {x | x = 0 ∨ x = 2 ∨ x = 4}
  zero_mem' := by decide
  add_mem' {a b} := by revert a b; decide
  neg_mem' {a} := by revert a; decide

instance : DecidablePred (· ∈ H6) := fun x => inferInstanceAs (Decidable (x = 0 ∨ x = 2 ∨ x = 4))

/-- The subgroup `{e, (1 2)}` of `S₃`. -/
def T3 : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {x | x = 1 ∨ x = Equiv.swap 0 1}
  one_mem' := by decide
  mul_mem' {a b} := by revert a b; decide
  inv_mem' {a} := by revert a; decide

instance : DecidablePred (· ∈ T3) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = Equiv.swap 0 1))

theorem H6_complement : AddOneInEachCoset H6 N6 := by
  rintro ⟨a⟩
  have : ∀ a : ZMod 6, ∃ h, (h ∈ H6 ∧ -h + a ∈ N6) ∧ ∀ y, (y ∈ H6 ∧ -y + a ∈ N6) → y = h := by
    decide +kernel
  obtain ⟨h, ⟨h1, h2⟩, u⟩ := this a
  exact ⟨h, ⟨h1, QuotientAddGroup.eq.2 h2⟩, fun y hy => u y ⟨hy.1, QuotientAddGroup.eq.1 hy.2⟩⟩

theorem T3_complement : OneInEachCoset T3 (alternatingGroup (Fin 3)) := by
  rintro ⟨a⟩
  have : ∀ a : Equiv.Perm (Fin 3), ∃ h, (h ∈ T3 ∧ h⁻¹ * a ∈ alternatingGroup (Fin 3)) ∧
      ∀ y, (y ∈ T3 ∧ y⁻¹ * a ∈ alternatingGroup (Fin 3)) → y = h := by
    simp only [Equiv.Perm.mem_alternatingGroup]
    decide +kernel
  obtain ⟨h, ⟨h1, h2⟩, u⟩ := this a
  exact ⟨h, ⟨h1, QuotientGroup.eq.2 h2⟩, fun y hy => u y ⟨hy.1, QuotientGroup.eq.1 hy.2⟩⟩

/-- `dev.grp.products.complement.homomorphic-section/which-fail-the-test`: a normal subgroup with a
complement passes the order test. The test finds a bad coset in `ℤ/9`, in `ℤ/2 × ℤ/4` and in `ℤ`,
with the orders that the explanation names; it finds none in `ℤ/6` and in `S₃`, where `{0, 2, 4}`
and `{e, (1 2)}` are complements. -/
theorem which_fail_the_test :
    ((∀ (G : Type*) [AddGroup G] (H N : AddSubgroup G) [N.Normal],
        AddOneInEachCoset H N → ¬ AddFailsOrderTest N) ∧
      ∀ (G : Type*) [Group G] (H N : Subgroup G) [N.Normal],
        OneInEachCoset H N → ¬ FailsOrderTest N) ∧
    (AddFailsOrderTest N9 ∧ addOrderOf ((1 : ZMod 9) : ZMod 9 ⧸ N9) = 3 ∧
      ∀ g : ZMod 9, ((g : ZMod 9 ⧸ N9) = ((1 : ZMod 9) : ZMod 9 ⧸ N9) ↔ g = 1 ∨ g = 4 ∨ g = 7) ∧
        ((g : ZMod 9 ⧸ N9) = ((1 : ZMod 9) : ZMod 9 ⧸ N9) → addOrderOf g = 9)) ∧
    (AddFailsOrderTest N24 ∧
      addOrderOf (((0, 1) : ZMod 2 × ZMod 4) : (ZMod 2 × ZMod 4) ⧸ N24) = 2 ∧
      ∀ g : ZMod 2 × ZMod 4,
        ((g : (ZMod 2 × ZMod 4) ⧸ N24) = (((0, 1) : ZMod 2 × ZMod 4) : (ZMod 2 × ZMod 4) ⧸ N24) ↔
          g = (0, 1) ∨ g = (0, 3)) ∧
        ((g : (ZMod 2 × ZMod 4) ⧸ N24) = (((0, 1) : ZMod 2 × ZMod 4) : (ZMod 2 × ZMod 4) ⧸ N24) →
          addOrderOf g = 4)) ∧
    (¬ AddFailsOrderTest N6 ∧ AddOneInEachCoset H6 N6 ∧
      ((4 : ZMod 6) : ZMod 6 ⧸ N6) = ((1 : ZMod 6) : ZMod 6 ⧸ N6) ∧ addOrderOf (4 : ZMod 6) = 3) ∧
    (¬ FailsOrderTest (alternatingGroup (Fin 3)) ∧
      OneInEachCoset T3 (alternatingGroup (Fin 3))) ∧
    (AddFailsOrderTest (AddSubgroup.zmultiples (5 : ℤ)) ∧
      addOrderOf ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ)) = 5 ∧
      ∀ g : ℤ, (g : ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ)) =
        ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ)) → addOrderOf g = 0) := by
  have o9 : addOrderOf ((1 : ZMod 9) : ZMod 9 ⧸ N9) = 3 :=
    order_coset _ _ 3 (by decide) (by decide +kernel) (by decide +kernel)
  have m9 : ∀ g : ZMod 9, -g + 1 ∈ N9 ↔ g = 1 ∨ g = 4 ∨ g = 7 := by decide +kernel
  have e9 : ∀ g : ZMod 9, (g : ZMod 9 ⧸ N9) = ((1 : ZMod 9) : ZMod 9 ⧸ N9) → addOrderOf g = 9 := by
    intro g hg
    rw [QuotientAddGroup.eq] at hg
    rw [addOrderOf_eq_iff (by decide)]
    revert g
    decide +kernel
  have o24 : addOrderOf (((0, 1) : ZMod 2 × ZMod 4) : (ZMod 2 × ZMod 4) ⧸ N24) = 2 :=
    order_coset _ _ 2 (by decide) (by decide +kernel) (by decide +kernel)
  have m24 : ∀ g : ZMod 2 × ZMod 4, -g + (0, 1) ∈ N24 ↔ g = (0, 1) ∨ g = (0, 3) := by
    decide +kernel
  have e24 : ∀ g : ZMod 2 × ZMod 4, (g : (ZMod 2 × ZMod 4) ⧸ N24) =
      (((0, 1) : ZMod 2 × ZMod 4) : (ZMod 2 × ZMod 4) ⧸ N24) → addOrderOf g = 4 := by
    intro g hg
    rw [QuotientAddGroup.eq] at hg
    rw [addOrderOf_eq_iff (by decide)]
    revert g
    decide +kernel
  have oZ : addOrderOf ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ)) = 5 := by
    refine order_coset _ _ 5 (by decide) ?_ ?_
    · rw [Int.mem_zmultiples_iff]; decide
    · intro m hm h0
      rw [Int.mem_zmultiples_iff, nsmul_one]
      omega
  have eZ : ∀ g : ℤ, (g : ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ)) =
      ((1 : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (5 : ℤ)) → addOrderOf g = 0 := by
    intro g hg
    rw [QuotientAddGroup.eq, Int.mem_zmultiples_iff] at hg
    rw [addOrderOf_eq_zero_iff']
    intro n hn
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by omega) (by omega)
  refine ⟨⟨fun G _ H N _ h => add_not_fails_of_complement h,
      fun G _ H N _ h => not_fails_of_complement h⟩,
    ⟨⟨_, fun g hg => by rw [e9 g hg, o9]; decide⟩, o9, fun g => ⟨?_, e9 g⟩⟩,
    ⟨⟨_, fun g hg => by rw [e24 g hg, o24]; decide⟩, o24, fun g => ⟨?_, e24 g⟩⟩,
    ⟨add_not_fails_of_complement H6_complement, H6_complement, ?_, ?_⟩,
    ⟨not_fails_of_complement T3_complement, T3_complement⟩,
    ⟨⟨_, fun g hg => by rw [eZ g hg, oZ]; decide⟩, oZ, eZ⟩⟩
  · rw [QuotientAddGroup.eq]; exact m9 g
  · rw [QuotientAddGroup.eq]; exact m24 g
  · rw [QuotientAddGroup.eq]; decide +kernel
  · rw [addOrderOf_eq_iff (by decide)]; decide +kernel

end Arche.Drills.Items.HomomorphicSection
