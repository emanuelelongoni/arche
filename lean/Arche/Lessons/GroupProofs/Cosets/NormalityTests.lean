import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Testing normality on generators

Two proofs of the test for normality on generators. The first uses the subgroup of the elements that
normalise `N`, the second works letter by letter through words. The group is arbitrary. The one-sided
tests and the example that shows that they need a hypothesis are attached to the first proof.
-/

namespace Arche.Lessons.GroupProofs.Cosets.NormalityTests

open Subgroup

variable {G : Type*} [Group G]

/-- An element of `⟨S⟩` is a product of elements of `S` and inverses of elements of `S`. -/
theorem word_of_mem_closure {S : Set G} {x : G} (hx : x ∈ closure S) :
    ∃ l : List G, (∀ y ∈ l, y ∈ S ∨ y⁻¹ ∈ S) ∧ l.prod = x := by
  rw [← mem_toSubmonoid, closure_toSubmonoid] at hx
  exact Submonoid.exists_list_of_mem_closure hx

/-- The conjugate subgroup `g N g⁻¹`. -/
def conjugate (g : G) (N : Subgroup G) : Subgroup G := N.map (MulAut.conj g).toMonoidHom

theorem mem_conjugate {g x : G} {N : Subgroup G} : x ∈ conjugate g N ↔ ∃ n ∈ N, g * n * g⁻¹ = x :=
  Iff.rfl

theorem conjugate_one (N : Subgroup G) : conjugate 1 N = N := by
  ext x; simp [mem_conjugate]

theorem conjugate_mul (g h : G) (N : Subgroup G) :
    conjugate (g * h) N = conjugate g (conjugate h N) := by
  ext x
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨h * n * h⁻¹, ⟨n, hn, rfl⟩, by simp [mul_assoc]⟩
  · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    exact ⟨n, hn, by simp [mul_assoc]⟩

theorem conjugate_mono (g : G) {A B : Subgroup G} (h : A ≤ B) : conjugate g A ≤ conjugate g B :=
  Subgroup.map_mono h

/-- The subgroup `M` of the elements `g` with `g N g⁻¹ = N`. -/
def normalising (N : Subgroup G) : Subgroup G where
  carrier := {g | conjugate g N = N}
  one_mem' := conjugate_one N
  mul_mem' {g h} hg hh := by
    change conjugate (g * h) N = N
    rw [conjugate_mul, show conjugate h N = N from hh, show conjugate g N = N from hg]
  inv_mem' {g} hg := by
    change conjugate g⁻¹ N = N
    have e := congrArg (conjugate g⁻¹) (show conjugate g N = N from hg)
    rw [← conjugate_mul, inv_mul_cancel, conjugate_one] at e
    exact e.symm

/-- The elements `g` with `g N g⁻¹ ⊆ N` contain `1` and are closed under products. -/
def preserving (N : Subgroup G) : Submonoid G where
  carrier := {g | conjugate g N ≤ N}
  one_mem' := (conjugate_one N).le
  mul_mem' {g h} hg hh := by
    change conjugate (g * h) N ≤ N
    rw [conjugate_mul]
    exact (conjugate_mono g hh).trans hg

theorem normal_of_conjugate_le {N : Subgroup G} (h : ∀ g : G, conjugate g N ≤ N) : N.Normal :=
  ⟨fun n hn g => h g ⟨n, hn, rfl⟩⟩

/-- `t⟨S⟩t⁻¹ = ⟨tSt⁻¹⟩`, so the generators of `N` decide whether `tNt⁻¹ ⊆ N`. -/
theorem conjugate_closure_le {S : Set G} {t : G} {K : Subgroup G}
    (h : ∀ s ∈ S, t * s * t⁻¹ ∈ K) : conjugate t (closure S) ≤ K := by
  rw [conjugate, MonoidHom.map_closure, closure_le]
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

/-- The last step of part 1: if each generator of `G` normalises `N`, so does every element. -/
theorem normal_of_generators_normalise {N : Subgroup G} {T : Set G} (gen : closure T = ⊤)
    (h : ∀ t ∈ T, conjugate t N = N) : N.Normal := by
  have large : closure T ≤ normalising N := (closure_le _).mpr h
  rw [gen] at large
  exact normal_of_conjugate_le fun g => (show conjugate g N = N from large (mem_top g)).le

/-- If the inverse of each `t` is a product of elements of `T`, one-sided inclusions suffice. -/
theorem normal_of_words {N : Subgroup G} {T : Set G} (gen : closure T = ⊤)
    (h : ∀ t ∈ T, conjugate t N ≤ N)
    (words : ∀ t ∈ T, ∃ w : List G, (∀ a ∈ w, a ∈ T) ∧ w.prod = t⁻¹) : N.Normal := by
  have inverses : ∀ t ∈ T, t⁻¹ ∈ preserving N := by
    intro t ht
    obtain ⟨w, hw, e⟩ := words t ht
    exact e ▸ Submonoid.list_prod_mem _ fun a ha => h a (hw a ha)
  refine normal_of_conjugate_le fun g => ?_
  obtain ⟨l, hl, e⟩ := word_of_mem_closure (gen ▸ mem_top g : g ∈ closure T)
  have : g ∈ preserving N := by
    rw [← e]
    refine Submonoid.list_prod_mem _ fun a ha => ?_
    rcases hl a ha with ha | ha
    · exact h a ha
    · simpa using inverses _ ha
  exact this

/-! ### The example without the hypotheses of part 2 -/

/-- The maps `x ↦ 2 ^ n x + a` of the rational line. -/
@[ext] structure Dyadic where
  a : ℚ
  n : ℤ

namespace Dyadic

instance : Mul Dyadic := ⟨fun x y => ⟨x.a + 2 ^ x.n * y.a, x.n + y.n⟩⟩
instance : One Dyadic := ⟨⟨0, 0⟩⟩
instance : Inv Dyadic := ⟨fun x => ⟨-(2 ^ (-x.n) * x.a), -x.n⟩⟩

@[simp] theorem mul_a (x y : Dyadic) : (x * y).a = x.a + 2 ^ x.n * y.a := rfl
@[simp] theorem mul_n (x y : Dyadic) : (x * y).n = x.n + y.n := rfl
@[simp] theorem one_a : (1 : Dyadic).a = 0 := rfl
@[simp] theorem one_n : (1 : Dyadic).n = 0 := rfl
@[simp] theorem inv_a (x : Dyadic) : x⁻¹.a = -(2 ^ (-x.n) * x.a) := rfl
@[simp] theorem inv_n (x : Dyadic) : x⁻¹.n = -x.n := rfl

instance : Group Dyadic := Group.ofLeftAxioms
  (fun x y z => by
    ext
    · simp only [mul_a, mul_n, zpow_add₀ (two_ne_zero : (2 : ℚ) ≠ 0)]; ring
    · simp only [mul_n]; ring)
  (fun x => by ext <;> simp)
  (fun x => by ext <;> simp)

theorem translation_zpow (k : ℤ) : (⟨1, 0⟩ : Dyadic) ^ k = ⟨k, 0⟩ := by
  induction k using Int.induction_on with
  | zero => ext <;> simp
  | succ i ih => rw [zpow_add_one, ih]; ext <;> simp
  | pred i ih => rw [zpow_sub_one, ih]; ext <;> simp [sub_eq_add_neg]

theorem dilation_zpow (k : ℤ) : (⟨0, 1⟩ : Dyadic) ^ k = ⟨0, k⟩ := by
  induction k using Int.induction_on with
  | zero => ext <;> simp
  | succ i ih => rw [zpow_add_one, ih]; ext <;> simp
  | pred i ih => rw [zpow_sub_one, ih]; ext <;> simp [sub_eq_add_neg]

/-- Let `T` hold all translations and `x ↦ 2x`, and let `N` be generated by `x ↦ x + 1`. -/
theorem forward_conditions_do_not_suffice : ∃ S T : Set Dyadic, closure T = ⊤ ∧
    (∀ t ∈ T, ∀ s ∈ S, t * s * t⁻¹ ∈ closure S) ∧ ¬ (closure S).Normal := by
  refine ⟨{⟨1, 0⟩}, {x | x.n = 0} ∪ {⟨0, 1⟩}, ?_, ?_, ?_⟩
  · refine (eq_top_iff' _).mpr fun x => ?_
    have e : x = ⟨x.a, 0⟩ * (⟨0, 1⟩ : Dyadic) ^ x.n := by
      rw [dilation_zpow]; ext <;> simp
    rw [e]
    exact mul_mem (subset_closure (Or.inl rfl)) (zpow_mem (subset_closure (Or.inr rfl)) _)
  · rintro t ht _ rfl
    rcases ht with ht | rfl
    · have ht : t.n = 0 := ht
      have e : t * ⟨1, 0⟩ * t⁻¹ = (⟨1, 0⟩ : Dyadic) := by ext <;> simp [ht]
      rw [e]
      exact subset_closure rfl
    · have e : (⟨0, 1⟩ : Dyadic) * ⟨1, 0⟩ * ⟨0, 1⟩⁻¹ = ⟨1, 0⟩ ^ (2 : ℤ) := by
        rw [translation_zpow]; ext <;> simp
      rw [e]
      exact zpow_mem (subset_closure rfl) _
  · intro hn
    have h := hn.conj_mem ⟨1, 0⟩ (subset_closure rfl) ⟨0, -1⟩
    obtain ⟨k, hk⟩ := mem_closure_singleton.mp h
    rw [translation_zpow] at hk
    have hk : (k : ℚ) = 2⁻¹ := by simpa using congrArg Dyadic.a hk
    have two : ((2 * k : ℤ) : ℚ) = (1 : ℤ) := by push_cast; rw [hk]; norm_num
    have := Int.cast_injective two
    omega

end Dyadic

/-- `grp.cosets.normality-on-generators.proof-conjugators-form-a-subgroup`: the elements normalising
`N` form a subgroup, which contains `T` because `t⟨S⟩t⁻¹ = ⟨tSt⁻¹⟩`. In part 2 the inclusion
`tNt⁻¹ ⊆ N` becomes an equality by counting elements or by the tower law, and when each `t⁻¹` is a
word in `T` the elements with `gNg⁻¹ ⊆ N`, which are closed under products, are all of `G`. -/
theorem normality_on_generators (S T : Set G) (gen : closure T = ⊤) :
    ((closure S).Normal ↔
      ∀ s ∈ S, ∀ t ∈ T, t * s * t⁻¹ ∈ closure S ∧ t⁻¹ * s * t ∈ closure S) ∧
    ((∀ s ∈ S, ∀ t ∈ T, t * s * t⁻¹ ∈ closure S) →
      ((∀ t ∈ T, ∃ w : List G, (∀ a ∈ w, a ∈ T) ∧ w.prod = t⁻¹) → (closure S).Normal) ∧
      ((∀ t ∈ T, IsOfFinOrder t) → (closure S).Normal) ∧
      (Finite G → (closure S).Normal) ∧
      ((∀ t ∈ T, t⁻¹ ∈ T) → (closure S).Normal) ∧
      (Finite (closure S) → (closure S).Normal) ∧
      ((closure S).index ≠ 0 → (closure S).Normal)) ∧
    (∃ S' T' : Set Dyadic, closure T' = ⊤ ∧
      (∀ t ∈ T', ∀ s ∈ S', t * s * t⁻¹ ∈ closure S') ∧ ¬ (closure S').Normal) := by
  refine ⟨⟨fun hn s hs t _ => ⟨hn.conj_mem s (subset_closure hs) t, ?_⟩, fun h => ?_⟩, fun h => ?_,
    Dyadic.forward_conditions_do_not_suffice⟩
  · simpa using hn.conj_mem s (subset_closure hs) t⁻¹
  · refine normal_of_generators_normalise gen fun t ht => le_antisymm
      (conjugate_closure_le fun s hs => (h s hs t ht).1) ?_
    have back : conjugate t⁻¹ (closure S) ≤ closure S :=
      conjugate_closure_le fun s hs => by simpa using (h s hs t ht).2
    have := conjugate_mono t back
    rwa [← conjugate_mul, mul_inv_cancel, conjugate_one] at this
  · have incl : ∀ t ∈ T, conjugate t (closure S) ≤ closure S :=
      fun t ht => conjugate_closure_le fun s hs => h s hs t ht
    have words := normal_of_words gen incl
    have order : (∀ t ∈ T, IsOfFinOrder t) → (closure S).Normal := by
      refine fun fin => words fun t ht => ⟨List.replicate (orderOf t - 1) t, ?_, ?_⟩
      · intro a ha
        rw [List.eq_of_mem_replicate ha]
        exact ht
      · rw [List.prod_replicate, eq_inv_iff_mul_eq_one, ← pow_succ,
          Nat.sub_add_cancel (fin t ht).orderOf_pos, pow_orderOf_eq_one]
    refine ⟨words, order, fun _ => order fun t _ => isOfFinOrder_of_finite t,
      fun inv => words fun t ht => ⟨[t⁻¹], by simpa using inv t ht, by simp⟩, fun _ => ?_,
      fun fin => ?_⟩
    · refine normal_of_generators_normalise gen fun t ht => eq_of_le_of_card_ge (incl t ht) ?_
      exact (Nat.card_congr ((closure S).equivMapOfInjective _
        (MulAut.conj t).injective).toEquiv).le
    · refine normal_of_generators_normalise gen fun t ht => le_antisymm (incl t ht) ?_
      have same : (conjugate t (closure S)).index = (closure S).index :=
        index_map_equiv (closure S) (MulAut.conj t)
      have tower := relIndex_mul_index (incl t ht)
      rw [same] at tower
      exact relIndex_eq_one.mp (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero fin)
        (tower.trans (one_mul _).symm))

/-- One letter: conjugating a word in `S` letter by letter. -/
theorem one_letter {S : Set G} {u : G} (h : ∀ s ∈ S, u * s * u⁻¹ ∈ closure S) :
    ∀ n ∈ closure S, u * n * u⁻¹ ∈ closure S := by
  intro n hn
  obtain ⟨l, hl, rfl⟩ := word_of_mem_closure hn
  clear hn
  induction l with
  | nil => simp [one_mem]
  | cons a l ih =>
    have rest := ih fun y hy => hl y (List.mem_cons_of_mem a hy)
    have first : u * a * u⁻¹ ∈ closure S := by
      rcases hl a List.mem_cons_self with ha | ha
      · exact h a ha
      · have := inv_mem (h _ ha)
        rwa [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc] at this
    have split : u * (a :: l).prod * u⁻¹ = (u * a * u⁻¹) * (u * l.prod * u⁻¹) := by
      rw [List.prod_cons]; group
    rw [split]
    exact mul_mem first rest

/-- `grp.cosets.normality-on-generators.proof-induct-on-word-length`: conjugation by one letter
preserves `N`, by writing an element of `N` as a word in `S`; then induction on the length of a word
in `T` and the inverses of its elements. -/
theorem normality_two_sided_test (S T : Set G) (gen : closure T = ⊤) :
    (closure S).Normal ↔
      ∀ s ∈ S, ∀ t ∈ T, t * s * t⁻¹ ∈ closure S ∧ t⁻¹ * s * t ∈ closure S := by
  refine ⟨fun hn s hs t _ => ⟨hn.conj_mem s (subset_closure hs) t, ?_⟩, fun h => ⟨?_⟩⟩
  · simpa using hn.conj_mem s (subset_closure hs) t⁻¹
  · intro n hn g
    obtain ⟨l, hl, rfl⟩ := word_of_mem_closure (gen ▸ mem_top g : g ∈ closure T)
    induction l with
    | nil => simpa using hn
    | cons u l ih =>
      have inner := ih fun y hy => hl y (List.mem_cons_of_mem u hy)
      have letter : ∀ s ∈ S, u * s * u⁻¹ ∈ closure S := by
        intro s hs
        rcases hl u List.mem_cons_self with hu | hu
        · exact (h s hs u hu).1
        · simpa using (h s hs _ hu).2
      have split : (u :: l).prod * n * (u :: l).prod⁻¹ =
          u * (l.prod * n * l.prod⁻¹) * u⁻¹ := by
        rw [List.prod_cons]; group
      rw [split]
      exact one_letter letter _ inner

end Arche.Lessons.GroupProofs.Cosets.NormalityTests
