import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic
import Arche.Drills.Items.JustBeforeEverything
import Arche.Lessons.Foundations.MixedSheet

/-! Certificates for the fixed drills of `dev.grp.order.subgroup-lattice.hidden-names`. The subgroups of `G`
are ordered by inclusion; `⊥` is the subgroup with one element and `⊤` the whole group. `H ⋖ K` says that `K`
contains `H`, is not equal to it, and that nothing lies strictly between: this is a line of the drawing. Two
groups have the same pattern of subgroups if there is an order isomorphism (`≃o`) between their subgroups. -/

set_option autoImplicit false

namespace Arche.Drills.Items.HiddenNames

open Arche.Drills.Items.JustBeforeEverything (IsFour mem_powers four_exists maximal_above_finite
  card_subgroups_cyclic mod_maximal)

/-! ### Subgroups and divisors -/

/-- The members of `P` are arranged like the positive divisors of `n`, where `c H` is the divisor that belongs
to `H`. For the subgroups of a cyclic group of order `n`, `c H` is the number of elements. -/
structure ByDivisors (P : Type*) [PartialOrder P] (c : P → ℕ) (n : ℕ) : Prop where
  pos : n ≠ 0
  le : ∀ H K, H ≤ K ↔ c H ∣ c K
  dvd : ∀ H, c H ∣ n
  ex : ∀ d, d ∣ n → ∃ H, c H = d

/-- The subgroups of a finite cyclic group are arranged like the divisors of its order. -/
theorem cyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] :
    ByDivisors (Subgroup G) (fun H => Nat.card H) (Nat.card G) := by
  classical
  have := Fintype.ofFinite G
  have roots : ∀ (L : Subgroup G) (x : G), x ∈ L ↔ x ^ Nat.card L = 1 := fun L x => by
    have : (L : Set G) = ((Finset.univ.filter fun x : G => x ^ Nat.card L = 1 : Finset G) : Set G) := by
      refine Set.eq_of_subset_of_ncard_le (fun x hx => ?_) ?_ (Set.toFinite _)
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : L)))
      · rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq]
        exact IsCyclic.card_pow_eq_one_le Nat.card_pos
    rw [← SetLike.mem_coe, this]; simp
  refine ⟨Nat.card_pos.ne', fun H K => ⟨Subgroup.card_dvd_of_le, fun h x hx => ?_⟩,
    Subgroup.card_subgroup_dvd_card, fun d hd => ?_⟩
  · obtain ⟨m, hm⟩ := h
    have hm : Nat.card K = Nat.card H * m := hm
    rw [roots, hm, pow_mul, (roots H x).1 hx, one_pow]
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have og : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
    obtain ⟨k, hk⟩ := hd
    have k0 : k ≠ 0 := by rintro rfl; exact Nat.card_pos.ne' (hk.trans (mul_zero d))
    refine ⟨Subgroup.zpowers (g ^ k), ?_⟩
    rw [Nat.card_zpowers, orderOf_pow_of_dvd k0 (by rw [og, hk]; exact Dvd.intro_left _ rfl), og, hk,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero k0)]

/-- The subgroups of the residues modulo `n` are arranged like the divisors of `n`. -/
theorem residues (n : ℕ) [NeZero n] :
    ByDivisors (AddSubgroup (ZMod n)) (fun H => Nat.card H) n := by
  have h := cyclic (G := Multiplicative (ZMod n))
  have e : Nat.card (Multiplicative (ZMod n)) = n := Nat.card_zmod n
  rw [e] at h
  refine ⟨h.pos, fun H K => ?_, fun H => h.dvd (AddSubgroup.toSubgroup H), fun d hd => ?_⟩
  · exact (AddSubgroup.toSubgroup.le_iff_le).symm.trans
      (h.le (AddSubgroup.toSubgroup H) (AddSubgroup.toSubgroup K))
  · obtain ⟨H, hH⟩ := h.ex d hd
    exact ⟨AddSubgroup.toSubgroup.symm H, hH⟩

namespace ByDivisors

variable {P : Type*} [PartialOrder P] {c : P → ℕ} {n : ℕ}

theorem inj (h : ByDivisors P c n) {H K : P} (e : c H = c K) : H = K :=
  le_antisymm ((h.le _ _).2 (dvd_of_eq e)) ((h.le _ _).2 (dvd_of_eq e.symm))

/-- There is exactly one member for each divisor. -/
theorem unique (h : ByDivisors P c n) {d : ℕ} (hd : d ∣ n) : ∃! H, c H = d := by
  obtain ⟨H, hH⟩ := h.ex d hd
  exact ⟨H, hH, fun K hK => h.inj (Eq.trans hK hH.symm)⟩

/-- The members correspond to the divisors. -/
noncomputable def equiv (h : ByDivisors P c n) : P ≃ {d // d ∈ n.divisors} :=
  Equiv.ofBijective (fun H => ⟨c H, Nat.mem_divisors.2 ⟨h.dvd H, h.pos⟩⟩)
    ⟨fun _ _ e => h.inj (congrArg Subtype.val e), fun ⟨d, hd⟩ => by
      obtain ⟨H, hH⟩ := h.ex d (Nat.dvd_of_mem_divisors hd)
      exact ⟨H, Subtype.ext hH⟩⟩

theorem card (h : ByDivisors P c n) : Nat.card P = n.divisors.card := by
  rw [Nat.card_congr h.equiv, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The numbers that occur are the divisors. -/
theorem range (h : ByDivisors P c n) : Set.range c = (n.divisors : Set ℕ) := by
  ext d
  simp only [Set.mem_range, Finset.mem_coe, Nat.mem_divisors]
  exact ⟨fun ⟨H, e⟩ => ⟨e ▸ h.dvd H, h.pos⟩, fun k => h.ex d k.1⟩

end ByDivisors

/-- The pairs of divisors `(d, e)` of `n` such that `d` divides `e`, `d ≠ e`, and no other divisor of `e` is a
multiple of `d`. -/
def steps (n : ℕ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun q => q.1 ∣ q.2 ∧ q.1 ≠ q.2 ∧
    ∀ k ∈ n.divisors, q.1 ∣ k → k ∣ q.2 → k = q.1 ∨ k = q.2

/-- The lines of a drawing. -/
abbrev Lines (P : Type*) [PartialOrder P] : Type _ := {q : P × P // q.1 ⋖ q.2}

theorem ByDivisors.line {P : Type*} [PartialOrder P] {c : P → ℕ} {n : ℕ} (h : ByDivisors P c n) (H K : P) :
    H ⋖ K ↔ (c H, c K) ∈ steps n := by
  have m : ∀ H, c H ∈ n.divisors := fun H => Nat.mem_divisors.2 ⟨h.dvd H, h.pos⟩
  simp only [steps, Finset.mem_filter, Finset.mem_product, m, true_and]
  constructor
  · intro l
    refine ⟨(h.le _ _).1 l.le, fun e => l.ne (h.inj e), fun k hk a b => ?_⟩
    obtain ⟨L, rfl⟩ := h.ex k (Nat.dvd_of_mem_divisors hk)
    rcases l.eq_or_eq ((h.le _ _).2 a) ((h.le _ _).2 b) with e | e
    exacts [.inl (by rw [e]), .inr (by rw [e])]
  · rintro ⟨a, b, l⟩
    refine ⟨lt_of_le_of_ne ((h.le _ _).2 a) fun e => b (by rw [e]), fun L x y => ?_⟩
    rcases l _ (m L) ((h.le _ _).1 x.le) ((h.le _ _).1 y.le) with e | e
    exacts [x.ne (h.inj e).symm, y.ne (h.inj e)]

/-- So the lines can be counted among the divisors. -/
theorem ByDivisors.card_lines {P : Type*} [PartialOrder P] {c : P → ℕ} {n : ℕ} (h : ByDivisors P c n) :
    Nat.card (Lines P) = (steps n).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun q => ⟨(c q.1.1, c q.1.2), (h.line _ _).1 q.2⟩) ⟨fun q q' e => ?_, fun ⟨⟨d, e⟩, m⟩ => ?_⟩)
  · have e := congrArg Subtype.val e
    exact Subtype.ext (Prod.ext (h.inj (congrArg Prod.fst e)) (h.inj (congrArg Prod.snd e)))
  · have m' := (Finset.mem_product.1 (Finset.mem_filter.1 m).1)
    obtain ⟨H, rfl⟩ := h.ex d (Nat.dvd_of_mem_divisors m'.1)
    obtain ⟨K, rfl⟩ := h.ex e (Nat.dvd_of_mem_divisors m'.2)
    exact ⟨⟨(H, K), (h.line _ _).2 m⟩, rfl⟩

/-- Two groups with the same pattern have equally many lines. -/
theorem lines_congr {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q) :
    Nat.card (Lines P) = Nat.card (Lines Q) :=
  Nat.card_congr ((Equiv.prodCongr f.toEquiv f.toEquiv).subtypeEquiv fun q =>
    (apply_covBy_apply_iff f (a := q.1) (b := q.2)).symm)

/-- If `n` is a power of a prime number, one of any two divisors divides the other. -/
theorem ByDivisors.chain {P : Type*} [PartialOrder P] {c : P → ℕ} {n p k : ℕ} (h : ByDivisors P c n)
    (pr : p.Prime) (e : n = p ^ k) (H K : P) : H ≤ K ∨ K ≤ H := by
  subst e
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow pr).1 (h.dvd H)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow pr).1 (h.dvd K)
  rw [h.le, h.le, hi, hj]
  exact (le_total i j).imp (pow_dvd_pow p) (pow_dvd_pow p)

/-! ### Four elements -/

/-- The five subgroups of a group `{e, a, b, c}` as described. -/
def five {G : Type*} [Group G] (a b c : G) : Fin 5 → Subgroup G :=
  ![⊥, Subgroup.zpowers a, Subgroup.zpowers b, Subgroup.zpowers c, ⊤]

/-- They are all the subgroups. -/
theorem five_all {G : Type*} [Group G] {a b c : G} (h : IsFour a b c) (M : Subgroup G) :
    ∃ i, five a b c i = M := by
  have up : ∀ x, IsCoatom (Subgroup.zpowers x) → x ∈ M → M = Subgroup.zpowers x ∨ M = ⊤ :=
    fun x hx k => by
      by_cases t : M = ⊤
      · exact .inr t
      · exact .inl ((hx.le_iff_eq t).1 (Subgroup.zpowers_le.2 k))
  by_cases ha : a ∈ M
  · rcases up a h.coatom ha with e | e
    exacts [⟨1, e.symm⟩, ⟨4, e.symm⟩]
  by_cases hb : b ∈ M
  · rcases up b h.turn.coatom hb with e | e
    exacts [⟨2, e.symm⟩, ⟨4, e.symm⟩]
  by_cases hc : c ∈ M
  · rcases up c h.turn.turn.coatom hc with e | e
    exacts [⟨3, e.symm⟩, ⟨4, e.symm⟩]
  refine ⟨0, ((Subgroup.eq_bot_iff_forall M).2 fun x hx => ?_).symm⟩
  rcases h.all x with e | rfl | rfl | rfl
  exacts [e, absurd hx ha, absurd hx hb, absurd hx hc]

/-- One contains another only if they are equal, or the smaller is `{e}`, or the larger is the group. -/
theorem five_le {G : Type*} [Group G] {a b c : G} (h : IsFour a b c) (i j : Fin 5) :
    five a b c i ≤ five a b c j ↔ i = j ∨ i = 0 ∨ j = 4 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h.ne
  obtain ⟨s1, s2, s3⟩ := h.sq
  have t1 := h.coatom.1
  have t2 := h.turn.coatom.1
  have t3 := h.turn.turn.coatom.1
  have t0 : (⊥ : Subgroup G) ≠ ⊤ := fun e => n1 (Subgroup.mem_bot.1 (e ▸ Subgroup.mem_top a))
  fin_cases i <;> fin_cases j <;>
    simp [five, mem_powers s1, mem_powers s2, mem_powers s3, n1, n2, n3, n4, n5, n6, n4.symm, n5.symm,
      n6.symm, t0.symm, t1, t2, t3, top_le_iff]

theorem five_bijective {G : Type*} [Group G] {a b c : G} (h : IsFour a b c) :
    Function.Bijective (five a b c) := by
  refine ⟨fun i j e => ?_, five_all h⟩
  have a := (five_le h i j).1 e.le
  have b := (five_le h j i).1 e.ge
  clear e
  revert i j; decide

theorem four_card {G : Type*} [Group G] {a b c : G} (h : IsFour a b c) : Nat.card (Subgroup G) = 5 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (five_bijective h)), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Drill `dev.grp.order.subgroup-lattice.hidden-names/count-the-lines`. There are `4`, `4`, `7` and `7` lines.
Modulo `16`, `10`, `12` and `18` there are `5`, `4`, `6` and `6` subgroups, exactly one with `d` elements for each
divisor `d`, and the lines join exactly the numbers of elements listed. Modulo `16` one of any two subgroups
contains the other. -/
theorem count_the_lines :
    (Nat.card (Lines (AddSubgroup (ZMod 16))) = 4 ∧
      Nat.card (Lines (AddSubgroup (ZMod 10))) = 4 ∧
      Nat.card (Lines (AddSubgroup (ZMod 12))) = 7 ∧
      Nat.card (Lines (AddSubgroup (ZMod 18))) = 7) ∧
    (Nat.card (AddSubgroup (ZMod 16)) = 5 ∧
      Nat.card (AddSubgroup (ZMod 10)) = 4 ∧
      Nat.card (AddSubgroup (ZMod 12)) = 6 ∧
      Nat.card (AddSubgroup (ZMod 18)) = 6) ∧
    ((∀ d ∈ ({1, 2, 4, 8, 16} : Finset ℕ), ∃! H : AddSubgroup (ZMod 16), Nat.card H = d) ∧
      (∀ d ∈ ({1, 2, 5, 10} : Finset ℕ), ∃! H : AddSubgroup (ZMod 10), Nat.card H = d) ∧
      (∀ d ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ), ∃! H : AddSubgroup (ZMod 12), Nat.card H = d) ∧
      (∀ d ∈ ({1, 2, 3, 6, 9, 18} : Finset ℕ), ∃! H : AddSubgroup (ZMod 18), Nat.card H = d)) ∧
    ((∀ H K : AddSubgroup (ZMod 16), H ⋖ K ↔ (Nat.card H, Nat.card K) ∈
        ({(1, 2), (2, 4), (4, 8), (8, 16)} : Finset (ℕ × ℕ))) ∧
      (∀ H K : AddSubgroup (ZMod 10), H ⋖ K ↔ (Nat.card H, Nat.card K) ∈
        ({(1, 2), (1, 5), (2, 10), (5, 10)} : Finset (ℕ × ℕ))) ∧
      (∀ H K : AddSubgroup (ZMod 12), H ⋖ K ↔ (Nat.card H, Nat.card K) ∈
        ({(1, 2), (1, 3), (2, 4), (2, 6), (3, 6), (4, 12), (6, 12)} : Finset (ℕ × ℕ))) ∧
      (∀ H K : AddSubgroup (ZMod 18), H ⋖ K ↔ (Nat.card H, Nat.card K) ∈
        ({(1, 2), (1, 3), (2, 6), (3, 6), (3, 9), (6, 18), (9, 18)} : Finset (ℕ × ℕ)))) ∧
    (∀ H K : AddSubgroup (ZMod 16), H ≤ K ∨ K ≤ H) := by
  have r16 := residues 16
  have r10 := residues 10
  have r12 := residues 12
  have r18 := residues 18
  have s16 : steps 16 = {(1, 2), (2, 4), (4, 8), (8, 16)} := by decide +kernel
  have s10 : steps 10 = {(1, 2), (1, 5), (2, 10), (5, 10)} := by decide +kernel
  have s12 : steps 12 = {(1, 2), (1, 3), (2, 4), (2, 6), (3, 6), (4, 12), (6, 12)} := by decide +kernel
  have s18 : steps 18 = {(1, 2), (1, 3), (2, 6), (3, 6), (3, 9), (6, 18), (9, 18)} := by decide +kernel
  refine ⟨⟨by rw [r16.card_lines, s16]; rfl,
    by rw [r10.card_lines, s10]; rfl,
    by rw [r12.card_lines, s12]; rfl,
    by rw [r18.card_lines, s18]; rfl⟩,
    ⟨by rw [r16.card]; decide +kernel,
      by rw [r10.card]; decide +kernel,
      by rw [r12.card]; decide +kernel,
      by rw [r18.card]; decide +kernel⟩,
    ⟨fun d hd => r16.unique ?_, fun d hd => r10.unique ?_,
      fun d hd => r12.unique ?_, fun d hd => r18.unique ?_⟩,
    ⟨fun H K => by rw [r16.line, s16], fun H K => by rw [r10.line, s10],
      fun H K => by rw [r12.line, s12], fun H K => by rw [r18.line, s18]⟩,
    r16.chain Nat.prime_two (k := 4) (by norm_num)⟩ <;>
  · revert d; decide

/-! ### Two groups with one drawing -/

/-- The subgroup with the elements of `F`. -/
def ofFinset {G : Type*} [Group G] (F : Finset G)
    (h : 1 ∈ F ∧ (∀ x ∈ F, ∀ y ∈ F, x * y ∈ F) ∧ ∀ x ∈ F, x⁻¹ ∈ F) : Subgroup G where
  carrier := F
  one_mem' := h.1
  mul_mem' {x y} hx hy := h.2.1 x hx y hy
  inv_mem' {x} hx := h.2.2 x hx

/-- If `F` and `F'` list the subgroups of two groups, each once, and the inclusions are the same, then the two
groups have the same pattern of subgroups. -/
theorem same_pattern {G G' I : Type*} [Group G] [Group G'] [Finite G] [Finite G']
    (F : I → Finset G) (F' : I → Finset G')
    (sub : ∀ i, 1 ∈ F i ∧ (∀ x ∈ F i, ∀ y ∈ F i, x * y ∈ F i) ∧ ∀ x ∈ F i, x⁻¹ ∈ F i)
    (sub' : ∀ i, 1 ∈ F' i ∧ (∀ x ∈ F' i, ∀ y ∈ F' i, x * y ∈ F' i) ∧ ∀ x ∈ F' i, x⁻¹ ∈ F' i)
    (inj : Function.Injective F) (inj' : Function.Injective F')
    (all : ∀ s : Finset G, 1 ∈ s → (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) → ∃ i, F i = s)
    (all' : ∀ s : Finset G', 1 ∈ s → (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) → ∃ i, F' i = s)
    (le : ∀ i j, F i ⊆ F j ↔ F' i ⊆ F' j) : Nonempty (Subgroup G ≃o Subgroup G') := by
  have bij : ∀ {G : Type _} [Group G] [Finite G] (F : I → Finset G)
      (sub : ∀ i, 1 ∈ F i ∧ (∀ x ∈ F i, ∀ y ∈ F i, x * y ∈ F i) ∧ ∀ x ∈ F i, x⁻¹ ∈ F i),
      Function.Injective F →
      (∀ s : Finset G, 1 ∈ s → (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) → ∃ i, F i = s) →
      Function.Bijective fun i => ofFinset (F i) (sub i) := fun {G} _ _ F sub inj all => by
    refine ⟨fun i j e => inj (Finset.coe_injective (congrArg (fun H : Subgroup G => (H : Set G)) e)),
      fun H => ?_⟩
    obtain ⟨i, hi⟩ := all (Set.toFinite (H : Set G)).toFinset (by simp [H.one_mem])
      (by simpa using fun x hx y hy => H.mul_mem hx hy)
    refine ⟨i, SetLike.coe_injective ?_⟩
    change ((F i : Finset G) : Set G) = H
    rw [hi, Set.Finite.coe_toFinset]
  have b := bij F sub inj all
  have b' : Function.Bijective fun i => ofFinset (F' i) (sub' i) := by
    refine ⟨fun i j e => inj' (Finset.coe_injective (congrArg (fun H : Subgroup G' => (H : Set G')) e)),
      fun H => ?_⟩
    obtain ⟨i, hi⟩ := all' (Set.toFinite (H : Set G')).toFinset (by simp [H.one_mem])
      (by simpa using fun x hx y hy => H.mul_mem hx hy)
    refine ⟨i, SetLike.coe_injective ?_⟩
    change ((F' i : Finset G') : Set G') = H
    rw [hi, Set.Finite.coe_toFinset]
  let e := Equiv.ofBijective _ b
  let e' := Equiv.ofBijective _ b'
  refine ⟨⟨e.symm.trans e', fun {H K} => ?_⟩⟩
  obtain ⟨i, rfl⟩ := e.surjective H
  obtain ⟨j, rfl⟩ := e.surjective K
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact (le i j).symm

/-- The permutations of three things. -/
abbrev S3 := Equiv.Perm (Fin 3)

/-- The pairs of residues modulo `3`, written with multiplication. -/
abbrev Nine := Multiplicative (ZMod 3 × ZMod 3)

instance : DecidableEq Nine := inferInstanceAs (DecidableEq (ZMod 3 × ZMod 3))

/-- The six subgroups of the permutations of three things. -/
def ofS3 : Fin 6 → Finset S3 :=
  ![{1}, {1, Equiv.swap 0 1}, {1, Equiv.swap 0 2}, {1, Equiv.swap 1 2},
    {1, finRotate 3, (finRotate 3)⁻¹}, Finset.univ]

/-- The six subgroups of the pairs of residues modulo `3`. -/
def ofNine : Fin 6 → Finset Nine :=
  ![{1}, {1, .ofAdd (1, 0), .ofAdd (2, 0)}, {1, .ofAdd (0, 1), .ofAdd (0, 2)},
    {1, .ofAdd (1, 1), .ofAdd (2, 2)}, {1, .ofAdd (1, 2), .ofAdd (2, 1)}, Finset.univ]

/-- The permutations of three things and the pairs of residues modulo `3` have the same pattern. -/
theorem s3_nine : Nonempty (Subgroup S3 ≃o Subgroup Nine) :=
  same_pattern ofS3 ofNine (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- A group of prime order has only the subgroups `{e}` and the group itself. -/
theorem prime_simple {G : Type*} [Group G] (p : (Nat.card G).Prime) : IsSimpleOrder (Subgroup G) := by
  have := Nat.finite_of_card_ne_zero p.ne_zero
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 p.one_lt
  exact ⟨fun H => ((Nat.dvd_prime p).1 (Subgroup.card_subgroup_dvd_card H)).imp
    (Subgroup.eq_bot_of_card_eq H) (Subgroup.eq_top_of_card_eq H)⟩

/-- Two groups of prime order have the same pattern of subgroups. -/
theorem prime_pattern {G G' : Type*} [Group G] [Group G'] (p : (Nat.card G).Prime)
    (p' : (Nat.card G').Prime) : Nonempty (Subgroup G ≃o Subgroup G') := by
  have a := prime_simple p
  have b := prime_simple p'
  classical
  exact ⟨IsSimpleOrder.orderIsoBool.trans IsSimpleOrder.orderIsoBool.symm⟩

/-- Two subgroups have only `e` in common exactly when their intersection is `{e}`. -/
theorem meet {G : Type*} [Group G] (H K : Subgroup G) :
    (∀ x, x ∈ H → x ∈ K → x = 1) ↔ H ⊓ K = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]; simp only [Subgroup.mem_inf, and_imp]

/-- Drill `dev.grp.order.subgroup-lattice.hidden-names/what-can-be-read`. Let `f` match the subgroups of `G`
with those of `G'` and respect inclusion, for any two groups. Then both have the same number of maximal
subgroups, two subgroups have only `e` in common exactly when their partners do, and the subgroup generated by
two goes to the one generated by their partners. The order cannot be found: all groups of order `2` and `3`
have the same pattern. Nor can one see whether the group is abelian: the permutations of three things and
the pairs of residues modulo `3` have the same pattern. In every group the maximal subgroups are those with
only `G` above them, and the intersection is the largest subgroup that lies in both. -/
theorem what_can_be_read :
    (∀ (G G' : Type*) [Group G] [Group G'] (f : Subgroup G ≃o Subgroup G'),
      Nat.card {M : Subgroup G // IsCoatom M} = Nat.card {M : Subgroup G' // IsCoatom M} ∧
      (∀ H K, (∀ x, x ∈ H → x ∈ K → x = 1) ↔ ∀ x, x ∈ f H → x ∈ f K → x = 1) ∧
      ∀ H K : Subgroup G, f (Subgroup.closure ((H : Set G) ∪ K)) = Subgroup.closure ((f H : Set G') ∪ f K)) ∧
    (¬ ∀ (G G' : Type) [Group G] [Group G'] [Finite G] [Finite G'],
      Nonempty (Subgroup G ≃o Subgroup G') → Nat.card G = Nat.card G') ∧
    (¬ ∀ (G G' : Type) [Group G] [Group G'] [Finite G] [Finite G'],
      Nonempty (Subgroup G ≃o Subgroup G') →
        ((∀ x y : G, x * y = y * x) ↔ ∀ x y : G', x * y = y * x)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (IsCoatom H ↔ H ≠ ⊤ ∧ ∀ L, H < L → L = ⊤) ∧ IsGreatest {L | L ≤ H ∧ L ≤ K} (H ⊓ K) ∧
      ((∀ x, x ∈ H → x ∈ K → x = 1) ↔ H ⊓ K = ⊥) ∧
      IsLeast {L | H ≤ L ∧ K ≤ L} (Subgroup.closure ((H : Set G) ∪ K))) ∧
    (∀ (G G' : Type*) [Group G] [Group G'], Nat.card G = 2 → Nat.card G' = 3 →
      Nonempty (Subgroup G ≃o Subgroup G')) ∧
    (Nonempty (Subgroup S3 ≃o AddSubgroup (ZMod 3 × ZMod 3)) ∧ ∃ x y : S3, x * y ≠ y * x) := by
  have non : ∃ x y : S3, x * y ≠ y * x := by decide
  refine ⟨fun G G' _ _ f => ⟨?_, fun H K => ?_, fun H K => ?_⟩, fun h => ?_, fun h => ?_,
    fun G _ H K => ⟨Iff.rfl, ⟨⟨inf_le_left, inf_le_right⟩, fun L h => le_inf h.1 h.2⟩, meet H K, ?_⟩,
    fun G G' _ _ h h' => prime_pattern (h ▸ Nat.prime_two) (h' ▸ Nat.prime_three),
    ⟨s3_nine.map fun f => f.trans AddSubgroup.toSubgroup.symm, non⟩⟩
  · exact Nat.card_congr (f.toEquiv.subtypeEquiv fun M => (f.isCoatom_iff M).symm)
  · rw [meet, meet, ← map_inf, map_eq_bot_iff]
  · simp only [Subgroup.closure_union, Subgroup.closure_eq, map_sup]
  · have := h (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) (prime_pattern
      (by change (Nat.card (ZMod 2)).Prime; rw [Nat.card_zmod]; norm_num)
      (by change (Nat.card (ZMod 3)).Prime; rw [Nat.card_zmod]; norm_num))
    change Nat.card (ZMod 2) = Nat.card (ZMod 3) at this
    rw [Nat.card_zmod, Nat.card_zmod] at this
    omega
  · obtain ⟨x, y, ne⟩ := non
    exact ne ((h S3 Nine s3_nine).2 mul_comm x y)
  · rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    exact ⟨⟨le_sup_left, le_sup_right⟩, fun L h => sup_le h.1 h.2⟩

/-! ### One inside the other -/

/-- Drill `dev.grp.order.subgroup-lattice.hidden-names/chains-of-subgroups`. Modulo `9` and modulo `16` one of
any two subgroups contains the other; modulo `10`, for the pairs modulo `3`, and in `ℤ` this fails. The
numbers of elements that occur are `1, 3, 9` and `1, 2, 4, 8, 16`. The pairs of subgroups that the
explanation names have the numbers of elements given, and neither contains the other. -/
theorem chains_of_subgroups :
    ((∀ H K : AddSubgroup (ZMod 9), H ≤ K ∨ K ≤ H) ∧ (¬ ∀ H K : AddSubgroup (ZMod 10), H ≤ K ∨ K ≤ H) ∧
      (∀ H K : AddSubgroup (ZMod 16), H ≤ K ∨ K ≤ H) ∧
      (¬ ∀ H K : AddSubgroup (ZMod 3 × ZMod 3), H ≤ K ∨ K ≤ H) ∧
      ¬ ∀ H K : AddSubgroup ℤ, H ≤ K ∨ K ≤ H) ∧
    (Set.range (fun H : AddSubgroup (ZMod 9) => Nat.card H) = {1, 3, 9} ∧
      Set.range (fun H : AddSubgroup (ZMod 16) => Nat.card H) = {1, 2, 4, 8, 16}) ∧
    (∃ H K : AddSubgroup (ZMod 10), Nat.card H = 2 ∧ Nat.card K = 5 ∧ ¬ H ≤ K ∧ ¬ K ≤ H) ∧
    (Nat.card (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) = 3 ∧
      Nat.card (AddSubgroup.zmultiples ((0, 1) : ZMod 3 × ZMod 3)) = 3 ∧
      ¬ AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3) ≤ AddSubgroup.zmultiples (0, 1) ∧
      ¬ AddSubgroup.zmultiples ((0, 1) : ZMod 3 × ZMod 3) ≤ AddSubgroup.zmultiples (1, 0)) ∧
    (¬ AddSubgroup.zmultiples (2 : ℤ) ≤ AddSubgroup.zmultiples 3 ∧
      ¬ AddSubgroup.zmultiples (3 : ℤ) ≤ AddSubgroup.zmultiples 2) := by
  have r9 := residues 9
  have r10 := residues 10
  have r16 := residues 16
  obtain ⟨H, hH⟩ := r10.ex 2 (by norm_num)
  obtain ⟨K, hK⟩ := r10.ex 5 (by norm_num)
  have a : ¬ H ≤ K := by rw [r10.le, hH, hK]; norm_num
  have b : ¬ K ≤ H := by rw [r10.le, hH, hK]; norm_num
  have o : addOrderOf ((1, 0) : ZMod 3 × ZMod 3) = 3 := addOrderOf_eq_prime (by decide) (by decide)
  have o' : addOrderOf ((0, 1) : ZMod 3 × ZMod 3) = 3 := addOrderOf_eq_prime (by decide) (by decide)
  have x : ¬ AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3) ≤ AddSubgroup.zmultiples (0, 1) := by
    rw [AddSubgroup.zmultiples_le]
    rintro ⟨k, hk⟩
    have := congrArg Prod.fst hk
    simp at this
  have y : ¬ AddSubgroup.zmultiples ((0, 1) : ZMod 3 × ZMod 3) ≤ AddSubgroup.zmultiples (1, 0) := by
    rw [AddSubgroup.zmultiples_le]
    rintro ⟨k, hk⟩
    have := congrArg Prod.snd hk
    simp at this
  have u : ¬ AddSubgroup.zmultiples (2 : ℤ) ≤ AddSubgroup.zmultiples 3 := by
    rw [Int.zmultiples_le_zmultiples_iff]; norm_num
  have v : ¬ AddSubgroup.zmultiples (3 : ℤ) ≤ AddSubgroup.zmultiples 2 := by
    rw [Int.zmultiples_le_zmultiples_iff]; norm_num
  have d9 : Nat.divisors 9 = {1, 3, 9} := by decide +kernel
  have d16 : Nat.divisors 16 = {1, 2, 4, 8, 16} := by decide +kernel
  exact ⟨⟨r9.chain Nat.prime_three (k := 2) (by norm_num), fun h => (h H K).elim a b,
    r16.chain Nat.prime_two (k := 4) (by norm_num), fun h => (h _ _).elim x y, fun h => (h _ _).elim u v⟩,
    ⟨by rw [r9.range, d9]; simp, by rw [r16.range, d16]; simp⟩, ⟨H, K, hH, hK, a, b⟩,
    ⟨by rw [Nat.card_zmultiples, o], by rw [Nat.card_zmultiples, o'], x, y⟩, u, v⟩

/-- A subgroup whose index is a prime number is maximal. -/
theorem maximal_of_index {G : Type*} [Group G] (H : Subgroup G) (h : H.index.Prime) : IsCoatom H := by
  refine ⟨fun e => h.ne_one (by rw [e, Subgroup.index_top]), fun K l => ?_⟩
  have e := Subgroup.relIndex_mul_index l.le
  rcases (Nat.dvd_prime h).1 (Dvd.intro_left _ e) with i | i
  · exact Subgroup.index_eq_one.1 i
  · rw [i] at e
    have : H.relIndex K = 1 := Nat.eq_of_mul_eq_mul_right h.pos (e.trans (one_mul _).symm)
    exact absurd (Subgroup.relIndex_eq_one.1 this) l.not_ge

/-- A finite cyclic group has a subgroup of index `p` for each prime `p` that divides the order, and it is
maximal. -/
theorem index_prime (G : Type*) [Group G] [Finite G] [IsCyclic G] (p : ℕ) (pr : p.Prime)
    (d : p ∣ Nat.card G) : ∃ H : Subgroup G, H.index = p ∧ IsCoatom H := by
  obtain ⟨m, hm⟩ := d
  obtain ⟨H, hH⟩ := (cyclic (G := G)).ex m (Dvd.intro_left _ hm.symm)
  have hH : Nat.card H = m := hH
  have m0 : 0 < m := hH ▸ Nat.card_pos
  have i : H.index = p := by
    have := H.card_mul_index
    rw [hH, hm, mul_comm] at this
    exact Nat.eq_of_mul_eq_mul_right m0 this
  exact ⟨H, i, maximal_of_index H (i ▸ pr)⟩

/-- The steps of the explanation, for a finite group with only one maximal subgroup `M`. -/
theorem only_one (G : Type*) [Group G] [Finite G] (M : Subgroup G) (hM : IsCoatom M)
    (only : ∀ L, IsCoatom L → L = M) :
    (∃ g, g ∉ M) ∧ (∀ g, g ∉ M → Subgroup.zpowers g = ⊤) ∧ IsCyclic G ∧
      ∃ p k, p.Prime ∧ Nat.card G = p ^ k := by
  have ex : ∃ g, g ∉ M := by
    by_contra c
    push Not at c
    exact hM.1 (eq_top_iff.2 fun g _ => c g)
  have gen : ∀ g, g ∉ M → Subgroup.zpowers g = ⊤ := fun g hg => by
    by_contra c
    obtain ⟨L, hL, le⟩ := maximal_above_finite _ c
    exact hg (only L hL ▸ le (Subgroup.mem_zpowers g))
  obtain ⟨g, hg⟩ := ex
  have cyc : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.2 ⟨g, gen g hg⟩
  refine ⟨⟨g, hg⟩, gen, cyc, ?_⟩
  have c1 : Nat.card G ≠ 1 := fun e => by
    have := (Nat.card_eq_one_iff_unique.1 e).1
    exact hg (Subsingleton.elim 1 g ▸ M.one_mem)
  refine ⟨(Nat.card G).minFac, _, Nat.minFac_prime c1,
    Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {q} hq d => ?_⟩
  obtain ⟨H, i, h⟩ := index_prime G q hq d
  obtain ⟨K, j, k⟩ := index_prime G _ (Nat.minFac_prime c1) (Nat.minFac_dvd _)
  rw [← i, ← j, only H h, only K k]

/-- Drill `dev.grp.order.subgroup-lattice.hidden-names/one-maximal-one-line`. If a finite group has exactly one
maximal subgroup, then one of any two of its subgroups contains the other. Each proper subgroup of a finite
group lies in a maximal one, each element outside the only maximal subgroup generates the group, the group
is cyclic, and its order is a power of a prime number. In a finite cyclic group there is a subgroup of index
`p` for each prime `p` that divides the order, and it is maximal. If the order of a cyclic group is a power of a
prime number, there is exactly one subgroup for each divisor, one contains another exactly when the numbers of
elements divide, and of two such numbers one divides the other. The residues modulo `8` have exactly one maximal
subgroup. -/
theorem one_maximal_one_line :
    (∀ (G : Type*) [Group G] [Finite G], (∃! M : Subgroup G, IsCoatom M) →
      ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ → ∃ M, IsCoatom M ∧ H ≤ M) ∧
    (∀ (G : Type*) [Group G] [Finite G] (M : Subgroup G), IsCoatom M → (∀ L, IsCoatom L → L = M) →
      (∃ g, g ∉ M) ∧ (∀ g, g ∉ M → Subgroup.zpowers g = ⊤) ∧ IsCyclic G ∧
        ∃ p k, p.Prime ∧ Nat.card G = p ^ k) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G] (p : ℕ), p.Prime → p ∣ Nat.card G →
      ∃ H : Subgroup G, H.index = p ∧ IsCoatom H) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G] (p k : ℕ), p.Prime → Nat.card G = p ^ k →
      (∀ d, d ∣ Nat.card G → ∃! H : Subgroup G, Nat.card H = d) ∧
      ∀ H K : Subgroup G, (H ≤ K ↔ Nat.card H ∣ Nat.card K) ∧
        (Nat.card H ∣ Nat.card K ∨ Nat.card K ∣ Nat.card H)) ∧
    (∃! M : AddSubgroup (ZMod 8), IsCoatom M) := by
  refine ⟨fun G _ _ ⟨M, hM, only⟩ => ?_, fun _ _ _ => maximal_above_finite, only_one, index_prime,
    fun G _ _ _ p k pr e => ⟨fun d hd => cyclic.unique hd, fun H K => ⟨cyclic.le H K,
      (cyclic.chain pr e H K).imp (cyclic.le H K).1 (cyclic.le K H).1⟩⟩, ?_⟩
  · obtain ⟨-, -, cyc, p, k, pr, e⟩ := only_one G M hM only
    exact (cyclic (G := G)).chain pr e
  · refine ⟨AddSubgroup.zmultiples ((2 : ℕ) : ZMod 8), (mod_maximal 8 _).2 ⟨2, by norm_num, by norm_num, rfl⟩,
      fun M hM => ?_⟩
    obtain ⟨p, pr, d, rfl⟩ := (mod_maximal 8 M).1 hM
    rw [(Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).1 (pr.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from d))]

/-! ### Like the subsets of a set -/

/-- The members of `P` are arranged like the subsets of a finite set with `k` elements. -/
def LikeSubsets (P : Type*) [PartialOrder P] (k : ℕ) : Prop :=
  ∃ X : Type, Finite X ∧ Nat.card X = k ∧ Nonempty (P ≃o Set X)

/-- Then there are `2 ^ k` of them. -/
theorem LikeSubsets.card {P : Type*} [PartialOrder P] {k : ℕ} (h : LikeSubsets P k) :
    Nat.card P = 2 ^ k := by
  obtain ⟨X, _, rfl, ⟨f⟩⟩ := h
  have := Fintype.ofFinite X
  classical
  rw [Nat.card_congr f.toEquiv, Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

/-- If `n` is a product of different primes, the divisors of `n` are arranged like the sets of these primes. -/
theorem ByDivisors.like {P : Type*} [PartialOrder P] {c : P → ℕ} {n : ℕ} (h : ByDivisors P c n)
    (sq : Squarefree n) : LikeSubsets P n.primeFactors.card := by
  classical
  have prod : ∀ H, ∏ p ∈ (c H).primeFactors, p = c H := fun H =>
    Nat.prod_primeFactors_of_squarefree (sq.squarefree_of_dvd (h.dvd H))
  let f : P → Set {p // p ∈ n.primeFactors} := fun H => {p | p.1 ∣ c H}
  have le : ∀ H K, f H ⊆ f K ↔ H ≤ K := fun H K => by
    rw [h.le]
    refine ⟨fun s => ?_, fun d p hp => dvd_trans hp d⟩
    rw [← prod H, ← prod K]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    have hp' := Nat.mem_primeFactors.1 hp
    have pn : p ∈ n.primeFactors := Nat.mem_primeFactors.2 ⟨hp'.1, hp'.2.1.trans (h.dvd H), h.pos⟩
    have : (⟨p, pn⟩ : {p // p ∈ n.primeFactors}) ∈ f K := s hp'.2.1
    exact Nat.mem_primeFactors.2 ⟨hp'.1, this, fun z => h.pos (Nat.eq_zero_of_zero_dvd (z ▸ h.dvd K))⟩
  have bij : Function.Bijective f := by
    refine ⟨fun H K e => le_antisymm ((le _ _).1 e.le) ((le _ _).1 e.ge), fun s => ?_⟩
    let T := n.primeFactors.filter fun p => ∃ hp, (⟨p, hp⟩ : {p // p ∈ n.primeFactors}) ∈ s
    obtain ⟨H, hH⟩ := h.ex (∏ p ∈ T, p) (by
      conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree sq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
    refine ⟨H, Set.ext fun ⟨p, hp⟩ => ?_⟩
    have pr := Nat.prime_of_mem_primeFactors hp
    change p ∣ c H ↔ _
    rw [hH, Prime.dvd_finsetProd_iff (Nat.Prime.prime pr)]
    constructor
    · rintro ⟨q, hq, d⟩
      obtain ⟨hq, hq', m⟩ := Finset.mem_filter.1 hq
      obtain rfl := (Nat.prime_dvd_prime_iff_eq pr (Nat.prime_of_mem_primeFactors hq)).1 d
      exact m
    · exact fun m => ⟨p, Finset.mem_filter.2 ⟨hp, hp, m⟩, dvd_rfl⟩
  exact ⟨{p // p ∈ n.primeFactors}, inferInstance, by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe], ⟨⟨Equiv.ofBijective f bij, fun {H K} => le H K⟩⟩⟩

/-- Drill `dev.grp.order.subgroup-lattice.hidden-names/subgroups-and-divisors`. Every cyclic group of order `42`,
`210`, `20` or `24` has `8`, `16`, `6` or `8` subgroups. Every finite cyclic group has exactly one subgroup for
each positive divisor of its order, and no others. The divisors are those of the explanation. The groups of order `24`
and `42` have equally many subgroups, but not the same pattern. -/
theorem subgroups_and_divisors :
    (∀ (G : Type*) [Group G] [IsCyclic G], (Nat.card G = 42 → Nat.card (Subgroup G) = 8) ∧
      (Nat.card G = 210 → Nat.card (Subgroup G) = 16) ∧ (Nat.card G = 20 → Nat.card (Subgroup G) = 6) ∧
      (Nat.card G = 24 → Nat.card (Subgroup G) = 8)) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G], (∀ H : Subgroup G, Nat.card H ∣ Nat.card G) ∧
      ∀ d, d ∣ Nat.card G → ∃! H : Subgroup G, Nat.card H = d) ∧
    (42 = 2 * 3 * 7 ∧ 210 = 2 * 3 * 5 * 7 ∧ (Nat.divisors 42).card = 2 ^ 3 ∧
      (Nat.divisors 210).card = 2 ^ 4 ∧ Nat.divisors 20 = {1, 2, 4, 5, 10, 20} ∧
      Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24}) ∧
    (∀ (G G' : Type*) [Group G] [IsCyclic G] [Group G'] [IsCyclic G'], Nat.card G = 24 → Nat.card G' = 42 →
      IsEmpty (Subgroup G ≃o Subgroup G')) := by
  have d42 : (Nat.divisors 42).card = 8 := by decide +kernel
  have d210 : (Nat.divisors 210).card = 16 := by decide +kernel
  have d20 : Nat.divisors 20 = {1, 2, 4, 5, 10, 20} := by decide +kernel
  have d24 : Nat.divisors 24 = {1, 2, 3, 4, 6, 8, 12, 24} := by decide +kernel
  refine ⟨fun G _ _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    fun G _ _ _ => ⟨cyclic.dvd, fun d hd => cyclic.unique hd⟩,
    ⟨by norm_num, by norm_num, d42, d210, d20, d24⟩, fun G G' _ _ _ _ h h' => ⟨fun f => ?_⟩⟩
  · have := Nat.finite_of_card_ne_zero (h ▸ by norm_num : Nat.card G ≠ 0)
    rw [card_subgroups_cyclic, h, d42]
  · have := Nat.finite_of_card_ne_zero (h ▸ by norm_num : Nat.card G ≠ 0)
    rw [card_subgroups_cyclic, h, d210]
  · have := Nat.finite_of_card_ne_zero (h ▸ by norm_num : Nat.card G ≠ 0)
    rw [card_subgroups_cyclic, h, d20]; rfl
  · have := Nat.finite_of_card_ne_zero (h ▸ by norm_num : Nat.card G ≠ 0)
    rw [card_subgroups_cyclic, h, d24]; rfl
  · have := Nat.finite_of_card_ne_zero (h ▸ by norm_num : Nat.card G ≠ 0)
    have := Nat.finite_of_card_ne_zero (h' ▸ by norm_num : Nat.card G' ≠ 0)
    have e := lines_congr f
    rw [cyclic.card_lines, cyclic.card_lines, h, h'] at e
    exact absurd e (by decide +kernel)

/-- The only subgroup of a group with one element is arranged like the only subset of the empty set. -/
theorem like_trivial (G : Type*) [Group G] (h : Nat.card G = 1) : LikeSubsets (Subgroup G) 0 := by
  have := (Nat.card_eq_one_iff_unique.1 h).1
  have l := (cyclic (G := G)).like (by rw [h]; exact squarefree_one)
  rwa [h, Nat.primeFactors_one, Finset.card_empty] at l

/-- Drill `dev.grp.order.subgroup-lattice.hidden-names/arranged-like-subsets`. Modulo `30`, modulo `7`, and in
every group with one element, the subgroups are arranged like the subsets of a set with `3`, `1` and `0`
elements. Modulo `12` and in every group `{e, a, b, c}` as described they are not arranged like the subsets of
any finite set: there are `6` and `5` subgroups, and neither is a power of two. There is such a group. -/
theorem arranged_like_subsets :
    ((∃ k, LikeSubsets (AddSubgroup (ZMod 30)) k) ∧ (¬ ∃ k, LikeSubsets (AddSubgroup (ZMod 12)) k) ∧
      (∃ k, LikeSubsets (AddSubgroup (ZMod 7)) k) ∧
      (∀ (G : Type*) [Group G] (a b c : G), IsFour a b c → ¬ ∃ k, LikeSubsets (Subgroup G) k) ∧
      ∀ (G : Type*) [Group G], Nat.card G = 1 → ∃ k, LikeSubsets (Subgroup G) k) ∧
    (LikeSubsets (AddSubgroup (ZMod 30)) 3 ∧ LikeSubsets (AddSubgroup (ZMod 7)) 1 ∧
      ∀ (G : Type*) [Group G], Nat.card G = 1 → LikeSubsets (Subgroup G) 0) ∧
    (Nat.card (AddSubgroup (ZMod 12)) = 6 ∧
      (∀ (G : Type*) [Group G] (a b c : G), IsFour a b c → Nat.card (Subgroup G) = 5) ∧
      ∀ k : ℕ, 2 ^ k ≠ 6 ∧ 2 ^ k ≠ 5) ∧
    (∀ (P : Type*) [PartialOrder P] (k : ℕ), LikeSubsets P k → Nat.card P = 2 ^ k) ∧
    (∃ a b c : Multiplicative (ZMod 2 × ZMod 2), IsFour a b c) := by
  have pow : ∀ k : ℕ, 2 ^ k ≠ 6 ∧ 2 ^ k ≠ 5 := fun k => by
    rcases lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · have := Nat.pow_le_pow_right (n := 2) (by norm_num) h
      omega
  have c12 : Nat.card (AddSubgroup (ZMod 12)) = 6 := by rw [(residues 12).card]; decide +kernel
  have p30 : (Nat.primeFactors 30).card = 3 := by decide +kernel
  have p7 : (Nat.primeFactors 7).card = 1 := by decide +kernel
  have l30 := (residues 30).like (by decide +kernel)
  have l7 := (residues 7).like (by decide +kernel)
  rw [p30] at l30
  rw [p7] at l7
  exact ⟨⟨⟨3, l30⟩, fun ⟨k, l⟩ => (pow k).1 (l.card.symm.trans c12), ⟨1, l7⟩,
    fun G _ a b c h ⟨k, l⟩ => (pow k).2 (l.card.symm.trans (four_card h)), fun G _ h => ⟨0, like_trivial G h⟩⟩,
    ⟨l30, l7, like_trivial⟩, ⟨c12, fun G _ a b c h => four_card h, pow⟩, fun P _ k h => h.card, four_exists⟩

/-! ### The second group of order sixteen -/

/-- Drill `dev.grp.order.subgroup-lattice.hidden-names/multiply-in-the-second-group`. In every group with such
elements `a` and `b` the exponents are `6`, `4`, `2`, `5`, and no other `k` with `0 ≤ k ≤ 7` is right. Every `b`
that passes `a ^ k` turns it into `a ^ (5 * k)`, and `a ^ 25 = a`. There is such a group: the maps `x ↦ x + 1`
and `x ↦ 5 x` of the residues modulo `8`. -/
theorem multiply_in_the_second_group :
    (∀ (G : Type*) [Group G] (a b : G), orderOf a = 8 → orderOf b = 2 → b * a = a ^ 5 * b →
      (∀ k ≤ 7, ((a * b) ^ 2 = a ^ k ↔ k = 6) ∧ ((a * b) ^ 4 = a ^ k ↔ k = 4) ∧
        (b * a ^ 2 * b = a ^ k ↔ k = 2) ∧ (b * a * b = a ^ k ↔ k = 5)) ∧
      (∀ k : ℕ, b * a ^ k = a ^ (5 * k) * b) ∧ a ^ 25 = a) ∧
    (∃ a b : Equiv.Perm (ZMod 8), (∀ x, a x = x + 1) ∧ (∀ x, b x = 5 * x) ∧
      orderOf a = 8 ∧ orderOf b = 2 ∧ b * a = a ^ 5 * b) := by
  refine ⟨fun G _ a b ha hb r => ?_, Equiv.addRight 1, ⟨fun x => 5 * x, fun x => 5 * x, by decide, by decide⟩,
    fun x => rfl, fun x => rfl, ?_, orderOf_eq_prime (by decide +kernel) (by decide +kernel),
    by decide +kernel⟩
  · have a8 : a ^ 8 = 1 := ha ▸ pow_orderOf_eq_one a
    have b2 : b * b = 1 := by rw [← pow_two]; exact hb ▸ pow_orderOf_eq_one b
    have pass : ∀ k : ℕ, b * a ^ k = a ^ (5 * k) * b := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← mul_assoc, ih, mul_assoc, r, ← mul_assoc, ← pow_add, mul_add, mul_one]
    have red : ∀ m : ℕ, a ^ m = a ^ (m % 8) := fun m => by rw [← ha, pow_mod_orderOf]
    have uniq : ∀ {x : G} {m : ℕ}, x = a ^ m → m ≤ 7 → ∀ k ≤ 7, (x = a ^ k ↔ k = m) := by
      rintro x m rfl hm k hk
      refine ⟨fun e => (pow_injOn_Iio_orderOf (x := a) ?_ ?_ e).symm, fun e => by rw [e]⟩
      · rw [ha]; exact Set.mem_Iio.2 (by omega)
      · rw [ha]; exact Set.mem_Iio.2 (by omega)
    have s : (a * b) ^ 2 = a ^ 6 := by
      calc (a * b) ^ 2 = a * (b * a) * b := by rw [pow_two]; group
        _ = a ^ 6 * (b * b) := by rw [r]; group
        _ = a ^ 6 := by rw [b2, mul_one]
    have f : (a * b) ^ 4 = a ^ 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, s, ← pow_mul, red]
    have t : b * a ^ 2 * b = a ^ 2 := by rw [pass, mul_assoc, b2, mul_one, red]
    have u : b * a * b = a ^ 5 := by rw [r, mul_assoc, b2, mul_one]
    exact ⟨fun k hk => ⟨uniq s (by norm_num) k hk, uniq f (by norm_num) k hk, uniq t (by norm_num) k hk,
      uniq u (by norm_num) k hk⟩, pass, by rw [red]; exact pow_one a⟩
  · exact orderOf_eq_prime_pow (p := 2) (n := 2) (by decide +kernel) (by decide +kernel)

/-! ### Like each of its parts -/

/-- The complex numbers `z` with `z ^ (2 ^ n) = 1` for some `n`, under multiplication. -/
def roots : Subgroup ℂˣ where
  carrier := {z | ∃ n : ℕ, z ^ 2 ^ n = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hm, one_pow, one_mul, mul_comm, pow_mul, hn, one_pow]
  inv_mem' := by
    rintro x ⟨m, hm⟩
    exact ⟨m, by rw [inv_pow, hm, inv_one]⟩

/-- There are infinitely many of them. -/
theorem roots_infinite : Infinite roots := by
  have ex : ∀ n : ℕ, ∃ z : roots, orderOf z = 2 ^ n := fun n => by
    have h := Complex.isPrimitiveRoot_exp (2 ^ n) (by positivity)
    obtain ⟨u, hu⟩ := h.isUnit (by positivity)
    have o : orderOf u = 2 ^ n := by rw [← orderOf_units, hu, ← h.eq_orderOf]
    exact ⟨⟨u, n, o ▸ pow_orderOf_eq_one u⟩, (Subgroup.orderOf_coe _).symm.trans o⟩
  choose z hz using ex
  exact Infinite.of_injective z fun m n e =>
    Nat.pow_right_injective le_rfl (by change 2 ^ m = 2 ^ n; rw [← hz, ← hz, e])

/-- They are not the powers of one of them. -/
theorem roots_not_cyclic : ¬ IsCyclic roots := by
  intro h
  obtain ⟨⟨g, n, hn⟩, hg⟩ := IsCyclic.exists_generator (α := roots)
  have := roots_infinite
  have o := Infinite.orderOf_eq_zero_of_forall_mem_zpowers hg
  exact orderOf_eq_zero_iff'.1 o (2 ^ n) (by positivity) (Subtype.ext hn)

theorem rat_not_cyclic : ¬ IsAddCyclic ℚ := by
  rintro ⟨q, hq⟩
  have q0 : q ≠ 0 := by
    rintro rfl
    obtain ⟨k, hk⟩ := hq 1
    simp at hk
  obtain ⟨k, hk⟩ := hq (q / 2)
  have hk : (k : ℚ) * q = q / 2 := by simpa [zsmul_eq_mul] using hk
  have : (k : ℚ) * 2 = 1 := by field_simp at hk; linarith
  have : k * 2 = 1 := by exact_mod_cast this
  omega

theorem pairs_not_cyclic : ¬ IsAddCyclic (ℤ × ℤ) := by
  rintro ⟨⟨x, y⟩, h⟩
  obtain ⟨k, hk⟩ := h (1, 0)
  obtain ⟨l, hl⟩ := h (0, 1)
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hk hl
  rcases mul_eq_zero.1 hk.2 with e | e
  · simp [e] at hk
  · simp [e] at hl

/-- Drill `dev.grp.order.subgroup-lattice.hidden-names/isomorphic-to-its-subgroups`. All four groups are
infinite. `ℤ` is isomorphic to each of its subgroups other than `{0}`; the other three groups are not. A
subgroup of `ℤ` other than `{0}` consists of the multiples of some `n ≥ 1`, and `k ↦ n k` is an isomorphism onto
it. The others are not cyclic but have the cyclic subgroups `ℤ`, `⟨(1, 0)⟩` and `{1, -1}`, to which they are not
isomorphic. An infinite group with the property is cyclic, and conversely. -/
theorem isomorphic_to_its_subgroups :
    ((∀ H : AddSubgroup ℤ, H ≠ ⊥ → Nonempty (H ≃+ ℤ)) ∧
      (¬ ∀ H : AddSubgroup ℚ, H ≠ ⊥ → Nonempty (H ≃+ ℚ)) ∧
      (¬ ∀ H : AddSubgroup (ℤ × ℤ), H ≠ ⊥ → Nonempty (H ≃+ ℤ × ℤ)) ∧
      ¬ ∀ H : Subgroup roots, H ≠ ⊥ → Nonempty (H ≃* roots)) ∧
    (Infinite ℤ ∧ Infinite ℚ ∧ Infinite (ℤ × ℤ) ∧ Infinite roots) ∧
    (∀ H : AddSubgroup ℤ, H ≠ ⊥ → ∃ n : ℤ, 1 ≤ n ∧ H = AddSubgroup.zmultiples n ∧
      ∃ f : ℤ ≃+ H, ∀ k, (f k : ℤ) = n * k) ∧
    (¬ IsAddCyclic ℚ ∧ ¬ IsAddCyclic (ℤ × ℤ) ∧ ¬ IsCyclic roots) ∧
    (AddSubgroup.zmultiples (1 : ℚ) ≠ ⊥ ∧ IsEmpty (AddSubgroup.zmultiples (1 : ℚ) ≃+ ℚ) ∧
      AddSubgroup.zmultiples ((1, 0) : ℤ × ℤ) ≠ ⊥ ∧
      IsEmpty (AddSubgroup.zmultiples ((1, 0) : ℤ × ℤ) ≃+ ℤ × ℤ) ∧
      ∃ H : Subgroup roots, H ≠ ⊥ ∧ (∀ z : roots, z ∈ H ↔ (z : ℂˣ) = 1 ∨ (z : ℂˣ) = -1) ∧
        Finite H ∧ IsCyclic H ∧ IsEmpty (H ≃* roots)) ∧
    (∀ (G : Type*) [Group G] [Infinite G],
      IsCyclic G ↔ ∀ H : Subgroup G, H ≠ ⊥ → Nonempty (H ≃* G)) := by
  have int : ∀ H : AddSubgroup ℤ, H ≠ ⊥ → ∃ n : ℤ, 1 ≤ n ∧ H = AddSubgroup.zmultiples n ∧
      ∃ f : ℤ ≃+ H, ∀ k, (f k : ℤ) = n * k := fun H hH => by
    obtain ⟨n, rfl⟩ := JustBeforeEverything.int_subgroup H
    have n0 : (n : ℤ) ≠ 0 := fun e => hH (by rw [e, AddSubgroup.zmultiples_zero_eq_bot])
    refine ⟨n, by omega, rfl, AddEquiv.ofBijective
      ((AddMonoidHom.mulLeft (n : ℤ)).codRestrict _ fun k => Int.mem_zmultiples_iff.2 (Dvd.intro _ rfl))
      ⟨fun x y e => mul_left_cancel₀ n0 (congrArg Subtype.val e), fun ⟨x, hx⟩ => ?_⟩, fun k => rfl⟩
    obtain ⟨k, rfl⟩ := Int.mem_zmultiples_iff.1 hx
    exact ⟨k, rfl⟩
  have q1 : AddSubgroup.zmultiples (1 : ℚ) ≠ ⊥ := by simp
  have q2 : IsEmpty (AddSubgroup.zmultiples (1 : ℚ) ≃+ ℚ) :=
    ⟨fun f => rat_not_cyclic (isAddCyclic_of_surjective f f.surjective)⟩
  have z1 : AddSubgroup.zmultiples ((1, 0) : ℤ × ℤ) ≠ ⊥ := by simp
  have z2 : IsEmpty (AddSubgroup.zmultiples ((1, 0) : ℤ × ℤ) ≃+ ℤ × ℤ) :=
    ⟨fun f => pairs_not_cyclic (isAddCyclic_of_surjective f f.surjective)⟩
  let m : roots := ⟨-1, 1, by simp⟩
  have m2 : m ^ 2 = 1 := Subtype.ext (by simp [m])
  have m1 : m ≠ 1 := fun e => by
    have := congrArg (fun z : roots => ((z : ℂˣ) : ℂ)) e
    norm_num [m] at this
  have r1 : Subgroup.zpowers m ≠ ⊥ := by rwa [Ne, Subgroup.zpowers_eq_bot]
  have r2 : IsEmpty (Subgroup.zpowers m ≃* roots) :=
    ⟨fun f => roots_not_cyclic (isCyclic_of_surjective f f.surjective)⟩
  refine ⟨⟨fun H hH => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨inferInstance, inferInstance, inferInstance, roots_infinite⟩, int,
    ⟨rat_not_cyclic, pairs_not_cyclic, roots_not_cyclic⟩,
    ⟨q1, q2, z1, z2, Subgroup.zpowers m, r1, fun z => ?_, ?_, inferInstance, r2⟩,
    fun G _ _ => Arche.Lessons.Foundations.MixedSheet.infiniteCyclicBySubgroups⟩
  · obtain ⟨n, -, -, f, -⟩ := int H hH
    exact ⟨f.symm⟩
  · exact (h _ q1).elim q2.false
  · exact (h _ z1).elim z2.false
  · exact (h _ r1).elim r2.false
  · rw [mem_powers m2, Subtype.ext_iff, Subtype.ext_iff]; rfl
  · refine Nat.finite_of_card_ne_zero ?_
    rw [Nat.card_zpowers, orderOf_eq_prime m2 m1]; norm_num

end Arche.Drills.Items.HiddenNames
