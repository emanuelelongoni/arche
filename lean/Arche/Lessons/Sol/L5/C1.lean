import Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder
import Arche.Lessons.Catalogue.Sylow.ForcedOrders
import Arche.Lessons.Catalogue.Sylow.OrderThirty
import Arche.Lessons.Catalogue.Sylow.DihedralGroups
import Mathlib

/-!
Certificates for worked solutions on Sylow subgroups: conjugacy and counting, and counting elements.
-/

namespace Arche.Lessons.Sol.L5.C1

open Subgroup MulAction
open scoped Pointwise

universe u

/-! ### General lemmas -/

/-- The number of Sylow `p`-subgroups from the number of elements of order `p`. -/
lemma nsyl {G : Type*} [Group G] [Finite G] {p n c : ℕ} (hp : p.Prime) (h1 : p ∣ Nat.card G)
    (h2 : ¬ p ^ 2 ∣ Nat.card G) (hc : {x : G | orderOf x = p}.ncard = c) (e : c = n * (p - 1)) :
    Nat.card (Sylow p G) = n := by
  have h := ((Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder.certificate (G := G) hp).2.2.1
    h1 h2).2
  rw [hc, e] at h
  exact (Nat.eq_of_mul_eq_mul_right (by have := hp.one_lt; omega) h).symm

lemma order_count {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p c : ℕ} [Fact p.Prime]
    (h : (Finset.univ.filter fun x : G => x ^ p = 1 ∧ x ≠ 1).card = c) :
    {x : G | orderOf x = p}.ncard = c := by
  rw [← h, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [orderOf_eq_prime_iff]

lemma syl_card {G : Type*} [Group G] [Finite G] {p n m : ℕ} [Fact p.Prime]
    (h : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P.toSubgroup = p ^ n :=
  (Arche.Lessons.Sylow.ConjugateAndCounted.fullOrder h hm).1 P

/-- In a `p`-group every prime has exactly one Sylow subgroup. -/
lemma pgroup_unique {G : Type*} [Group G] [Finite G] {p k q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : Nat.card G = p ^ k) : Nat.card (Sylow q G) = 1 := by
  have key : ∀ S T : Sylow q G, S = T := by
    intro S T
    apply Sylow.ext
    by_cases e : q = p
    · subst e
      have t : IsPGroup q (⊤ : Subgroup G) := (IsPGroup.of_card h).to_subgroup _
      rw [← S.maximal_isPGroup.eq_of_ge t le_top, ← T.maximal_isPGroup.eq_of_ge t le_top]
    · have bot : ∀ U : Sylow q G, (U : Subgroup G) = ⊥ := by
        intro U
        have := Fact.mk hq
        obtain ⟨j, hj⟩ := IsPGroup.iff_card.mp U.isPGroup
        have d : q ^ j ∣ p ^ k := hj ▸ h ▸ card_subgroup_dvd_card _
        rcases Nat.eq_zero_or_pos j with rfl | pos
        · exact card_eq_one.mp (by simpa using hj)
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow
            ((dvd_pow_self q pos.ne').trans d))) e
      rw [bot S, bot T]
  have : Subsingleton (Sylow q G) := ⟨key⟩
  have : Nonempty (Sylow q G) := Sylow.nonempty
  exact Nat.card_unique

lemma normal_of_one {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] [Finite (Sylow p G)]
    (h : Nat.card (Sylow p G) = 1) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have := (Nat.card_eq_one_iff_unique.mp h).1
  exact P.normal_of_subsingleton

/-- Two normal abelian subgroups of coprime orders whose orders multiply to `|G|`. -/
lemma comm_of_two {G : Type*} [Group G] [Finite G] (P Q : Subgroup G) [P.Normal] [Q.Normal]
    (cop : (Nat.card P).Coprime (Nat.card Q)) (prod : Nat.card P * Nat.card Q = Nat.card G)
    (hP : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a) (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) :
    ∀ x y : G, x * y = y * x := by
  have dis : Disjoint P Q := disjoint_of_coprime_natCard cop
  have top : P ⊔ Q = ⊤ := (isComplement'_of_card_mul_and_disjoint prod dis).sup_eq_top
  intro x y
  have split : ∀ z : G, ∃ a ∈ P, ∃ b ∈ Q, a * b = z := fun z =>
    mem_sup_of_normal_right.mp (top ▸ mem_top z)
  obtain ⟨a, ha, b, hb, rfl⟩ := split x
  obtain ⟨c, hc, d, hd, rfl⟩ := split y
  have cm : ∀ u ∈ P, ∀ v ∈ Q, Commute u v := fun u hu v hv =>
    commute_of_normal_of_disjoint P Q inferInstance inferInstance dis u v hu hv
  have h1 : Commute a (c * d) := Commute.mul_right (hP a ha c hc) (cm a ha d hd)
  have h2 : Commute b (c * d) := Commute.mul_right (cm c hc b hb).symm (hQ b hb d hd)
  exact (h1.mul_left h2).eq

lemma comm_prime {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (h : Nat.card G = p) :
    ∀ a b : G, a * b = b * a := by
  have := isCyclic_of_prime_card h
  intro a b
  let := IsCyclic.commGroup (α := G)
  exact mul_comm a b

lemma sub_comm {G : Type*} [Group G] {H : Subgroup G} (h : ∀ a b : H, a * b = b * a) :
    ∀ a ∈ H, ∀ b ∈ H, a * b = b * a :=
  fun a ha b hb => congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩)

/-! ### Conjugacy and counting, exercise 5 -/

/-- `x.grp.sylow.conjugacy-and-counting.05.solution`. -/
theorem fixed_coset {G : Type u} [Group G] (P H : Subgroup G) (g : G) :
    (∀ h ∈ H, (((h * g : G)) : G ⧸ P) = (g : G ⧸ P) ↔ g⁻¹ * h * g ∈ P) ∧
    (∀ h : G, g⁻¹ * h * g ∈ P ↔ h ∈ P.map (MulAut.conj g).toMonoidHom) ∧
    ((∀ h ∈ H, h • (g : G ⧸ P) = (g : G ⧸ P)) ↔ H ≤ P.map (MulAut.conj g).toMonoidHom) := by
  have one : ∀ h : G, (((h * g : G)) : G ⧸ P) = (g : G ⧸ P) ↔ g⁻¹ * h * g ∈ P := by
    intro h
    rw [eq_comm, QuotientGroup.eq, mul_assoc]
  have two : ∀ h : G, g⁻¹ * h * g ∈ P ↔ h ∈ P.map (MulAut.conj g).toMonoidHom := by
    intro h
    constructor
    · intro hh
      exact ⟨_, hh, by simp [mul_assoc]⟩
    · rintro ⟨u, hu, rfl⟩
      simpa [mul_assoc] using hu
  refine ⟨fun h _ => one h, two, ?_⟩
  exact forall₂_congr fun h _ => (one h).trans (two h)

/-! ### Conjugacy and counting, exercise 6 -/

/-- `x.grp.sylow.conjugacy-and-counting.06.solution`. -/
theorem counting_lines {G : Type u} [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G) :
    (∀ R : Sylow p G, R ∈ fixedPoints (S : Subgroup G) (Sylow p G) ↔
      (S : Subgroup G) ≤ normalizer (R : Set G)) ∧
    (∀ R : Sylow p G, (S : Subgroup G) ≤ normalizer (R : Set G) → (S : Subgroup G) ≤ R) ∧
    (∀ R : Sylow p G, (S : Subgroup G) ≤ R → S = R) ∧
    fixedPoints (S : Subgroup G) (Sylow p G) = {S} ∧
    Nat.card (fixedPoints (S : Subgroup G) (Sylow p G)) ≡ Nat.card (Sylow p G) [MOD p] ∧
    Nat.card (Sylow p G) ≡ 1 [MOD p] ∧
    (orbit G S).ncard = (normalizer (S : Set G)).index ∧
    ((S : Subgroup G).Normal → ∀ R : Sylow p G, ∀ s : (S : Subgroup G), s • R = R) ∧
    (∃ T : Sylow 2 (DihedralGroup 3), ¬ (T : Subgroup (DihedralGroup 3)).Normal) := by
  have C : ∀ R : Sylow p G, R ∈ fixedPoints (S : Subgroup G) (Sylow p G) ↔
      (S : Subgroup G) ≤ normalizer (R : Set G) := fun R =>
    (S : Subgroup G).sylow_mem_fixedPoints_iff
  have H : ∀ R : Sylow p G, (S : Subgroup G) ≤ normalizer (R : Set G) → (S : Subgroup G) ≤ R :=
    fun R h => S.isPGroup.sylow_mem_fixedPoints_iff.mp ((C R).mpr h)
  have A : ∀ R : Sylow p G, (S : Subgroup G) ≤ R → S = R := fun R h =>
    Sylow.ext (S.maximal_isPGroup.eq_of_ge R.isPGroup h).symm
  have Gl : fixedPoints (S : Subgroup G) (Sylow p G) = {S} := by
    ext R
    rw [Set.mem_singleton_iff, C]
    constructor
    · exact fun h => (A R (H R h)).symm
    · rintro rfl
      exact le_normalizer
  have D : Nat.card (fixedPoints (S : Subgroup G) (Sylow p G)) ≡ Nat.card (Sylow p G) [MOD p] :=
    (S.isPGroup.card_modEq_card_fixedPoints (Sylow p G)).symm
  refine ⟨C, H, A, Gl, D, card_sylow_modEq_one p G, ?_, ?_, ?_⟩
  · rw [← index_stabilizer, Sylow.stabilizer_eq_normalizer]
  · intro n R s
    have : Unique (Sylow p G) := Sylow.unique_of_normal S n
    exact Subsingleton.elim _ _
  · by_contra no
    push Not at no
    have h3 : Nat.card (Sylow 2 (DihedralGroup 3)) = 3 :=
      (Arche.Lessons.Catalogue.Sylow.DihedralGroups.sylow_of_dihedral (n := 3) (k := 3) (a := 1 - 1)
        (by norm_num) (by decide)).2.1.2.2.1
    obtain ⟨T⟩ := Sylow.nonempty (p := 2) (G := DihedralGroup 3)
    have : Unique (Sylow 2 (DihedralGroup 3)) := Sylow.unique_of_normal T (no T)
    rw [Nat.card_unique] at h3
    exact absurd h3 (by decide)

/-! ### Conjugacy and counting, exercise 19 -/

/-- The infinite dihedral group: the subgroup generated by a reflection is a maximal
`2`-subgroup. -/
def refl (k : ZMod 0) : Sylow 2 (DihedralGroup 0) where
  toSubgroup :=
    { carrier := {x | x = 1 ∨ x = DihedralGroup.sr k}
      one_mem' := Or.inl rfl
      mul_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl)
        · exact Or.inl (one_mul _)
        · exact Or.inr (one_mul _)
        · exact Or.inr (mul_one _)
        · exact Or.inl (DihedralGroup.sr_mul_self _)
      inv_mem' := by
        rintro a (rfl | rfl)
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right (DihedralGroup.sr_mul_self _)) }
  maximal_isPGroup := by
    refine ⟨?_, fun Q hQ le x hx => ?_⟩
    · rintro ⟨x, hx⟩
      refine ⟨1, Subtype.ext ?_⟩
      rcases hx with rfl | rfl
      · exact one_pow _
      · exact (pow_two _).trans (DihedralGroup.sr_mul_self _)
    · have mem : DihedralGroup.sr (k : ZMod 0) ∈ Q := le (Or.inr rfl)
      have rot : ∀ i : ZMod 0, DihedralGroup.r i ∈ Q → i = 0 := by
        intro i hi
        obtain ⟨m, hm⟩ := hQ ⟨_, hi⟩
        have h : DihedralGroup.r i ^ 2 ^ m = 1 := congrArg Subtype.val hm
        rw [DihedralGroup.r_pow, DihedralGroup.one_def] at h
        have h' : i * ((2 ^ m : ℕ) : ZMod 0) = 0 := DihedralGroup.r.inj h
        have h'' : (show ℤ from i) * ((2 ^ m : ℕ) : ℤ) = 0 := h'
        exact (mul_eq_zero.mp h'').resolve_right (by positivity)
      cases x with
      | r i =>
        left
        rw [rot i hx]
        rfl
      | sr j =>
        right
        have h : DihedralGroup.r (j - k) ∈ Q := by
          rw [← DihedralGroup.sr_mul_sr]
          exact mul_mem mem hx
        rw [sub_eq_zero.mp (rot _ h)]

lemma refl_mem (k : ZMod 0) (x : DihedralGroup 0) :
    x ∈ (refl k : Subgroup (DihedralGroup 0)) ↔ x = 1 ∨ x = DihedralGroup.sr k := Iff.rfl

lemma sr_ne_one (j : ZMod 0) : DihedralGroup.sr j ≠ 1 := by
  rw [DihedralGroup.one_def]; exact fun h => by cases h

lemma refl_sr {j k : ZMod 0} (h : DihedralGroup.sr j ∈ (refl k : Subgroup (DihedralGroup 0))) :
    j = k := by
  rcases h with h | h
  · exact absurd h (sr_ne_one _)
  · exact DihedralGroup.sr.inj h

/-- `x.grp.sylow.conjugacy-and-counting.19.solution`. -/
theorem maximal_finitely_many_conjugates :
    (∀ (G : Type u) [Group G] (p : ℕ) [Fact p.Prime] (S : Sylow p G), Finite (orbit G S) →
      (orbit G S).ncard ≡ 1 [MOD p] ∧
      (∀ T : Subgroup G, IsPGroup p T → ∃ R ∈ orbit G S, T ≤ (R : Subgroup G)) ∧
      (∀ Q : Subgroup G, (IsPGroup p Q ∧ ∀ Q' : Subgroup G, IsPGroup p Q' → Q ≤ Q' → Q' = Q) ↔
        ∃ g : G, Q = (S : Subgroup G).map (MulAut.conj g).toMonoidHom)) ∧
    (∃ S T : Sylow 2 (DihedralGroup 0), (orbit (DihedralGroup 0) S).Infinite ∧
      T ∉ orbit (DihedralGroup 0) S) ∧
    (∀ k : ZMod 0,
      (∀ x : DihedralGroup 0, x ∈ (refl k : Subgroup (DihedralGroup 0)) ↔
        x = 1 ∨ x = DihedralGroup.sr k) ∧
      (orbit (DihedralGroup 0) (refl k)).Infinite) := by
  refine and_assoc.mp ⟨?_, ?_⟩
  swap
  · intro k
    refine ⟨refl_mem k, ?_⟩
    have conj : ∀ m : ZMod 0, (DihedralGroup.r m) • refl k = refl (k - 2 * m) := by
      intro m
      symm
      apply Sylow.ext
      refine ((refl (k - 2 * m)).maximal_isPGroup.eq_of_ge
        ((DihedralGroup.r m) • refl k).isPGroup ?_).symm
      intro x hx
      rcases hx with rfl | rfl
      · exact one_mem _
      · refine ⟨DihedralGroup.sr k, Or.inr rfl, ?_⟩
        show DihedralGroup.r m * DihedralGroup.sr k * (DihedralGroup.r m)⁻¹ = _
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        congr 1
        ring
    have inj : Function.Injective fun m : ℤ => refl (k - 2 * (show ZMod 0 from m)) := by
      intro m n h
      have h' : DihedralGroup.sr (k - 2 * (show ZMod 0 from m)) ∈
          (refl (k - 2 * (show ZMod 0 from n)) : Subgroup (DihedralGroup 0)) := by
        rw [← show refl (k - 2 * (show ZMod 0 from m)) = refl (k - 2 * (show ZMod 0 from n)) from h]
        exact Or.inr rfl
      have e : (show ℤ from k) - 2 * m = (show ℤ from k) - 2 * n := refl_sr h'
      omega
    refine (Set.infinite_range_of_injective inj).mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨_, conj _⟩
  constructor
  · intro G _ p _ S fin
    have fix : ∀ (T : Subgroup G), IsPGroup p T → ∀ R : orbit G S,
        R ∈ fixedPoints T (orbit G S) ↔ T ≤ (R.1 : Subgroup G) := by
      intro T hT R
      rw [← hT.sylow_mem_fixedPoints_iff]
      exact forall_congr' fun a => Subtype.ext_iff
    have modS : ∀ (T : Subgroup G), IsPGroup p T →
        Nat.card (orbit G S) ≡ Nat.card (fixedPoints T (orbit G S)) [MOD p] := fun T hT =>
      hT.card_modEq_card_fixedPoints (orbit G S)
    have a : Nat.card (orbit G S) ≡ 1 [MOD p] := by
      have one : fixedPoints (S : Subgroup G) (orbit G S) = {⟨S, mem_orbit_self S⟩} := by
        ext R
        rw [fix _ S.isPGroup, Set.mem_singleton_iff]
        constructor
        · intro h
          exact Subtype.ext (Sylow.ext (S.maximal_isPGroup.eq_of_ge R.1.isPGroup h))
        · rintro rfl
          exact le_rfl
      have := modS _ S.isPGroup
      rw [one] at this
      simpa using this
    have b : ∀ T : Subgroup G, IsPGroup p T → ∃ R ∈ orbit G S, T ≤ (R : Subgroup G) := by
      intro T hT
      have h : Nat.card (fixedPoints T (orbit G S)) ≠ 0 := by
        intro z
        have := (z ▸ modS T hT).symm.trans a
        exact (Fact.out : p.Prime).not_dvd_one (Nat.modEq_zero_iff_dvd.mp this.symm)
      obtain ⟨⟨R, hR⟩⟩ := (Nat.card_ne_zero.mp h).1
      exact ⟨R.1, R.2, (fix T hT R).mp hR⟩
    refine ⟨by rwa [← Nat.card_coe_set_eq], b, fun Q => ⟨fun ⟨hQ, mx⟩ => ?_, ?_⟩⟩
    · obtain ⟨R, ⟨g, rfl⟩, le⟩ := b Q hQ
      exact ⟨g, (mx _ (g • S).isPGroup le).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨(g • S).isPGroup, fun Q' h le => (g • S).maximal_isPGroup.eq_of_ge h le⟩
  · have mem : ∀ (g : DihedralGroup 0) (j k : ZMod 0), g • refl j = refl k →
        g * DihedralGroup.sr j * g⁻¹ = DihedralGroup.sr k := by
      intro g j k h
      have : g * DihedralGroup.sr j * g⁻¹ ∈
          ((g • refl j : Sylow 2 (DihedralGroup 0)) : Subgroup (DihedralGroup 0)) :=
        ⟨DihedralGroup.sr j, Or.inr rfl, rfl⟩
      rw [h] at this
      rcases this with e | e
      · exact absurd (conj_eq_one_iff.mp e) (sr_ne_one _)
      · exact e
    have conj0 : ∀ m : ZMod 0, (DihedralGroup.r m) • refl 0 = refl (-(2 * m)) := by
      intro m
      symm
      apply Sylow.ext
      refine ((refl (-(2 * m))).maximal_isPGroup.eq_of_ge
        ((DihedralGroup.r m) • refl 0).isPGroup ?_).symm
      intro x hx
      rcases hx with rfl | rfl
      · exact one_mem _
      · refine ⟨DihedralGroup.sr 0, Or.inr rfl, ?_⟩
        show DihedralGroup.r m * DihedralGroup.sr 0 * (DihedralGroup.r m)⁻¹ = _
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
        congr 1
        ring
    refine ⟨refl 0, refl 1, ?_, ?_⟩
    · have inj : Function.Injective fun m : ℤ => refl (-(2 * (show ZMod 0 from m))) := by
        intro m n h
        have h' : DihedralGroup.sr (-(2 * (show ZMod 0 from m))) ∈
            (refl (-(2 * (show ZMod 0 from n))) : Subgroup (DihedralGroup 0)) := by
          rw [← show refl (-(2 * (show ZMod 0 from m))) = refl (-(2 * (show ZMod 0 from n))) from h]
          exact Or.inr rfl
        have e : -(2 * m) = -(2 * n) := refl_sr h'
        omega
      refine (Set.infinite_range_of_injective inj).mono ?_
      rintro _ ⟨m, rfl⟩
      exact ⟨_, conj0 _⟩
    · rintro ⟨g, hg⟩
      have h := mem g 0 1 hg
      cases g with
      | r i =>
        rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h
        have h' : (0 : ZMod 0) - i + -i = 1 := DihedralGroup.sr.inj h
        have h'' : (0 : ℤ) - (show ℤ from i) + -(show ℤ from i) = 1 := h'
        omega
      | sr i =>
        rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr] at h
        have h' : i - ((0 : ZMod 0) - i) = 1 := DihedralGroup.sr.inj h
        have h'' : (show ℤ from i) - ((0 : ℤ) - (show ℤ from i)) = 1 := h'
        omega

/-! ### The group of order 21 -/

/-- The maps `x ↦ a x + b` of the integers modulo `7` with `a` in `{1, 2, 4}`. -/
def F : Subgroup (Equiv.Perm (ZMod 7)) where
  carrier := {s | ∃ a b : ZMod 7, a ^ 3 = 1 ∧ ∀ x, s x = a * x + b}
  one_mem' := ⟨1, 0, one_pow _, fun x => by simp⟩
  mul_mem' := by
    rintro s t ⟨a, b, ha, hs⟩ ⟨c, d, hc, ht⟩
    refine ⟨a * c, a * d + b, by rw [mul_pow, ha, hc, one_mul], fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, ht, hs]
    ring
  inv_mem' := by
    rintro s ⟨a, b, ha, hs⟩
    refine ⟨a ^ 2, -(a ^ 2 * b), by rw [← pow_mul, pow_mul', ha, one_pow], fun x => ?_⟩
    apply s.injective
    rw [show s (s⁻¹ x) = x from s.apply_symm_apply x, hs]
    linear_combination (b - x) * ha

lemma cube_roots : ∀ a : ZMod 7, a ^ 3 = 1 ↔ a = 1 ∨ a = 2 ∨ a = 4 := by decide

/-- The permutation `x ↦ a x + b`. -/
def aff (a b : ZMod 7) (ha : a ^ 3 = 1) : Equiv.Perm (ZMod 7) where
  toFun x := a * x + b
  invFun x := a ^ 2 * (x - b)
  left_inv x := by linear_combination x * ha
  right_inv x := by linear_combination (x - b) * ha

lemma aff_mem (a b : ZMod 7) (ha : a ^ 3 = 1) : aff a b ha ∈ F := ⟨a, b, ha, fun _ => rfl⟩

lemma card_F : Nat.card F = 21 := by
  let f : {a : ZMod 7 // a ^ 3 = 1} × ZMod 7 → F := fun q => ⟨aff q.1.1 q.2 q.1.2, aff_mem _ _ _⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨c, hc⟩, d⟩ h
      have h' : ∀ x, a * x + b = c * x + d := fun x =>
        congrArg (fun s : F => (s : Equiv.Perm (ZMod 7)) x) h
      have e0 : b = d := by simpa using h' 0
      have e1 : a = c := by simpa [e0] using h' 1
      subst e0 e1
      rfl
    · rintro ⟨s, a, b, ha, hs⟩
      exact ⟨(⟨a, ha⟩, b), Subtype.ext (Equiv.ext fun x => (hs x).symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card]
  have : Fintype.card {a : ZMod 7 // a ^ 3 = 1} = 3 := by decide
  rw [this]

def s0 : F := ⟨aff 2 0 (by decide), aff_mem _ _ _⟩
def s1 : F := ⟨aff 2 (-1) (by decide), aff_mem _ _ _⟩
def tr : F := ⟨aff 1 1 (by decide), aff_mem _ _ _⟩

lemma F_facts : Nat.card (zpowers s0) = 3 ∧ Nat.card (zpowers s1) = 3 ∧
    zpowers s0 ≠ zpowers s1 ∧ s0 * tr ≠ tr * s0 := by
  have at0 : ∀ s t : F, s = t → (s : Equiv.Perm (ZMod 7)) 0 = (t : Equiv.Perm (ZMod 7)) 0 :=
    fun s t h => by rw [h]
  have pow3 : ∀ s : F, (∀ x, (s : Equiv.Perm (ZMod 7)) ((s : Equiv.Perm (ZMod 7))
      ((s : Equiv.Perm (ZMod 7)) x)) = x) → s ^ 3 = 1 := by
    intro s h
    apply Subtype.ext
    apply Equiv.ext
    intro x
    simpa [pow_succ, Equiv.Perm.mul_apply] using h x
  have o0 : orderOf s0 = 3 := orderOf_eq_prime (pow3 s0 (by unfold s0 aff; decide))
    (fun h => by
      have := congrArg (fun s : F => (s : Equiv.Perm (ZMod 7)) 1) h
      exact absurd this (by unfold s0 aff; decide))
  have o1 : orderOf s1 = 3 := orderOf_eq_prime (pow3 s1 (by unfold s1 aff; decide))
    (fun h => by
      have := at0 _ _ h
      exact absurd this (by unfold s1 aff; decide))
  refine ⟨by rw [Nat.card_zpowers, o0], by rw [Nat.card_zpowers, o1], fun h => ?_, fun h => ?_⟩
  · have mem : s1 ∈ zpowers s0 := h ▸ mem_zpowers s1
    have le : zpowers s0 ≤ stabilizer F (0 : ZMod 7) := by
      rw [zpowers_le, mem_stabilizer_iff]
      show (s0 : Equiv.Perm (ZMod 7)) 0 = 0
      unfold s0 aff; decide
    have : (s1 : Equiv.Perm (ZMod 7)) 0 = 0 := le mem
    exact absurd this (by unfold s1 aff; decide)
  · exact absurd (at0 _ _ h) (by unfold s0 tr aff; decide)

lemma n3_F : Nat.card (Sylow 3 F) = 7 := by
  obtain ⟨h0, h1, ne, -⟩ := F_facts
  have card : Nat.card F = 3 ^ 1 * 7 := by rw [card_F]; rfl
  have m := card_sylow_modEq_one 3 F
  obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := F)
  have d : Nat.card (Sylow 3 F) ∣ 7 := by
    have hS := syl_card card (by decide) S
    have ix : (S : Subgroup F).index = 7 := by
      have := (S : Subgroup F).card_mul_index
      rw [hS, card_F] at this
      omega
    exact S.card_dvd_index.trans (dvd_of_eq ix)
  rcases (Nat.dvd_prime (by norm_num)).mp d with h | h
  · have := (Nat.card_eq_one_iff_unique.mp h).1
    have h0' : Nat.card (zpowers s0) = 3 ^ (Nat.card F).factorization 3 := by
      obtain ⟨T⟩ := Sylow.nonempty (p := 3) (G := F)
      rw [h0, ← T.card_eq_multiplicity, syl_card card (by decide) T, pow_one]
    have h1' : Nat.card (zpowers s1) = 3 ^ (Nat.card F).factorization 3 := by
      exact h1.trans (h0.symm.trans h0')
    have e := Subsingleton.elim (Sylow.ofCard _ h0') (Sylow.ofCard _ h1')
    exact absurd (congrArg (fun S : Sylow 3 F => (S : Subgroup F)) e) ne
  · exact h

/-! ### Conjugacy and counting, exercise 8 -/

/-- `x.grp.sylow.conjugacy-and-counting.08.solution`. -/
theorem example_hunt :
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧ Nat.card (Sylow 3 (alternatingGroup (Fin 4))) = 4 ∧
      Nat.card (Sylow 3 (Equiv.Perm (Fin 4))) = 4) ∧
    (Nat.card (DihedralGroup 7) = 14 ∧ Nat.card (Sylow 2 (DihedralGroup 7)) = 7) ∧
    (Nat.card F = 21 ∧ Nat.card (Sylow 3 F) = 7) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G = 100 → Nat.card (Sylow 5 G) ≠ 4) ∧
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime → Nat.card (Sylow p G) ≠ 2) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G = 20 → Nat.card (Sylow 5 G) ≠ 6) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have A4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have S4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨A4, ?_, ?_⟩, ⟨DihedralGroup.nat_card, ?_⟩, ⟨card_F, n3_F⟩, ?_, ?_, ?_⟩
  · exact nsyl (c := 8) (by norm_num) (by rw [A4]; decide) (by rw [A4]; decide)
      (order_count (by decide)) rfl
  · exact nsyl (c := 8) (by norm_num) (by rw [S4]; decide) (by rw [S4]; decide)
      (order_count (by decide)) rfl
  · exact (Arche.Lessons.Catalogue.Sylow.DihedralGroups.sylow_of_dihedral (n := 7) (k := 7) (a := 0)
      (by norm_num) (by decide)).2.1.2.2.1
  · intro G _ _ _ h
    have m := card_sylow_modEq_one 5 G
    rw [h] at m
    exact absurd m (by decide)
  · intro G _ _ p hp h
    have := Fact.mk hp
    have m := card_sylow_modEq_one p G
    rw [h] at m
    have : p ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).mp m.symm
    exact hp.not_dvd_one this
  · intro G _ _ hG h
    obtain ⟨S⟩ := Sylow.nonempty (p := 5) (G := G)
    have hS := syl_card (n := 1) (m := 4) (by rw [hG]; rfl) (by decide) S
    have ix : (S : Subgroup G).index = 4 := by
      have := (S : Subgroup G).card_mul_index
      rw [hS, hG] at this
      omega
    have d := S.card_dvd_index
    rw [ix, h] at d
    exact absurd d (by decide)

/-! ### Conjugacy and counting, exercise 4 -/

/-- `x.grp.sylow.conjugacy-and-counting.04.solution`. -/
theorem true_or_false :
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ S T : Sylow p G, Nonempty (S ≃* T)) ∧
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ (P : Sylow p G) (H : Subgroup G),
      (P : Subgroup G) ≤ H →
      (∀ Q : Sylow p H, ∃ R : Sylow p G, (R : Subgroup G) = (Q : Subgroup H).map H.subtype) ∧
      Nat.card (Sylow p H) ≤ Nat.card (Sylow p G)) ∧
    (4 ∣ Nat.card (DihedralGroup 6) ∧ Nat.card (DihedralGroup 6) = 12 ∧
      Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧
      ¬ Nat.card (Sylow 2 (DihedralGroup 6)) ≡ 1 [MOD 2 ^ 2]) ∧
    (∀ (G : Type u) [Group G] [Finite G] (p : ℕ), p.Prime → p ^ 2 ∣ Nat.card G →
      Nat.card G < 12 → Nat.card (Sylow p G) = 1) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 99 → ∀ x y : G, x * y = y * x) ∧
    ((∀ q : ℕ, q.Prime → Nat.card (Sylow q (DihedralGroup 4)) = 1) ∧
      (∃ x y : DihedralGroup 4, x * y ≠ y * x) ∧
      (∀ q : ℕ, q.Prime → Nat.card (Sylow q (QuaternionGroup 2)) = 1) ∧
      (∃ x y : QuaternionGroup 2, x * y ≠ y * x)) ∧
    (∀ (G : Type u) [Group G] [Finite G], Nat.card G < 8 →
      (∀ q : ℕ, q.Prime → Nat.card (Sylow q G) = 1) → ∀ x y : G, x * y = y * x) ∧
    Nat.card (Sylow 2 (DihedralGroup 3)) = 3 := by
  have h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h11 : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have D6 : Nat.card (Sylow 2 (DihedralGroup 6)) = 3 :=
    (Arche.Lessons.Catalogue.Sylow.DihedralGroups.sylow_of_dihedral (n := 6) (k := 3) (a := 1)
      (by norm_num) (by decide)).2.1.2.2.1
  have D3 : Nat.card (Sylow 2 (DihedralGroup 3)) = 3 :=
    (Arche.Lessons.Catalogue.Sylow.DihedralGroups.sylow_of_dihedral (n := 3) (k := 3) (a := 0)
      (by norm_num) (by decide)).2.1.2.2.1
  refine ⟨?_, ?_, ⟨by rw [DihedralGroup.nat_card]; decide, DihedralGroup.nat_card, D6, by rw [D6]; decide⟩,
    ?_, ?_, ⟨?_, by decide, ?_, by decide⟩, ?_, D3⟩
  · intro G _ _ p hp S T
    have := Fact.mk hp
    exact ⟨Sylow.equiv S T⟩
  · intro G _ _ p hp P H le
    have := Fact.mk hp
    have img : ∀ Q : Sylow p H, ∃ R : Sylow p G,
        (R : Subgroup G) = (Q : Subgroup H).map H.subtype := by
      intro Q
      have c : Nat.card ((Q : Subgroup H).map H.subtype) = p ^ (Nat.card G).factorization p := by
        rw [card_map_of_injective H.subtype_injective, ← P.card_eq_multiplicity,
          Nat.card_congr (Sylow.equiv Q (P.subtype le)).toEquiv]
        exact Nat.card_congr (subgroupOfEquivOfLe le).toEquiv
      exact ⟨Sylow.ofCard _ c, rfl⟩
    refine ⟨img, ?_⟩
    choose f hf using img
    refine Nat.card_le_card_of_injective f fun a b h => Sylow.ext ?_
    exact map_injective H.subtype_injective (by rw [← hf a, ← hf b, h])
  · intro G _ _ p hp d lt
    have pos : 0 < Nat.card G := Nat.card_pos
    have p2 := hp.two_le
    have le := Nat.le_of_dvd pos d
    have p3 : p ≤ 3 := by nlinarith
    have cases : (p = 2 ∧ (Nat.card G = 2 ^ 2 ∨ Nat.card G = 2 ^ 3)) ∨
        (p = 3 ∧ Nat.card G = 3 ^ 2) := by
      interval_cases p
      · left; refine ⟨rfl, ?_⟩; omega
      · right; refine ⟨rfl, ?_⟩; omega
      -- no other primes
    rcases cases with ⟨rfl, h | h⟩ | ⟨rfl, h⟩
    · exact pgroup_unique hp hp h
    · exact pgroup_unique hp hp h
    · exact pgroup_unique hp hp h
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
    obtain ⟨Q⟩ := Sylow.nonempty (p := 11) (G := G)
    have cP : Nat.card (P : Subgroup G) = 3 ^ 2 := syl_card (m := 11) (by rw [hG]; rfl) (by decide) P
    have cQ : Nat.card (Q : Subgroup G) = 11 := by
      simpa using syl_card (n := 1) (m := 9) (by rw [hG]; rfl) (by decide) Q
    have nQ : (Q : Subgroup G).Normal :=
      (Arche.Lessons.Catalogue.Sylow.ForcedOrders.index_below_p_by_counting (p := 11) (a := 1) (m := 9)
        (by norm_num) le_rfl (by norm_num) (by norm_num) (by rw [hG]; rfl)).2.2 Q
    have nP : (P : Subgroup G).Normal := by
      refine normal_of_one ?_ P
      have ix : (P : Subgroup G).index = 11 := by
        have := (P : Subgroup G).card_mul_index
        rw [cP, hG] at this
        omega
      have d := ix ▸ P.card_dvd_index
      rcases (Nat.dvd_prime (by norm_num)).mp d with h | h
      · exact h
      · have m := card_sylow_modEq_one 3 G
        rw [h] at m
        exact absurd m (by decide)
    refine comm_of_two (P : Subgroup G) (Q : Subgroup G) (by rw [cP, cQ]; decide)
      (by rw [cP, cQ, hG]; rfl) (sub_comm ?_) (sub_comm (comm_prime cQ))
    have := IsPGroup.isMulCommutative_of_card_eq_prime_sq cP
    exact fun a b => mul_comm' a b
  · intro q hq
    exact pgroup_unique (p := 2) (k := 3) (by norm_num) hq DihedralGroup.nat_card
  · intro q hq
    exact pgroup_unique (p := 2) (k := 3) (by norm_num) hq
      (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; rfl)
  · intro G _ _ lt one
    have pos : 0 < Nat.card G := Nat.card_pos
    have prime : ∀ p : ℕ, p.Prime → Nat.card G = p → ∀ x y : G, x * y = y * x := by
      intro p hp h
      have := Fact.mk hp
      exact comm_prime h
    have cases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
        Nat.card G = 5 ∨ Nat.card G = 6 ∨ Nat.card G = 7 := by omega
    rcases cases with h | h | h | h | h | h | h
    · have := (Nat.card_eq_one_iff_unique.mp h).1
      exact fun x y => Subsingleton.elim _ _
    · exact prime 2 (by norm_num) h
    · exact prime 3 (by norm_num) h
    · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h]; rfl)
      exact fun a b => mul_comm' a b
    · exact prime 5 (by norm_num) h
    · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
      obtain ⟨Q⟩ := Sylow.nonempty (p := 3) (G := G)
      have cP : Nat.card (P : Subgroup G) = 2 := by
        simpa using syl_card (n := 1) (m := 3) (by rw [h]; rfl) (by decide) P
      have cQ : Nat.card (Q : Subgroup G) = 3 := by
        simpa using syl_card (n := 1) (m := 2) (by rw [h]; rfl) (by decide) Q
      have := normal_of_one (one 2 (by norm_num)) P
      have := normal_of_one (one 3 (by norm_num)) Q
      exact comm_of_two (P : Subgroup G) (Q : Subgroup G) (by rw [cP, cQ]; decide)
        (by rw [cP, cQ, h]) (sub_comm (comm_prime cP)) (sub_comm (comm_prime cQ))
    · exact prime 7 (by norm_num) h

/-! ### Conjugacy and counting, exercise 2 -/

abbrev A := alternatingGroup (Fin 5)

lemma cardA : Nat.card A = 60 := by rw [Nat.card_eq_fintype_card]; decide

def Vf (i : Fin 5) : Finset A :=
  Finset.univ.filter fun g => (g : Equiv.Perm (Fin 5)) i = i ∧ g * g = 1

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma Vf_mul : ∀ i, ∀ a ∈ Vf i, ∀ b ∈ Vf i, a * b ∈ Vf i := by decide +kernel
lemma Vf_one : ∀ i, (1 : A) ∈ Vf i := by decide +kernel
lemma Vf_inv : ∀ i, ∀ a ∈ Vf i, a⁻¹ ∈ Vf i := by decide +kernel
lemma Vf_card : ∀ i, (Vf i).card = 4 := by decide +kernel
lemma Vf_inj : ∀ i j, Vf i = Vf j → i = j := by decide +kernel

def V (i : Fin 5) : Subgroup A where
  carrier := Vf i
  one_mem' := Vf_one i
  mul_mem' ha hb := Vf_mul i _ ha _ hb
  inv_mem' ha := Vf_inv i _ ha

lemma mem_V (i : Fin 5) (g : A) : g ∈ V i ↔ (g : Equiv.Perm (Fin 5)) i = i ∧ g * g = 1 := by
  show g ∈ Vf i ↔ _
  simp [Vf]

lemma card_V (i : Fin 5) : Nat.card (V i) = 4 := by
  rw [← Vf_card i]
  exact Nat.card_eq_finsetCard (Vf i)

lemma fA : (Nat.card A).factorization 2 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨T⟩ := Sylow.nonempty (p := 2) (G := A)
  have h := T.card_eq_multiplicity
  rw [syl_card (n := 2) (m := 15) (by rw [cardA]; rfl) (by decide) T] at h
  exact (Nat.pow_right_injective le_rfl h).symm

def W (i : Fin 5) : Sylow 2 A := Sylow.ofCard (V i) (by rw [card_V, fA]; rfl)

lemma W_coe (i : Fin 5) : (W i : Subgroup A) = V i := rfl

lemma W_inj : Function.Injective W := by
  intro i j h
  apply Vf_inj
  have h' : V i = V j := congrArg (fun S : Sylow 2 A => (S : Subgroup A)) h
  exact Finset.coe_injective (congrArg (fun H : Subgroup A => (H : Set A)) h')

lemma W_smul (g : A) (i : Fin 5) : g • W i = W ((g : Equiv.Perm (Fin 5)) i) := by
  apply Sylow.ext
  refine eq_of_le_of_card_ge ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := (mem_V i x).mp hx
    show g * x * g⁻¹ ∈ V _
    rw [mem_V]
    constructor
    · show (g : Equiv.Perm (Fin 5)) ((x : Equiv.Perm (Fin 5))
        ((g : Equiv.Perm (Fin 5)).symm ((g : Equiv.Perm (Fin 5)) i))) = _
      rw [Equiv.symm_apply_apply, hx'.1]
    · have : g * x * g⁻¹ * (g * x * g⁻¹) = g * (x * x) * g⁻¹ := by group
      rw [this, hx'.2, mul_one, mul_inv_cancel]
  · rw [show ((g • W i : Sylow 2 A) : Subgroup A) = MulAut.conj g • (W i : Subgroup A) from rfl,
      ← Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) (W i : Subgroup A)).toEquiv,
      W_coe, W_coe, card_V, card_V]

lemma W_surj : Function.Surjective W := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  intro R
  obtain ⟨g, rfl⟩ := exists_smul_eq A (W 4) R
  exact ⟨_, (W_smul g 4).symm⟩

lemma orbit_prime {G : Type*} [Group G] [Finite G] {p q : ℕ} (hp : p.Prime) (H : Subgroup G)
    (hH : Nat.card H = p) (R : Sylow q G) :
    (H ≤ normalizer (R : Set G) → (orbit H R).ncard = 1) ∧
    (¬ H ≤ normalizer (R : Set G) → (orbit H R).ncard = p) := by
  have d : (orbit H R).ncard ∣ p := by
    rw [← index_stabilizer, ← hH]
    exact index_dvd_card _
  have one : (orbit H R).ncard = 1 ↔ H ≤ normalizer (R : Set G) := by
    rw [← index_stabilizer, index_eq_one, ← H.sylow_mem_fixedPoints_iff]
    exact eq_top_iff' _
  refine ⟨one.mpr, fun h => ?_⟩
  exact ((Nat.dvd_prime hp).mp d).resolve_left fun e => h (one.mp e)

lemma ord3_zpowers (c d : A)
    (h : ({c, c ^ 2} : Finset A) = {d, d ^ 2}) : zpowers c = zpowers d := by
  have key : ∀ x : A, closure (({x, x ^ 2} : Finset A) : Set A) = zpowers x := by
    intro x
    apply le_antisymm
    · rw [closure_le]
      intro y hy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact mem_zpowers _
      · exact pow_mem (mem_zpowers _) _
    · rw [zpowers_le]
      exact subset_closure (by simp)
  rw [← key c, ← key d, h]

lemma V_orbit3 : ∀ c : A, c ^ 3 = 1 → c ≠ 1 →
    ((Vf 4).image fun v => ({v * c * v⁻¹, (v * c * v⁻¹) ^ 2} : Finset A)).card
      = if (c : Equiv.Perm (Fin 5)) 4 = 4 then 4 else 2 := by decide +kernel

/-- A three-cycle on the first three points. -/
def c0 : A := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

lemma c0_three : c0 ^ 3 = 1 ∧ c0 ≠ 1 ∧ (c0 : Equiv.Perm (Fin 5)) 4 = 4 := by decide +kernel

lemma V_trans : ∀ c : A, c ^ 3 = 1 → c ≠ 1 → (c : Equiv.Perm (Fin 5)) 4 = 4 →
    ∃ v ∈ Vf 4, ({c, c ^ 2} : Finset A) = {v * c0 * v⁻¹, (v * c0 * v⁻¹) ^ 2} := by decide +kernel

lemma V_orbit2 : ∀ i : Fin 5, ((Vf 4).image fun v : A => v.1 i).card
    = if i = 4 then 1 else 4 := by decide +kernel

lemma V_fix : ∀ i : Fin 5, (∀ g ∈ Vf i, (g : Equiv.Perm (Fin 5)) 4 = 4) → i = 4 := by
  decide +kernel

/-- `x.grp.sylow.conjugacy-and-counting.02.solution`. -/
theorem a5_counts :
    (Nat.card (Sylow 5 A) = 6 ∧ Nat.card (Sylow 3 A) = 10 ∧ Nat.card (Sylow 2 A) = 5 ∧
      (∀ P : Sylow 5 A, Nat.card (normalizer (P : Set A)) = 10) ∧
      (∀ P : Sylow 3 A, Nat.card (normalizer (P : Set A)) = 6) ∧
      (∀ P : Sylow 2 A, Nat.card (normalizer (P : Set A)) = 12)) ∧
    (∀ P : Sylow 5 A,
      (orbit (P : Subgroup A) P).ncard = 1 ∧
      (∀ R : Sylow 5 A, R ≠ P → (orbit (P : Subgroup A) R).ncard = 5) ∧
      (∀ R : Sylow 3 A, (orbit (P : Subgroup A) R).ncard = 5) ∧
      (∀ R : Sylow 2 A, (orbit (P : Subgroup A) R).ncard = 5)) ∧
    (∃ U : Sylow 2 A, (∀ g ∈ (U : Subgroup A), (g : Equiv.Perm (Fin 5)) 4 = 4) ∧
      (∀ U' : Sylow 2 A, (∀ g ∈ (U' : Subgroup A), (g : Equiv.Perm (Fin 5)) 4 = 4) → U' = U) ∧
      (orbit (U : Subgroup A) U).ncard = 1 ∧
      (∀ R : Sylow 2 A, R ≠ U → (orbit (U : Subgroup A) R).ncard = 4) ∧
      (∀ R : Sylow 3 A, (orbit (U : Subgroup A) R).ncard = 4 ∨
        (orbit (U : Subgroup A) R).ncard = 2) ∧
      {R : Sylow 3 A | (orbit (U : Subgroup A) R).ncard = 4}.ncard = 4 ∧
      {R : Sylow 3 A | (orbit (U : Subgroup A) R).ncard = 2}.ncard = 6) := by
  have h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have n5 : Nat.card (Sylow 5 A) = 6 :=
    nsyl (c := 24) (by norm_num) (by rw [cardA]; decide) (by rw [cardA]; decide)
      (order_count (by decide +kernel)) rfl
  have n3 : Nat.card (Sylow 3 A) = 10 :=
    nsyl (c := 20) (by norm_num) (by rw [cardA]; decide) (by rw [cardA]; decide)
      (order_count (by decide +kernel)) rfl
  have n2 : Nat.card (Sylow 2 A) = 5 := by
    rw [← Nat.card_congr (Equiv.ofBijective W ⟨W_inj, W_surj⟩), Nat.card_fin]
  have nz : ∀ (p n : ℕ) [Fact p.Prime], Nat.card (Sylow p A) = n → ∀ P : Sylow p A,
      Nat.card (normalizer (P : Set A)) * n = 60 := by
    intro p n _ h P
    have := (normalizer (P : Set A)).card_mul_index
    rwa [← P.card_eq_index_normalizer, h, cardA] at this
  have N5 : ∀ P : Sylow 5 A, Nat.card (normalizer (P : Set A)) = 10 := fun P => by
    have := nz 5 6 n5 P; omega
  have N3 : ∀ P : Sylow 3 A, Nat.card (normalizer (P : Set A)) = 6 := fun P => by
    have := nz 3 10 n3 P; omega
  have N2 : ∀ P : Sylow 2 A, Nat.card (normalizer (P : Set A)) = 12 := fun P => by
    have := nz 2 5 n2 P; omega
  refine ⟨⟨n5, n3, n2, N5, N3, N2⟩, ?_, ?_⟩
  · intro P
    have cP : Nat.card (P : Subgroup A) = 5 := by
      simpa using syl_card (n := 1) (m := 12) (by rw [cardA]; rfl) (by decide) P
    have far : ∀ {q : ℕ} (R : Sylow q A), Nat.card (normalizer (R : Set A)) % 5 ≠ 0 →
        (orbit (P : Subgroup A) R).ncard = 5 := by
      intro q R h
      refine (orbit_prime (by norm_num) _ cP R).2 fun le => h ?_
      exact Nat.mod_eq_zero_of_dvd ((dvd_of_eq cP.symm).trans (card_dvd_of_le le))
    refine ⟨(orbit_prime (by norm_num) _ cP P).1 le_normalizer, fun R ne => ?_,
      fun R => far R (by rw [N3]; decide), fun R => far R (by rw [N2]; decide)⟩
    refine (orbit_prime (by norm_num) _ cP R).2 fun le => ne ?_
    have : (P : Subgroup A) ≤ R := P.isPGroup.sylow_mem_fixedPoints_iff.mp
      ((P : Subgroup A).sylow_mem_fixedPoints_iff.mpr le)
    exact Sylow.ext (P.maximal_isPGroup.eq_of_ge R.isPGroup this)
  · have o2 : ∀ i : Fin 5, (orbit (W 4 : Subgroup A) (W i)).ncard = if i = 4 then 1 else 4 := by
      intro i
      have e : orbit (W 4 : Subgroup A) (W i)
          = W '' (((Vf 4).image fun v : A => v.1 i : Finset (Fin 5)) : Set _) := by
        ext R
        constructor
        · rintro ⟨⟨v, hv⟩, rfl⟩
          exact ⟨_, Finset.mem_image.mpr ⟨v, hv, rfl⟩, (W_smul v i).symm⟩
        · rintro ⟨j, hj, rfl⟩
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
          exact ⟨⟨v, hv⟩, W_smul v i⟩
      rw [e, Set.ncard_image_of_injective _ W_inj, Set.ncard_coe_finset, V_orbit2]
    have c3 : ∀ R : Sylow 3 A, ∃ c : A, c ^ 3 = 1 ∧ c ≠ 1 ∧ (R : Subgroup A) = zpowers c := by
      intro R
      have cR : Nat.card (R : Subgroup A) = 3 := by
        simpa using syl_card (n := 1) (m := 20) (by rw [cardA]; rfl) (by decide) R
      have := isCyclic_of_prime_card cR
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (R : Subgroup A))
      have o : orderOf (g : A) = 3 := by rw [orderOf_coe, hg, cR]
      refine ⟨g, (orderOf_eq_prime_iff.mp o).1, (orderOf_eq_prime_iff.mp o).2, ?_⟩
      exact (eq_of_le_of_card_ge (zpowers_le.mpr g.2) (by rw [Nat.card_zpowers, o, cR])).symm
    have ord : ∀ c : A, c ^ 3 = 1 → c ≠ 1 → orderOf c = 3 := fun c a b => orderOf_eq_prime a b
    have conjord : ∀ (v c : A), orderOf c = 3 → orderOf (v * c * v⁻¹) = 3 := fun v c h => by
      rw [show v * c * v⁻¹ = MulAut.conj v c from rfl, MulEquiv.orderOf_eq, h]
    have sm : ∀ (v c : A) (R : Sylow 3 A), (R : Subgroup A) = zpowers c →
        ((v • R : Sylow 3 A) : Subgroup A) = zpowers (v * c * v⁻¹) := by
      intro v c R h
      rw [show ((v • R : Sylow 3 A) : Subgroup A) = (R : Subgroup A).map
          (MulAut.conj v).toMonoidHom from rfl, h, MonoidHom.map_zpowers]
      rfl
    have o3 : ∀ (R : Sylow 3 A) (c : A), c ^ 3 = 1 → c ≠ 1 → (R : Subgroup A) = zpowers c →
        (orbit (W 4 : Subgroup A) R).ncard
          = if (c : Equiv.Perm (Fin 5)) 4 = 4 then 4 else 2 := by
      intro R c a b h
      let F : Finset A → Subgroup A := fun s => closure (s : Set A)
      let k : A → Finset A := fun v => {v * c * v⁻¹, (v * c * v⁻¹) ^ 2}
      have Fk : ∀ v : A, F (k v) = zpowers (v * c * v⁻¹) := by
        intro v
        apply le_antisymm
        · rw [closure_le]
          intro y hy
          simp only [k, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · exact mem_zpowers _
          · exact pow_mem (mem_zpowers _) _
        · rw [zpowers_le]
          exact subset_closure (by simp [k])
      have inj : Set.InjOn F (((Vf 4).image k : Finset (Finset A)) : Set (Finset A)) := by
        intro s hs t ht e
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hs
        obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp ht
        rw [Fk, Fk] at e
        have set : ∀ x : A, orderOf x = 3 → ∀ y : A, y ∈ ({x, x ^ 2} : Finset A) ↔
            y ∈ zpowers x ∧ y ≠ 1 := by
          intro x hx y
          have x3 : x ^ 3 = 1 := hx ▸ pow_orderOf_eq_one x
          rw [mem_zpowers_iff_mem_range_orderOf, hx]
          have r : (Finset.range 3).image (x ^ ·) = {1, x, x ^ 2} := by
            rw [show Finset.range 3 = {0, 1, 2} by decide]
            simp [Finset.image_insert]
          rw [r]
          have x1 : x ≠ 1 := (orderOf_eq_prime_iff.mp hx).2
          have x2 : x ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), x1⟩
            · exact ⟨Or.inr (Or.inr rfl), x2⟩
          · rintro ⟨h | h, ne⟩
            · exact absurd h ne
            · exact h
        ext y
        simp only [k]
        rw [set _ (conjord v c (ord c a b)), set _ (conjord w c (ord c a b)), e]
      have img : orbit (W 4 : Subgroup A) R
          = (fun S : Sylow 3 A => S) '' orbit (W 4 : Subgroup A) R := by simp
      have e : (fun S : Sylow 3 A => (S : Subgroup A)) '' orbit (W 4 : Subgroup A) R
          = F '' (((Vf 4).image k : Finset (Finset A)) : Set (Finset A)) := by
        ext H
        constructor
        · rintro ⟨_, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
          exact ⟨_, Finset.mem_image.mpr ⟨v, hv, rfl⟩, (Fk v).trans (sm v c R h).symm⟩
        · rintro ⟨_, hs, rfl⟩
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hs
          exact ⟨v • R, ⟨⟨v, hv⟩, rfl⟩, (sm v c R h).trans (Fk v).symm⟩
      rw [← Set.ncard_image_of_injective _ (f := fun S : Sylow 3 A => (S : Subgroup A))
        (fun _ _ => Sylow.ext), e, inj.ncard_image, Set.ncard_coe_finset]
      exact V_orbit3 c a b
    have uniq : ∀ U' : Sylow 2 A, (∀ g ∈ (U' : Subgroup A), (g : Equiv.Perm (Fin 5)) 4 = 4) →
        U' = W 4 := by
      intro U' h
      obtain ⟨i, rfl⟩ := W_surj U'
      rw [V_fix i h]
    refine ⟨W 4, fun g hg => ((mem_V 4 g).mp hg).1, uniq, by rw [o2]; rfl, ?_, ?_, ?_⟩
    · intro R ne
      obtain ⟨i, rfl⟩ := W_surj R
      rw [o2, ite_eq_right fun h => ne (by rw [h])]
    · intro R
      obtain ⟨c, a, b, h⟩ := c3 R
      rw [o3 R c a b h]
      split <;> simp
    · obtain ⟨c0a, c0b, c0c⟩ := c0_three
      obtain ⟨R0, hR0⟩ : ∃ R0 : Sylow 3 A, (R0 : Subgroup A) = zpowers c0 := by
        have c : Nat.card (zpowers c0) = 3 := by rw [Nat.card_zpowers, ord c0 c0a c0b]
        refine ⟨Sylow.ofCard (zpowers c0) ?_, rfl⟩
        obtain ⟨T⟩ := Sylow.nonempty (p := 3) (G := A)
        rw [c, ← T.card_eq_multiplicity,
          syl_card (n := 1) (m := 20) (by rw [cardA]; rfl) (by decide) T, pow_one]
      have four : (orbit (W 4 : Subgroup A) R0).ncard = 4 := by rw [o3 R0 c0 c0a c0b hR0, ite_eq_left c0c]
      have set4 : {R : Sylow 3 A | (orbit (W 4 : Subgroup A) R).ncard = 4}
          = orbit (W 4 : Subgroup A) R0 := by
        ext R
        constructor
        · intro hR
          obtain ⟨c, a, b, h⟩ := c3 R
          have fix : (c : Equiv.Perm (Fin 5)) 4 = 4 := by
            by_contra no
            have := o3 R c a b h
            rw [ite_eq_right no, show (orbit (W 4 : Subgroup A) R).ncard = 4 from hR] at this
            exact absurd this (by decide)
          obtain ⟨v, hv, e⟩ := V_trans c a b fix
          refine ⟨⟨v, hv⟩, Sylow.ext ?_⟩
          show ((v • R0 : Sylow 3 A) : Subgroup A) = R
          rw [sm v c0 R0 hR0, h]
          exact (ord3_zpowers _ _ e).symm
        · rintro ⟨v, rfl⟩
          show (orbit _ (v • R0)).ncard = 4
          rw [orbit_smul]
          exact four
      have compl : {R : Sylow 3 A | (orbit (W 4 : Subgroup A) R).ncard = 2}
          = {R : Sylow 3 A | (orbit (W 4 : Subgroup A) R).ncard = 4}ᶜ := by
        ext R
        obtain ⟨c, a, b, h⟩ := c3 R
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        rw [o3 R c a b h]
        split <;> simp
      refine ⟨by rw [set4, four], ?_⟩
      have sum := Set.ncard_add_ncard_compl {R : Sylow 3 A | (orbit (W 4 : Subgroup A) R).ncard = 4}
      rw [← compl, n3, set4, four] at sum
      omega

/-! ### Counting elements, exercise 1 -/

abbrev S5 := Equiv.Perm (Fin 5)

lemma cardS5 : Nat.card S5 = 120 := by rw [Nat.card_eq_fintype_card]; decide

def Df : Finset S5 := Finset.univ.filter fun g =>
  g 4 = 4 ∧ (g 0).val / 2 = (g 1).val / 2 ∧ (g 2).val / 2 = (g 3).val / 2

lemma Df_mul : ∀ a ∈ Df, ∀ b ∈ Df, a * b ∈ Df := by decide +kernel
lemma Df_one : (1 : S5) ∈ Df := by decide +kernel
lemma Df_inv : ∀ a ∈ Df, a⁻¹ ∈ Df := by decide +kernel
lemma Df_card : Df.card = 8 := by decide +kernel
lemma Df_norm : ∀ g : S5, (∀ d ∈ Df, g * d * g⁻¹ ∈ Df) → g ∈ Df := by decide +kernel

def D : Subgroup S5 where
  carrier := Df
  one_mem' := Df_one
  mul_mem' ha hb := Df_mul _ ha _ hb
  inv_mem' ha := Df_inv _ ha

/-- `x.grp.sylow.counting-elements.01.solution`. -/
theorem s5_counts :
    ({x : S5 | orderOf x = 5}.ncard = 24 ∧ Nat.card (Sylow 5 S5) = 6) ∧
    ({x : S5 | orderOf x = 3}.ncard = 20 ∧ Nat.card (Sylow 3 S5) = 10) ∧
    ({x : S5 | x ≠ 1 ∧ ∃ k, orderOf x = 2 ^ k}.ncard = 55 ∧ Nat.card (Sylow 2 S5) = 15 ∧
      (∀ S : Sylow 2 S5, Nat.card (S : Subgroup S5) = 8) ∧ ¬ (2 ^ 3 - 1) ∣ 55 ∧
      (∃ S T : Sylow 2 S5, S ≠ T ∧ (S : Subgroup S5) ⊓ (T : Subgroup S5) ≠ ⊥) ∧
      (∃ S T : Sylow 2 S5, S ≠ T ∧ Nat.card ((S : Subgroup S5) ⊓ (T : Subgroup S5) : Subgroup S5) = 2) ∧
      ∃ S T : Sylow 2 S5, S ≠ T ∧ Nat.card ((S : Subgroup S5) ⊓ (T : Subgroup S5) : Subgroup S5) = 4) := by
  have h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have e5 : {x : S5 | orderOf x = 5}.ncard = 24 := order_count (by decide +kernel)
  have e3 : {x : S5 | orderOf x = 3}.ncard = 20 := order_count (by decide +kernel)
  have c8 : ∀ S : Sylow 2 S5, Nat.card (S : Subgroup S5) = 8 := fun S => by
    simpa using syl_card (n := 3) (m := 15) (by rw [cardS5]; rfl) (by decide) S
  have cD : Nat.card D = 8 := by
    rw [← Df_card]
    exact Nat.card_eq_finsetCard Df
  obtain ⟨S, hS⟩ : ∃ S : Sylow 2 S5, (S : Subgroup S5) = D := by
    refine ⟨Sylow.ofCard D ?_, rfl⟩
    obtain ⟨T⟩ := Sylow.nonempty (p := 2) (G := S5)
    rw [cD, ← T.card_eq_multiplicity, c8]
  have norm : normalizer (S : Set S5) = D := by
    have : (S : Set S5) = (D : Set S5) := by rw [← hS]; rfl
    rw [this]
    refine le_antisymm (fun g hg => ?_) le_normalizer
    exact Df_norm g fun d hd => (mem_normalizer_iff.mp hg d).mp hd
  have n2 : Nat.card (Sylow 2 S5) = 15 := by
    have := (normalizer (S : Set S5)).card_mul_index
    rw [← S.card_eq_index_normalizer, norm, cD, cardS5] at this
    omega
  refine ⟨⟨e5, nsyl (by norm_num) (by rw [cardS5]; decide) (by rw [cardS5]; decide) e5 rfl⟩,
    ⟨e3, nsyl (by norm_num) (by rw [cardS5]; decide) (by rw [cardS5]; decide) e3 rfl⟩,
    ?_, n2, c8, by decide, ?_, ?_⟩
  rotate_left 2
  · have key : ∀ (g : S5) (m : ℕ), g ∉ Df → (Df.filter fun x => g⁻¹ * x * g ∈ Df).card = m →
        ∃ S T : Sylow 2 S5, S ≠ T ∧
          Nat.card ((S : Subgroup S5) ⊓ (T : Subgroup S5) : Subgroup S5) = m := by
      intro g m hg hm
      refine ⟨S, g • S, fun h => ?_, ?_⟩
      · have n : g ∈ normalizer (S : Set S5) := Sylow.smul_eq_iff_mem_normalizer.mp h.symm
        rw [norm] at n
        exact hg n
      · have mem : ∀ x : S5, x ∈ (S : Subgroup S5) ⊓ ((g • S : Sylow 2 S5) : Subgroup S5) ↔
            x ∈ Df.filter fun x => g⁻¹ * x * g ∈ Df := by
          intro x
          have e : x ∈ ((g • S : Sylow 2 S5) : Subgroup S5) ↔ g⁻¹ * x * g ∈ (S : Subgroup S5) := by
            constructor
            · rintro ⟨y, hy, rfl⟩
              have : g⁻¹ * (g * y * g⁻¹) * g = y := by group
              exact this.symm ▸ hy
            · intro hy
              refine ⟨g⁻¹ * x * g, hy, ?_⟩
              show g * (g⁻¹ * x * g) * g⁻¹ = x
              group
          rw [mem_inf, e, hS, Finset.mem_filter]
          rfl
        rw [← hm, ← Nat.card_eq_finsetCard]
        exact Nat.card_congr (Equiv.subtypeEquivRight mem)
    exact ⟨key (Equiv.swap 3 4) 2 (by decide +kernel) (by decide +kernel),
      key (Equiv.swap 1 2) 4 (by decide +kernel) (by decide +kernel)⟩
  · have e : {x : S5 | x ≠ 1 ∧ ∃ k, orderOf x = 2 ^ k}
        = ((Finset.univ.filter fun x : S5 => x ≠ 1 ∧ x ^ 8 = 1 : Finset S5) : Set S5) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => ⟨?_, fun h => ?_⟩
      · rintro ⟨k, hk⟩
        have d : 2 ^ k ∣ 2 ^ 3 * 15 := by
          have := orderOf_dvd_natCard x
          rwa [hk, cardS5] at this
        have d' : 2 ^ k ∣ 2 ^ 3 :=
          (Nat.Coprime.pow_left k (show Nat.Coprime 2 15 by decide)).dvd_of_dvd_mul_right d
        exact orderOf_dvd_iff_pow_eq_one.mp (hk ▸ d')
      · have d : orderOf x ∣ 2 ^ 3 := orderOf_dvd_of_pow_eq_one h
        obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (by norm_num)).mp d
        exact ⟨k, hk⟩
    rw [e, Set.ncard_coe_finset]
    decide +kernel
  · let g : S5 := Equiv.swap 1 2
    refine ⟨S, g • S, fun h => ?_, fun h => ?_⟩
    · have m : g ∈ normalizer (S : Set S5) := Sylow.smul_eq_iff_mem_normalizer.mp h.symm
      rw [norm] at m
      exact absurd (show g ∈ Df from m) (by decide +kernel)
    · let z : S5 := Equiv.swap 0 1 * Equiv.swap 2 3
      have zS : z ∈ (S : Subgroup S5) := by
        rw [hS]; show z ∈ Df; decide +kernel
      have zT : z ∈ ((g • S : Sylow 2 S5) : Subgroup S5) := by
        refine ⟨g⁻¹ * z * g, ?_, ?_⟩
        · show g⁻¹ * z * g ∈ (S : Subgroup S5)
          rw [hS]; show g⁻¹ * z * g ∈ Df; decide +kernel
        · show g * (g⁻¹ * z * g) * g⁻¹ = z
          group
      have : z ∈ (S : Subgroup S5) ⊓ ((g • S : Sylow 2 S5) : Subgroup S5) := ⟨zS, zT⟩
      rw [h, mem_bot] at this
      exact absurd this (by decide +kernel)

/-! ### Counting elements, exercise 2 -/

/-- `x.grp.sylow.counting-elements.02.solution`. -/
theorem counting_true_or_false :
    ((∀ (G : Type) [Group G] [Finite G], Nat.card G = 63 → Nat.card (Sylow 7 G) = 1) ∧
      (Nat.card (F × Multiplicative (ZMod 3)) = 63 ∧
        (∃ x y : F × Multiplicative (ZMod 3), x * y ≠ y * x) ∧
        Nat.card (Sylow 3 (F × Multiplicative (ZMod 3))) = 7)) ∧
    (Nat.card (DihedralGroup 10) = 20 ∧ Nat.card (Sylow 2 (DihedralGroup 10)) = 5 ∧
      ∀ S : Sylow 2 (DihedralGroup 10), ¬ (S : Subgroup (DihedralGroup 10)).Normal) ∧
    (∀ (G : Type u) [Group G], Nat.card G = 28 → ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 7) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∃ S : Sylow 2 (alternatingGroup (Fin 4)),
        (S : Subgroup (alternatingGroup (Fin 4))).Normal ∧
        ∀ g, g ∈ (S : Subgroup (alternatingGroup (Fin 4))) ↔ g * g = 1) ∧
      ∃ x y : alternatingGroup (Fin 4), x * y ≠ y * x) := by
  have h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro G _ _ hG
    obtain ⟨S⟩ := Sylow.nonempty (p := 7) (G := G)
    have hS := syl_card (n := 1) (m := 9) (by rw [hG]; rfl) (by decide) S
    have ix : (S : Subgroup G).index = 9 := by
      have := (S : Subgroup G).card_mul_index
      rw [hS, hG] at this
      omega
    have d := ix ▸ S.card_dvd_index
    have m := card_sylow_modEq_one 7 G
    have le := Nat.le_of_dvd (by norm_num) d
    have pos : 0 < Nat.card (Sylow 7 G) := Nat.card_pos
    unfold Nat.ModEq at m
    interval_cases h : Nat.card (Sylow 7 G) <;> omega
  · refine ⟨?_, ?_, ?_⟩
    · rw [Nat.card_prod, card_F]
      simp
    · refine ⟨(s0, 1), (tr, 1), fun h => ?_⟩
      exact F_facts.2.2.2 (congrArg Prod.fst h)
    · have card : Nat.card (F × Multiplicative (ZMod 3)) = 3 ^ 2 * 7 := by
        rw [Nat.card_prod, card_F]; simp
      obtain ⟨S⟩ := Sylow.nonempty (p := 3) (G := F × Multiplicative (ZMod 3))
      have c9 := syl_card card (by decide)
      have ix : (S : Subgroup (F × Multiplicative (ZMod 3))).index = 7 := by
        have := (S : Subgroup (F × Multiplicative (ZMod 3))).card_mul_index
        rw [c9 S, card] at this
        omega
      have d := ix ▸ S.card_dvd_index
      rcases (Nat.dvd_prime (by norm_num)).mp d with h | h
      · exfalso
        have := (Nat.card_eq_one_iff_unique.mp h).1
        obtain ⟨h0, h1, ne, -⟩ := F_facts
        have mk : ∀ T : Subgroup F, Nat.card T = 3 →
            Nat.card (T.prod (⊤ : Subgroup (Multiplicative (ZMod 3)))) =
              3 ^ (Nat.card (F × Multiplicative (ZMod 3))).factorization 3 := by
          intro T hT
          rw [← S.card_eq_multiplicity, c9 S,
            Nat.card_congr (T.prodEquiv ⊤).toEquiv, Nat.card_prod, hT, card_top]
          simp
        have e := Subsingleton.elim (Sylow.ofCard _ (mk _ h0)) (Sylow.ofCard _ (mk _ h1))
        have e' : (zpowers s0).prod (⊤ : Subgroup (Multiplicative (ZMod 3)))
            = (zpowers s1).prod ⊤ :=
          congrArg Sylow.toSubgroup e
        apply ne
        ext x
        have := SetLike.ext_iff.mp e' (x, 1)
        simpa [mem_prod] using this
      · exact h
  · have n : Nat.card (Sylow 2 (DihedralGroup 10)) = 5 :=
      (Arche.Lessons.Catalogue.Sylow.DihedralGroups.sylow_of_dihedral (n := 10) (k := 5) (a := 1)
        (by norm_num) (by decide)).2.1.2.2.1
    refine ⟨DihedralGroup.nat_card, n, fun S normal => ?_⟩
    have : Unique (Sylow 2 (DihedralGroup 10)) := Sylow.unique_of_normal S normal
    rw [Nat.card_unique] at n
    exact absurd n (by decide)
  · intro G _ hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    obtain ⟨S⟩ := Sylow.nonempty (p := 7) (G := G)
    have hS := syl_card (n := 1) (m := 4) (by rw [hG]; rfl) (by decide) S
    exact ⟨S, (Arche.Lessons.Catalogue.Sylow.ForcedOrders.index_below_p_by_counting (p := 7) (a := 1)
      (m := 4) (by norm_num) le_rfl (by norm_num) (by norm_num) (by rw [hG]; rfl)).2.2 S,
      by simpa using hS⟩
  · have A4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    have mul : ∀ a b : alternatingGroup (Fin 4), a * a = 1 → b * b = 1 →
        a * b * (a * b) = 1 := by decide +kernel
    let K : Subgroup (alternatingGroup (Fin 4)) :=
      { carrier := {g | g * g = 1}
        one_mem' := mul_one 1
        mul_mem' := fun ha hb => mul _ _ ha hb
        inv_mem' := fun {a} (ha : a * a = 1) => show a⁻¹ * a⁻¹ = 1 by
          rw [← mul_inv_rev, ha, inv_one] }
    have cK : Nat.card K = 4 := by
      have : Nat.card {g : alternatingGroup (Fin 4) // g * g = 1} = 4 := by
        rw [Nat.card_eq_fintype_card]; decide +kernel
      exact this
    have normal : K.Normal := ⟨fun a (ha : a * a = 1) g => show
        g * a * g⁻¹ * (g * a * g⁻¹) = 1 by
      have : g * a * g⁻¹ * (g * a * g⁻¹) = g * (a * a) * g⁻¹ := by group
      rw [this, ha, mul_one, mul_inv_cancel]⟩
    obtain ⟨T⟩ := Sylow.nonempty (p := 2) (G := alternatingGroup (Fin 4))
    have c : Nat.card K = 2 ^ (Nat.card (alternatingGroup (Fin 4))).factorization 2 := by
      rw [cK, ← T.card_eq_multiplicity,
        syl_card (n := 2) (m := 3) (by rw [A4]; rfl) (by decide) T]
      rfl
    exact ⟨A4, ⟨Sylow.ofCard K c, normal, fun _ => Iff.rfl⟩, by decide +kernel⟩

/-! ### Counting elements, exercise 3 -/

/-- `x.grp.sylow.counting-elements.03.solution`. -/
theorem order_thirty (G : Type u) [Group G] (hG : Nat.card G = 30)
    (h15 : {x : G | orderOf x = 2}.ncard = 15) :
    {x : G | orderOf x = 1}.ncard = 1 ∧ {x : G | orderOf x = 2}.ncard = 15 ∧
    {x : G | orderOf x = 3}.ncard = 2 ∧ {x : G | orderOf x = 5}.ncard = 4 ∧
    {x : G | orderOf x = 15}.ncard = 8 ∧ {x : G | orderOf x = 6}.ncard = 0 ∧
    {x : G | orderOf x = 10}.ncard = 0 ∧ {x : G | orderOf x = 30}.ncard = 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨n3, n5, join⟩ := Arche.Lessons.Catalogue.Sylow.OrderThirty.byCounting G hG
  have prime : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → ¬ p ^ 2 ∣ Nat.card G →
      Nat.card (Sylow p G) = 1 → {x : G | orderOf x = p}.ncard = p - 1 := by
    intro p hp a b one
    have := ((Arche.Lessons.Catalogue.Sylow.ElementsOfPrimeOrder.certificate (G := G) hp).2.2.1
      a b).2
    rwa [one, one_mul] at this
  have e3 : {x : G | orderOf x = 3}.ncard = 2 :=
    prime 3 (by norm_num) (by rw [hG]; decide) (by rw [hG]; decide) n3
  have e5 : {x : G | orderOf x = 5}.ncard = 4 :=
    prime 5 (by norm_num) (by rw [hG]; decide) (by rw [hG]; decide) n5
  obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
  obtain ⟨Q⟩ := Sylow.nonempty (p := 5) (G := G)
  obtain ⟨H, -, cyc, -, cH, -, odd⟩ := join P Q
  have inH : ∀ x : G, x ∈ H → orderOf x ∣ 15 := fun x hx => cH ▸ orderOf_dvd_natCard H hx
  have e15 : {x : G | orderOf x = 15}.ncard = 8 := by
    classical
    have := Fintype.ofFinite H
    have t := IsCyclic.card_orderOf_eq_totient (α := H) (d := 15)
      (by rw [← Nat.card_eq_fintype_card, cH])
    have img : {x : G | orderOf x = 15}
        = Subtype.val '' ((Finset.univ.filter fun a : H => orderOf a = 15 : Finset H) : Set H) := by
      ext x
      constructor
      · intro hx
        have hx' : orderOf x = 15 := hx
        refine ⟨⟨x, odd x (by rw [hx']; decide)⟩, ?_, rfl⟩
        simp [hx']
      · rintro ⟨a, ha, rfl⟩
        simpa using ha
    rw [img, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset, t]
    decide
  have out : {x : G | orderOf x = 2} = (H : Set G)ᶜ := by
    refine Set.eq_of_subset_of_ncard_le (fun x hx hH => ?_) ?_
    · have := inH x hH
      rw [show orderOf x = 2 from hx] at this
      exact absurd this (by decide)
    · have sum := Set.ncard_add_ncard_compl (H : Set G)
      have : (H : Set G).ncard = 15 := by rw [← Nat.card_coe_set_eq]; exact cH
      rw [this, hG] at sum
      omega
  have zero : ∀ d : ℕ, ¬ d ∣ 15 → d ≠ 2 → {x : G | orderOf x = d}.ncard = 0 := by
    intro d nd ne
    have : {x : G | orderOf x = d} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' : orderOf x = d := hx
      by_cases hH : x ∈ H
      · exact nd (hx' ▸ inH x hH)
      · have : x ∈ {x : G | orderOf x = 2} := out ▸ hH
        exact ne (hx'.symm.trans this)
    rw [this, Set.ncard_empty]
  refine ⟨?_, h15, e3, e5, e15, zero 6 (by decide) (by decide), zero 10 (by decide) (by decide),
    zero 30 (by decide) (by decide)⟩
  have : {x : G | orderOf x = 1} = {1} := by
    ext x
    simp [orderOf_eq_one_iff]
  rw [this, Set.ncard_singleton]

/-! ### Counting elements, exercise 4 -/

/-- `x.grp.sylow.counting-elements.04.solution`. -/
theorem order_fifty_six (G : Type u) [Group G] (hG : Nat.card G = 56) :
    (¬ IsSimpleGroup G ∧
      ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 7 ∨ Nat.card N = 8) ∧ N ≠ ⊥ ∧ N ≠ ⊤) ∧
    (Nat.card (Sylow 7 G) = 8 → ∀ V : Sylow 2 G, (V : Subgroup G).Normal ∧
      ∀ v ∈ (V : Subgroup G), v ≠ 1 → orderOf v = 2) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have h2 : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have c2 : ∀ V : Sylow 2 G, Nat.card (V : Subgroup G) = 8 := fun V => by
    simpa using syl_card (n := 3) (m := 7) (by rw [hG]; rfl) (by decide) V
  have c7 : ∀ S : Sylow 7 G, Nat.card (S : Subgroup G) = 7 := fun S => by
    simpa using syl_card (n := 1) (m := 8) (by rw [hG]; rfl) (by decide) S
  have mers := Arche.Lessons.Catalogue.Sylow.ForcedOrders.mersenne_order (G := G) (k := 3) (q := 7)
    (by norm_num) (by norm_num) (by norm_num) (by rw [hG]; rfl)
  have N : ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 7 ∨ Nat.card N = 8) ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    have fin : ∀ N : Subgroup G, N.Normal → Nat.card N = 7 ∨ Nat.card N = 8 →
        ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 7 ∨ Nat.card N = 8) ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
      intro N hn h
      refine ⟨N, hn, h, fun e => ?_, fun e => ?_⟩
      · rw [e, card_bot] at h; omega
      · rw [e, card_top, hG] at h; omega
    rcases mers.2.2.1 with ⟨S, hS⟩ | ⟨S, hS⟩
    · exact fin _ hS (Or.inr (c2 S))
    · exact fin _ hS (Or.inl (c7 S))
  refine ⟨⟨fun simple => ?_, N⟩, fun n7 V => ?_⟩
  · obtain ⟨N, hn, -, b, t⟩ := N
    exact (hn.eq_bot_or_eq_top).elim b t
  have nV : (V : Subgroup G).Normal := normal_of_one (mers.2.1 n7) V
  refine ⟨nV, fun v hv v1 => ?_⟩
  obtain ⟨S⟩ := Sylow.nonempty (p := 7) (G := G)
  have normS : normalizer ((S : Subgroup G) : Set G) = (S : Subgroup G) := by
    refine (eq_of_le_of_card_ge le_normalizer ?_).symm
    have := (normalizer ((S : Subgroup G) : Set G)).card_mul_index
    have ix : (normalizer ((S : Subgroup G) : Set G)).index = 8 :=
      S.card_eq_index_normalizer.symm.trans n7
    rw [ix, hG] at this
    rw [c7]
    omega
  have free : ∀ u ∈ (V : Subgroup G), u ≠ 1 → ∀ s ∈ (S : Subgroup G), s * u = u * s → s = 1 := by
    intro u hu u1 s hs com
    by_contra s1
    have os : orderOf s = 7 := by
      have d : orderOf s ∣ 7 := c7 S ▸ orderOf_dvd_natCard _ hs
      exact ((Nat.dvd_prime (by norm_num)).mp d).resolve_left (by rwa [orderOf_eq_one_iff])
    have gen : zpowers s = (S : Subgroup G) :=
      eq_of_le_of_card_ge (zpowers_le.mpr hs) (by rw [c7, Nat.card_zpowers, os])
    have uc : ∀ t ∈ (S : Subgroup G), Commute t u := by
      intro t ht
      rw [← gen] at ht
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp ht
      exact Commute.zpow_left com n
    have un : u ∈ normalizer ((S : Subgroup G) : Set G) := by
      rw [mem_normalizer_iff]
      intro t
      constructor
      · intro ht
        rw [← (uc t ht).eq, mul_inv_cancel_right]
        exact ht
      · intro ht
        have e : u * t * u⁻¹ = t := by
          have := (uc _ ht).eq
          rw [inv_mul_cancel_right] at this
          exact (mul_left_cancel this).symm
        exact e ▸ ht
    rw [normS] at un
    have a : orderOf u ∣ 7 := c7 S ▸ orderOf_dvd_natCard _ un
    have b : orderOf u ∣ 8 := c2 V ▸ orderOf_dvd_natCard _ hu
    have : orderOf u ∣ 1 := Nat.dvd_gcd a b
    exact u1 (orderOf_eq_one_iff.mp (Nat.dvd_one.mp this))
  -- the conjugates of `v` by the elements of `S` are all of `V` but `1`
  let X : Set G := (V : Set G) \ {1}
  have cX : X.ncard = 7 := by
    have : (V : Set G).ncard = 8 := by rw [← Nat.card_coe_set_eq]; exact c2 V
    show ((V : Set G) \ {1}).ncard = 7
    rw [Set.ncard_sdiff_singleton_of_mem (show (1 : G) ∈ (V : Set G) from one_mem _), this]
  let f : G → G := fun s => s * v * s⁻¹
  have inj : Set.InjOn f (S : Set G) := by
    intro a ha b hb e
    have com : (b⁻¹ * a) * v = v * (b⁻¹ * a) := by
      have h' := congrArg (fun z => b⁻¹ * z * a) e
      simpa [f, mul_assoc] using h'
    have := free v hv v1 (b⁻¹ * a) (mul_mem (inv_mem hb) ha) com
    exact (inv_mul_eq_one.mp this).symm
  have img : f '' (S : Set G) = X := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · rintro _ ⟨s, -, rfl⟩
      exact ⟨nV.conj_mem v hv s, fun h => v1 (conj_eq_one_iff.mp h)⟩
    · have : (S : Set G).ncard = 7 := by rw [← Nat.card_coe_set_eq]; exact c7 S
      rw [cX, inj.ncard_image, this]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (V : Subgroup G)) 2 (by rw [c2]; decide)
  have ou : orderOf (u : G) = 2 := by rw [orderOf_coe, hu]
  have uX : (u : G) ∈ X := ⟨u.2, fun h => by
    rw [Set.mem_singleton_iff] at h
    rw [h, orderOf_one] at ou
    exact absurd ou (by decide)⟩
  rw [← img] at uX
  obtain ⟨s, -, hs⟩ := uX
  rw [← hs] at ou
  rw [← ou]
  exact ((MulAut.conj s).orderOf_eq v).symm

end Arche.Lessons.Sol.L5.C1
