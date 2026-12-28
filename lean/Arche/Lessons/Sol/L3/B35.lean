import Mathlib
import Arche.Lessons.Astra.PermutationsClassSplitting1.Total

/-!
# Worked solutions: class splitting and conjugacy (batch B35)
-/

namespace Arche.Lessons.Sol.L3.B35

open Equiv Equiv.Perm

/-! ### Class splitting 15 -/

section E15
open DihedralGroup

lemma dihedral_class (n : ℕ) (k : ZMod n) :
    {y : DihedralGroup n | IsConj (r k) y} = {r k, r (-k)} := by
  ext y
  simp only [Set.mem_ofPred_eq, isConj_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, rfl⟩
    cases c with
    | r i => left; simp
    | sr i => right; simp [sub_eq_add_neg, add_comm]
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨sr 0, by simp [sub_eq_add_neg]⟩

lemma dihedral_rot (n : ℕ) [NeZero n] (y : DihedralGroup n) :
    y ∈ Subgroup.zpowers (r 1 : DihedralGroup n) ↔ ∃ i, y = r i := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨(i.val : ℤ), by simp⟩

lemma comm_classes {G : Type*} [Group G] (R : Subgroup G) (hR : ∀ a ∈ R, ∀ b ∈ R, a * b = b * a)
    (y z : R) : IsConj y z ↔ y = z := by
  rw [isConj_iff]
  constructor
  · rintro ⟨c, rfl⟩
    have h : (c : G) * y = y * c := hR c c.2 y y.2
    apply Subtype.ext
    push_cast
    rw [h, mul_inv_cancel_right]
  · rintro rfl
    exact ⟨1, by simp⟩

/-- The number of classes of the abelian subgroup `R` met by a subset of `R`. -/
lemma comm_count {G : Type*} [Group G] (R : Subgroup G) (hR : ∀ a ∈ R, ∀ b ∈ R, a * b = b * a)
    (S : Set G) (hS : S ⊆ R) :
    (ConjClasses.mk '' {y : R | (y : G) ∈ S}).ncard = S.ncard := by
  have inj : Function.Injective (ConjClasses.mk : R → ConjClasses R) := fun a b h =>
    (comm_classes R hR a b).mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [Set.ncard_image_of_injective _ inj]
  exact Set.ncard_preimage_of_injective_subset_range Subtype.val_injective (by simpa using hS)

abbrev H8 : Subgroup (QuaternionGroup 2) := Subgroup.zpowers (QuaternionGroup.a 1)

lemma H8_mem (y : QuaternionGroup 2) : y ∈ H8 ↔ ∃ i, y = QuaternionGroup.a i := by
  constructor
  · rintro ⟨m, rfl⟩
    cases m with
    | ofNat m =>
      exact ⟨m, by simp [QuaternionGroup.a_one_pow]⟩
    | negSucc m =>
      refine ⟨-((m + 1 : ℕ) : ZMod (2 * 2)), ?_⟩
      show QuaternionGroup.a 1 ^ (Int.negSucc m) = _
      rw [zpow_negSucc, QuaternionGroup.a_one_pow]
      rfl
  · rintro ⟨i, rfl⟩
    exact ⟨(i.val : ℤ), by
      show QuaternionGroup.a 1 ^ (i.val : ℤ) = _
      rw [zpow_natCast, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]⟩

open QuaternionGroup in
lemma q8_classes :
    (∀ y : QuaternionGroup 2, IsConj (1 : QuaternionGroup 2) y ↔ y = 1) ∧
    (∀ y, IsConj (a 2 : QuaternionGroup 2) y ↔ y = a 2) ∧
    (∀ y, IsConj (a 1 : QuaternionGroup 2) y ↔ y = a 1 ∨ y = a 3) ∧
    (∀ y, IsConj (xa 0 : QuaternionGroup 2) y ↔ y = xa 0 ∨ y = xa 2) ∧
    (∀ y, IsConj (xa 1 : QuaternionGroup 2) y ↔ y = xa 1 ∨ y = xa 3) := by
  simp only [isConj_iff]
  decide

open QuaternionGroup in
/-- x.grp.permutations.class-splitting.15.solution -/
theorem splitting15 :
    (∀ n : ℕ, 3 ≤ n → ∀ k : ℕ,
      let c : Set (DihedralGroup n) := {y | IsConj ((r 1) ^ k) y}
      let R : Subgroup (DihedralGroup n) := Subgroup.zpowers (r 1)
      c = {(r 1) ^ k, ((r 1) ^ k)⁻¹} ∧ c ⊆ R ∧
      (∀ y z : R, IsConj y z ↔ y = z) ∧
      ((r 1 : DihedralGroup n) ^ (2 * k) = 1 ↔ n ∣ 2 * k) ∧
      (ConjClasses.mk '' {y : R | (y : DihedralGroup n) ∈ c}).ncard = (if n ∣ 2 * k then 1 else 2)) ∧
    ((∀ y : QuaternionGroup 2, IsConj (1 : QuaternionGroup 2) y ↔ y = 1) ∧
    (∀ y, IsConj (a 2 : QuaternionGroup 2) y ↔ y = a 2) ∧
    (∀ y, IsConj (a 1 : QuaternionGroup 2) y ↔ y = a 1 ∨ y = a 3) ∧
    (∀ y, IsConj (xa 0 : QuaternionGroup 2) y ↔ y = xa 0 ∨ y = xa 2) ∧
    (∀ y, IsConj (xa 1 : QuaternionGroup 2) y ↔ y = xa 1 ∨ y = xa 3)) ∧
    (∀ x : QuaternionGroup 2, {y | IsConj x y} ⊆ (H8 : Set (QuaternionGroup 2)) ↔
      x = 1 ∨ x = a 2 ∨ x = a 1 ∨ x = a 3) ∧
    (∀ x ∈ H8, (ConjClasses.mk '' {y : H8 | IsConj x y.1}).ncard =
      (if x = a 1 ∨ x = a 3 then 2 else 1)) := by
  refine ⟨?_, q8_classes, ?_, ?_⟩
  · intro n hn k c R
    have : NeZero n := ⟨by omega⟩
    have hk : (r 1 : DihedralGroup n) ^ k = r (k : ZMod n) := r_one_pow k
    have hc : c = {r (k : ZMod n), r (-(k : ZMod n))} := by
      simp only [c, hk, dihedral_class]
    have sub : c ⊆ R := by
      rw [hc]
      rintro y (rfl | rfl) <;> exact (dihedral_rot n _).mpr ⟨_, rfl⟩
    have hR : ∀ a ∈ R, ∀ b ∈ R, a * b = b * a := by
      intro a ha b hb
      obtain ⟨i, rfl⟩ := (dihedral_rot n a).mp ha
      obtain ⟨j, rfl⟩ := (dihedral_rot n b).mp hb
      simp [add_comm]
    have two : (r 1 : DihedralGroup n) ^ (2 * k) = 1 ↔ n ∣ 2 * k := by
      rw [← orderOf_dvd_iff_pow_eq_one, orderOf_r_one]
    have neg : r (-(k : ZMod n)) = r (k : ZMod n) ↔ n ∣ 2 * k := by
      rw [← ZMod.natCast_eq_zero_iff, r.injEq, neg_eq_iff_add_eq_zero]
      push_cast
      rw [two_mul]
    refine ⟨?_, sub, comm_classes R hR, two, ?_⟩
    · rw [hc, hk, inv_r]
    · rw [comm_count R hR c sub, hc]
      split_ifs with h
      · rw [neg.mpr h]; simp
      · exact Set.ncard_pair (fun e => h (neg.mp e.symm))
  · intro x
    have key : ∀ x : QuaternionGroup 2, (∀ y, IsConj x y → ∃ i, y = a i) ↔
        x = 1 ∨ x = a 2 ∨ x = a 1 ∨ x = a 3 := by
      simp only [isConj_iff]
      decide
    rw [← key]
    exact forall_congr' fun y => imp_congr_right fun _ => H8_mem y
  · intro x hx
    have hR : ∀ a ∈ H8, ∀ b ∈ H8, a * b = b * a := by
      intro u hu v hv
      obtain ⟨i, rfl⟩ := (H8_mem u).mp hu
      obtain ⟨j, rfl⟩ := (H8_mem v).mp hv
      simp [add_comm]
    have sub : {y | IsConj x y} ⊆ (H8 : Set (QuaternionGroup 2)) := by
      intro y hy
      obtain ⟨c, rfl⟩ := isConj_iff.mp hy
      obtain ⟨i, rfl⟩ := (H8_mem x).mp hx
      have : ∀ (c : QuaternionGroup 2) i, ∃ j, c * a i * c⁻¹ = a j := by decide
      exact (H8_mem _).mpr (this c i)
    have e : {y : H8 | IsConj x y.1} = {y : H8 | (y : QuaternionGroup 2) ∈ {y | IsConj x y}} := rfl
    rw [e, comm_count H8 hR _ sub]
    obtain ⟨i, rfl⟩ := (H8_mem x).mp hx
    obtain ⟨h1, h2, h3, _, _⟩ := q8_classes
    have cases : ∀ i : ZMod (2 * 2), i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases i with rfl | rfl | rfl | rfl
    · have : {y | IsConj (a 0 : QuaternionGroup 2) y} = {1} := Set.ext h1
      rw [this, Set.ncard_singleton, if_neg (by decide)]
    · have : {y | IsConj (a 1 : QuaternionGroup 2) y} = {a 1, a 3} := Set.ext h3
      rw [this, Set.ncard_pair (by decide), if_pos (by decide)]
    · have : {y | IsConj (a 2 : QuaternionGroup 2) y} = {a 2} := Set.ext h2
      rw [this, Set.ncard_singleton, if_neg (by decide)]
    · have : {y | IsConj (a 3 : QuaternionGroup 2) y} = {a 1, a 3} := by
        have c : IsConj (a 1 : QuaternionGroup 2) (a 3) := (h3 _).mpr (Or.inr rfl)
        ext y
        exact ⟨fun h => (h3 y).mp (c.trans h), fun h => c.symm.trans ((h3 y).mpr h)⟩
      rw [this, Set.ncard_pair (by decide), if_pos (by decide)]

end E15

/-! ### Class splitting 16 -/

section E16

abbrev A4 := alternatingGroup (Fin 4)

def v1 : A4 := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
def v2 : A4 := ⟨swap 0 2 * swap 1 3, by rw [mem_alternatingGroup]; decide⟩
def v3 : A4 := ⟨swap 0 3 * swap 1 2, by rw [mem_alternatingGroup]; decide⟩

def V : Subgroup A4 where
  carrier := {x | x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have : ∀ a b : A4, (a = 1 ∨ a = v1 ∨ a = v2 ∨ a = v3) → (b = 1 ∨ b = v1 ∨ b = v2 ∨ b = v3) →
        (a * b = 1 ∨ a * b = v1 ∨ a * b = v2 ∨ a * b = v3) := by decide
    exact fun {a b} => this a b
  inv_mem' := by
    have : ∀ a : A4, (a = 1 ∨ a = v1 ∨ a = v2 ∨ a = v3) →
        (a⁻¹ = 1 ∨ a⁻¹ = v1 ∨ a⁻¹ = v2 ∨ a⁻¹ = v3) := by decide
    exact fun {a} => this a

instance : DecidablePred (· ∈ V) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3))

lemma V_normal : V.Normal := ⟨by
  have : ∀ a : A4, a ∈ V → ∀ g : A4, g * a * g⁻¹ ∈ V := by decide
  exact this⟩

lemma A4_card : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

lemma only_normal (N : Subgroup A4) (hN : N.Normal) : N = ⊥ ∨ N = V ∨ N = ⊤ := by
  by_cases h : ∀ c ∈ N, c ∈ V
  · by_cases hb : N = ⊥
    · exact Or.inl hb
    right; left
    obtain ⟨⟨v, hv⟩, v1'⟩ := N.ne_bot_iff_exists_ne_one.mp hb
    have v1'' : v ≠ 1 := fun e => v1' (Subtype.ext e)
    apply le_antisymm h
    intro w hw
    by_cases w1 : w = 1
    · rw [w1]; exact N.one_mem
    have conj : ∀ v ∈ V, v ≠ 1 → ∀ w ∈ V, w ≠ 1 → ∃ g : A4, g * v * g⁻¹ = w := by decide
    obtain ⟨g, rfl⟩ := conj v (h v hv) v1'' w hw w1
    exact hN.conj_mem v hv g
  · right; right
    push Not at h
    obtain ⟨c, hc, hcV⟩ := h
    have big : ∀ c : A4, c ∉ V → 9 ≤ (insert 1 (Finset.univ.image (fun g : A4 => g * c * g⁻¹) ∪
        Finset.univ.image (fun g : A4 => g * c⁻¹ * g⁻¹))).card := by decide +kernel
    have le : 9 ≤ Nat.card N := by
      classical
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine le_trans (big c hcV) (Finset.card_le_card fun x hx => ?_)
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.mem_filter] at hx ⊢
      rcases hx with rfl | ⟨g, rfl⟩ | ⟨g, rfl⟩
      · exact N.one_mem
      · exact hN.conj_mem c hc g
      · exact hN.conj_mem _ (N.inv_mem hc) g
    have dvd := N.card_subgroup_dvd_card
    rw [A4_card] at dvd
    apply Subgroup.eq_top_of_card_eq
    rw [A4_card]
    have := Nat.le_of_dvd (by norm_num) dvd
    interval_cases h : Nat.card N <;> omega

/-- x.grp.permutations.class-splitting.16.solution -/
theorem splitting16 :
    (∀ N : Subgroup (alternatingGroup (Fin 5)), N.Normal → N = ⊥ ∨ N = ⊤) ∧
    (({15, 20, 12, 12} : Multiset ℕ).powerset.map (fun s => 1 + s.sum)).toFinset =
      {1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} ∧
    ({1, 13, 16, 21, 25, 28, 33, 36, 40, 45, 48, 60} : Finset ℕ).filter (· ∣ 60) = {1, 60} ∧
    (({3, 4, 4} : Multiset ℕ).powerset.map (fun s => 1 + s.sum)).toFinset = {1, 4, 5, 8, 9, 12} ∧
    ({1, 4, 5, 8, 9, 12} : Finset ℕ).filter (· ∣ 12) = {1, 4, 12} ∧
    (V.Normal ∧ Nat.card V = 4 ∧ V ≠ ⊥ ∧ V ≠ ⊤ ∧
      (V : Set A4) = {1, v1, v2, v3} ∧
      (∀ a ∈ V, ∀ b ∈ V, a ≠ 1 → b ≠ 1 → a ≠ b → a * b ∈ V ∧ a * b ≠ 1 ∧ a * b ≠ a ∧ a * b ≠ b) ∧
      ∀ N : Subgroup A4, N.Normal → N ≠ ⊥ → N ≠ ⊤ → N = V) := by
  have card : Nat.card V = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨?_, by decide, by decide, by decide, by decide, V_normal, card, ?_, ?_, ?_, by decide, ?_⟩
  · intro N hN
    have := alternatingGroup.isSimpleGroup (α := Fin 5) (by simp)
    exact hN.eq_bot_or_eq_top
  · intro h
    rw [h, Subgroup.card_bot] at card
    omega
  · intro h
    rw [h, Subgroup.card_top, A4_card] at card
    omega
  · rfl
  · intro N hN h1 h2
    rcases only_normal N hN with h | h | h
    exacts [(h1 h).elim, h, (h2 h).elim]

end E16

/-! ### Class splitting 17 -/

section E17
open Pointwise

variable {G : Type*} [Group G]

def cls (N : Subgroup G) (x : G) : Set G := {z | ∃ n ∈ N, n * x * n⁻¹ = z}

lemma mem_smul (g y : G) (S : Set G) :
    y ∈ ConjAct.toConjAct g • S ↔ g⁻¹ * y * g ∈ S := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, inv_inv]

lemma smul_cls (H : Subgroup G) [H.Normal] (g y : G) :
    ConjAct.toConjAct g • cls H y = cls H (g * y * g⁻¹) := by
  ext w
  rw [mem_smul]
  constructor
  · rintro ⟨h, hh, e⟩
    refine ⟨g * h * g⁻¹, Subgroup.Normal.conj_mem h hh g, ?_⟩
    have : w = g * (g⁻¹ * w * g) * g⁻¹ := by group
    rw [this, ← e]; group
  · rintro ⟨h, hh, rfl⟩
    refine ⟨g⁻¹ * h * g, by simpa using Subgroup.Normal.conj_mem (H := H) h hh g⁻¹, ?_⟩
    group

lemma mem_cls_self (H : Subgroup G) (y : G) : y ∈ cls H y := ⟨1, H.one_mem, by simp⟩

lemma cls_eq_iff (H : Subgroup G) (y z : G) : cls H y = cls H z ↔ y ∈ cls H z := by
  constructor
  · intro e; rw [← e]; exact mem_cls_self H y
  · rintro ⟨h, hh, rfl⟩
    ext w
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k * h, H.mul_mem hk hh, by group⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k * h⁻¹, H.mul_mem hk (H.inv_mem hh), by group⟩

lemma stab (H : Subgroup G) [H.Normal] (x g : G) :
    ConjAct.toConjAct g • cls H x = cls H x ↔ g ∈ H ⊔ Subgroup.centralizer {x} := by
  rw [smul_cls, cls_eq_iff, Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨h, hh, e⟩
    refine ⟨h, hh, h⁻¹ * g, ?_, by group⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    have : h⁻¹ * g * x = h⁻¹ * (g * x * g⁻¹) * g := by group
    show _ = _
    rw [this, ← e]; group
  · rintro ⟨h, hh, c, hc, rfl⟩
    rw [Subgroup.mem_centralizer_singleton_iff] at hc
    have hc' : c * x = x * c := hc
    refine ⟨h, hh, ?_⟩
    have : h * c * x * (h * c)⁻¹ = h * (c * x * c⁻¹) * h⁻¹ := by group
    rw [this, hc', mul_inv_cancel_right]

/-- The classes of `H` contained in the class of `x` in `G`. -/
def pieces (H : Subgroup G) (x : G) : Set (Set G) := {C | ∃ g : G, C = cls H (g * x * g⁻¹)}

lemma orbit_eq (H : Subgroup G) [H.Normal] (x : G) :
    MulAction.orbit (ConjAct G) (cls H x) = pieces H x := by
  ext C
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨ConjAct.ofConjAct g, by simpa using smul_cls H (ConjAct.ofConjAct g) x⟩
  · rintro ⟨g, rfl⟩
    exact ⟨ConjAct.toConjAct g, smul_cls H g x⟩

lemma count (H : Subgroup G) [H.Normal] (x : G) :
    (pieces H x).ncard = (H ⊔ Subgroup.centralizer {x}).index := by
  rw [← orbit_eq, ← MulAction.index_stabilizer]
  have e : (MulAction.stabilizer (ConjAct G) (cls H x)) =
      (H ⊔ Subgroup.centralizer {x}).comap (ConjAct.ofConjAct : ConjAct G ≃* G).toMonoidHom := by
    ext g
    exact stab H x (ConjAct.ofConjAct g)
  rw [e]
  exact Subgroup.index_comap_of_surjective _ (ConjAct.ofConjAct : ConjAct G ≃* G).surjective

lemma card_piece (H : Subgroup G) [H.Normal] (x g : G) :
    (cls H (g * x * g⁻¹)).ncard = (cls H x).ncard := by
  rw [← smul_cls, ← Set.image_smul]
  exact Set.ncard_image_of_injective _ (MulAction.injective _)

lemma union_pieces (H : Subgroup G) (x : G) :
    ⋃₀ pieces H x = {y | IsConj x y} := by
  ext y
  constructor
  · rintro ⟨C, ⟨g, rfl⟩, h, hh, rfl⟩
    exact isConj_iff.mpr ⟨h * g, by group⟩
  · intro hy
    obtain ⟨g, rfl⟩ := isConj_iff.mp hy
    exact ⟨_, ⟨g, rfl⟩, mem_cls_self H _⟩

/-- x.grp.permutations.class-splitting.17.solution -/
theorem splitting17 {G : Type*} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    (x : G) (hx : x ∈ H) :
    (⋃₀ pieces H x = {y | IsConj x y}) ∧
    (∀ C ∈ pieces H x, C ⊆ H) ∧
    (∀ g, ∀ C ∈ pieces H x, (fun z => g * z * g⁻¹) '' C ∈ pieces H x) ∧
    (∀ C ∈ pieces H x, ∃ g : G, (fun z => g * z * g⁻¹) '' cls H x = C) ∧
    (∀ g, (fun z => g * z * g⁻¹) '' cls H x = cls H x ↔ g ∈ H ⊔ Subgroup.centralizer {x}) ∧
    (pieces H x).ncard = (H ⊔ Subgroup.centralizer {x}).index ∧
    (∀ C ∈ pieces H x, C.ncard = (cls H x).ncard) ∧
    (pieces H x).ncard ∣ H.index ∧
    (H.index = 2 →
      {y | IsConj x y} ⊆ H ∧
      ((∃ g ∉ H, g * x = x * g) → {y | IsConj x y} = cls H x) ∧
      ((¬ ∃ g ∉ H, g * x = x * g) → (pieces H x).ncard = 2 ∧
        ∀ g ∉ H, ∀ C ∈ pieces H x, (fun z => g * z * g⁻¹) '' C ∈ pieces H x ∧
          (fun z => g * z * g⁻¹) '' C ≠ C ∧ ((fun z => g * z * g⁻¹) '' C).ncard = C.ncard)) := by
  have im : ∀ g y : G, (fun z => g * z * g⁻¹) '' cls H y = cls H (g * y * g⁻¹) := by
    intro g y
    rw [← smul_cls, ← Set.image_smul]
    rfl
  have sub : ∀ C ∈ pieces H x, C ⊆ H := by
    rintro _ ⟨g, rfl⟩ z ⟨h, hh, rfl⟩
    exact Subgroup.Normal.conj_mem _ (Subgroup.Normal.conj_mem x hx g) h
  have act : ∀ g, ∀ C ∈ pieces H x, (fun z => g * z * g⁻¹) '' C ∈ pieces H x := by
    rintro g _ ⟨k, rfl⟩
    refine ⟨g * k, ?_⟩
    rw [im]; congr 1; group
  have stabs : ∀ g, (fun z => g * z * g⁻¹) '' cls H x = cls H x ↔
      g ∈ H ⊔ Subgroup.centralizer {x} := by
    intro g
    rw [im, ← smul_cls]
    exact stab H x g
  have size : ∀ C ∈ pieces H x, C.ncard = (cls H x).ncard := by
    rintro _ ⟨g, rfl⟩
    exact card_piece H x g
  refine ⟨union_pieces H x, sub, act, ?_, stabs, count H x, size, ?_, ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨g, im g x⟩
  · rw [count]
    exact Subgroup.index_dvd_of_le le_sup_left
  · intro h2
    have inH : {y | IsConj x y} ⊆ H := by
      rw [← union_pieces H x]
      exact Set.sUnion_subset sub
    refine ⟨inH, ?_, ?_⟩
    · rintro ⟨g, hg, hc⟩
      have top : H ⊔ Subgroup.centralizer {x} = ⊤ := by
        apply Subgroup.index_eq_one.mp
        have d := Subgroup.index_dvd_of_le (le_sup_left : H ≤ H ⊔ Subgroup.centralizer {x})
        rw [h2] at d
        rcases (Nat.dvd_prime Nat.prime_two).mp d with h | h
        · exact h
        have eq : H = H ⊔ Subgroup.centralizer {x} := by
          apply Subgroup.eq_of_le_of_card_ge le_sup_left
          have a := H.card_mul_index
          have b := (H ⊔ Subgroup.centralizer {x}).card_mul_index
          rw [h2] at a
          rw [h] at b
          omega
        refine (hg ?_).elim
        rw [eq]
        exact Subgroup.mem_sup_right (Subgroup.mem_centralizer_singleton_iff.mpr hc)
      rw [← union_pieces H x]
      have one : (pieces H x).ncard = 1 := by rw [count, top, Subgroup.index_top]
      obtain ⟨C, hC⟩ := Set.ncard_eq_one.mp one
      have : cls H x ∈ pieces H x := ⟨1, by simp⟩
      rw [hC, Set.mem_singleton_iff] at this
      rw [hC, Set.sUnion_singleton, this]
    · intro no
      have le : Subgroup.centralizer {x} ≤ H := by
        intro g hg
        by_contra h
        exact no ⟨g, h, Subgroup.mem_centralizer_singleton_iff.mp hg⟩
      have two : (pieces H x).ncard = 2 := by rw [count, sup_eq_left.mpr le, h2]
      refine ⟨two, fun g hg C hC => ⟨act g C hC, ?_, ?_⟩⟩
      · obtain ⟨k, rfl⟩ := hC
        intro e
        rw [im, ← smul_cls, stab] at e
        have leC : Subgroup.centralizer {k * x * k⁻¹} ≤ H := by
          intro c hc
          rw [Subgroup.mem_centralizer_singleton_iff] at hc
          have : k⁻¹ * c * k ∈ Subgroup.centralizer {x} := by
            rw [Subgroup.mem_centralizer_singleton_iff]
            change k⁻¹ * c * k * x = x * (k⁻¹ * c * k)
            have l : k⁻¹ * c * k * x = k⁻¹ * (c * (k * x * k⁻¹)) * k := by group
            rw [l, hc.eq]; group
          have := Subgroup.Normal.conj_mem (H := H) _ (le this) k
          simpa [mul_assoc] using this
        rw [sup_eq_left.mpr leC] at e
        exact hg e
      · exact Set.ncard_image_of_injective _ (MulAut.conj g).injective

end E17

/-! ### Class splitting 18 -/

section E18
variable {p : ℕ} [Fact p.Prime]

/-- `i ↦ i + 1`: the `p`-cycle, with the point `p` renamed `0`. -/
def X : Perm (ZMod p) := Equiv.addRight 1

/-- `i ↦ k i`. -/
def M : (ZMod p)ˣ →* Perm (ZMod p) where
  toFun k := Units.mulLeft k
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

lemma M_apply (k : (ZMod p)ˣ) (i : ZMod p) : M k i = k * i := rfl

lemma X_pow (n : ℕ) (i : ZMod p) : (X ^ n) i = i + n := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, ih]
    simp only [X, Equiv.coe_addRight]
    push_cast; ring

lemma X_pow_val (a : ZMod p) : X ^ a.val = Equiv.addRight a := by
  ext i
  rw [X_pow]
  simp

lemma carries (h : Perm (ZMod p)) (a : ZMod p) :
    h * X * h⁻¹ = X ^ a.val ↔ ∀ i, h i = a * i + h 0 := by
  rw [mul_inv_eq_iff_eq_mul, X_pow_val]
  constructor
  · intro e
    have step : ∀ i, h (i + 1) = h i + a := fun i => by
      simpa [X] using congrArg (fun f : Perm (ZMod p) => f i) e
    have nat : ∀ n : ℕ, h n = a * n + h 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => push_cast; rw [step, ih]; ring
    intro i
    simpa using nat i.val
  · intro e
    ext i
    simp only [Perm.mul_apply, X, Equiv.coe_addRight]
    rw [e (i + 1), e i]; ring

lemma affine (k : (ZMod p)ˣ) (c : ZMod p) (h : Perm (ZMod p)) :
    (∀ i, h i = k * i + c) ↔ h = M k * X ^ ((↑k⁻¹ : ZMod p) * c).val := by
  have e : ∀ i, (M k * X ^ ((↑k⁻¹ : ZMod p) * c).val : Perm (ZMod p)) i = k * i + c := by
    intro i
    rw [Perm.mul_apply, X_pow_val, M_apply, Equiv.coe_addRight, mul_add, ← mul_assoc,
      Units.mul_inv, one_mul]
  constructor
  · intro f
    ext i
    rw [f, e]
  · rintro rfl
    exact e

lemma sign_X (hp : p ≠ 2) : sign (X : Perm (ZMod p)) = 1 := by
  have odd := (Fact.out : p.Prime).odd_of_ne_two hp
  have h : (sign (X : Perm (ZMod p))) ^ p = 1 := by
    have : (X : Perm (ZMod p)) ^ p = 1 := by
      ext i; rw [X_pow]; simp
    rw [← map_pow, this, map_one]
  rcases Int.units_eq_one_or (sign (X : Perm (ZMod p))) with e | e
  · exact e
  · rw [e, odd.neg_one_pow] at h
    exact absurd h (by decide)

lemma sign_generator (hp : p ≠ 2) (g : (ZMod p)ˣ) (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    sign (M g) = -1 := by
  have P : p.Prime := Fact.out
  have odd := P.odd_of_ne_two hp
  have three : 3 ≤ p := by
    have := P.two_le; omega
  have g1 : (g : ZMod p) ≠ 1 := by
    intro h
    have g1 : g = 1 := Units.ext h
    have : Nat.card (ZMod p)ˣ = 1 := by
      rw [← orderOf_eq_card_of_forall_mem_zpowers hg, g1, orderOf_one]
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at this
    omega
  have moved : ∀ y : ZMod p, M g y ≠ y ↔ y ≠ 0 := by
    intro y
    rw [M_apply]
    constructor
    · rintro h rfl; simp at h
    · intro y0 h
      exact g1 ((mul_left_eq_self₀.mp h).resolve_right y0)
  have cyc : (M g).IsCycle := by
    refine ⟨1, (moved 1).mpr one_ne_zero, fun y hy => ?_⟩
    have y0 := (moved y).mp hy
    obtain ⟨j, hj⟩ := hg (Units.mk0 y y0)
    refine ⟨j, ?_⟩
    have hj' : g ^ j = Units.mk0 y y0 := hj
    rw [← map_zpow, hj', M_apply, mul_one, Units.val_mk0]
  have sup : (M g).supportFinset = Finset.univ.erase 0 := by
    ext y
    simp [moved]
  rw [cyc.sign, sup, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  obtain ⟨t, ht⟩ := odd
  have : p - 1 = 2 * t := by omega
  rw [this, pow_mul]
  simp

/-- `m_k` is even exactly when `k` is a square. -/
lemma sign_M (hp : p ≠ 2) (k : (ZMod p)ˣ) : sign (M k) = 1 ↔ IsSquare (k : ZMod p) := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  constructor
  · intro h
    obtain ⟨j, hj⟩ := hg k
    have hj' : g ^ j = k := hj
    rcases Int.even_or_odd j with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨((g ^ i : (ZMod p)ˣ) : ZMod p), ?_⟩
      rw [← Units.val_mul, ← zpow_add, ← hi, hj']
    · rw [← hj', map_zpow, map_zpow, sign_generator hp g hg, hi] at h
      rw [Odd.neg_one_zpow ⟨i, rfl⟩] at h
      exact absurd h (by decide)
  · rintro ⟨c, hc⟩
    have c0 : c ≠ 0 := by
      rintro rfl
      exact k.ne_zero (by rw [hc, mul_zero])
    have : k = Units.mk0 c c0 * Units.mk0 c c0 := Units.ext (by simpa using hc)
    rw [this, map_mul, Perm.sign_mul]
    exact Int.units_mul_self _

lemma conj_even (hp : p ≠ 2) (k : (ZMod p)ˣ) :
    (∃ h : Perm (ZMod p), sign h = 1 ∧ h * X * h⁻¹ = X ^ (k : ZMod p).val) ↔
      IsSquare (k : ZMod p) := by
  rw [← sign_M hp]
  constructor
  · rintro ⟨h, hs, he⟩
    have f := (carries h _).mp he
    rw [(affine k _ h).mp f, Perm.sign_mul, map_pow sign, sign_X hp, one_pow, mul_one] at hs
    exact hs
  · intro hs
    refine ⟨M k, hs, (carries _ _).mpr fun i => ?_⟩
    simp [M_apply]

/-- The affine maps `i ↦ k i + c` with `k` in `K`. -/
def A (K : Subgroup (ZMod p)ˣ) : Set (Perm (ZMod p)) :=
  {h | ∃ k ∈ K, ∃ c : ZMod p, ∀ i, h i = k * i + c}

lemma card_A (K : Subgroup (ZMod p)ˣ) : (A K).ncard = p * Nat.card K := by
  let f : K × ZMod p → Perm (ZMod p) := fun q => (Equiv.addRight q.2) * M q.1.1
  have fa : ∀ q i, f q i = (q.1.1 : ZMod p) * i + q.2 := fun q i => rfl
  have inj : Function.Injective f := by
    rintro ⟨k, c⟩ ⟨k', c'⟩ e
    have h0 := congrArg (fun h : Perm (ZMod p) => h 0) e
    have h1 := congrArg (fun h : Perm (ZMod p) => h 1) e
    simp only [fa, mul_zero, zero_add, mul_one] at h0 h1
    subst h0
    have : (k.1 : ZMod p) = k'.1 := add_right_cancel h1
    rw [Subtype.ext (Units.ext this)]
  have : A K = Set.range f := by
    ext h
    constructor
    · rintro ⟨k, hk, c, e⟩
      exact ⟨(⟨k, hk⟩, c), Equiv.ext fun i => by rw [fa, e]⟩
    · rintro ⟨⟨k, c⟩, rfl⟩
      exact ⟨k.1, k.2, c, fa _⟩
  rw [this, Set.ncard_range_of_injective inj, Nat.card_prod, Nat.card_zmod, mul_comm]

lemma order_X : orderOf (X : Perm (ZMod p)) = p := by
  have P : p.Prime := Fact.out
  apply orderOf_eq_prime
  · ext i; rw [X_pow]; simp
  · intro h
    have := congrArg (fun f : Perm (ZMod p) => f 0) h
    simp [X] at this

lemma normaliser (h : Perm (ZMod p)) :
    h ∈ Subgroup.normalizer (Subgroup.zpowers (X : Perm (ZMod p)) : Set (Perm (ZMod p))) ↔
      h ∈ A (⊤ : Subgroup (ZMod p)ˣ) := by
  constructor
  · intro hn
    have m : h * X * h⁻¹ ∈ Subgroup.zpowers (X : Perm (ZMod p)) :=
      (Subgroup.mem_normalizer_iff.mp hn X).mp (Subgroup.mem_zpowers _)
    have fin : IsOfFinOrder (X : Perm (ZMod p)) := isOfFinOrder_of_finite _
    rw [← fin.mem_powers_iff_mem_zpowers] at m
    obtain ⟨n, hn'⟩ := m
    have e : h * X * h⁻¹ = X ^ (n : ZMod p).val := by
      rw [← hn', ZMod.val_natCast]
      have := pow_mod_orderOf (X : Perm (ZMod p)) n
      rw [order_X] at this
      exact this.symm
    have f := (carries h _).mp e
    have n0 : (n : ZMod p) ≠ 0 := by
      intro z
      have := f 1
      rw [z, zero_mul, zero_add] at this
      exact one_ne_zero (h.injective this)
    exact ⟨Units.mk0 _ n0, Subgroup.mem_top _, h 0, f⟩
  · rintro ⟨k, -, c, f⟩
    have e : h * X * h⁻¹ = X ^ (k : ZMod p).val := by
      rw [carries]
      intro i
      rw [f i, f 0]; simp
    have le : ∀ y ∈ Subgroup.zpowers (X : Perm (ZMod p)), h * y * h⁻¹ ∈
        Subgroup.zpowers (X : Perm (ZMod p)) := by
      rintro _ ⟨j, rfl⟩
      rw [← conj_zpow, e]
      exact Subgroup.zpow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) _
    have fin : (Subgroup.zpowers (X : Perm (ZMod p)) : Set (Perm (ZMod p))).Finite :=
      Set.toFinite _
    rw [Subgroup.mem_normalizer_iff]
    intro y
    refine ⟨le y, fun hy => ?_⟩
    have maps : Set.MapsTo (fun y => h * y * h⁻¹) (Subgroup.zpowers (X : Perm (ZMod p)))
        (Subgroup.zpowers (X : Perm (ZMod p))) := le
    have surj := (fin.injOn_iff_bijOn_of_mapsTo maps).mp
      (fun a _ b _ hab => mul_left_cancel (mul_right_cancel hab))
    obtain ⟨z, hz, ez⟩ := surj.surjOn hy
    have : z = y := mul_left_cancel (mul_right_cancel ez)
    exact this ▸ hz

/-- The squares among the units, as the kernel of the sign of `m_k`. -/
def Sq (p : ℕ) [Fact p.Prime] : Subgroup (ZMod p)ˣ := (sign.comp (M (p := p))).ker

lemma card_Sq (hp : p ≠ 2) : Nat.card (Sq p) = (p - 1) / 2 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have surj : Function.Surjective (sign.comp (M (p := p))) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨g, sign_generator hp g hg⟩
  have h := (Sq p).card_mul_index
  have i : (Sq p).index = 2 := by
    unfold Sq
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr surj, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    rfl
  rw [i, Nat.card_eq_fintype_card (α := (ZMod p)ˣ), ZMod.card_units] at h
  omega

lemma even_normaliser (hp : p ≠ 2) :
    ((Subgroup.normalizer (Subgroup.zpowers (X : Perm (ZMod p)) : Set (Perm (ZMod p))) ⊓
      alternatingGroup (ZMod p) : Subgroup (Perm (ZMod p))) : Set (Perm (ZMod p))) =
      A (Sq p) := by
  ext h
  rw [SetLike.mem_coe, Subgroup.mem_inf, normaliser, mem_alternatingGroup]
  have s : ∀ (k : (ZMod p)ˣ) (c : ZMod p), (∀ i, h i = k * i + c) → sign h = sign (M k) := by
    intro k c f
    rw [(affine k c h).mp f, Perm.sign_mul, map_pow sign, sign_X hp, one_pow, mul_one]
  constructor
  · rintro ⟨⟨k, -, c, f⟩, e⟩
    exact ⟨k, show sign (M k) = 1 by rw [← s k c f]; exact e, c, f⟩
  · rintro ⟨k, hk, c, f⟩
    exact ⟨⟨k, Subgroup.mem_top _, c, f⟩, (s k c f).trans hk⟩

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- x.grp.permutations.class-splitting.18.solution -/
theorem splitting18 :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (∀ (k : (ZMod p)ˣ) (h : Perm (ZMod p)),
        h * X * h⁻¹ = X ^ (k : ZMod p).val ↔ ∃ c : ZMod p, ∀ i, h i = k * i + c) ∧
      (∀ k : (ZMod p)ˣ, M k * X * (M k)⁻¹ = X ^ (k : ZMod p).val) ∧
      sign (X : Perm (ZMod p)) = 1 ∧
      (∀ k : (ZMod p)ˣ,
        (∃ h : Perm (ZMod p), sign h = 1 ∧ h * X * h⁻¹ = X ^ (k : ZMod p).val) ↔
          sign (M k) = 1) ∧
      (∀ k : (ZMod p)ˣ,
        (∃ h : Perm (ZMod p), sign h = 1 ∧ h * X * h⁻¹ = X ^ (k : ZMod p).val) ↔
          IsSquare (k : ZMod p)) ∧
      (∀ h : Perm (ZMod p),
        h ∈ Subgroup.normalizer (Subgroup.zpowers (X : Perm (ZMod p)) : Set (Perm (ZMod p))) ↔
          ∃ k : (ZMod p)ˣ, ∃ c : ZMod p, ∀ i, h i = k * i + c) ∧
      (∀ h : Perm (ZMod p),
        h ∈ Subgroup.normalizer (Subgroup.zpowers (X : Perm (ZMod p)) : Set (Perm (ZMod p))) ⊓
            alternatingGroup (ZMod p) ↔
          ∃ k : (ZMod p)ˣ, IsSquare (k : ZMod p) ∧ ∃ c : ZMod p, ∀ i, h i = k * i + c) ∧
      Nat.card (Subgroup.normalizer
        (Subgroup.zpowers (X : Perm (ZMod p)) : Set (Perm (ZMod p)))) = p * (p - 1) ∧
      Nat.card (Subgroup.normalizer
          (Subgroup.zpowers (X : Perm (ZMod p)) : Set (Perm (ZMod p))) ⊓
        alternatingGroup (ZMod p) : Subgroup (Perm (ZMod p))) = p * (p - 1) / 2 ∧
      Function.Surjective (sign.comp (M (p := p)))) ∧
    ((∀ k : (ZMod 5)ˣ,
        ((k : ZMod 5) = 2 → M k = c[1, 2, 4, 3] ∧ sign (M k) = -1) ∧
        ((k : ZMod 5) = 3 → M k = c[1, 3, 4, 2] ∧ sign (M k) = -1) ∧
        ((k : ZMod 5) = 4 → M k = c[1, 4] * c[2, 3] ∧ sign (M k) = 1) ∧
        ((∃ h : Perm (ZMod 5), sign h = 1 ∧ h * X * h⁻¹ = X ^ (k : ZMod 5).val) ↔
          (k : ZMod 5) = 1 ∨ (k : ZMod 5) = 4)) ∧
      (∀ k : (ZMod 7)ˣ,
        ((k : ZMod 7) = 2 → M k = c[1, 2, 4] * c[3, 6, 5] ∧ sign (M k) = 1) ∧
        ((k : ZMod 7) = 4 → M k = c[1, 4, 2] * c[3, 5, 6] ∧ sign (M k) = 1) ∧
        ((k : ZMod 7) = 3 → M k = c[1, 3, 2, 6, 4, 5] ∧ sign (M k) = -1) ∧
        ((k : ZMod 7) = 5 → M k = c[1, 5, 4, 6, 2, 3] ∧ sign (M k) = -1) ∧
        ((k : ZMod 7) = 6 → M k = c[1, 6] * c[2, 5] * c[3, 4] ∧ sign (M k) = -1) ∧
        ((∃ h : Perm (ZMod 7), sign h = 1 ∧ h * X * h⁻¹ = X ^ (k : ZMod 7).val) ↔
          (k : ZMod 7) = 1 ∨ (k : ZMod 7) = 2 ∨ (k : ZMod 7) = 4)) ∧
      (∀ k : (ZMod 3)ˣ, IsSquare (k : ZMod 3) ↔ (k : ZMod 3) = 1)) := by
  refine ⟨?_, ?_, ?_, by decide⟩
  · intro p _ hp
    have c1 : ∀ (k : (ZMod p)ˣ) (h : Perm (ZMod p)),
        h * X * h⁻¹ = X ^ (k : ZMod p).val ↔ ∃ c : ZMod p, ∀ i, h i = k * i + c := by
      intro k h
      rw [carries]
      constructor
      · intro f; exact ⟨_, f⟩
      · rintro ⟨c, f⟩ i
        rw [f i, f 0]; simp
    have nA : (Subgroup.normalizer (Subgroup.zpowers (X : Perm (ZMod p)) : Set (Perm (ZMod p))) :
        Set (Perm (ZMod p))) = A ⊤ := Set.ext normaliser
    refine ⟨c1, fun k => (c1 k _).mpr ⟨0, fun i => by rw [M_apply, add_zero]⟩, sign_X hp,
      fun k => (conj_even hp k).trans (sign_M hp k).symm, conj_even hp, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [normaliser]
      exact ⟨fun ⟨k, _, c, f⟩ => ⟨k, c, f⟩, fun ⟨k, c, f⟩ => ⟨k, Subgroup.mem_top _, c, f⟩⟩
    · intro h
      rw [← SetLike.mem_coe, even_normaliser hp]
      constructor
      · rintro ⟨k, hk, c, f⟩
        exact ⟨k, (sign_M hp k).mp hk, c, f⟩
      · rintro ⟨k, hk, c, f⟩
        exact ⟨k, (sign_M hp k).mpr hk, c, f⟩
    · rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, nA, card_A, Subgroup.card_top,
        Nat.card_eq_fintype_card, ZMod.card_units]
    · rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, even_normaliser hp, card_A, card_Sq hp]
      have : 2 ∣ p - 1 := by
        obtain ⟨t, ht⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
        omega
      rw [Nat.mul_div_assoc _ this]
    · intro u
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨g, sign_generator hp g hg⟩
  · have a : ∀ k : (ZMod 5)ˣ,
        ((k : ZMod 5) = 2 → M k = c[1, 2, 4, 3] ∧ sign (M k) = -1) ∧
        ((k : ZMod 5) = 3 → M k = c[1, 3, 4, 2] ∧ sign (M k) = -1) ∧
        ((k : ZMod 5) = 4 → M k = c[1, 4] * c[2, 3] ∧ sign (M k) = 1) ∧
        (IsSquare (k : ZMod 5) ↔ (k : ZMod 5) = 1 ∨ (k : ZMod 5) = 4) := by decide
    exact fun k => ⟨(a k).1, (a k).2.1, (a k).2.2.1,
      (conj_even (by norm_num) k).trans (a k).2.2.2⟩
  · have a : ∀ k : (ZMod 7)ˣ,
        ((k : ZMod 7) = 2 → M k = c[1, 2, 4] * c[3, 6, 5] ∧ sign (M k) = 1) ∧
        ((k : ZMod 7) = 4 → M k = c[1, 4, 2] * c[3, 5, 6] ∧ sign (M k) = 1) ∧
        ((k : ZMod 7) = 3 → M k = c[1, 3, 2, 6, 4, 5] ∧ sign (M k) = -1) ∧
        ((k : ZMod 7) = 5 → M k = c[1, 5, 4, 6, 2, 3] ∧ sign (M k) = -1) ∧
        ((k : ZMod 7) = 6 → M k = c[1, 6] * c[2, 5] * c[3, 4] ∧ sign (M k) = -1) ∧
        (IsSquare (k : ZMod 7) ↔ (k : ZMod 7) = 1 ∨ (k : ZMod 7) = 2 ∨ (k : ZMod 7) = 4) := by
      decide
    exact fun k => ⟨(a k).1, (a k).2.1, (a k).2.2.1, (a k).2.2.2.1, (a k).2.2.2.2.1,
      (conj_even (by norm_num) k).trans (a k).2.2.2.2.2⟩

end E18

/-! ### Class splitting 19 -/

section E19
open Finset

/-- The cells of the hooks with arms `l`, nested from the outside in. -/
def cells : List ℕ → Finset (ℕ × ℕ)
  | [] => ∅
  | a :: l => (range (a + 1)).image (fun j => (0, j)) ∪ (range (a + 1)).image (fun j => (j, 0)) ∪
      (cells l).image (fun c => (c.1 + 1, c.2 + 1))

def Good (D : Finset (ℕ × ℕ)) : Prop :=
  (∀ x y, (x, y) ∈ D → (y, x) ∈ D) ∧ ∀ x y x' y', (x, y) ∈ D → x' ≤ x → y' ≤ y → (x', y') ∈ D

lemma mem_cons (a : ℕ) (l : List ℕ) (x y : ℕ) : (x, y) ∈ cells (a :: l) ↔
    (x = 0 ∧ y ≤ a) ∨ (y = 0 ∧ x ≤ a) ∨ (0 < x ∧ 0 < y ∧ (x - 1, y - 1) ∈ cells l) := by
  simp only [cells, mem_union, mem_image, mem_range, Prod.mk.injEq, Prod.exists, or_assoc]
  refine or_congr ?_ (or_congr ?_ ?_)
  · constructor
    · rintro ⟨j, hj, h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨y, by omega, h1.symm, rfl⟩
  · constructor
    · rintro ⟨j, hj, h1, h2⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x, by omega, rfl, h1.symm⟩
  · constructor
    · rintro ⟨u, v, h, rfl, rfl⟩; exact ⟨by omega, by omega, by simpa using h⟩
    · rintro ⟨h1, h2, h⟩; exact ⟨_, _, h, by omega, by omega⟩

lemma bound (a : ℕ) (l : List ℕ) (h : (a :: l).Pairwise (· > ·)) (x y : ℕ)
    (m : (x, y) ∈ cells (a :: l)) : x ≤ a ∧ y ≤ a := by
  induction l generalizing a x y with
  | nil =>
    rw [mem_cons] at m
    rcases m with h | h | ⟨_, _, h⟩
    · omega
    · omega
    · simp [cells] at h
  | cons b l ih =>
    rw [List.pairwise_cons] at h
    have ab : b < a := h.1 b (by simp)
    rw [mem_cons] at m
    rcases m with m | m | ⟨_, _, m⟩
    · omega
    · omega
    · have := ih b h.2 _ _ m
      omega

lemma good_cells (l : List ℕ) (h : l.Pairwise (· > ·)) : Good (cells l) := by
  induction l with
  | nil => exact ⟨by simp [cells], by simp [cells]⟩
  | cons a l ih =>
    have h' := List.pairwise_cons.mp h
    obtain ⟨sym, low⟩ := ih h'.2
    constructor
    · intro x y m
      rw [mem_cons] at m ⊢
      rcases m with m | m | ⟨x0, y0, m⟩
      · exact Or.inr (Or.inl m)
      · exact Or.inl m
      · exact Or.inr (Or.inr ⟨y0, x0, sym _ _ m⟩)
    · intro x y x' y' m hx hy
      have b := bound a l h x y m
      rw [mem_cons] at m ⊢
      by_cases x0 : x' = 0
      · exact Or.inl ⟨x0, by omega⟩
      by_cases y0 : y' = 0
      · exact Or.inr (Or.inl ⟨y0, by omega⟩)
      rcases m with m | m | ⟨_, _, m⟩
      · omega
      · omega
      · exact Or.inr (Or.inr ⟨by omega, by omega, low _ _ _ _ m (by omega) (by omega)⟩)

lemma card_cells (l : List ℕ) (h : l.Pairwise (· > ·)) :
    (cells l).card = (l.map (fun a => 2 * a + 1)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h' := List.pairwise_cons.mp h
    have d : Disjoint ((range (a + 1)).image (fun j => ((0 : ℕ), j)) ∪
        (range (a + 1)).image (fun j => (j, (0 : ℕ))))
        ((cells l).image (fun c => (c.1 + 1, c.2 + 1))) := by
      rw [disjoint_left]
      intro c hc hd
      simp only [mem_union, mem_image] at hc hd
      obtain ⟨u, -, rfl⟩ := hd
      rcases hc with ⟨j, -, e⟩ | ⟨j, -, e⟩ <;> simp at e
    have inter : (range (a + 1)).image (fun j => ((0 : ℕ), j)) ∩
        (range (a + 1)).image (fun j => (j, (0 : ℕ))) = {(0, 0)} := by
      ext ⟨x, y⟩
      simp only [mem_inter, mem_image, mem_range, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨j, _, h1, _⟩, k, _, _, h2⟩; omega
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨0, by omega, rfl, rfl⟩, 0, by omega, rfl, rfl⟩
    have u := card_union_add_card_inter ((range (a + 1)).image (fun j => ((0 : ℕ), j)))
      ((range (a + 1)).image (fun j => (j, (0 : ℕ))))
    rw [inter, card_singleton, card_image_of_injective _ (fun a b e => by simpa using e),
      card_image_of_injective _ (fun a b e => by simpa using e), card_range] at u
    rw [cells, card_union_of_disjoint d,
      card_image_of_injective _ (fun a b e => by
        simp only [Prod.mk.injEq] at e; exact Prod.ext (by omega) (by omega)),
      ih h'.2, List.map_cons, List.sum_cons]
    omega

lemma cells_inj (l m : List ℕ) (hl : l.Pairwise (· > ·)) (hm : m.Pairwise (· > ·))
    (e : cells l = cells m) : l = m := by
  have ne : ∀ (a : ℕ) l, (0, 0) ∈ cells (a :: l) := fun a l =>
    (mem_cons a l 0 0).mpr (Or.inl ⟨rfl, Nat.zero_le _⟩)
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => rfl
    | cons b m => have := ne b m; rw [← e] at this; simp [cells] at this
  | cons a l ih =>
    cases m with
    | nil => have := ne a l; rw [e] at this; simp [cells] at this
    | cons b m =>
      have top : ∀ (a : ℕ) l, (0, a) ∈ cells (a :: l) := fun a l =>
        (mem_cons a l 0 a).mpr (Or.inl ⟨rfl, le_rfl⟩)
      have ab : a = b := by
        have h1 := top a l; rw [e] at h1
        have h2 := top b m; rw [← e] at h2
        have := (bound b m hm _ _ h1).2
        have := (bound a l hl _ _ h2).2
        omega
      subst ab
      have shift : ∀ l : List ℕ, ∀ x y, (x, y) ∈ cells l ↔ (x + 1, y + 1) ∈ cells (a :: l) := by
        intro l x y
        rw [mem_cons]
        simp
      rw [ih m (List.pairwise_cons.mp hl).2 (List.pairwise_cons.mp hm).2]
      ext ⟨x, y⟩
      rw [shift l, shift m, e]

lemma cells_surj (D : Finset (ℕ × ℕ)) (hD : Good D) :
    ∃ l : List ℕ, l.Pairwise (· > ·) ∧ cells l = D := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D = ∅
    · exact ⟨[], List.Pairwise.nil, h ▸ rfl⟩
    obtain ⟨⟨x, y⟩, hxy⟩ := nonempty_of_ne_empty h
    have o : (0, 0) ∈ D := hD.2 _ _ _ _ hxy (Nat.zero_le _) (Nat.zero_le _)
    set row : Finset ℕ := (D.filter (fun c => c.1 = 0)).image Prod.snd with hrow
    have mrow : ∀ j, j ∈ row ↔ (0, j) ∈ D := by
      intro j
      simp [hrow]
    have nr : row.Nonempty := ⟨0, (mrow 0).mpr o⟩
    set a := row.max' nr with ha
    have top : (0, a) ∈ D := (mrow a).mp (row.max'_mem nr)
    have le : ∀ j, (0, j) ∈ D → j ≤ a := fun j hj => row.le_max' j ((mrow j).mpr hj)
    have inj : Set.InjOn (fun c : ℕ × ℕ => (c.1 + 1, c.2 + 1)) Set.univ := fun a _ b _ e => by
      simp only [Prod.mk.injEq] at e; exact Prod.ext (by omega) (by omega)
    set E := D.preimage (fun c : ℕ × ℕ => (c.1 + 1, c.2 + 1)) (inj.mono (Set.subset_univ _)) with hE
    have mE : ∀ u v, (u, v) ∈ E ↔ (u + 1, v + 1) ∈ D := by
      intro u v; simp [hE]
    have goodE : Good E := by
      constructor
      · intro u v m
        rw [mE] at m ⊢
        exact hD.1 _ _ m
      · intro u v u' v' m hu hv
        rw [mE] at m ⊢
        exact hD.2 _ _ _ _ m (by omega) (by omega)
    have small : E.card < D.card := by
      have sub : E.image (fun c : ℕ × ℕ => (c.1 + 1, c.2 + 1)) ⊆ D.erase (0, 0) := by
        intro c hc
        obtain ⟨⟨u, v⟩, m, rfl⟩ := mem_image.mp hc
        exact mem_erase.mpr ⟨by simp, (mE u v).mp m⟩
      have := card_le_card sub
      rw [card_image_of_injective _ (fun a b e => by
        simp only [Prod.mk.injEq] at e; exact Prod.ext (by omega) (by omega))] at this
      exact this.trans_lt (card_erase_lt_of_mem o)
    have sh : ∀ u v, (u + 1, v + 1) ∈ D → (u, v) ∈ D := fun u v m =>
      hD.2 _ _ _ _ m (by omega) (by omega)
    have sub : E ⊂ D := by
      refine (ssubset_iff_of_subset ?_).mpr ?_
      · rintro ⟨u, v⟩ m
        exact sh u v ((mE u v).mp m)
      · refine ⟨(0, a), top, fun m => ?_⟩
        rw [mE] at m
        have := le (a + 1) (hD.2 _ _ 0 (a + 1) m (by omega) le_rfl)
        omega
    obtain ⟨l, pl, el⟩ := ih E sub goodE
    have pair : (a :: l).Pairwise (· > ·) := by
      refine List.pairwise_cons.mpr ⟨fun b hb => ?_, pl⟩
      cases l with
      | nil => simp at hb
      | cons c l =>
        have hc : (0, c) ∈ E := el ▸ (mem_cons c l 0 c).mpr (Or.inl ⟨rfl, le_rfl⟩)
        rw [mE] at hc
        have := le (c + 1) (hD.2 _ _ 0 (c + 1) hc (by omega) le_rfl)
        rcases List.mem_cons.mp hb with rfl | hb
        · omega
        · have := (List.pairwise_cons.mp pl).1 b hb
          omega
    refine ⟨a :: l, pair, ?_⟩
    ext ⟨u, v⟩
    rw [mem_cons, el]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨u0, v0, m⟩)
      · exact hD.2 _ _ _ _ top le_rfl h
      · exact hD.1 _ _ (hD.2 _ _ _ _ top le_rfl h)
      · rw [mE] at m
        have eu : u - 1 + 1 = u := by omega
        have ev : v - 1 + 1 = v := by omega
        rwa [eu, ev] at m
    · intro m
      by_cases u0 : u = 0
      · subst u0; exact Or.inl ⟨rfl, le v m⟩
      by_cases v0 : v = 0
      · subst v0; exact Or.inr (Or.inl ⟨rfl, le u (hD.1 _ _ m)⟩)
      refine Or.inr (Or.inr ⟨by omega, by omega, (mE _ _).mpr ?_⟩)
      have eu : u - 1 + 1 = u := by omega
      have ev : v - 1 + 1 = v := by omega
      rwa [eu, ev]

/-- The transpose of a partition, given by its multiset of parts. -/
def tr (s : Multiset ℕ) : Multiset ℕ :=
  (Multiset.range s.sup).map (fun j => (s.filter (j < ·)).card)

/-- The row lengths of a diagram, as a multiset. -/
def rows (μ : YoungDiagram) : Multiset ℕ := (μ.rowLens : Multiset ℕ)

lemma rows_sup (ν : YoungDiagram) : (rows ν).sup = ν.rowLen 0 := by
  apply le_antisymm
  · refine Multiset.sup_le.mpr fun b hb => ?_
    simp only [rows, YoungDiagram.rowLens, Multiset.mem_coe, List.mem_map, List.mem_range] at hb
    obtain ⟨i, -, rfl⟩ := hb
    exact ν.rowLen_anti 0 i (Nat.zero_le _)
  · by_cases h : ν.rowLen 0 = 0
    · omega
    refine Multiset.le_sup ?_
    simp only [rows, YoungDiagram.rowLens, Multiset.mem_coe, List.mem_map, List.mem_range]
    refine ⟨0, ?_, rfl⟩
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]
    omega

lemma rows_countP (μ : YoungDiagram) (j : ℕ) :
    ((rows μ).filter (j < ·)).card = μ.colLen j := by
  have : rows μ = (Multiset.range (μ.colLen 0)).map μ.rowLen := rfl
  rw [this, Multiset.filter_map, Multiset.card_map]
  have e : (Finset.range (μ.colLen 0)).filter (fun i => j < μ.rowLen i) =
      Finset.range (μ.colLen j) := by
    ext i
    rw [mem_filter, mem_range, mem_range, ← YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_colLen]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact h.trans_le (μ.colLen_anti 0 j (Nat.zero_le _))
  have := congrArg (fun t : Finset ℕ => t.val.card) e
  simpa [Function.comp_def] using this

lemma tr_rows (μ : YoungDiagram) : tr (rows μ) = rows μ.transpose := by
  have : rows μ.transpose =
      (Multiset.range (μ.transpose.colLen 0)).map μ.transpose.rowLen := rfl
  rw [this, YoungDiagram.colLen_transpose, tr, rows_sup]
  refine Multiset.map_congr rfl fun j _ => ?_
  rw [rows_countP, YoungDiagram.rowLen_transpose]

lemma rows_inj : Function.Injective rows := by
  intro μ ν h
  have e : μ.rowLens = ν.rowLens :=
    (Multiset.coe_eq_coe.mp h).eq_of_pairwise' μ.rowLens_sorted.pairwise ν.rowLens_sorted.pairwise
  apply YoungDiagram.equivListRowLens.injective
  exact Subtype.ext e

lemma rows_sum (μ : YoungDiagram) : (rows μ).sum = μ.card := by
  rw [rows, Multiset.sum_coe, YoungDiagram.sum_rowLens_eq_card]

/-- The diagram of a partition. -/
lemma exists_diagram (s : Multiset ℕ) (pos : ∀ a ∈ s, 0 < a) : ∃ μ, rows μ = s := by
  have hw : (s.sort (· ≥ ·)).SortedGE := (s.pairwise_sort _).sortedGE
  have hpos : ∀ x ∈ s.sort (· ≥ ·), 0 < x := fun x hx => pos x (by simpa using hx)
  refine ⟨YoungDiagram.ofRowLens _ hw, ?_⟩
  rw [rows, YoungDiagram.rowLens_ofRowLens_eq_self hpos, Multiset.sort_eq]

def diagram (l : List ℕ) (h : l.Pairwise (· > ·)) : YoungDiagram where
  cells := cells l
  isLowerSet := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hle m
    exact (good_cells l h).2 x y x' y' m hle.1 hle.2

lemma diagram_transpose (l : List ℕ) (h : l.Pairwise (· > ·)) :
    (diagram l h).transpose = diagram l h := by
  ext ⟨x, y⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_transpose]
  exact ⟨fun m => (good_cells l h).1 _ _ m, fun m => (good_cells l h).1 _ _ m⟩

/-- Strictly decreasing lists of arms whose hooks have `n` cells in all. -/
abbrev Arms (n : ℕ) := {l : List ℕ // l.Pairwise (· > ·) ∧ (l.map (fun a => 2 * a + 1)).sum = n}

def selfMap (n : ℕ) (l : Arms n) : Nat.Partition n where
  parts := rows (diagram l.1 l.2.1)
  parts_pos := fun h => (diagram l.1 l.2.1).pos_of_mem_rowLens _ (by simpa [rows] using h)
  parts_sum := by
    rw [rows_sum]
    exact (card_cells l.1 l.2.1).trans l.2.2

def oddMap (n : ℕ) (l : Arms n) : Nat.Partition n where
  parts := (l.1.map (fun a => 2 * a + 1) : Multiset ℕ)
  parts_pos := fun h => by
    simp only [Multiset.mem_coe, List.mem_map] at h
    obtain ⟨a, -, rfl⟩ := h
    omega
  parts_sum := by simpa using l.2.2

lemma selfMap_inj (n : ℕ) : Function.Injective (selfMap n) := by
  intro l m h
  have e := rows_inj (congrArg Nat.Partition.parts h)
  exact Subtype.ext (cells_inj _ _ l.2.1 m.2.1 (congrArg YoungDiagram.cells e))

lemma oddMap_inj (n : ℕ) : Function.Injective (oddMap n) := by
  intro l m h
  have e : (l.1.map (fun a => 2 * a + 1)).Perm (m.1.map (fun a => 2 * a + 1)) :=
    Multiset.coe_eq_coe.mp (congrArg Nat.Partition.parts h)
  have pw : ∀ l : List ℕ, l.Pairwise (· > ·) →
      (l.map (fun a => 2 * a + 1)).Pairwise (fun x y => x ≥ y) := fun l h =>
    h.map _ (fun a b (ab : a > b) => by omega)
  have := e.eq_of_pairwise' (pw _ l.2.1) (pw _ m.2.1)
  exact Subtype.ext (List.map_injective_iff.mpr (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega) this)

lemma selfMap_range (n : ℕ) : Set.range (selfMap n) = {p | tr p.parts = p.parts} := by
  ext q
  constructor
  · rintro ⟨l, rfl⟩
    change tr (rows (diagram l.1 l.2.1)) = rows (diagram l.1 l.2.1)
    rw [tr_rows, diagram_transpose]
  · intro h
    obtain ⟨μ, hμ⟩ := exists_diagram q.parts (fun a ha => q.parts_pos ha)
    have sym : μ.transpose = μ := by
      apply rows_inj
      rw [← tr_rows, hμ]
      exact h
    have good : Good μ.cells := by
      constructor
      · intro x y m
        rw [YoungDiagram.mem_cells] at m ⊢
        rw [← sym, YoungDiagram.mem_transpose]
        exact m
      · intro x y x' y' m hx hy
        exact μ.up_left_mem hx hy m
    obtain ⟨l, pl, el⟩ := cells_surj μ.cells good
    have e : diagram l pl = μ := by
      ext c
      exact Finset.ext_iff.mp el c
    have sum : (l.map (fun a => 2 * a + 1)).sum = n := by
      rw [← card_cells l pl, el, ← q.parts_sum, ← hμ, rows_sum]
    refine ⟨⟨l, pl, sum⟩, Nat.Partition.ext ?_⟩
    change rows (diagram l pl) = q.parts
    rw [e, hμ]

lemma oddMap_range (n : ℕ) :
    Set.range (oddMap n) = {p | (∀ a ∈ p.parts, Odd a) ∧ p.parts.Nodup} := by
  ext q
  constructor
  · rintro ⟨l, rfl⟩
    constructor
    · intro a ha
      simp only [oddMap, Multiset.mem_coe, List.mem_map] at ha
      obtain ⟨b, -, rfl⟩ := ha
      exact ⟨b, rfl⟩
    · change (l.1.map (fun a => 2 * a + 1)).Nodup
      exact List.Nodup.map (fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega)
        (l.2.1.imp (fun h => ne_of_gt h))
  · rintro ⟨odd, nd⟩
    have back : (q.parts.map (fun a => a / 2)).map (fun a => 2 * a + 1) = q.parts := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id q.parts]
      refine Multiset.map_congr rfl fun a ha => ?_
      obtain ⟨b, rfl⟩ := odd a ha
      simp only [Function.comp, id]; omega
    have nd' : (q.parts.map (fun a => a / 2)).Nodup := by
      refine nd.map_on fun a ha b hb e => ?_
      obtain ⟨c, rfl⟩ := odd a ha
      obtain ⟨d, rfl⟩ := odd b hb
      omega
    set l := (q.parts.map (fun a => a / 2)).sort (· ≥ ·) with hl
    have coe : (l : Multiset ℕ) = q.parts.map (fun a => a / 2) := Multiset.sort_eq ..
    have ndl : l.Nodup := by
      rw [← Multiset.coe_nodup, coe]; exact nd'
    have pl : l.Pairwise (· > ·) :=
      List.Pairwise.imp₂ (fun a b (h1 : a ≥ b) (h2 : a ≠ b) => lt_of_le_of_ne h1 h2.symm)
        (Multiset.pairwise_sort _ _) ndl
    have parts : (l.map (fun a => 2 * a + 1) : Multiset ℕ) = q.parts := by
      rw [← Multiset.map_coe, coe, back]
    have sum : (l.map (fun a => 2 * a + 1)).sum = n := by
      rw [← Multiset.sum_coe, parts, q.parts_sum]
    exact ⟨⟨l, pl, sum⟩, Nat.Partition.ext parts⟩

/-- `d(n) = s(n)`. -/
lemma d_eq_s (n : ℕ) :
    Nat.card {p : Nat.Partition n // (∀ a ∈ p.parts, Odd a) ∧ p.parts.Nodup} =
    Nat.card {p : Nat.Partition n // tr p.parts = p.parts} := by
  have a : Nat.card (Arms n) = Nat.card (Set.range (oddMap n)) :=
    Nat.card_congr (Equiv.ofInjective _ (oddMap_inj n))
  have b : Nat.card (Arms n) = Nat.card (Set.range (selfMap n)) :=
    Nat.card_congr (Equiv.ofInjective _ (selfMap_inj n))
  rw [oddMap_range] at a
  rw [selfMap_range] at b
  exact a.symm.trans b

lemma card_arms (n : ℕ) : Nat.card (Arms n) =
    ((range n).powerset.filter (fun A => ∑ a ∈ A, (2 * a + 1) = n)).card := by
  have sum : ∀ l : List ℕ, l.Nodup → ∑ a ∈ l.toFinset, (2 * a + 1) =
      (l.map (fun a => 2 * a + 1)).sum := fun l h => List.sum_toFinset _ h
  have nd : ∀ l : Arms n, l.1.Nodup := fun l => l.2.1.imp (fun h => ne_of_gt h)
  let f : Arms n → ((range n).powerset.filter (fun A => ∑ a ∈ A, (2 * a + 1) = n)) :=
    fun l => ⟨l.1.toFinset, by
      have e := (sum _ (nd l)).trans l.2.2
      rw [mem_filter, mem_powerset]
      refine ⟨fun a ha => ?_, e⟩
      have := single_le_sum (f := fun a => 2 * a + 1) (fun _ _ => Nat.zero_le _) ha
      rw [mem_range]
      omega⟩
  have bij : Function.Bijective f := by
    constructor
    · intro l m h
      have h' : l.1.toFinset = m.1.toFinset := congrArg Subtype.val h
      have p := List.perm_of_nodup_nodup_toFinset_eq (nd l) (nd m) h'
      exact Subtype.ext (p.eq_of_pairwise' (l.2.1.imp le_of_lt) (m.2.1.imp le_of_lt))
    · rintro ⟨A, hA⟩
      rw [mem_filter] at hA
      have nl : (A.sort (· ≥ ·)).Nodup := A.sort_nodup _
      have pl : (A.sort (· ≥ ·)).Pairwise (· > ·) :=
        List.Pairwise.imp₂ (fun a b (h1 : a ≥ b) (h2 : a ≠ b) => lt_of_le_of_ne h1 h2.symm)
          (A.pairwise_sort _) nl
      have tf : (A.sort (· ≥ ·)).toFinset = A := A.sort_toFinset _
      have sm : ((A.sort (· ≥ ·)).map (fun a => 2 * a + 1)).sum = n := by
        rw [← sum _ nl, tf]; exact hA.2
      exact ⟨⟨_, pl, sm⟩, Subtype.ext tf⟩
  rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, Fintype.card_coe]

lemma table (n : ℕ) :
    Nat.card {p : Nat.Partition n // (∀ a ∈ p.parts, Odd a) ∧ p.parts.Nodup} =
      ((range n).powerset.filter (fun A => ∑ a ∈ A, (2 * a + 1) = n)).card := by
  have a : Nat.card (Arms n) = Nat.card (Set.range (oddMap n)) :=
    Nat.card_congr (Equiv.ofInjective _ (oddMap_inj n))
  rw [oddMap_range] at a
  exact a.symm.trans (card_arms n)

open Arche.Lessons.Astra.PermutationsClassSplitting1.Total (evenTypes oddTypes) in
/-- x.grp.permutations.class-splitting.19.solution -/
theorem splitting19 :
    (∀ i : Fin 10,
      Nat.card {p : Nat.Partition (i.val + 1) // (∀ a ∈ p.parts, Odd a) ∧ p.parts.Nodup} =
        (![1, 0, 1, 1, 1, 1, 1, 2, 2, 2] : Fin 10 → ℕ) i ∧
      Nat.card {p : Nat.Partition (i.val + 1) // tr p.parts = p.parts} =
        (![1, 0, 1, 1, 1, 1, 1, 2, 2, 2] : Fin 10 → ℕ) i) ∧
    (∀ p : Nat.Partition 8, tr p.parts = p.parts ↔ p.parts = {4, 2, 1, 1} ∨ p.parts = {3, 3, 2}) ∧
    (∀ p : Nat.Partition 9,
      tr p.parts = p.parts ↔ p.parts = {5, 1, 1, 1, 1} ∨ p.parts = {3, 3, 3}) ∧
    (∀ n : ℕ,
      Nat.card {p : Nat.Partition n // (∀ a ∈ p.parts, Odd a) ∧ p.parts.Nodup} =
        Nat.card {p : Nat.Partition n // tr p.parts = p.parts}) ∧
    (∀ n : ℕ, 2 ≤ n → Nat.card (ConjClasses (alternatingGroup (Fin n))) =
      Nat.card {p : Nat.Partition n // Even (p.parts.filter Even).card} +
      Nat.card {p : Nat.Partition n // tr p.parts = p.parts}) ∧
    Nat.card {p : Nat.Partition 8 // Even (p.parts.filter Even).card} = 12 ∧
    Nat.card {p : Nat.Partition 8 // tr p.parts = p.parts} = 2 ∧
    Nat.card (ConjClasses (alternatingGroup (Fin 8))) = 14 := by
  have tab : ∀ i : Fin 10,
      Nat.card {p : Nat.Partition (i.val + 1) // (∀ a ∈ p.parts, Odd a) ∧ p.parts.Nodup} =
        (![1, 0, 1, 1, 1, 1, 1, 2, 2, 2] : Fin 10 → ℕ) i ∧
      Nat.card {p : Nat.Partition (i.val + 1) // tr p.parts = p.parts} =
        (![1, 0, 1, 1, 1, 1, 1, 2, 2, 2] : Fin 10 → ℕ) i := by
    intro i
    have h : Nat.card {p : Nat.Partition (i.val + 1) //
        (∀ a ∈ p.parts, Odd a) ∧ p.parts.Nodup} =
        (![1, 0, 1, 1, 1, 1, 1, 2, 2, 2] : Fin 10 → ℕ) i := by
      rw [table]
      revert i
      decide +kernel
    exact ⟨h, (d_eq_s _).symm.trans h⟩
  have two : ∀ (n : ℕ) (a b : Nat.Partition n), a.parts ≠ b.parts → tr a.parts = a.parts →
      tr b.parts = b.parts → Nat.card {p : Nat.Partition n // tr p.parts = p.parts} = 2 →
      ∀ p : Nat.Partition n, tr p.parts = p.parts ↔ p.parts = a.parts ∨ p.parts = b.parts := by
    intro n a b ab ha hb c p
    have sub : ({a, b} : Set (Nat.Partition n)) ⊆ {p | tr p.parts = p.parts} := by
      rintro x (rfl | rfl)
      exacts [ha, hb]
    have ne : a ≠ b := fun e => ab (by rw [e])
    have eq := Set.eq_of_subset_of_ncard_le sub (by
      rw [Set.ncard_pair ne, ← Nat.card_coe_set_eq]; exact c.le)
    constructor
    · intro h
      have : p ∈ ({a, b} : Set (Nat.Partition n)) := eq ▸ h
      rcases this with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (h | h) <;> rw [h]
      exacts [ha, hb]
  have gen : ∀ n : ℕ, 2 ≤ n → Nat.card (ConjClasses (alternatingGroup (Fin n))) =
      Nat.card {p : Nat.Partition n // Even (p.parts.filter Even).card} +
      Nat.card {p : Nat.Partition n // tr p.parts = p.parts} := by
    intro n hn
    rw [← d_eq_s]
    exact Arche.Lessons.Astra.PermutationsClassSplitting1.Total.certificate.1 n hn
  have e8 : Nat.card {p : Nat.Partition 8 // Even (p.parts.filter Even).card} = 12 :=
    (Arche.Lessons.Astra.PermutationsClassSplitting1.Total.certificate.2 6).1
  have s8 : Nat.card {p : Nat.Partition 8 // tr p.parts = p.parts} = 2 := (tab 7).2
  have s9 : Nat.card {p : Nat.Partition 9 // tr p.parts = p.parts} = 2 := (tab 8).2
  refine ⟨tab, ?_, ?_, d_eq_s, gen, e8, s8, ?_⟩
  · exact two 8 ⟨{4, 2, 1, 1}, by decide, rfl⟩ ⟨{3, 3, 2}, by decide, rfl⟩
      (by show ({4, 2, 1, 1} : Multiset ℕ) ≠ {3, 3, 2}; decide)
      (by show tr {4, 2, 1, 1} = {4, 2, 1, 1}; decide)
      (by show tr {3, 3, 2} = {3, 3, 2}; decide) s8
  · exact two 9 ⟨{5, 1, 1, 1, 1}, by decide, rfl⟩ ⟨{3, 3, 3}, by decide, rfl⟩
      (by show ({5, 1, 1, 1, 1} : Multiset ℕ) ≠ {3, 3, 3}; decide)
      (by show tr {5, 1, 1, 1, 1} = {5, 1, 1, 1, 1}; decide)
      (by show tr {3, 3, 3} = {3, 3, 3}; decide) s9
  · rw [gen 8 (by norm_num), e8, s8]

end E19

/-! ### Class splitting 20 -/

section E20
open Arche.Lessons.Permutations.ClassSplitting (CommutesWithOdd)
open Arche.Lessons.CertFour.PermSmall.Shared (DistinctOdd commutesWithOdd_iff)

/-- `σ` regarded as a permutation of `k` more points, which it fixes. -/
def ext (n k : ℕ) : Perm (Fin n) →* Perm (Fin (n + k)) :=
  (finSumFinEquiv.permCongrHom).toMonoidHom.comp
    ((Perm.sumCongrHom (Fin n) (Fin k)).comp (MonoidHom.inl _ _))

lemma ext_apply (n k : ℕ) (σ : Perm (Fin n)) (z : Fin n ⊕ Fin k) :
    ext n k σ (finSumFinEquiv z) = finSumFinEquiv (Sum.map σ id z) := by
  change finSumFinEquiv (Equiv.sumCongr σ 1 (finSumFinEquiv.symm (finSumFinEquiv z))) = _
  rw [Equiv.symm_apply_apply]
  rfl

lemma ext_castAdd (n k : ℕ) (σ : Perm (Fin n)) (i : Fin n) :
    ext n k σ (Fin.castAdd k i) = Fin.castAdd k (σ i) := by
  simpa using ext_apply n k σ (Sum.inl i)

lemma ext_natAdd (n k : ℕ) (σ : Perm (Fin n)) (j : Fin k) :
    ext n k σ (Fin.natAdd n j) = Fin.natAdd n j := by
  simpa using ext_apply n k σ (Sum.inr j)

lemma ext_eq (n k : ℕ) (σ : Perm (Fin n)) :
    ext n k σ = finSumFinEquiv.permCongr (Equiv.sumCongr σ 1) := rfl

lemma sign_ext (n k : ℕ) (σ : Perm (Fin n)) : sign (ext n k σ) = sign σ := by
  rw [ext_eq, sign_permCongr, sign_sumCongr, map_one, mul_one]

lemma cycleType_ext (n k : ℕ) (σ : Perm (Fin n)) : (ext n k σ).cycleType = σ.cycleType := by
  let f : Fin n ≃ {z : Fin (n + k) // (z : ℕ) < n} :=
    { toFun := fun i => ⟨Fin.castAdd k i, i.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun i => by simp
      right_inv := fun z => by simp }
  have : ext n k σ = σ.extendDomain f := by
    ext z
    induction z using Fin.addCases with
    | left i =>
      have := extendDomain_apply_image σ f i
      change σ.extendDomain f (Fin.castAdd k i) = Fin.castAdd k (σ i) at this
      rw [this, ext_castAdd]
    | right j =>
      rw [ext_natAdd, extendDomain_apply_not_subtype]
      simp
  rw [this, cycleType_extendDomain]

/-- x.grp.permutations.class-splitting.20.solution -/
theorem splitting20 :
    (∀ (n : ℕ) (x y : Perm (Fin n)), sign x = 1 → sign y = 1 → (∃ σ, σ * x * σ⁻¹ = y) →
      ∃ τ : Perm (Fin (n + 2)), sign τ = 1 ∧ τ * ext n 2 x * τ⁻¹ = ext n 2 y) ∧
    (∃ x y : Perm (Fin 3), sign x = 1 ∧ sign y = 1 ∧ (∃ σ, σ * x * σ⁻¹ = y) ∧
      ¬ ∃ τ : Perm (Fin 4), sign τ = 1 ∧ τ * ext 3 1 x * τ⁻¹ = ext 3 1 y) ∧
    (∀ (n : ℕ) (x σ : Perm (Fin n)), (∃ p, x p = p) →
      ∃ τ : Perm (Fin (n + 1)), sign τ = 1 ∧
        τ * ext n 1 x * τ⁻¹ = ext n 1 (σ * x * σ⁻¹)) ∧
    (∀ (n : ℕ) (x : Perm (Fin n)), (∀ p, x p ≠ p) → (∀ a ∈ x.cycleType, Odd a) → x.cycleType.Nodup →
      (ext n 1 x).cycleType = x.cycleType ∧
      ∀ σ : Perm (Fin n), sign σ = -1 → ¬ ∃ τ : Perm (Fin (n + 1)), sign τ = 1 ∧
        τ * ext n 1 x * τ⁻¹ = ext n 1 (σ * x * σ⁻¹)) := by
  have fix : ∀ (n k : ℕ) (x σ : Perm (Fin n)) (t : Perm (Fin (n + k))), sign σ = -1 →
      sign t = -1 → t * ext n k x = ext n k x * t →
      ∃ τ : Perm (Fin (n + k)), sign τ = 1 ∧ τ * ext n k x * τ⁻¹ = ext n k (σ * x * σ⁻¹) := by
    intro n k x σ t hσ ht com
    refine ⟨ext n k σ * t, by rw [Perm.sign_mul, sign_ext, hσ, ht]; decide, ?_⟩
    have : ext n k σ * t * ext n k x * (ext n k σ * t)⁻¹ =
        ext n k σ * (t * ext n k x * t⁻¹) * (ext n k σ)⁻¹ := by group
    rw [this, com, mul_inv_cancel_right, map_mul, map_mul, map_inv]
  have even : ∀ (n k : ℕ) (x σ : Perm (Fin n)), sign σ = 1 →
      ∃ τ : Perm (Fin (n + k)), sign τ = 1 ∧ τ * ext n k x * τ⁻¹ = ext n k (σ * x * σ⁻¹) := by
    intro n k x σ h
    exact ⟨ext n k σ, by rw [sign_ext, h], by rw [map_mul, map_mul, map_inv]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n x y - - ⟨σ, rfl⟩
    rcases Int.units_eq_one_or (sign σ) with h | h
    · exact even n 2 x σ h
    have ne : Fin.natAdd n (0 : Fin 2) ≠ Fin.natAdd n 1 := by simp [Fin.ext_iff]
    refine fix n 2 x σ (swap (Fin.natAdd n 0) (Fin.natAdd n 1)) h (sign_swap ne) ?_
    have := swap_apply_apply (ext n 2 x) (Fin.natAdd n (0 : Fin 2)) (Fin.natAdd n 1)
    rw [ext_natAdd, ext_natAdd] at this
    conv_lhs => rw [this]
    group
  · refine ⟨swap 0 1 * swap 1 2, swap 1 2 * swap 0 1, by decide, by decide,
      ⟨swap 1 2, by decide⟩, ?_⟩
    decide +kernel
  · rintro n x σ ⟨p, hp⟩
    rcases Int.units_eq_one_or (sign σ) with h | h
    · exact even n 1 x σ h
    have ne : Fin.castAdd 1 p ≠ Fin.natAdd n (0 : Fin 1) := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      have := p.2
      omega
    refine fix n 1 x σ (swap (Fin.castAdd 1 p) (Fin.natAdd n 0)) h (sign_swap ne) ?_
    have := swap_apply_apply (ext n 1 x) (Fin.castAdd 1 p) (Fin.natAdd n (0 : Fin 1))
    rw [ext_natAdd, ext_castAdd, hp] at this
    conv_lhs => rw [this]
    group
  · intro n x free odd nd
    refine ⟨cycleType_ext n 1 x, fun σ hσ => ?_⟩
    rintro ⟨τ, hτ, e⟩
    have sum : x.cycleType.sum = n := by
      rw [sum_cycleType]
      have : x.supportFinset = Finset.univ := by
        ext p; simp [free p]
      simp [this]
    have no : ¬ CommutesWithOdd (ext n 1 x) := by
      rw [commutesWithOdd_iff, not_not, cycleType_ext]
      exact ⟨odd, by omega, nd⟩
    apply no
    refine ⟨τ⁻¹ * ext n 1 σ, by rw [Perm.sign_mul, Perm.sign_inv, sign_ext, hτ, hσ]; decide, ?_⟩
    rw [map_mul, map_mul, map_inv] at e
    have : τ * ext n 1 x = ext n 1 σ * ext n 1 x * (ext n 1 σ)⁻¹ * τ := by
      rw [← e]; group
    calc τ⁻¹ * ext n 1 σ * ext n 1 x
        = τ⁻¹ * (ext n 1 σ * ext n 1 x * (ext n 1 σ)⁻¹ * τ) * (τ⁻¹ * ext n 1 σ) := by group
      _ = ext n 1 x * (τ⁻¹ * ext n 1 σ) := by rw [← this, inv_mul_cancel_left]

end E20

/-! ### Conjugacy 01 -/

/-- x.grp.permutations.conjugacy.01.solution. The points `1..5` are `0..4`. -/
theorem conjugacy01 :
    let α : Perm (Fin 5) := c[2, 1, 4, 3, 0]
    let σ : Perm (Fin 5) := c[0, 2] * c[1, 3, 4]
    let ρ : Perm (Fin 5) := c[0, 4, 1]
    σ * α * σ⁻¹ = c[0, 3, 1, 4, 2] ∧
    σ⁻¹ * α * σ = c[0, 4, 3, 1, 2] ∧
    σ⁻¹ = c[0, 2] * c[1, 4, 3] ∧
    ρ * (c[0, 1] * c[2, 3, 4]) * ρ⁻¹ = c[0, 4] * c[1, 2, 3] ∧
    σ * α * σ⁻¹ ≠ σ⁻¹ * α * σ ∧
    (∀ (G : Type) [Group G] (a s : G), s * a * s⁻¹ = s⁻¹ * a * s ↔ Commute (s ^ 2) a) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro G _ a s
  unfold Commute SemiconjBy
  rw [pow_two]
  constructor
  · intro h
    calc s * s * a = s * (s * a * s⁻¹) * s := by group
      _ = a * (s * s) := by rw [h]; group
  · intro h
    calc s * a * s⁻¹ = s⁻¹ * (s * s * a) * s⁻¹ := by group
      _ = s⁻¹ * a * s := by rw [h]; group

/-! ### Conjugacy 02 -/

/-- x.grp.permutations.conjugacy.02.solution. The points `1..n` are `0..n-1`,
and a cycle is the `formPerm` of its list of entries. -/
theorem conjugacy02 (m : ℕ) :
    let n := m + 3
    let l : List (Fin n) := List.finRange n
    let α : Perm (Fin n) := l.formPerm
    let z : Fin n := 0
    let o : Fin n := 1
    let t : Fin n := Fin.last (m + 2)
    (∀ i, α i = i + 1) ∧
    (∀ ρ : Perm (Fin n), ρ * α * ρ⁻¹ = (l.map ρ).formPerm) ∧
    (swap z o * α * (swap z o)⁻¹ = (o :: z :: l.drop 2).formPerm ∧
      (swap z o * α * (swap z o)⁻¹) o ≠ α o ∧ ¬ Commute (swap z o) α) ∧
    (swap z t * α * (swap z t)⁻¹ = (t :: ((l.drop 1).take (m + 1) ++ [z])).formPerm ∧
      (t :: ((l.drop 1).take (m + 1) ++ [z])).formPerm =
        (z :: t :: (l.drop 1).take (m + 1)).formPerm ∧
      (swap z t * α * (swap z t)⁻¹) z ≠ α z ∧ ¬ Commute (swap z t) α) ∧
    (Fin.revPerm * α * (Fin.revPerm)⁻¹ = l.reverse.formPerm ∧
      l.reverse.formPerm = α⁻¹ ∧ α⁻¹ ≠ α ∧ ¬ Commute (Fin.revPerm : Perm (Fin n)) α) := by
  intro n l α z o t
  have app : ∀ i, α i = i + 1 := by
    intro i
    have nd : l.Nodup := List.nodup_finRange n
    have hi : i.val < l.length := by simp [l, n]
    have e : l[i.val] = i := by simp [l]
    have h := List.formPerm_apply_getElem l nd i.val hi
    rw [e] at h
    refine h.trans (Fin.ext ?_)
    rw [List.getElem_finRange]
    simp only [Fin.val_cast, Fin.val_add, Fin.val_one, l, List.length_finRange]
  have conj : ∀ ρ : Perm (Fin n), ρ * α * ρ⁻¹ = (l.map ρ).formPerm := by
    intro ρ
    have nd : l.Nodup := List.nodup_finRange n
    have nd' : (l.map ρ).Nodup := nd.map ρ.injective
    ext1 y
    obtain ⟨x, rfl⟩ := ρ.surjective y
    have hx : x ∈ l := List.mem_finRange x
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have e : (l.map ρ)[i]'(by simpa using hi) = ρ l[i] := List.getElem_map ..
    rw [← e, List.formPerm_apply_getElem _ nd', e]
    simp only [Perm.mul_apply, List.getElem_map, List.length_map, Perm.coe_inv,
      Equiv.symm_apply_apply]
    exact congrArg ρ (List.formPerm_apply_getElem _ nd i hi)
  have nc : ∀ ρ : Perm (Fin n), ρ * α * ρ⁻¹ ≠ α → ¬ Commute ρ α := by
    intro ρ h c
    apply h
    rw [c.eq, mul_inv_cancel_right]
  have vz : z.val = 0 := rfl
  have vo : o.val = 1 := rfl
  have vt : t.val = m + 2 := rfl
  have len : l.length = m + 3 := List.length_finRange
  have get : ∀ (i : ℕ) (h : i < l.length), (l[i]).val = i := fun i h => by simp [l]
  have ev : ∀ i : Fin n, (i + 1).val = if i.val = m + 2 then 0 else i.val + 1 := by
    intro i
    rw [Fin.val_add_one]
    simp only [Fin.ext_iff, Fin.val_last]
  have l1 : l.map (swap z o) = o :: z :: l.drop 2 := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_cons, List.length_drop, len]; omega
    intro i h1 h2
    rw [List.getElem_map]
    match i, h1, h2 with
    | 0, h1, _ =>
      have : l[0]'(by simpa using h1) = z := Fin.ext (get 0 _)
      rw [this, swap_apply_left]; rfl
    | 1, h1, _ =>
      have : l[1]'(by simpa using h1) = o := Fin.ext (get 1 _)
      rw [this, swap_apply_right]; rfl
    | j + 2, h1, h2 =>
      simp only [List.getElem_cons_succ, List.getElem_drop, Nat.add_comm 2 j]
      apply swap_apply_of_ne_of_ne <;> (rw [ne_eq, Fin.ext_iff, get]; omega)
  have l2 : l.map (swap z t) = t :: ((l.drop 1).take (m + 1) ++ [z]) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_cons, List.length_drop, List.length_append,
        List.length_take, List.length_nil, len]; omega
    intro i h1 h2
    rw [List.getElem_map]
    have hi : i < m + 3 := by simpa [len] using h1
    match i, h1, h2 with
    | 0, h1, _ =>
      have : l[0]'(by simpa using h1) = z := Fin.ext (get 0 _)
      rw [this, swap_apply_left]; rfl
    | j + 1, h1, h2 =>
      rw [List.getElem_cons_succ, List.getElem_append]
      split_ifs with h
      · have hj : j < m + 1 := by
          simp only [List.length_take, List.length_drop, len] at h; omega
        rw [List.getElem_take, List.getElem_drop]
        simp only [Nat.add_comm 1 j]
        apply swap_apply_of_ne_of_ne <;> (rw [ne_eq, Fin.ext_iff, get]; omega)
      · have hj : j = m + 1 := by
          simp only [List.length_take, List.length_drop, len] at h; omega
        have : l[j + 1]'(by simpa using h1) = t := Fin.ext (by rw [get]; omega)
        rw [this, swap_apply_right]
        simp
  have ne1 : (swap z o * α * (swap z o)⁻¹) o ≠ α o := by
    have a : (swap z o)⁻¹ o = z := by rw [swap_inv, swap_apply_right]
    have b : z + 1 = o := Fin.ext (by rw [ev, if_neg (by omega)]; omega)
    rw [Perm.mul_apply, Perm.mul_apply, a, app, app, b, swap_apply_right, ne_eq, Fin.ext_iff,
      ev, if_neg (by omega)]
    omega
  have ne2 : (swap z t * α * (swap z t)⁻¹) z ≠ α z := by
    have a : (swap z t)⁻¹ z = t := by rw [swap_inv, swap_apply_left]
    have b : t + 1 = z := Fin.ext (by rw [ev, if_pos vt]; rfl)
    have c : z + 1 = o := Fin.ext (by rw [ev, if_neg (by omega)]; omega)
    rw [Perm.mul_apply, Perm.mul_apply, a, app, app, b, c, swap_apply_left, ne_eq, Fin.ext_iff]
    omega
  have rv : Fin.revPerm * α * (Fin.revPerm)⁻¹ = l.reverse.formPerm := by
    rw [conj]
    congr 1
    simp [l, List.finRange_reverse]
  have inv : l.reverse.formPerm = α⁻¹ := List.formPerm_reverse l
  have ne3 : α⁻¹ ≠ α := by
    intro h
    have h2 : α (α z) = z := by
      nth_rewrite 1 [← h]
      simp
    rw [app, app, Fin.ext_iff, ev, ev, if_neg (show z.val ≠ m + 2 by omega),
      if_neg (by omega)] at h2
    omega
  refine ⟨app, conj, ⟨by rw [conj, l1], ne1, nc _ (fun h => ne1 (by rw [h]))⟩,
    ⟨by rw [conj, l2], ?_, ne2, nc _ (fun h => ne2 (by rw [h]))⟩,
    rv, inv, ne3, nc _ (by rw [rv, inv]; exact ne3)⟩
  have nd : (z :: t :: (l.drop 1).take (m + 1)).Nodup := by
    have e : (t :: ((l.drop 1).take (m + 1) ++ [z])).Nodup :=
      l2 ▸ (List.nodup_finRange n).map (swap z t).injective
    have p : (t :: ((l.drop 1).take (m + 1) ++ [z])).Perm (z :: t :: (l.drop 1).take (m + 1)) :=
      (List.perm_append_singleton z (t :: (l.drop 1).take (m + 1)))
    exact p.nodup_iff.mp e
  have := List.formPerm_rotate_one _ nd
  simpa using this

end Arche.Lessons.Sol.L3.B35
