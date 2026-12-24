import Arche.Lessons.PermutationGroups.RankThree
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

/-! The symmetric group on the pairs of points. -/

namespace Arche.Lessons.PermutationGroups.Pairs

open MulAction Equiv Pointwise Arche.Lessons.PermutationGroups.Defs
open Arche.Lessons.PermutationGroups.RankThree

variable {n : ℕ}

/-- The set of all subsets of `Fin n` with two elements; `S_n` acts by `σ A = {σ a : a ∈ A}`. -/
abbrev Duo (n : ℕ) : Type := Set.powersetCard (Fin n) 2

/-- Two different pairs are joined if they meet. -/
def meet (n : ℕ) : Set (Duo n × Duo n) :=
  {q | q.1 ≠ q.2 ∧ ¬ Disjoint (q.1 : Finset (Fin n)) q.2}

/-- The pairs of disjoint pairs. -/
def apart (n : ℕ) : Set (Duo n × Duo n) :=
  {q | Disjoint (q.1 : Finset (Fin n)) q.2}

def mk (a b : Fin n) (h : a ≠ b) : Duo n := ⟨{a, b}, Finset.card_pair h⟩

lemma exists_mk (A : Duo n) : ∃ a b, ∃ h : a ≠ b, A = mk a b h := by
  obtain ⟨a, b, h, e⟩ := Finset.card_eq_two.1 A.2
  exact ⟨a, b, h, Subtype.ext e⟩

lemma smul_mk (σ : Perm (Fin n)) (a b : Fin n) (h : a ≠ b) :
    σ • mk a b h = mk (σ a) (σ b) (σ.injective.ne h) := by
  apply Subtype.ext
  rw [Set.powersetCard.coe_smul]
  change σ • ({a, b} : Finset (Fin n)) = {σ a, σ b}
  rw [Finset.smul_finset_insert, Finset.smul_finset_singleton]
  rfl

/-- Two pairs that meet have the form `{a, b}`, `{a, c}`. -/
lemma meet_form {A B : Duo n} (h : (A, B) ∈ meet n) :
    ∃ a b c, ∃ (hab : a ≠ b) (hac : a ≠ c), b ≠ c ∧ A = mk a b hab ∧ B = mk a c hac := by
  obtain ⟨hne, hd⟩ := h
  obtain ⟨a, haA, haB⟩ := Finset.not_disjoint_iff.1 hd
  have other : ∀ C : Duo n, a ∈ (C : Finset (Fin n)) → ∃ b, ∃ h : a ≠ b, C = mk a b h := by
    intro C hC
    obtain ⟨u, v, huv, rfl⟩ := exists_mk C
    rcases Finset.mem_insert.1 hC with rfl | h
    · exact ⟨v, huv, rfl⟩
    · rw [Finset.mem_singleton] at h
      subst h
      exact ⟨u, huv.symm, Subtype.ext (Finset.pair_comm _ _)⟩
  obtain ⟨b, hab, rfl⟩ := other A haA
  obtain ⟨c, hac, rfl⟩ := other B haB
  refine ⟨a, b, c, hab, hac, ?_, rfl, rfl⟩
  rintro rfl; exact hne rfl

/-- Two disjoint pairs have the form `{a, b}`, `{c, d}` with four different points. -/
lemma apart_form {A B : Duo n} (h : (A, B) ∈ apart n) :
    ∃ a b c d, ∃ (hab : a ≠ b) (hcd : c ≠ d), (a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) ∧
      A = mk a b hab ∧ B = mk c d hcd := by
  obtain ⟨a, b, hab, rfl⟩ := exists_mk A
  obtain ⟨c, d, hcd, rfl⟩ := exists_mk B
  have h : Disjoint ({a, b} : Finset (Fin n)) {c, d} := h
  refine ⟨a, b, c, d, hab, hcd, ?_, rfl, rfl⟩
  simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left, Finset.mem_insert,
    Finset.mem_singleton, not_or] at h
  tauto

/-- A list of different points can be carried to any other such list. -/
lemma carry {k : ℕ} (f g : Fin k → Fin n) (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ σ : Perm (Fin n), ∀ i, σ (f i) = g i := by
  obtain ⟨σ, hσ⟩ := Perm.exists_smul_eq_embedding (⟨f, hf⟩ : Fin k ↪ Fin n) ⟨g, hg⟩
  exact ⟨σ, fun i => DFunLike.congr_fun hσ i⟩

lemma transitive : IsPretransitive (Perm (Fin n)) (Duo n) := by
  constructor
  intro A B
  obtain ⟨a, b, hab, rfl⟩ := exists_mk A
  obtain ⟨c, d, hcd, rfl⟩ := exists_mk B
  obtain ⟨σ, hσ⟩ := carry ![a, b] ![c, d]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
  have h0 := hσ 0
  have h1 := hσ 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨σ, by rw [smul_mk]; simp only [h0, h1]⟩

lemma disjoint_smul (σ : Perm (Fin n)) (A B : Duo n) :
    Disjoint ((σ • A : Duo n) : Finset (Fin n)) (σ • B : Duo n) ↔
      Disjoint (A : Finset (Fin n)) B := by
  rw [Set.powersetCard.coe_smul, Set.powersetCard.coe_smul, Finset.disjoint_iff_inter_eq_empty,
    ← Finset.smul_finset_inter, Finset.smul_finset_eq_empty, Finset.disjoint_iff_inter_eq_empty]

lemma meet_smul (σ : Perm (Fin n)) {A B : Duo n} (h : (A, B) ∈ meet n) :
    (σ • A, σ • B) ∈ meet n :=
  ⟨fun e => h.1 (MulAction.injective σ e), fun e => h.2 ((disjoint_smul σ A B).1 e)⟩

lemma apart_smul (σ : Perm (Fin n)) {A B : Duo n} (h : (A, B) ∈ apart n) :
    (σ • A, σ • B) ∈ apart n :=
  (disjoint_smul σ A B).2 h

lemma isOrbital_of {O : Set (Duo n × Duo n)} (ne : O.Nonempty)
    (inv : ∀ (σ : Perm (Fin n)) {A B}, (A, B) ∈ O → (σ • A, σ • B) ∈ O)
    (one : ∀ {A B A' B'}, (A, B) ∈ O → (A', B') ∈ O →
      ∃ σ : Perm (Fin n), σ • A = A' ∧ σ • B = B') : IsOrbital (Perm (Fin n)) O := by
  obtain ⟨⟨A, B⟩, h⟩ := ne
  refine ⟨(A, B), Set.ext fun ⟨A', B'⟩ => ⟨fun h' => ?_, ?_⟩⟩
  · obtain ⟨σ, h1, h2⟩ := one h h'
    exact ⟨σ, Prod.ext h1 h2⟩
  · rintro ⟨σ, hσ⟩
    have := inv σ h
    rwa [show σ • A = A' from congrArg Prod.fst hσ,
      show σ • B = B' from congrArg Prod.snd hσ] at this

/-- Step 1. The ordered pairs that meet form one orbital, since a permutation carries `a, b, c`
to any other three different points. -/
lemma isOrbital_meet (hn : 4 ≤ n) : IsOrbital (Perm (Fin n)) (meet n) := by
  refine isOrbital_of ?_ meet_smul ?_
  · refine ⟨(mk ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp), mk ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)),
      ?_, ?_⟩
    · intro e
      have := congrArg Subtype.val e
      simp [mk, Finset.ext_iff] at this
      have := this ⟨1, by omega⟩
      simp at this
    · simp [mk]
  · intro A B A' B' h h'
    obtain ⟨a, b, c, hab, hac, hbc, rfl, rfl⟩ := meet_form h
    obtain ⟨a', b', c', hab', hac', hbc', rfl, rfl⟩ := meet_form h'
    obtain ⟨σ, hσ⟩ := carry ![a, b, c] ![a', b', c']
      (by intro i j; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
      (by intro i j; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    have h0 : σ a = a' := hσ 0
    have h1 : σ b = b' := hσ 1
    have h2 : σ c = c' := hσ 2
    exact ⟨σ, by rw [smul_mk]; simp only [h0, h1], by rw [smul_mk]; simp only [h0, h2]⟩

/-- Step 1. The ordered pairs that are disjoint form one orbital. -/
lemma isOrbital_apart (hn : 4 ≤ n) : IsOrbital (Perm (Fin n)) (apart n) := by
  refine isOrbital_of ?_ apart_smul ?_
  · refine ⟨(mk ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp), mk ⟨2, by omega⟩ ⟨3, by omega⟩ (by simp)),
      ?_⟩
    simp [apart, mk]
  · intro A B A' B' h h'
    obtain ⟨a, b, c, d, hab, hcd, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩ := apart_form h
    obtain ⟨a', b', c', d', hab', hcd', ⟨h1', h2', h3', h4'⟩, rfl, rfl⟩ := apart_form h'
    obtain ⟨σ, hσ⟩ := carry ![a, b, c, d] ![a', b', c', d']
      (by intro i j; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
      (by intro i j; fin_cases i <;> fin_cases j <;> simp_all [eq_comm])
    have e0 : σ a = a' := hσ 0
    have e1 : σ b = b' := hσ 1
    have e2 : σ c = c' := hσ 2
    have e3 : σ d = d' := hσ 3
    exact ⟨σ, by rw [smul_mk]; simp only [e0, e1], by rw [smul_mk]; simp only [e2, e3]⟩

lemma meet_nontrivial (hn : 4 ≤ n) : meet n ≠ trivialOrbital (Duo n) := by
  obtain ⟨⟨A, B⟩, h⟩ := (isOrbital_meet hn).nonempty
  intro e
  exact h.1 (e ▸ h : (A, B) ∈ trivialOrbital (Duo n))

lemma apart_ne {A B : Duo n} (h : (A, B) ∈ apart n) : A ≠ B := by
  rintro rfl
  obtain ⟨a, b, hab, rfl⟩ := exists_mk A
  have := Finset.disjoint_left.1 (show Disjoint ({a, b} : Finset (Fin n)) {a, b} from h)
    (Finset.mem_insert_self a _)
  exact this (Finset.mem_insert_self a _)

lemma apart_nontrivial (hn : 4 ≤ n) : apart n ≠ trivialOrbital (Duo n) := by
  obtain ⟨⟨A, B⟩, h⟩ := (isOrbital_apart hn).nonempty
  intro e
  exact apart_ne h (e ▸ h : (A, B) ∈ trivialOrbital (Duo n))

lemma meet_ne_apart (hn : 4 ≤ n) : meet n ≠ apart n := by
  obtain ⟨⟨A, B⟩, h⟩ := (isOrbital_meet hn).nonempty
  intro e
  exact h.2 (e ▸ h : (A, B) ∈ apart n)

lemma cases (A B : Duo n) : A = B ∨ (A, B) ∈ meet n ∨ (A, B) ∈ apart n := by
  by_cases h : A = B
  · exact Or.inl h
  by_cases hd : Disjoint (A : Finset (Fin n)) B
  · exact Or.inr (Or.inr hd)
  · exact Or.inr (Or.inl ⟨h, hd⟩)

/-- Step 1. The orbitals. -/
lemma orbitals (hn : 4 ≤ n) (O : Set (Duo n × Duo n)) :
    IsOrbital (Perm (Fin n)) O ↔ O = trivialOrbital _ ∨ O = meet n ∨ O = apart n := by
  have := transitive (n := n)
  have : Nonempty (Duo n) := by
    obtain ⟨⟨A, _⟩, _⟩ := (isOrbital_meet hn).nonempty; exact ⟨A⟩
  constructor
  · intro h
    obtain ⟨⟨A, B⟩, hAB⟩ := h.nonempty
    rcases cases A B with e | e | e
    · exact Or.inl (h.eq_of_mem isOrbital_trivial hAB e)
    · exact Or.inr (Or.inl (h.eq_of_mem (isOrbital_meet hn) hAB e))
    · exact Or.inr (Or.inr (h.eq_of_mem (isOrbital_apart hn) hAB e))
  · rintro (rfl | rfl | rfl)
    · exact isOrbital_trivial
    · exact isOrbital_meet hn
    · exact isOrbital_apart hn

lemma rank_eq (hn : 4 ≤ n) : rank (Perm (Fin n)) (Duo n) = 3 := by
  rw [rank_eq_ncard, Set.ncard_eq_three]
  exact ⟨_, _, _, (meet_nontrivial hn).symm, (apart_nontrivial hn).symm, meet_ne_apart hn,
    Set.ext fun O => orbitals hn O⟩

lemma selfPaired_meet : SelfPaired (meet n) := by
  ext ⟨A, B⟩
  exact and_congr ne_comm (not_congr disjoint_comm)

lemma selfPaired_apart : SelfPaired (apart n) := by
  ext ⟨A, B⟩
  exact disjoint_comm

/-- `mem` of the neighbours of `{a, b}`, for the set underlying a pair. -/
lemma mem_nbr {a b : Fin n} (hab : a ≠ b) (s : Finset (Fin n)) :
    (∃ B ∈ nbr (meet n) (mk a b hab), (B : Finset (Fin n)) = s) ↔
      s.card = 2 ∧ s ≠ {a, b} ∧ (a ∈ s ∨ b ∈ s) := by
  constructor
  · rintro ⟨B, ⟨h1, h2⟩, rfl⟩
    refine ⟨B.2, fun e => h1 (Subtype.ext e.symm), ?_⟩
    change ¬ Disjoint ({a, b} : Finset (Fin n)) B at h2
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left] at h2
    tauto
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨s, h1⟩, ⟨fun e => h2 (congrArg Subtype.val e).symm, ?_⟩, rfl⟩
    change ¬ Disjoint ({a, b} : Finset (Fin n)) s
    simp only [Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    tauto

lemma ncard_val (S : Set (Duo n)) (F : Finset (Finset (Fin n)))
    (h : ∀ s, (∃ B ∈ S, (B : Finset (Fin n)) = s) ↔ s ∈ F) : S.ncard = F.card := by
  rw [← Set.ncard_image_of_injective S Subtype.val_injective, ← Set.ncard_coe_finset]
  exact congrArg _ (Set.ext h)

lemma pair_eq {a b c d : Fin n} :
    ({a, b} : Finset (Fin n)) = {c, d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Finset.coe_inj]; push_cast; exact Set.pair_eq_pair_iff

/-- Step 2. The parameters are `k = 2 (n - 2)`, `l = n - 2` and `m = 4`. -/
lemma params (hn : 4 ≤ n) : Params (meet n) (2 * (n - 2)) (n - 2) 4 := by
  refine ⟨fun A => ?_, fun A B h => ?_, fun A B hne h => ?_⟩
  · -- the neighbours of `{a, b}` are `{a, j}` and `{b, j}` with `j` different from `a` and `b`
    obtain ⟨a, b, hab, rfl⟩ := exists_mk A
    rw [ncard_val _ ((({a, b} : Finset (Fin n)) ×ˢ ({a, b} : Finset (Fin n))ᶜ).image
      fun q => {q.1, q.2})]
    · rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_compl,
        Finset.card_pair hab, Fintype.card_fin]
      rintro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_compl, not_or] at h1 h2
      simp only [pair_eq] at e
      grind
    · intro s
      rw [mem_nbr]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_compl, not_or, Prod.exists]
      constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h1
        simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq, pair_eq] at h2 h3
        by_cases hu : u = a ∨ u = b
        · exact ⟨u, v, ⟨hu, by grind⟩, rfl⟩
        · exact ⟨v, u, ⟨by grind, by grind⟩, Finset.pair_comm _ _⟩
      · rintro ⟨u, v, ⟨h1, h2⟩, rfl⟩
        have : u ≠ v := by grind
        refine ⟨Finset.card_pair this, ?_, ?_⟩
        · rw [ne_eq, pair_eq]; grind
        · simp only [Finset.mem_insert, Finset.mem_singleton]; grind
  · -- the common neighbours of `{a, b}` and `{a, c}` are `{b, c}` and `{a, j}` for other `j`
    obtain ⟨a, b, c, hab, hac, hbc, rfl, rfl⟩ := meet_form h
    rw [ncard_val _ (insert {b, c} ((({a, b, c} : Finset (Fin n))ᶜ).image fun j => {a, j}))]
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn, Finset.card_compl,
        Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩, Fintype.card_fin]
      · omega
      · intro u _ v _ e
        simp only [pair_eq] at e
        grind
      · simp only [Finset.mem_image, not_exists, pair_eq, Finset.mem_compl, Finset.mem_insert,
          Finset.mem_singleton]
        grind
    · intro s
      have : (∃ B ∈ nbr (meet n) (mk a b hab) ∩ nbr (meet n) (mk a c hac),
          (B : Finset (Fin n)) = s) ↔ (∃ B ∈ nbr (meet n) (mk a b hab), (B : Finset (Fin n)) = s) ∧
          (∃ B ∈ nbr (meet n) (mk a c hac), (B : Finset (Fin n)) = s) := by
        constructor
        · rintro ⟨B, ⟨h1, h2⟩, e⟩; exact ⟨⟨B, h1, e⟩, ⟨B, h2, e⟩⟩
        · rintro ⟨⟨B, h1, e⟩, ⟨B', h2, e'⟩⟩
          obtain rfl : B = B' := Subtype.ext (e.trans e'.symm)
          exact ⟨B, ⟨h1, h2⟩, e⟩
      rw [this, mem_nbr, mem_nbr]
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_compl, Finset.mem_singleton,
        not_or]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, -, h4, h5⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h1
        simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq, pair_eq] at h2 h3 h4 h5 ⊢
        by_cases hu : u = a
        · exact Or.inr ⟨v, by grind, by grind⟩
        by_cases hv : v = a
        · exact Or.inr ⟨u, by grind, by grind⟩
        · exact Or.inl (by grind)
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq, pair_eq]
          rw [Finset.card_pair hbc]; grind
        · have : a ≠ j := by grind
          simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq, pair_eq]
          rw [Finset.card_pair this]; grind
  · -- the common neighbours of `{a, b}` and `{c, d}` have one element in each of them
    have hd : (A, B) ∈ apart n := ((cases A B).resolve_left hne).resolve_left h
    obtain ⟨a, b, c, d, hab, hcd, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩ := apart_form hd
    rw [ncard_val _ ((({a, b} : Finset (Fin n)) ×ˢ ({c, d} : Finset (Fin n))).image
      fun q => {q.1, q.2})]
    · rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_pair hab,
        Finset.card_pair hcd]
      rintro ⟨u, v⟩ h1 ⟨u', v'⟩ h2 e
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton] at h1 h2
      simp only [pair_eq] at e
      grind
    · intro s
      have : (∃ B ∈ nbr (meet n) (mk a b hab) ∩ nbr (meet n) (mk c d hcd),
          (B : Finset (Fin n)) = s) ↔ (∃ B ∈ nbr (meet n) (mk a b hab), (B : Finset (Fin n)) = s) ∧
          (∃ B ∈ nbr (meet n) (mk c d hcd), (B : Finset (Fin n)) = s) := by
        constructor
        · rintro ⟨B, ⟨h1, h2⟩, e⟩; exact ⟨⟨B, h1, e⟩, ⟨B, h2, e⟩⟩
        · rintro ⟨⟨B, h1, e⟩, ⟨B', h2, e'⟩⟩
          obtain rfl : B = B' := Subtype.ext (e.trans e'.symm)
          exact ⟨B, ⟨h1, h2⟩, e⟩
      rw [this, mem_nbr, mem_nbr]
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
        Prod.exists]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, -, h4, h5⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h1
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3 h5
        by_cases hu : u = a ∨ u = b
        · exact ⟨u, v, ⟨hu, by grind⟩, rfl⟩
        · exact ⟨v, u, ⟨by grind, by grind⟩, Finset.pair_comm _ _⟩
      · rintro ⟨u, v, ⟨h1, h2⟩, rfl⟩
        have : u ≠ v := by grind
        simp only [Finset.mem_insert, Finset.mem_singleton, ne_eq, pair_eq]
        rw [Finset.card_pair this]; grind

/-- Only `1` fixes all pairs, so `S_n` is a group of permutations of the set of pairs. -/
lemma faithful (hn : 4 ≤ n) : FaithfulSMul (Perm (Fin n)) (Duo n) := by
  have key : ∀ σ : Perm (Fin n), (∀ A : Duo n, σ • A = A) → σ = 1 := by
    intro σ hσ
    ext1 a
    by_contra hne
    rw [Perm.one_apply] at hne
    obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, σ a} : Finset (Fin n)) := by
      by_contra hall
      push Not at hall
      have := Finset.card_le_card (fun c _ => hall c : (Finset.univ : Finset (Fin n)) ⊆ _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := Finset.card_le_two (a := a) (b := σ a)
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    have h := congrArg Subtype.val (hσ (mk a c (Ne.symm hc.1)))
    rw [smul_mk] at h
    have h : ({σ a, σ c} : Finset (Fin n)) = {a, c} := h
    rw [pair_eq] at h
    grind
  refine ⟨fun {σ τ} h => ?_⟩
  have := key (τ⁻¹ * σ) fun A => by rw [mul_smul, h, inv_smul_smul]
  exact (inv_mul_eq_one.1 this).symm

/-- For four points, two different pairs are disjoint exactly if their union is everything. -/
lemma union_four (A B : Duo 4) :
    Disjoint (A : Finset (Fin 4)) B ↔ (A : Finset (Fin 4)) ∪ B = Finset.univ := by
  have h := Finset.card_union_add_card_inter (A : Finset (Fin 4)) B
  have hA : (A : Finset (Fin 4)).card = 2 := A.2
  have hB : (B : Finset (Fin 4)).card = 2 := B.2
  rw [hA, hB] at h
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, ← Finset.card_eq_iff_eq_univ,
    Fintype.card_fin]
  omega

/-- Step 3 for `n = 4`. Here `m = k = 4`, so being equal or not joined is an equivalence
relation, and its classes are `{A, B}` with `A ∪ B = {1, 2, 3, 4}`. -/
lemma partition_four : ∃ r : Setoid (Duo 4),
      (∀ A B, r A B ↔ A = B ∨ Disjoint (A : Finset (Fin 4)) B) ∧
      (∀ (σ : Perm (Fin 4)) A B, r A B → r (σ • A) (σ • B)) ∧
      (∀ A B, r A B ↔ A = B ∨ (A : Finset (Fin 4)) ∪ B = Finset.univ) ∧
      (∀ A, {B | r A B}.ncard = 2) ∧ Nat.card (Quotient r) = 3 := by
  have t := transitive (n := 4)
  have f := faithful (n := 4) le_rfl
  have three := (rank_three (rank_eq le_rfl) (meet 4) (apart 4) (isOrbital_meet le_rfl)
    (isOrbital_apart le_rfl) (meet_nontrivial le_rfl) (apart_nontrivial le_rfl)
    (meet_ne_apart le_rfl)).2 selfPaired_meet
  let r : Setoid (Duo 4) := ⟨_, (three.2 _ _ _ (params le_rfl)).2.1 rfl⟩
  have h1 : ∀ A B, r A B ↔ A = B ∨ Disjoint (A : Finset (Fin 4)) B := by
    intro A B
    change (A = B ∨ ¬ (A ≠ B ∧ ¬ Disjoint (A : Finset (Fin 4)) B)) ↔ _
    tauto
  have h2 : ∀ A B, r A B ↔ A = B ∨ (A : Finset (Fin 4)) ∪ B = Finset.univ := fun A B => by
    rw [h1, union_four]
  have h3 : ∀ A, {B | r A B}.ncard = 2 := by
    intro A
    have hc : ((A : Finset (Fin 4))ᶜ).card = 2 := by
      rw [Finset.card_compl, Fintype.card_fin, show (A : Finset (Fin 4)).card = 2 from A.2]
    have hne : A ≠ ⟨_, hc⟩ := apart_ne (show (A, (⟨_, hc⟩ : Duo 4)) ∈ apart 4 from
      disjoint_compl_right)
    rw [← Set.ncard_pair hne]
    congr 1
    ext B
    change r A B ↔ B = A ∨ B = ⟨_, hc⟩
    rw [h1, eq_comm]
    refine or_congr Iff.rfl ⟨fun hd => Subtype.ext ?_, fun e => ?_⟩
    · refine Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_compl.2 fun hA => Finset.disjoint_left.1 hd hA hx) ?_
      rw [hc]; exact B.2.ge
    · rw [e]; exact disjoint_compl_right
  refine ⟨r, h1, ?_, h2, h3, ?_⟩
  · intro σ A B h
    rw [h1] at h ⊢
    exact h.imp (fun e => by rw [e]) (disjoint_smul σ A B).2
  · -- six pairs in classes of two elements
    have six : Nat.card (Duo 4) = 6 := by
      rw [Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
    have fib : ∀ q : Quotient r, Nat.card {B : Duo 4 // Quotient.mk r B = q} = 2 := by
      intro q
      obtain ⟨A, rfl⟩ := Quotient.exists_rep q
      rw [← h3 A, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun B =>
        ⟨fun h => r.symm (Quotient.exact h), fun h => Quotient.sound (r.symm h)⟩)
    have : Fintype (Quotient r) := Fintype.ofFinite _
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk r)), Nat.card_sigma,
      Finset.sum_congr rfl fun q _ => fib q, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul] at six
    omega

/-- x.grp.permutation-groups.pairs.solution. Let `n ≥ 4` and let `S_n` act on the pairs.
(a) The action is transitive of rank 3 and all orbitals are self-paired. (b) The graph of the
pairs that meet has the parameters `2 (n - 2)`, `n - 2` and `4`. (c) The action is primitive
exactly if `n ≥ 5`. For `n = 4`, being equal or disjoint is an invariant equivalence relation;
the class of `A` consists of `A` and the `B` with `A ∪ B = {1, 2, 3, 4}`, it has two elements,
and there are three classes. -/
theorem pairs (hn : 4 ≤ n) :
    (IsPretransitive (Perm (Fin n)) (Duo n) ∧ rank (Perm (Fin n)) (Duo n) = 3 ∧
      ∀ O : Set (Duo n × Duo n), IsOrbital (Perm (Fin n)) O → SelfPaired O) ∧
    Params (meet n) (2 * (n - 2)) (n - 2) 4 ∧
    (IsPreprimitive (Perm (Fin n)) (Duo n) ↔ 5 ≤ n) ∧
    ∃ r : Setoid (Duo 4),
      (∀ A B, r A B ↔ A = B ∨ Disjoint (A : Finset (Fin 4)) B) ∧
      (∀ (σ : Perm (Fin 4)) A B, r A B → r (σ • A) (σ • B)) ∧
      (∀ A B, r A B ↔ A = B ∨ (A : Finset (Fin 4)) ∪ B = Finset.univ) ∧
      (∀ A, {B | r A B}.ncard = 2) ∧ Nat.card (Quotient r) = 3 := by
  have t := transitive (n := n)
  have f := faithful hn
  have three := (rank_three (rank_eq hn) (meet n) (apart n) (isOrbital_meet hn)
    (isOrbital_apart hn) (meet_nontrivial hn) (apart_nontrivial hn) (meet_ne_apart hn)).2
    selfPaired_meet
  refine ⟨⟨t, rank_eq hn, fun O hO => ?_⟩, params hn, ?_, ?_⟩
  · rcases (orbitals hn O).1 hO with rfl | rfl | rfl
    · ext ⟨A, B⟩; exact eq_comm
    · exact selfPaired_meet
    · exact selfPaired_apart
  · rw [(three.2 _ _ _ (params hn)).2.2]; omega
  · exact partition_four

end Arche.Lessons.PermutationGroups.Pairs
