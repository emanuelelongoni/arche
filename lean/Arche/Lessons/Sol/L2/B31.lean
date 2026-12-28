import Mathlib
import Arche.Lessons.Sol.L2.B25
import Arche.Lessons.Sol.L2.B12
import Arche.Lessons.CertFour.PermSmall.NormalS4

/-!
# Worked solutions: maps into products, and the lattice of subgroups (exercises 01 to 09)
-/

namespace Arche.Lessons.Sol.L2.B31

open Subgroup Equiv Arche.Lessons.Sol.L2.B25 Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup

open scoped Pointwise

universe u v w

set_option synthInstance.maxSize 2000

/-! ## Maps into a product -/

/-- x.grp.order.sets-families-multisets.21.solution -/
theorem maps_into_product :
    (∀ (I : Type u) (X : I → Type v) (Z : Type w),
      Function.Bijective (fun (φ : Z → ∀ i, X i) (i : I) => fun z => φ z i)) ∧
    (∀ (I : Type u) (G : I → Type v) [∀ i, Group (G i)] (K : Type w) [Group K]
      (φ : K → ∀ i, G i),
      (∀ k k', φ (k * k') = φ k * φ k') ↔ ∀ i k k', φ (k * k') i = φ k i * φ k' i) ∧
    (∀ (I : Type u) (G : I → Type v) [∀ i, Group (G i)] (K : Type w) [Group K]
      (φ : K →* ∀ i, G i),
      φ.ker = ⨅ i, ((Pi.evalMonoidHom G i).comp φ).ker ∧ (IsEmpty I → φ.ker = ⊤)) ∧
    (∀ (G : Type u) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal],
      ((QuotientGroup.mk' M).prod (QuotientGroup.mk' N)).ker = M ⊓ N ∧
      ∃ H : Subgroup ((G ⧸ M) × (G ⧸ N)), Nonempty (G ⧸ (M ⊓ N) ≃* H)) := by
  refine ⟨fun I X Z => ?_, fun I G _ K _ φ => ?_, fun I G _ K _ φ => ?_, fun G _ M N _ _ => ?_⟩
  · constructor
    · intro φ ψ h
      funext z i
      exact congrFun (congrFun h i) z
    · intro f
      exact ⟨fun z i => f i z, rfl⟩
  · constructor
    · intro h i k k'
      rw [h]; rfl
    · intro h k k'
      funext i
      exact h i k k'
  · have key : φ.ker = ⨅ i, ((Pi.evalMonoidHom G i).comp φ).ker := by
      ext k
      simp only [mem_iInf, MonoidHom.mem_ker, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
      exact funext_iff
    refine ⟨key, fun _ => ?_⟩
    rw [key, iInf_of_empty]
  · have k : ((QuotientGroup.mk' M).prod (QuotientGroup.mk' N)).ker = M ⊓ N := by
      rw [MonoidHom.ker_prod, QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    refine ⟨k, _, ⟨(QuotientGroup.quotientMulEquivOfEq k.symm).trans
      (QuotientGroup.quotientKerEquivRange _)⟩⟩

/-! ## Exercise 01 -/

abbrev A4 : Type := alternatingGroup (Fin 4)

def a12 : A4 := ⟨swap 0 1 * swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def a13 : A4 := ⟨swap 0 2 * swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def a14 : A4 := ⟨swap 0 3 * swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def c123 : A4 := ⟨swap 0 1 * swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
def c124 : A4 := ⟨swap 0 1 * swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def sV : Finset A4 := {1, a12, a13, a14}
def sX : Finset A4 := {1, a12}
def sY : Finset A4 := {1, a13}
def sT : Finset A4 := {1, c123, c123 * c123}
def sU : Finset A4 := {1, c124, c124 * c124}

def ofFin {G : Type*} [Group G] [Finite G] [DecidableEq G] (s : Finset G) (h1 : (1 : G) ∈ s)
    (h : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) : Subgroup G where
  carrier := s
  one_mem' := h1
  mul_mem' ha hb := h _ ha _ hb
  inv_mem' {x} hx := by
    have m : ∀ n : ℕ, x ^ n ∈ s := by
      intro n
      induction n with
      | zero => simpa using h1
      | succ n ih => rw [pow_succ]; exact h _ ih _ hx
    have : x⁻¹ = x ^ (orderOf x - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
    rw [this]; exact m _

def V : Subgroup A4 := ofFin sV (by decide) (by decide)

lemma cyc {G : Type*} [Group G] [Finite G] [DecidableEq G] (g : G) (s : Finset G)
    (h1 : (1 : G) ∈ s) (h : ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) (hg : g ∈ s)
    (hs : ∀ x ∈ s, x = 1 ∨ x = g ∨ x = g * g) :
    ∀ x, x ∈ zpowers g ↔ x ∈ s := by
  intro x
  constructor
  · intro hx
    have : zpowers g ≤ ofFin s h1 h := zpowers_le.2 hg
    exact this hx
  · intro hx
    rcases hs x hx with rfl | rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
    · exact mul_mem (mem_zpowers g) (mem_zpowers g)

lemma hX : ∀ x, x ∈ zpowers a12 ↔ x ∈ sX := cyc a12 sX (by decide) (by decide) (by decide) (by decide)
lemma hY : ∀ x, x ∈ zpowers a13 ↔ x ∈ sY := cyc a13 sY (by decide) (by decide) (by decide) (by decide)
lemma hT : ∀ x, x ∈ zpowers c123 ↔ x ∈ sT := cyc c123 sT (by decide) (by decide) (by decide) (by decide)
lemma hU : ∀ x, x ∈ zpowers c124 ↔ x ∈ sU := cyc c124 sU (by decide) (by decide) (by decide) (by decide)
lemma hV : ∀ x, x ∈ V ↔ x ∈ sV := fun _ => Iff.rfl

lemma cardOfFin {G : Type*} [Group G] {H : Subgroup G} {s : Finset G} (h : ∀ x, x ∈ H ↔ x ∈ s) :
    Nat.card H = s.card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]

lemma setProd {G : Type*} [Group G] [DecidableEq G] {H K : Subgroup G} {s t : Finset G}
    (hs : ∀ x, x ∈ H ↔ x ∈ s) (ht : ∀ x, x ∈ K ↔ x ∈ t) :
    (H : Set G) * (K : Set G) = ((s * t : Finset G) : Set G) := by
  have a : (H : Set G) = s := Set.ext hs
  have b : (K : Set G) = t := Set.ext ht
  rw [a, b, Finset.coe_mul]

lemma infCard {G : Type*} [Group G] [DecidableEq G] {H K : Subgroup G} {s t : Finset G}
    (hs : ∀ x, x ∈ H ↔ x ∈ s) (ht : ∀ x, x ∈ K ↔ x ∈ t) :
    Nat.card (H ⊓ K : Subgroup G) = (s ∩ t).card :=
  cardOfFin fun x => by rw [mem_inf, hs, ht, Finset.mem_inter]

/-- The join is the whole group when every element is a word of length four. -/
lemma joinTop {G : Type*} [Group G] {H K : Subgroup G} {s t : Finset G}
    (hs : ∀ x, x ∈ H ↔ x ∈ s) (ht : ∀ x, x ∈ K ↔ x ∈ t)
    (w : ∀ x : G, ∃ a ∈ s, ∃ b ∈ t, ∃ c ∈ s, ∃ d ∈ t, x = a * b * c * d) : H ⊔ K = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩ := w x
  have l : H ≤ H ⊔ K := le_sup_left
  have r : K ≤ H ⊔ K := le_sup_right
  exact mul_mem (mul_mem (mul_mem (l ((hs a).2 ha)) (r ((ht b).2 hb))) (l ((hs c).2 hc)))
    (r ((ht d).2 hd))

/-- x.grp.order.subgroup-lattice.01.solution -/
theorem joins_in_a4 :
    (V.Normal ∧ (∀ x, x ∈ V ↔ x = 1 ∨ x = a12 ∨ x = a13 ∨ x = a14) ∧ Nat.card A4 = 12) ∧
    (V ⊔ zpowers c123 = ⊤ ∧
      Nat.card V * Nat.card (zpowers c123) = 12 * Nat.card (V ⊓ zpowers c123 : Subgroup A4) ∧
      ((V ⊔ zpowers c123 : Subgroup A4) : Set A4) = (V : Set A4) * (zpowers c123 : Set A4)) ∧
    (zpowers a12 ⊔ zpowers c123 = ⊤ ∧
      Nat.card (zpowers a12) * Nat.card (zpowers c123) =
        6 * Nat.card (zpowers a12 ⊓ zpowers c123 : Subgroup A4) ∧
      ((zpowers a12 ⊔ zpowers c123 : Subgroup A4) : Set A4) ≠
        (zpowers a12 : Set A4) * (zpowers c123 : Set A4)) ∧
    (zpowers c123 ⊔ zpowers c124 = ⊤ ∧
      Nat.card (zpowers c123) * Nat.card (zpowers c124) =
        9 * Nat.card (zpowers c123 ⊓ zpowers c124 : Subgroup A4) ∧
      ((zpowers c123 ⊔ zpowers c124 : Subgroup A4) : Set A4) ≠
        (zpowers c123 : Set A4) * (zpowers c124 : Set A4)) ∧
    (zpowers a12 ⊔ zpowers a13 = V ∧
      Nat.card (zpowers a12) * Nat.card (zpowers a13) =
        4 * Nat.card (zpowers a12 ⊓ zpowers a13 : Subgroup A4) ∧
      ((zpowers a12 ⊔ zpowers a13 : Subgroup A4) : Set A4) =
        (zpowers a12 : Set A4) * (zpowers a13 : Set A4)) := by
  have cA : Nat.card A4 = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have ne : ∀ s t : Finset A4, (s * t).card ≠ 12 → ∀ H : Subgroup A4, H = ⊤ →
      (H : Set A4) ≠ ((s * t : Finset A4) : Set A4) := by
    intro s t h H e q
    rw [e, coe_top, eq_comm, Finset.coe_eq_univ] at q
    rw [q, Finset.card_univ, ← Nat.card_eq_fintype_card, cA] at h
    exact h rfl
  refine ⟨⟨⟨fun x hx g => ?_⟩, fun x => ?_, cA⟩, ?_, ?_, ?_, ?_⟩
  · have h : ∀ x ∈ sV, ∀ g : A4, g * x * g⁻¹ ∈ sV := by decide
    exact h x hx g
  · show x ∈ sV ↔ _
    simp [sV]
  · have j : V ⊔ zpowers c123 = ⊤ := joinTop hV hT (by decide +kernel)
    refine ⟨j, ?_, ?_⟩
    · rw [cardOfFin hV, cardOfFin hT, infCard hV hT]; decide
    · rw [j, setProd hV hT, coe_top, eq_comm, Finset.coe_eq_univ]
      decide +kernel
  · have j : zpowers a12 ⊔ zpowers c123 = ⊤ := joinTop hX hT (by decide +kernel)
    refine ⟨j, ?_, ?_⟩
    · rw [cardOfFin hX, cardOfFin hT, infCard hX hT]; decide
    · rw [setProd hX hT]; exact ne _ _ (by decide +kernel) _ j
  · have j : zpowers c123 ⊔ zpowers c124 = ⊤ := joinTop hT hU (by decide +kernel)
    refine ⟨j, ?_, ?_⟩
    · rw [cardOfFin hT, cardOfFin hU, infCard hT hU]; decide
    · rw [setProd hT hU]; exact ne _ _ (by decide +kernel) _ j
  · have p : (zpowers a12 : Set A4) * (zpowers a13 : Set A4) = (V : Set A4) := by
      rw [setProd hX hY]
      have : sX * sY = sV := by decide +kernel
      rw [this]
      rfl
    have j : zpowers a12 ⊔ zpowers a13 = V := by
      apply le_antisymm
      · exact sup_le (zpowers_le.2 ((hV _).2 (by decide))) (zpowers_le.2 ((hV _).2 (by decide)))
      · intro x hx
        have : x ∈ (zpowers a12 : Set A4) * (zpowers a13 : Set A4) := by rw [p]; exact hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 this
        exact mul_mem (le_sup_left (a := zpowers a12) (b := zpowers a13) ha)
          (le_sup_right (a := zpowers a12) (b := zpowers a13) hb)
    refine ⟨j, ?_, ?_⟩
    · rw [cardOfFin hX, cardOfFin hY, infCard hX hY]; decide
    · rw [j, p]

/-! ## Exercise 03 -/

/-- x.grp.order.subgroup-lattice.03.solution -/
theorem directed_union :
    (∀ (G : Type u) [Group G] (I : Type v) [Nonempty I] (H : I → Subgroup G),
      (∀ i j, ∃ k, H i ≤ H k ∧ H j ≤ H k) →
      (∀ x y : G, x ∈ (⋃ i, (H i : Set G)) → y ∈ (⋃ i, (H i : Set G)) →
        ∃ k, x ∈ H k ∧ y ∈ H k) ∧
      ∃ U : Subgroup G, (U : Set G) = ⋃ i, (H i : Set G) ∧ IsLUB (Set.range H) U) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      ¬ ∃ U : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
        (U : Set (Multiplicative (ZMod 2 × ZMod 2))) = (H : Set _) ∪ (K : Set _)) := by
  constructor
  · intro G _ I _ H hd
    have two : ∀ x y : G, x ∈ (⋃ i, (H i : Set G)) → y ∈ (⋃ i, (H i : Set G)) →
        ∃ k, x ∈ H k ∧ y ∈ H k := by
      intro x y hx hy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨k, a, b⟩ := hd i j
      exact ⟨k, a hi, b hj⟩
    refine ⟨two, ⨆ i, H i, ?_, isLUB_iSup⟩
    exact coe_iSup_of_directed fun i j => hd i j
  · refine ⟨zpowers (Multiplicative.ofAdd (1, 0)), zpowers (Multiplicative.ofAdd (0, 1)), ?_⟩
    rintro ⟨U, hU⟩
    have a : (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2)) ∈ U := by
      rw [← SetLike.mem_coe, hU]; exact Or.inl (mem_zpowers _)
    have b : (Multiplicative.ofAdd (0, 1) : Multiplicative (ZMod 2 × ZMod 2)) ∈ U := by
      rw [← SetLike.mem_coe, hU]; exact Or.inr (mem_zpowers _)
    have c := mul_mem a b
    rw [← SetLike.mem_coe, hU] at c
    have no : ∀ g h : Multiplicative (ZMod 2 × ZMod 2), h * h = 1 → (h ≠ g ∧ h ≠ 1) →
        h ∉ zpowers g ∨ g * g ≠ 1 := by
      intro g h _ n
      by_cases e : g * g = 1
      · left
        intro m
        have := (cyc g {1, g} (by simp) (by
          intro a ha b hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [e]) (by simp) (by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx.imp id Or.inl) h).1 m
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with q | q
        · exact n.2 q
        · exact n.1 q
      · exact Or.inr e
    rcases c with c | c
    · rcases no (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1))
        (by decide) (by decide) with h | h
      · exact h c
      · exact h (by decide)
    · rcases no (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1))
        (by decide) (by decide) with h | h
      · exact h c
      · exact h (by decide)

/-! ## Exercise 04 -/

abbrev C24 : Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 4)

def f24 : Fin 8 → C24 :=
  fun i => (Multiplicative.ofAdd ((i.val / 4 : ℕ) : ZMod 2), Multiplicative.ofAdd (i.val : ZMod 4))

def t24 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 5, 6, 7, 4], [2, 3, 0, 1, 6, 7, 4, 5], [3, 0, 1, 2, 7, 4, 5, 6], [4, 5, 6, 7, 0, 1, 2, 3], [5, 6, 7, 4, 1, 2, 3, 0], [6, 7, 4, 5, 2, 3, 0, 1], [7, 4, 5, 6, 3, 0, 1, 2]]

def l24 : List ℕ := [1, 5, 15, 17, 65, 85, 165, 255]

lemma ok24 : Cert f24 t24 l24 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

abbrev S32 : Type := Perm (Fin 3) × Multiplicative (ZMod 2)

def p3 : Fin 6 → Perm (Fin 3) :=
  ![1, swap 0 1 * swap 1 2, swap 0 2 * swap 2 1, swap 0 1, swap 1 2, swap 0 2]

def f32 : Fin 12 → S32 :=
  fun i => (p3 ⟨i.val % 6, Nat.mod_lt _ (by decide)⟩,
    Multiplicative.ofAdd ((i.val / 6 : ℕ) : ZMod 2))

def t32 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 0, 5, 3, 4, 7, 8, 6, 11, 9, 10], [2, 0, 1, 4, 5, 3, 8, 6, 7, 10, 11, 9], [3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8], [4, 5, 3, 2, 0, 1, 10, 11, 9, 8, 6, 7], [5, 3, 4, 1, 2, 0, 11, 9, 10, 7, 8, 6], [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5], [7, 8, 6, 11, 9, 10, 1, 2, 0, 5, 3, 4], [8, 6, 7, 10, 11, 9, 2, 0, 1, 4, 5, 3], [9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 1, 2], [10, 11, 9, 8, 6, 7, 4, 5, 3, 2, 0, 1], [11, 9, 10, 7, 8, 6, 5, 3, 4, 1, 2, 0]]

def l32 : List ℕ := [1, 7, 9, 17, 33, 63, 65, 455, 513, 585, 1025, 1105, 2049, 2145, 3591, 4095]

lemma ok32 : Cert f32 t32 l32 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A code whose subset is closed under mixing the two coordinates. -/
def Mix {n : ℕ} {A B : Type*} (f : Fin n → A × B) (m : ℕ) : Prop :=
  ∀ i j : Fin n, m.testBit i.val = true → m.testBit j.val = true →
    ∃ k : Fin n, m.testBit k.val = true ∧ f k = ((f i).1, (f j).2)

instance {n : ℕ} {A B : Type*} [DecidableEq A] [DecidableEq B] (f : Fin n → A × B) (m : ℕ) :
    Decidable (Mix f m) := by unfold Mix; infer_instance

lemma prod_iff {A B : Type*} [Group A] [Group B] (H : Subgroup (A × B)) :
    (∃ (P : Subgroup A) (Q : Subgroup B), H = P.prod Q) ↔
      ∀ x ∈ H, ∀ y ∈ H, (x.1, y.2) ∈ H := by
  constructor
  · rintro ⟨P, Q, rfl⟩ x hx y hy
    exact ⟨(mem_prod.1 hx).1, (mem_prod.1 hy).2⟩
  · intro h
    refine ⟨H.map (MonoidHom.fst A B), H.map (MonoidHom.snd A B), ?_⟩
    ext z
    constructor
    · intro hz
      exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
    · rintro ⟨⟨x, hx, e1⟩, ⟨y, hy, e2⟩⟩
      have : (x.1, y.2) = z := Prod.ext e1 e2
      rw [← this]; exact h x hx y hy

lemma mix_iff {n : ℕ} [NeZero n] {A B : Type*} [Group A] [Group B] {f : Fin n → A × B}
    {T : List (List ℕ)} {L : List ℕ} (C : Cert f T L) (e : {m // m ∈ L} ≃ Subgroup (A × B))
    (mem : ∀ m x, x ∈ e m ↔ ∃ i : Fin n, m.1.testBit i.val = true ∧ f i = x) (m : {m // m ∈ L}) :
    (∃ (P : Subgroup A) (Q : Subgroup B), e m = P.prod Q) ↔ Mix f m.1 := by
  rw [prod_iff]
  constructor
  · intro h i j hi hj
    exact (mem _ _).1 (h _ ((mem _ _).2 ⟨i, hi, rfl⟩) _ ((mem _ _).2 ⟨j, hj, rfl⟩))
  · intro h x hx y hy
    obtain ⟨i, hi, rfl⟩ := (mem _ _).1 hx
    obtain ⟨j, hj, rfl⟩ := (mem _ _).1 hy
    exact (mem _ _).2 (h i j hi hj)

def a24 : C24 := (Multiplicative.ofAdd 1, 1)
def b24 : C24 := (1, Multiplicative.ofAdd 1)

/-- The two generators of each of the eight subgroups. -/
def g24 : Fin 8 → C24 × C24 :=
  ![(1, 1), (a24, 1), (b24 ^ 2, 1), (a24 * b24 ^ 2, 1), (b24, 1), (a24 * b24, 1),
    (a24, b24 ^ 2), (a24, b24)]

def m24 : Fin 8 → {m // m ∈ l24} := fun i =>
  ⟨![1, 17, 5, 65, 15, 165, 85, 255] i, by revert i; decide⟩

lemma part_a :
    Nat.card (Subgroup C24) = 8 ∧
    ∃ E : Fin 8 ≃ Subgroup C24,
      (∀ i, E i = Subgroup.closure {(g24 i).1, (g24 i).2}) ∧
      (∀ i, Nat.card (E i) = ![1, 2, 2, 2, 4, 4, 4, 8] i) ∧
      (∀ i j, E i ⋖ E j ↔ (i, j) ∈ ([(4, 7), (5, 7), (6, 7), (2, 4), (2, 5), (1, 6), (2, 6),
        (3, 6), (0, 1), (0, 2), (0, 3)] : List (Fin 8 × Fin 8))) ∧
      (∀ i, (∃ (P : Subgroup (Multiplicative (ZMod 2))) (Q : Subgroup (Multiplicative (ZMod 4))),
        E i = P.prod Q) ↔ i ≠ 3 ∧ i ≠ 5) := by
  obtain ⟨e, mem, le⟩ := maskIso ok24
  have m_inj : Function.Injective m24 := by
    have h : Function.Injective (fun i => (m24 i).1) := by
      unfold Function.Injective; decide +kernel
    exact fun a b q => h (congrArg Subtype.val q)
  have m_surj : Function.Surjective m24 := by
    rintro ⟨m, hm⟩
    have h : ∀ m ∈ l24, ∃ i, (m24 i).1 = m := by decide +kernel
    obtain ⟨i, hi⟩ := h m hm
    exact ⟨i, Subtype.ext hi⟩
  let E : Fin 8 ≃ Subgroup C24 := (Equiv.ofBijective m24 ⟨m_inj, m_surj⟩).trans e
  have Ee : ∀ i, E i = e (m24 i) := fun _ => rfl
  have Ele : ∀ i j, E i ≤ E j ↔ (m24 i).1 &&& (m24 j).1 = (m24 i).1 := fun i j => le _ _
  have mem' : ∀ i k, f24 k ∈ E i ↔ (m24 i).1.testBit k.val = true := by
    intro i k
    rw [Ee, mem]
    exact ⟨fun ⟨j, hj, q⟩ => ok24.inj q ▸ hj, fun h => ⟨k, h, rfl⟩⟩
  have gen : ∀ i, E i = Subgroup.closure {(g24 i).1, (g24 i).2} := by
    intro i
    apply le_antisymm
    · intro x hx
      obtain ⟨k, rfl⟩ := ok24.surj x
      rw [mem'] at hx
      have h : ∀ (i : Fin 8) (k : Fin 8), (m24 i).1.testBit k.val = true →
          ∃ s t : Fin 4, f24 k = (g24 i).1 ^ s.val * (g24 i).2 ^ t.val := by decide +kernel
      obtain ⟨s, t, q⟩ := h i k hx
      rw [q]
      exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)
    · rw [closure_le]
      have h : ∀ i : Fin 8, (∃ k : Fin 8, f24 k = (g24 i).1 ∧ (m24 i).1.testBit k.val = true) ∧
          (∃ k : Fin 8, f24 k = (g24 i).2 ∧ (m24 i).1.testBit k.val = true) := by decide +kernel
      rintro x (rfl | rfl)
      · obtain ⟨k, q, hk⟩ := (h i).1
        rw [← q]; exact (mem' _ _).2 hk
      · obtain ⟨k, q, hk⟩ := (h i).2
        rw [← q]; exact (mem' _ _).2 hk
  have card : ∀ i, Nat.card (E i) = ![1, 2, 2, 2, 4, 4, 4, 8] i := by
    intro i
    have q : ∀ x, x ∈ E i ↔ x ∈ (Finset.univ.filter fun k : Fin 8 =>
        (m24 i).1.testBit k.val = true).image f24 := by
      intro x
      obtain ⟨k, rfl⟩ := ok24.surj x
      rw [mem', Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨k, h, rfl⟩, fun ⟨j, hj, q⟩ => ok24.inj q ▸ hj⟩
    have h : ∀ i : Fin 8, ((Finset.univ.filter fun k : Fin 8 =>
        (m24 i).1.testBit k.val = true).image f24).card = ![1, 2, 2, 2, 4, 4, 4, 8] i := by
      decide +kernel
    rw [cardOfFin q]
    exact h i
  refine ⟨by rw [Nat.card_congr E.symm, Nat.card_fin], E, gen, card, fun i j => ?_, fun i => ?_⟩
  · have lt : ∀ a b, E a < E b ↔ (m24 a).1 &&& (m24 b).1 = (m24 a).1 ∧ a ≠ b := by
      intro a b
      rw [lt_iff_le_and_ne, Ele, Ne, E.injective.eq_iff]
    have c : E i ⋖ E j ↔ E i < E j ∧ ∀ k, E i < E k → ¬ E k < E j := by
      constructor
      · exact fun h => ⟨h.lt, fun k a b => h.2 a b⟩
      · intro h
        refine ⟨h.1, fun H a b => ?_⟩
        obtain ⟨k, rfl⟩ := E.surjective H
        exact h.2 k a b
    have h : ∀ i j : Fin 8, (((m24 i).1 &&& (m24 j).1 = (m24 i).1 ∧ i ≠ j) ∧
        ∀ k : Fin 8, (m24 i).1 &&& (m24 k).1 = (m24 i).1 ∧ i ≠ k →
          ¬((m24 k).1 &&& (m24 j).1 = (m24 k).1 ∧ k ≠ j)) ↔
        (i, j) ∈ ([(4, 7), (5, 7), (6, 7), (2, 4), (2, 5), (1, 6), (2, 6),
          (3, 6), (0, 1), (0, 2), (0, 3)] : List (Fin 8 × Fin 8)) := by
      decide +kernel
    rw [c]
    simp only [lt]
    exact h i j
  · rw [Ee, mix_iff ok24 e mem]
    revert i
    decide +kernel

lemma part_b :
    Nat.card (Subgroup S32) = 16 ∧
    Nat.card {H : Subgroup S32 //
      ∃ (P : Subgroup (Perm (Fin 3))) (Q : Subgroup (Multiplicative (ZMod 2))), H = P.prod Q} = 12 ∧
    Nat.card {H : Subgroup S32 //
      ¬ ∃ (P : Subgroup (Perm (Fin 3))) (Q : Subgroup (Multiplicative (ZMod 2))), H = P.prod Q} = 4 := by
  obtain ⟨e, mem, -⟩ := maskIso ok32
  have nd : l32.Nodup := by decide +kernel
  have count : ∀ (P : Subgroup S32 → Prop) (q : ℕ → Bool), (∀ m, P (e m) ↔ q m.1 = true) →
      Nat.card {H // P H} = (l32.filter q).length := by
    intro P q h
    let F : {m // m ∈ l32.filter q} ≃ {H // P H} :=
      (Equiv.ofBijective (fun m : {m // m ∈ l32.filter q} =>
        (⟨e ⟨m.1, (List.mem_filter.1 m.2).1⟩, (h _).2 (List.mem_filter.1 m.2).2⟩ : {H // P H}))
        ⟨fun a b r => by
          have := e.injective (congrArg Subtype.val r)
          exact Subtype.ext (congrArg Subtype.val this :),
        fun H => by
          refine ⟨⟨(e.symm H.1).1, List.mem_filter.2 ⟨(e.symm H.1).2, (h _).1 ?_⟩⟩,
            Subtype.ext (e.apply_symm_apply _)⟩
          rw [e.apply_symm_apply]; exact H.2⟩)
    rw [← Nat.card_congr F, Nat.card_congr (Equiv.subtypeEquivRight fun m =>
      (List.mem_toFinset (l := l32.filter q) (a := m)).symm), Nat.card_eq_fintype_card,
      Fintype.card_coe, List.toFinset_card_of_nodup (nd.filter _)]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.card_congr (e.symm.trans (Equiv.subtypeEquivRight fun m =>
      (List.mem_toFinset (l := l32) (a := m)).symm)), Nat.card_eq_fintype_card, Fintype.card_coe,
      List.toFinset_card_of_nodup nd]
    rfl
  · rw [count _ (fun m => decide (Mix f32 m)) fun m => by
      rw [mix_iff ok32 e mem, decide_eq_true_iff]]
    decide +kernel
  · rw [count _ (fun m => decide (¬ Mix f32 m)) fun m => by
      rw [mix_iff ok32 e mem, decide_eq_true_iff]]
    decide +kernel

/-- x.grp.order.subgroup-lattice.04.solution -/
theorem two_products :
    (Nat.card (Subgroup C24) = 8 ∧
      ∃ E : Fin 8 ≃ Subgroup C24,
        (∀ i, E i = Subgroup.closure {(g24 i).1, (g24 i).2}) ∧
        (∀ i, Nat.card (E i) = ![1, 2, 2, 2, 4, 4, 4, 8] i) ∧
        (∀ i j, E i ⋖ E j ↔ (i, j) ∈ ([(4, 7), (5, 7), (6, 7), (2, 4), (2, 5), (1, 6), (2, 6),
          (3, 6), (0, 1), (0, 2), (0, 3)] : List (Fin 8 × Fin 8))) ∧
        (∀ i, (∃ (P : Subgroup (Multiplicative (ZMod 2))) (Q : Subgroup (Multiplicative (ZMod 4))),
          E i = P.prod Q) ↔ i ≠ 3 ∧ i ≠ 5)) ∧
    (Nat.card (Subgroup S32) = 16 ∧
      Nat.card {H : Subgroup S32 //
        ∃ (P : Subgroup (Perm (Fin 3))) (Q : Subgroup (Multiplicative (ZMod 2))),
          H = P.prod Q} = 12 ∧
      Nat.card {H : Subgroup S32 //
        ¬ ∃ (P : Subgroup (Perm (Fin 3))) (Q : Subgroup (Multiplicative (ZMod 2))),
          H = P.prod Q} = 4) :=
  ⟨part_a, part_b⟩

/-! ## Exercise 06 -/

/-- A minimal normal subgroup, that is an atom of the lattice of normal subgroups. -/
def MinNormal {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  H.Normal ∧ H ≠ ⊥ ∧ ∀ K : Subgroup G, K.Normal → K ≤ H → K = ⊥ ∨ K = H

/-- Coatoms, the order of their meet, atoms, the order of their join, minimal normal subgroups and
the order of their join. -/
def Sheet (G : Type*) [Group G] (c mc a ja k jk : ℕ) : Prop :=
  Nat.card {H : Subgroup G // IsCoatom H} = c ∧
  Nat.card (sInf {H : Subgroup G | IsCoatom H} : Subgroup G) = mc ∧
  Nat.card {H : Subgroup G // IsAtom H} = a ∧
  Nat.card (sSup {H : Subgroup G | IsAtom H} : Subgroup G) = ja ∧
  Nat.card {H : Subgroup G // MinNormal H} = k ∧
  Nat.card (sSup {H : Subgroup G | MinNormal H} : Subgroup G) = jk

def normalB (n : ℕ) (T : List (List ℕ)) (m : ℕ) : Bool :=
  (List.range n).all fun g => (elems n m).all fun i =>
    (elems n m).any fun k => mulT T g i == mulT T k g

def minB (n : ℕ) (T : List (List ℕ)) (L : List ℕ) (m : ℕ) : Bool :=
  normalB n T m && m != 1 && L.all fun t => !(normalB n T t) || t &&& m != t || t == 1 || t == m

def meetN (n : ℕ) (l : List ℕ) : ℕ :=
  ((List.range n).filter fun i => l.all fun m => m.testBit i).length

def IsJoin (L l : List ℕ) (J : ℕ) : Prop :=
  J ∈ L ∧ (∀ m ∈ l, m &&& J = m) ∧ ∀ t ∈ L, (∀ m ∈ l, m &&& t = m) → J &&& t = J

instance (L l J) : Decidable (IsJoin L l J) := by unfold IsJoin; infer_instance

lemma sheet {n : ℕ} [NeZero n] {G : Type*} [Group G] {f : Fin n → G} {T : List (List ℕ)}
    {L : List ℕ} (C : Cert f T L) (hfull : 2 ^ n - 1 ∈ L) (ja jk : ℕ)
    (hja : IsJoin L (L.filter (atomB L)) ja) (hjk : IsJoin L (L.filter (minB n T L)) jk) :
    Sheet G (L.filter (coatomB n L)).length (meetN n (L.filter (coatomB n L)))
      (L.filter (atomB L)).length (elems n ja).length
      (L.filter (minB n T L)).length (elems n jk).length := by
  classical
  obtain ⟨e, mem, le⟩ := maskIso C
  obtain ⟨-, hat, hco, -, -⟩ := counts C hfull
  obtain ⟨h1, nd, -⟩ := C.closed
  have fmem : ∀ m (i : Fin n), f i ∈ e m ↔ m.1.testBit i.val = true := fun m i => by
    rw [mem]
    exact ⟨fun ⟨j, hj, q⟩ => C.inj q ▸ hj, fun q => ⟨i, q, rfl⟩⟩
  have cardOf : ∀ (P : G → Prop) (p : ℕ → Bool), (∀ i : Fin n, P (f i) ↔ p i.val = true) →
      Nat.card {x // P x} = ((List.range n).filter p).length := by
    intro P p h
    have q : Nat.card {i : Fin n // p i.val = true} = Nat.card {x // P x} :=
      Nat.card_congr ((Equiv.ofBijective f ⟨C.inj, C.surj⟩).subtypeEquiv fun i => (h i).symm)
    rw [← q, Nat.card_eq_fintype_card, Fintype.card_subtype,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_) (fun a _ b _ q => Fin.ext q)
      (fun b hb => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [List.mem_filter, hi]
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  have eb : e ⟨1, h1⟩ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨i, rfl⟩ := C.surj x
    rw [fmem] at hx
    have : i = 0 := Fin.ext (by simpa using (bit_one _).1 hx)
    rw [this, C.one]; exact one_mem _
  have et : e ⟨_, hfull⟩ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨i, rfl⟩ := C.surj x
    rw [fmem]
    simp [Nat.testBit_two_pow_sub_one]
  have mono : ∀ a b, e a < e b ↔ a.1 &&& b.1 = a.1 ∧ a ≠ b := fun a b => by
    rw [lt_iff_le_and_ne, le, Ne, e.injective.eq_iff]
  have atom : ∀ m : {m // m ∈ L}, IsAtom (e m) ↔ atomB L m.1 = true := by
    intro m
    unfold IsAtom atomB
    rw [← eb, Ne, e.injective.eq_iff, Subtype.ext_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine and_congr Iff.rfl ⟨fun q t ht => ?_, fun q b hb => ?_⟩
    · by_cases c1 : t &&& m.1 = t
      · by_cases c2 : t = m.1
        · exact Or.inr c2
        · have := q (e ⟨t, ht⟩) ((mono ⟨t, ht⟩ m).2 ⟨c1, fun r => c2 (congrArg Subtype.val r)⟩)
          exact Or.inl (Or.inr (congrArg Subtype.val (e.injective this)))
      · exact Or.inl (Or.inl c1)
    · obtain ⟨t, rfl⟩ := e.surjective b
      have r := (mono _ _).1 hb
      rcases q t.1 t.2 with (c | c) | c
      · exact absurd r.1 c
      · exact congrArg e (Subtype.ext c)
      · exact absurd (Subtype.ext c) r.2
  have coatom : ∀ m : {m // m ∈ L}, IsCoatom (e m) ↔ coatomB n L m.1 = true := by
    intro m
    unfold IsCoatom coatomB
    rw [← et, Ne, e.injective.eq_iff, Subtype.ext_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
    refine and_congr Iff.rfl ⟨fun q t ht => ?_, fun q b hb => ?_⟩
    · by_cases c1 : m.1 &&& t = m.1
      · by_cases c2 : t = m.1
        · exact Or.inr c2
        · have := q (e ⟨t, ht⟩) ((mono m ⟨t, ht⟩).2
            ⟨c1, fun r => c2 (congrArg Subtype.val r).symm⟩)
          exact Or.inl (Or.inr (congrArg Subtype.val (e.injective this)))
      · exact Or.inl (Or.inl c1)
    · obtain ⟨t, rfl⟩ := e.surjective b
      have r := (mono _ _).1 hb
      rcases q t.1 t.2 with (c | c) | c
      · exact absurd r.1 c
      · exact congrArg e (Subtype.ext c)
      · exact absurd (Subtype.ext c.symm) r.2
  have mulv : ∀ i j k l : Fin n, mulT T i.val j.val = mulT T k.val l.val ↔ f i * f j = f k * f l := by
    intro i j k l
    obtain ⟨a, ha, ea⟩ := C.mul i j
    obtain ⟨b, hb, eb'⟩ := C.mul k l
    rw [ha, hb, ← ea, ← eb', C.inj.eq_iff, Fin.val_inj]
  have normal : ∀ m : {m // m ∈ L}, (e m).Normal ↔ normalB n T m.1 = true := by
    intro m
    unfold normalB
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq, List.mem_range, mem_elems]
    constructor
    · intro h g hg i hi
      have c := h.conj_mem _ ((fmem m ⟨i, hi.1⟩).2 hi.2) (f ⟨g, hg⟩)
      obtain ⟨k, hk, q⟩ := (mem _ _).1 c
      refine ⟨k.val, ⟨k.2, hk⟩, (mulv ⟨g, hg⟩ ⟨i, hi.1⟩ k ⟨g, hg⟩).2 ?_⟩
      rw [q, inv_mul_cancel_right]
    · intro h
      refine ⟨fun x hx y => ?_⟩
      obtain ⟨i, rfl⟩ := C.surj x
      obtain ⟨g, rfl⟩ := C.surj y
      rw [fmem] at hx
      obtain ⟨k, hk, q⟩ := h g.val g.2 i.val ⟨i.2, hx⟩
      rw [(mulv g i ⟨k, hk.1⟩ g).1 q, mul_inv_cancel_right, fmem]
      exact hk.2
  have minimal : ∀ m : {m // m ∈ L}, MinNormal (e m) ↔ minB n T L m.1 = true := by
    intro m
    unfold MinNormal minB
    rw [normal, ← eb, Ne, e.injective.eq_iff, Subtype.ext_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      Bool.not_eq_true', and_assoc]
    refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun q t ht => ?_, fun q K hK hle => ?_⟩)
    · by_cases c0 : normalB n T t = true
      · by_cases c1 : t &&& m.1 = t
        · rcases q (e ⟨t, ht⟩) ((normal _).2 c0) ((le _ _).2 c1) with r | r
          · exact Or.inl (Or.inr (congrArg Subtype.val (e.injective r)))
          · exact Or.inr (congrArg Subtype.val (e.injective r))
        · exact Or.inl (Or.inl (Or.inr c1))
      · exact Or.inl (Or.inl (Or.inl (Bool.not_eq_true _ ▸ c0)))
    · obtain ⟨t, rfl⟩ := e.surjective K
      rw [normal] at hK
      rw [le] at hle
      rcases q t.1 t.2 with ((c | c) | c) | c
      · rw [hK] at c; exact absurd c (by decide)
      · exact absurd hle c
      · exact Or.inl (congrArg e (Subtype.ext c))
      · exact Or.inr (congrArg e (Subtype.ext c))
  have join : ∀ (P : Subgroup G → Prop) (Q : ℕ → Bool), (∀ m, P (e m) ↔ Q m.1 = true) →
      ∀ J, IsJoin L (L.filter Q) J → Nat.card (sSup {H | P H} : Subgroup G) = (elems n J).length := by
    intro P Q h J ⟨hJ, up, least⟩
    have s : sSup {H | P H} = e ⟨J, hJ⟩ := by
      apply le_antisymm
      · refine sSup_le fun H hH => ?_
        obtain ⟨t, rfl⟩ := e.surjective H
        exact (le _ _).2 (up _ (List.mem_filter.2 ⟨t.2, (h _).1 hH⟩))
      · obtain ⟨t, ht⟩ := e.surjective (sSup {H | P H})
        rw [← ht, le]
        refine least _ t.2 fun m hm => ?_
        rw [List.mem_filter] at hm
        have : e ⟨m, hm.1⟩ ≤ e t := ht ▸ le_sSup ((h _).2 hm.2)
        exact (le _ _).1 this
    rw [s]
    exact cardOf (· ∈ e ⟨J, hJ⟩) _ (fun i => fmem _ i)
  have meet : Nat.card (sInf {H : Subgroup G | IsCoatom H} : Subgroup G) =
      meetN n (L.filter (coatomB n L)) := by
    refine cardOf (· ∈ sInf {H : Subgroup G | IsCoatom H}) _ (fun i => ?_)
    rw [mem_sInf]
    simp only [List.all_eq_true, List.mem_filter]
    constructor
    · intro q m hm
      exact (fmem ⟨m, hm.1⟩ i).1 (q _ ((coatom _).2 hm.2))
    · intro q H hH
      obtain ⟨t, rfl⟩ := e.surjective H
      exact (fmem t i).2 (q _ ⟨t.2, (coatom _).1 hH⟩)
  have minCount : Nat.card {H : Subgroup G // MinNormal H} = (L.filter (minB n T L)).length := by
    let F : {m // m ∈ L.filter (minB n T L)} ≃ {H : Subgroup G // MinNormal H} :=
      (Equiv.ofBijective (fun m : {m // m ∈ L.filter (minB n T L)} =>
        (⟨e ⟨m.1, (List.mem_filter.1 m.2).1⟩, (minimal _).2 (List.mem_filter.1 m.2).2⟩ :
          {H : Subgroup G // MinNormal H}))
        ⟨fun a b r => by
          have := e.injective (congrArg Subtype.val r)
          exact Subtype.ext (congrArg Subtype.val this :),
        fun H => by
          refine ⟨⟨(e.symm H.1).1, List.mem_filter.2 ⟨(e.symm H.1).2, (minimal _).1 ?_⟩⟩,
            Subtype.ext (e.apply_symm_apply _)⟩
          rw [e.apply_symm_apply]; exact H.2⟩)
    rw [← Nat.card_congr F, Nat.card_congr (Equiv.subtypeEquivRight fun m =>
      (List.mem_toFinset (l := L.filter (minB n T L)) (a := m)).symm), Nat.card_eq_fintype_card,
      Fintype.card_coe, List.toFinset_card_of_nodup (nd.filter _)]
  exact ⟨hco, meet, hat, join _ _ atom _ hja, minCount, join _ _ minimal _ hjk⟩

/-- Atoms of the lattice of subgroups are the subgroups of prime order. -/
lemma atom_iff_prime {G : Type*} [Group G] (H : Subgroup G) : IsAtom H ↔ (Nat.card H).Prime := by
  constructor
  · intro h
    obtain ⟨x, hx, x1⟩ := (bot_or_exists_ne_one H).resolve_left h.1
    have eq : ∀ y ∈ H, y ≠ 1 → zpowers y = H := by
      intro y hy y1
      rcases h.le_iff.1 (zpowers_le.2 hy) with q | q
      · exact absurd (zpowers_eq_bot.1 q) y1
      · exact q
    have fin : IsOfFinOrder x := by
      by_contra inf
      have inj := (injective_zpow_iff_not_isOfFinOrder.2 inf)
      have x2 : x ^ (2 : ℤ) ≠ 1 := fun q => by
        have := inj (q.trans (zpow_zero x).symm)
        omega
      have := eq _ (H.zpow_mem hx 2) x2
      rw [← this, mem_zpowers_iff] at hx
      obtain ⟨k, hk⟩ := hx
      rw [← zpow_mul] at hk
      have := inj (hk.trans (zpow_one x).symm)
      omega
    have n1 : orderOf x ≠ 1 := fun q => x1 (orderOf_eq_one_iff.1 q)
    have p := Nat.minFac_prime n1
    have pos := fin.orderOf_pos
    have d := Nat.minFac_dvd (orderOf x)
    have o : orderOf (x ^ (orderOf x / (orderOf x).minFac)) = (orderOf x).minFac :=
      orderOf_pow_orderOf_div pos.ne' d
    have := eq _ (H.pow_mem hx _) (fun q => by
      rw [q, orderOf_one] at o
      exact p.ne_one o.symm)
    rw [← this, Nat.card_zpowers, o]
    exact p
  · intro p
    have : Finite H := Nat.finite_of_card_ne_zero p.ne_zero
    refine ⟨fun q => ?_, fun K hK => ?_⟩
    · rw [q, card_bot] at p
      exact Nat.not_prime_one p
    · rcases p.eq_one_or_self_of_dvd _ (card_dvd_of_le hK.le) with q | q
      · exact card_eq_one.1 q
      · exact absurd (eq_of_le_of_card_ge hK.le q.ge) hK.ne

def fS3 : Fin 6 → Perm (Fin 3) := p3

def tS3 : List (List ℕ) := [[0, 1, 2, 3, 4, 5], [1, 2, 0, 5, 3, 4], [2, 0, 1, 4, 5, 3], [3, 4, 5, 0, 1, 2], [4, 5, 3, 2, 0, 1], [5, 3, 4, 1, 2, 0]]

def lS3 : List ℕ := [1, 7, 9, 17, 33, 63]

lemma okS3 : Cert fS3 tS3 lS3 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fA4 : Fin 12 → A4 :=
  ![1,
    ⟨swap 1 2 * swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 1 2 * swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 1 * swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 1 * swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 1 * swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 1 * swap 0 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 2 * swap 2 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 2 * swap 1 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 1 * swap 0 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 2 * swap 0 3, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨swap 0 3 * swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩]

def tA4 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 0, 6, 8, 7, 9, 11, 10, 3, 4, 5], [2, 0, 1, 9, 10, 11, 3, 5, 4, 6, 8, 7], [3, 5, 4, 0, 2, 1, 10, 9, 11, 7, 6, 8], [4, 3, 5, 7, 6, 8, 0, 1, 2, 10, 11, 9], [5, 4, 3, 10, 11, 9, 7, 8, 6, 0, 2, 1], [6, 7, 8, 1, 0, 2, 4, 3, 5, 11, 9, 10], [7, 8, 6, 4, 5, 3, 11, 10, 9, 1, 0, 2], [8, 6, 7, 11, 9, 10, 1, 2, 0, 4, 5, 3], [9, 11, 10, 2, 1, 0, 8, 6, 7, 5, 3, 4], [10, 9, 11, 5, 3, 4, 2, 0, 1, 8, 7, 6], [11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]]

def lA4 : List ℕ := [1, 7, 9, 81, 257, 545, 1153, 2049, 2313, 4095]

lemma okA4 : Cert fA4 tA4 lA4 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC12 : Fin 12 → Cy 12 := fun i => Multiplicative.ofAdd (i.val : ZMod 12)

def tC12 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1], [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2], [4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4], [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

def lC12 : List ℕ := [1, 65, 273, 585, 1365, 4095]

lemma okC12 : Cert fC12 tC12 lC12 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

lemma sheetS3 : Sheet (Perm (Fin 3)) 4 1 4 6 1 3 := by
  have h := sheet okS3 (by decide +kernel) 63 7 (by decide +kernel) (by decide +kernel)
  have q : (lS3.filter (coatomB 6 lS3)).length = 4 ∧ meetN 6 (lS3.filter (coatomB 6 lS3)) = 1 ∧
      (lS3.filter (atomB lS3)).length = 4 ∧ (elems 6 63).length = 6 ∧
      (lS3.filter (minB 6 tS3 lS3)).length = 1 ∧ (elems 6 7).length = 3 := by decide +kernel
  rwa [q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2] at h

lemma sheetD4 : Sheet (DihedralGroup 4) 3 2 5 8 1 2 := by
  have h := sheet okD4 (by decide +kernel) 255 5 (by decide +kernel) (by decide +kernel)
  have q : (lD4.filter (coatomB 8 lD4)).length = 3 ∧ meetN 8 (lD4.filter (coatomB 8 lD4)) = 2 ∧
      (lD4.filter (atomB lD4)).length = 5 ∧ (elems 8 255).length = 8 ∧
      (lD4.filter (minB 8 tD4 lD4)).length = 1 ∧ (elems 8 5).length = 2 := by decide +kernel
  rwa [q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2] at h

lemma sheetQ8 : Sheet (QuaternionGroup 2) 3 2 1 2 1 2 := by
  have h := sheet okQ2 (by decide +kernel) 5 5 (by decide +kernel) (by decide +kernel)
  have q : (lQ2.filter (coatomB 8 lQ2)).length = 3 ∧ meetN 8 (lQ2.filter (coatomB 8 lQ2)) = 2 ∧
      (lQ2.filter (atomB lQ2)).length = 1 ∧ (elems 8 5).length = 2 ∧
      (lQ2.filter (minB 8 tQ2 lQ2)).length = 1 := by decide +kernel
  rwa [q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2] at h

lemma sheetA4 : Sheet A4 5 1 7 12 1 4 := by
  have h := sheet okA4 (by decide +kernel) 4095 2313 (by decide +kernel) (by decide +kernel)
  have q : (lA4.filter (coatomB 12 lA4)).length = 5 ∧ meetN 12 (lA4.filter (coatomB 12 lA4)) = 1 ∧
      (lA4.filter (atomB lA4)).length = 7 ∧ (elems 12 4095).length = 12 ∧
      (lA4.filter (minB 12 tA4 lA4)).length = 1 ∧ (elems 12 2313).length = 4 := by decide +kernel
  rwa [q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2] at h

lemma sheetC12 : Sheet (Cy 12) 2 2 2 6 2 6 := by
  have h := sheet okC12 (by decide +kernel) 1365 1365 (by decide +kernel) (by decide +kernel)
  have q : (lC12.filter (coatomB 12 lC12)).length = 2 ∧
      meetN 12 (lC12.filter (coatomB 12 lC12)) = 2 ∧
      (lC12.filter (atomB lC12)).length = 2 ∧ (elems 12 1365).length = 6 ∧
      (lC12.filter (minB 12 tC12 lC12)).length = 2 := by decide +kernel
  rwa [q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2] at h

section S4

open Arche.Lessons.Sol.L2.B12 Arche.Lessons.CertFour.PermSmall

def pset (g : Perm (Fin 4)) : Finset (Perm (Fin 4)) := {1, g, g * g}

lemma sheetS4 : Sheet (Perm (Fin 4)) 8 1 13 24 1 4 := by
  classical
  have c24 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show Nat.card {M : Subgroup S4 | IsCoatom M} = 8
    rw [coatoms_S4, Nat.card_range_of_injective maxS4_injective, Nat.card_eq_fintype_card]
    rfl
  · have : sInf {H : Subgroup (Perm (Fin 4)) | IsCoatom H} = ⊥ := by
      rw [eq_bot_iff]
      intro g hg
      rw [mem_bot]
      refine Equiv.ext fun x => ?_
      have c : IsCoatom (Stab x) := by
        have : Stab x ∈ Set.range maxS4 := ⟨.inr (.inl x), rfl⟩
        rwa [← coatoms_S4] at this
      exact mem_sInf.1 hg _ c
    rw [this, card_bot]
  · let S : Finset (Finset (Perm (Fin 4))) :=
      (Finset.univ.filter fun g : Perm (Fin 4) => g ≠ 1 ∧ (g * g = 1 ∨ g * g * g = 1)).image pset
    have sc : S.card = 13 := by decide +kernel
    have zp : ∀ g : Perm (Fin 4), g * g = 1 ∨ g * g * g = 1 → ∀ x, x ∈ zpowers g ↔ x ∈ pset g := by
      intro g hg
      have h : ∀ g : Perm (Fin 4), g * g = 1 ∨ g * g * g = 1 →
          (1 : Perm (Fin 4)) ∈ pset g ∧ (∀ a ∈ pset g, ∀ b ∈ pset g, a * b ∈ pset g) ∧
            g ∈ pset g ∧ ∀ x ∈ pset g, x = 1 ∨ x = g ∨ x = g * g := by decide +kernel
      obtain ⟨a, b, c, d⟩ := h g hg
      exact cyc g _ a b c d
    have prime : ∀ g : Perm (Fin 4), g ≠ 1 → g * g = 1 ∨ g * g * g = 1 →
        (Nat.card (zpowers g)).Prime := by
      intro g g1 h
      rw [Nat.card_zpowers]
      rcases h with h | h
      · rw [orderOf_eq_prime (p := 2) (by rw [pow_two]; exact h) g1]; exact Nat.prime_two
      · rw [orderOf_eq_prime (p := 3) (by rw [pow_succ, pow_two]; exact h) g1]; exact Nat.prime_three
    have shape : ∀ H : Subgroup (Perm (Fin 4)), IsAtom H →
        ∃ g : Perm (Fin 4), g ≠ 1 ∧ (g * g = 1 ∨ g * g * g = 1) ∧ H = zpowers g := by
      intro H hH
      have p := (atom_iff_prime H).1 hH
      obtain ⟨x, hx, x1⟩ := (bot_or_exists_ne_one H).resolve_left hH.1
      have eq : zpowers x = H := by
        rcases hH.le_iff.1 (zpowers_le.2 hx) with q | q
        · exact absurd (zpowers_eq_bot.1 q) x1
        · exact q
      rw [← eq, Nat.card_zpowers] at p
      have d : orderOf x ∣ 24 := c24 ▸ orderOf_dvd_natCard x
      have o : orderOf x = 2 ∨ orderOf x = 3 := by
        have : orderOf x ∣ 2 ^ 3 * 3 := d
        rcases (Nat.Prime.dvd_mul p).1 this with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq p Nat.prime_two).1 (p.dvd_of_dvd_pow h))
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq p Nat.prime_three).1 h)
      refine ⟨x, x1, ?_, eq.symm⟩
      rcases o with o | o
      · left
        have := pow_orderOf_eq_one x
        rwa [o, pow_two] at this
      · right
        have := pow_orderOf_eq_one x
        rwa [o, pow_succ, pow_two] at this
    let F : {H : Subgroup (Perm (Fin 4)) // IsAtom H} → S := fun H =>
      ⟨Finset.univ.filter (· ∈ H.1), by
        obtain ⟨g, g1, hg, q⟩ := shape H.1 H.2
        refine Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, g1, hg⟩, ?_⟩
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [q, zp g hg]⟩
    have Fb : Function.Bijective F := by
      constructor
      · intro a b h
        apply Subtype.ext
        ext x
        have := Finset.ext_iff.1 (congrArg Subtype.val h) x
        simpa [F] using this
      · rintro ⟨s, hs⟩
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
        rw [Finset.mem_filter] at hg
        refine ⟨⟨zpowers g, (atom_iff_prime _).2 (prime g hg.2.1 hg.2.2)⟩, Subtype.ext ?_⟩
        ext x
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
        exact zp g hg.2.2 x
    rw [Nat.card_eq_of_bijective F Fb, Nat.card_eq_fintype_card, Fintype.card_coe, sc]
  · have : sSup {H : Subgroup (Perm (Fin 4)) | IsAtom H} = ⊤ := by
      rw [eq_top_iff, ← Equiv.Perm.closure_isSwap, closure_le]
      intro g hg
      have o : orderOf g = 2 := hg.orderOf
      have a : IsAtom (zpowers g) := by
        rw [atom_iff_prime, Nat.card_zpowers, o]; exact Nat.prime_two
      exact (le_sSup (s := {H : Subgroup (Perm (Fin 4)) | IsAtom H}) a) (mem_zpowers g)
    rw [this, card_top, c24]
  · have ch := NormalS4.chainS
    have nV : (Shared.V).Normal := (NormalS4.byClassSizes.1 _).2 (Or.inr (Or.inl rfl))
    have only : ∀ H : Subgroup (Perm (Fin 4)), MinNormal H ↔ H = Shared.V := by
      intro H
      constructor
      · rintro ⟨hn, h0, hm⟩
        have low : ∀ K : Subgroup (Perm (Fin 4)), Shared.V ≤ K → H = K → H = Shared.V := by
          intro K le q
          rcases hm _ nV (q ▸ le) with r | r
          · exact absurd r ch.1.ne'
          · exact r.symm
        rcases NormalS4.sumsS H hn with h | h | h | h
        · exact absurd h h0
        · exact h
        · exact low _ ch.2.1.le h
        · exact low _ le_top h
      · rintro rfl
        refine ⟨nV, ch.1.ne', fun K hK le => ?_⟩
        rcases NormalS4.sumsS K hK with h | h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h ▸ le) ch.2.1.not_ge
        · exact absurd (h ▸ le) (ch.2.1.trans ch.2.2).not_ge
    have set : {H : Subgroup (Perm (Fin 4)) | MinNormal H} = {Shared.V} := by
      ext H; exact only H
    refine ⟨?_, ?_⟩
    · rw [Nat.card_congr (Equiv.subtypeEquivRight only), Nat.card_unique]
    · rw [set, sSup_singleton, Shared.card_V]

end S4

/-- x.grp.order.subgroup-lattice.06.solution -/
theorem coatoms_atoms_minimal_normals :
    (∀ (G : Type u) [Group G] (H : Subgroup G), IsAtom H ↔ (Nat.card H).Prime) ∧
    Sheet (Perm (Fin 3)) 4 1 4 6 1 3 ∧
    Sheet (DihedralGroup 4) 3 2 5 8 1 2 ∧
    Sheet (QuaternionGroup 2) 3 2 1 2 1 2 ∧
    Sheet (alternatingGroup (Fin 4)) 5 1 7 12 1 4 ∧
    Sheet (Perm (Fin 4)) 8 1 13 24 1 4 ∧
    Sheet (Multiplicative (ZMod 12)) 2 2 2 6 2 6 :=
  ⟨fun _ _ H => atom_iff_prime H, sheetS3, sheetD4, sheetQ8, sheetA4, sheetS4, sheetC12⟩

/-! ## Exercise 07 -/

def Commutes {G : Type*} [Group G] (H : Subgroup G) : Prop := ∀ x ∈ H, ∀ y ∈ H, x * y = y * x

lemma two_elems {G : Type*} [Group G] [Finite G] [DecidableEq G] (g : G) (e : g * g = 1) :
    ∀ x, x ∈ zpowers g ↔ x ∈ ({1, g} : Finset G) :=
  cyc g {1, g} (by simp) (by
    intro a ha b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [e]) (by simp) (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    exact hx.imp id Or.inl)

lemma comm_two {G : Type*} [Group G] [Finite G] [DecidableEq G] (g : G) (e : g * g = 1) :
    Commutes (zpowers g) := by
  intro x hx y hy
  rw [two_elems g e] at hx hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp

lemma card_two {G : Type*} [Group G] [Finite G] [DecidableEq G] (g : G) (e : g * g = 1)
    (n : g ≠ 1) : Nat.card (zpowers g) = 2 := by
  rw [cardOfFin (two_elems g e), Finset.card_pair n.symm]

lemma s3_join : zpowers (swap 0 1 : Perm (Fin 3)) ⊔ zpowers (swap 0 2) = ⊤ := by
  apply joinTop (two_elems _ (by decide)) (two_elems _ (by decide))
  decide +kernel

lemma abelian_false : ∃ H K : Subgroup (Perm (Fin 3)), Commutes H ∧ Commutes K ∧ H ⊔ K = ⊤ ∧
    ¬ Commutes (H ⊔ K) := by
  refine ⟨_, _, comm_two (swap 0 1) (by decide), comm_two (swap 0 2) (by decide), s3_join, ?_⟩
  rw [s3_join]
  intro h
  have := h (swap 0 1) (mem_top _) (swap 0 2) (mem_top _)
  exact absurd this (by decide)

lemma cyclic_false : ∃ H K : Subgroup V4, IsCyclic H ∧ IsCyclic K ∧ H ⊔ K = ⊤ ∧
    ¬ IsCyclic (H ⊔ K : Subgroup V4) := by
  have j : zpowers (v 1 0) ⊔ zpowers (v 0 1) = ⊤ := by
    apply joinTop (two_elems _ (by decide)) (two_elems _ (by decide))
    decide +kernel
  refine ⟨_, _, isCyclic_zpowers (v 1 0), isCyclic_zpowers (v 0 1), j, ?_⟩
  rw [j]
  intro h
  have : IsCyclic V4 := isCyclic_of_surjective (⊤ : Subgroup V4).subtype
    (fun x => ⟨⟨x, mem_top _⟩, rfl⟩)
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := V4)
  have c : Nat.card V4 = 4 := by rw [Nat.card_eq_fintype_card]; rfl
  have sq : ∀ g : V4, g ^ 2 = 1 := by decide
  have d : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one (sq g)
  rw [hg, c] at d
  omega

lemma finite_false : ∃ H K : Subgroup (DihedralGroup 0), Finite H ∧ Finite K ∧
    ¬ Finite (H ⊔ K : Subgroup (DihedralGroup 0)) := by
  have fin : ∀ i : ZMod 0, Finite (zpowers (DihedralGroup.sr i)) := by
    intro i
    apply Nat.finite_of_card_ne_zero
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]; decide
  refine ⟨_, _, fin 0, fin 1, fun h => ?_⟩
  have m : DihedralGroup.r 1 ∈ zpowers (DihedralGroup.sr (0 : ZMod 0)) ⊔
      zpowers (DihedralGroup.sr 1) := by
    have q : (DihedralGroup.r 1 : DihedralGroup 0) =
        DihedralGroup.sr 0 * DihedralGroup.sr 1 := by
      rw [DihedralGroup.sr_mul_sr, sub_zero]
    rw [q]
    exact mul_mem (le_sup_left (a := zpowers (DihedralGroup.sr (0 : ZMod 0)))
        (b := zpowers (DihedralGroup.sr 1)) (mem_zpowers _))
      (le_sup_right (a := zpowers (DihedralGroup.sr (0 : ZMod 0)))
        (b := zpowers (DihedralGroup.sr 1)) (mem_zpowers _))
  have o := isOfFinOrder_of_finite (⟨_, m⟩ : (zpowers (DihedralGroup.sr (0 : ZMod 0)) ⊔
      zpowers (DihedralGroup.sr 1) : Subgroup (DihedralGroup 0)))
  rw [← orderOf_pos_iff, Subgroup.orderOf_mk, DihedralGroup.orderOf_r_one] at o
  exact lt_irrefl 0 o

lemma prime_power_false (p : ℕ) (hp : p.Prime) :
    ∃ H K : Subgroup (Perm (Fin (p + 1))), Nat.card H = p ∧ Nat.card K = p ∧
      ¬ ∃ n, Nat.card (H ⊔ K : Subgroup (Perm (Fin (p + 1)))) = p ^ n := by
  have p2 := hp.two_le
  let k : Fin (p + 1) := ⟨p - 1, by omega⟩
  let c : Perm (Fin (p + 1)) := Fin.cycleRange k
  let r : Perm (Fin (p + 1)) := finRotate (p + 1)
  let d := r * c * r⁻¹
  have k0 : k ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [k] at this
    omega
  have oc : orderOf c = p := by
    rw [← Equiv.Perm.lcm_cycleType, Fin.cycleType_cycleRange k0, Multiset.lcm_singleton,
      normalize_eq]
    show p - 1 + 1 = p
    omega
  have od : orderOf d = p := by
    have : d = MulAut.conj r c := rfl
    rw [this, MulEquiv.orderOf_eq, oc]
  let last : Fin (p + 1) := Fin.last p
  have cl : c last = last := by
    apply Fin.cycleRange_of_gt
    show p - 1 < p
    omega
  have dl : d last ≠ last := by
    have a : r⁻¹ last = k := by
      apply r.injective
      show r (r.symm last) = r k
      rw [r.apply_symm_apply]
      apply Fin.ext
      show p = (finRotate (p + 1) k).val
      rw [finRotate_apply, Fin.val_add_one_of_lt]
      · show p = p - 1 + 1
        omega
      · show p - 1 < p
        omega
    have b : c k = 0 := Fin.cycleRange_self k
    have e : d last = r 0 := by
      show r (c (r⁻¹ last)) = r 0
      rw [a, b]
    rw [e]
    intro h
    have := congrArg Fin.val h
    have z : (r 0).val = 1 := by
      show (finRotate (p + 1) 0).val = 1
      rw [finRotate_apply, zero_add]
      exact Fin.val_one' (p + 1) ▸ Nat.one_mod_eq_one.2 (by omega)
    rw [z] at this
    simp [last] at this
    omega
  have cH : Nat.card (zpowers c) = p := by rw [Nat.card_zpowers, oc]
  refine ⟨zpowers c, zpowers d, cH, by rw [Nat.card_zpowers, od], ?_⟩
  rintro ⟨n, hn⟩
  have ne : d ∉ zpowers c := by
    intro h
    have : zpowers c ≤ MulAction.stabilizer (Perm (Fin (p + 1))) last := zpowers_le.2 cl
    exact dl (this h)
  have lt : zpowers c < zpowers c ⊔ zpowers d :=
    lt_of_le_of_ne le_sup_left fun h => ne (h ▸ le_sup_right (a := zpowers c) (mem_zpowers d))
  have dv : p ∣ p ^ n := by
    rw [← hn]
    exact (dvd_of_eq cH.symm).trans (card_dvd_of_le lt.le)
  rcases n with _ | _ | n
  · rw [pow_zero] at dv
    exact hp.not_dvd_one dv
  · rw [zero_add, pow_one] at hn
    exact lt.ne (eq_of_le_of_card_ge lt.le (by rw [hn, cH]))
  · have sq : p * p ∣ (p + 1).factorial := by
      have a : p ^ (n + 2) ∣ Nat.card (Perm (Fin (p + 1))) := hn ▸ card_subgroup_dvd_card _
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at a
      exact (dvd_trans ⟨p ^ n, by ring⟩ a)
    have f : (p + 1).factorial = p * ((p + 1) * (p - 1).factorial) := by
      rw [Nat.factorial_succ, ← Nat.mul_factorial_pred hp.ne_zero]; ring
    rw [f] at sq
    have g := Nat.dvd_of_mul_dvd_mul_left hp.pos sq
    rcases hp.dvd_mul.1 g with h | h
    · have := Nat.dvd_sub h (dvd_refl p)
      rw [Nat.add_sub_cancel_left] at this
      exact hp.not_dvd_one this
    · have := (hp.dvd_factorial).1 h
      omega

def K1 : Subgroup (DihedralGroup 4) := Subgroup.closure {.r 2, .sr 0}

def sK : Finset (DihedralGroup 4) := {1, .r 2, .sr 0, .sr 2}

lemma hK1 : ∀ x, x ∈ K1 ↔ x ∈ sK := by
  intro x
  constructor
  · intro hx
    have : K1 ≤ ofFin sK (by decide) (by decide) := (closure_le _).2 (by
      rintro y (rfl | rfl)
      · show (DihedralGroup.r 2 : DihedralGroup 4) ∈ sK; decide
      · show (DihedralGroup.sr 0 : DihedralGroup 4) ∈ sK; decide)
    exact this hx
  · intro hx
    have a : (DihedralGroup.r 2 : DihedralGroup 4) ∈ K1 := subset_closure (Set.mem_insert _ _)
    have b : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ K1 :=
      subset_closure (Set.mem_insert_of_mem _ rfl)
    have h : ∀ x ∈ sK, x = 1 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 0 * .r 2 := by decide
    rcases h x hx with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact a
    · exact b
    · exact mul_mem b a

def sR : Finset (DihedralGroup 4) := {.r 0, .r 1, .r 2, .r 3}

lemma hR : ∀ x, x ∈ zpowers (DihedralGroup.r 1 : DihedralGroup 4) ↔ x ∈ sR := by
  intro x
  constructor
  · intro hx
    have : zpowers (DihedralGroup.r 1 : DihedralGroup 4) ≤ ofFin sR (by decide) (by decide) :=
      zpowers_le.2 (by show (DihedralGroup.r 1 : DihedralGroup 4) ∈ sR; decide)
    exact this hx
  · intro hx
    have h : ∀ x ∈ sR, ∃ k : Fin 4, x = (DihedralGroup.r 1 : DihedralGroup 4) ^ k.val := by
      decide
    obtain ⟨k, rfl⟩ := h x hx
    exact npow_mem_zpowers _ _

lemma abelian_normal_false : ∃ H K : Subgroup (DihedralGroup 4), Commutes H ∧ Commutes K ∧
    H.Normal ∧ K.Normal ∧ H ⊔ K = ⊤ ∧ ¬ Commutes (H ⊔ K) := by
  have j : zpowers (DihedralGroup.r 1 : DihedralGroup 4) ⊔ K1 = ⊤ := by
    apply joinTop hR hK1
    decide +kernel
  refine ⟨_, _, ?_, ?_, ⟨fun x hx g => ?_⟩, ⟨fun x hx g => ?_⟩, j, ?_⟩
  · intro x hx y hy
    rw [hR] at hx hy
    have h : ∀ x ∈ sR, ∀ y ∈ sR, x * y = y * x := by decide
    exact h x hx y hy
  · intro x hx y hy
    rw [hK1] at hx hy
    have h : ∀ x ∈ sK, ∀ y ∈ sK, x * y = y * x := by decide
    exact h x hx y hy
  · rw [hR] at hx ⊢
    have h : ∀ x ∈ sR, ∀ g : DihedralGroup 4, g * x * g⁻¹ ∈ sR := by decide +kernel
    exact h x hx g
  · rw [hK1] at hx ⊢
    have h : ∀ x ∈ sK, ∀ g : DihedralGroup 4, g * x * g⁻¹ ∈ sK := by decide +kernel
    exact h x hx g
  · rw [j]
    intro h
    have := h (.r 1) (mem_top _) (.sr 0) (mem_top _)
    exact absurd this (by decide)

/-- x.grp.order.subgroup-lattice.07.solution -/
theorem joins_and_properties :
    (∃ H K : Subgroup (Perm (Fin 3)), Commutes H ∧ Commutes K ∧ ¬ Commutes (H ⊔ K)) ∧
    (∃ H K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), IsCyclic H ∧ IsCyclic K ∧
      ¬ IsCyclic (H ⊔ K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)))) ∧
    (∃ H K : Subgroup (DihedralGroup 0), Finite H ∧ Finite K ∧
      ¬ Finite (H ⊔ K : Subgroup (DihedralGroup 0))) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H.Normal → K.Normal → (H ⊔ K).Normal) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H.Normal → K.Normal → Finite H → Finite K →
      (H ⊔ K).Normal ∧ Finite (H ⊔ K : Subgroup G) ∧
      Nat.card (H ⊔ K : Subgroup G) ≤ Nat.card H * Nat.card K) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H.FiniteIndex → K.FiniteIndex →
      (H ⊔ K).FiniteIndex) ∧
    (∀ p : ℕ, p.Prime → ∃ H K : Subgroup (Perm (Fin (p + 1))),
      Nat.card H = p ∧ Nat.card K = p ∧
      ¬ ∃ n, Nat.card (H ⊔ K : Subgroup (Perm (Fin (p + 1)))) = p ^ n) ∧
    (∀ (G : Type u) [Group G] (H K : Subgroup G), H ≤ center G → K ≤ center G →
      H ⊔ K ≤ center G) ∧
    (∃ H K : Subgroup (DihedralGroup 4), Commutes H ∧ Commutes K ∧ H.Normal ∧ K.Normal ∧
      ¬ Commutes (H ⊔ K)) := by
  refine ⟨?_, ?_, finite_false, ?_, ?_, ?_, prime_power_false, ?_, ?_⟩
  · obtain ⟨H, K, a, b, _, c⟩ := abelian_false; exact ⟨H, K, a, b, c⟩
  · obtain ⟨H, K, a, b, _, c⟩ := cyclic_false; exact ⟨H, K, a, b, c⟩
  · intro G _ H K h k
    infer_instance
  · intro G _ H K h k fh fk
    have q : ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := mul_normal H K
    have a : (H : Set G).Finite := Set.toFinite (H : Set G)
    have b : (K : Set G).Finite := Set.toFinite (K : Set G)
    have f : ((H ⊔ K : Subgroup G) : Set G).Finite := q ▸ a.mul b
    refine ⟨inferInstance, f.to_subtype, ?_⟩
    have c := Set.natCard_mul_le (s := (H : Set G)) (t := (K : Set G))
    rw [← q] at c
    exact c
  · intro G _ H K h _
    exact finiteIndex_of_le (le_sup_left : H ≤ H ⊔ K)
  · intro G _ H K h k
    exact sup_le h k
  · obtain ⟨H, K, a, b, c, d, _, e⟩ := abelian_normal_false; exact ⟨H, K, a, b, c, d, e⟩

/-! ## Exercise 08

The lines A, B, C, D, E, H are numbered 0 to 5. -/

def acceptedOrders : List (List (Fin 6)) :=
  [[0, 1, 2, 3, 4, 5], [0, 2, 1, 3, 4, 5], [0, 2, 3, 1, 4, 5], [0, 2, 3, 4, 1, 5],
    [2, 0, 1, 3, 4, 5], [2, 0, 3, 1, 4, 5], [2, 0, 3, 4, 1, 5]]

/-- x.grp.order.subgroup-lattice.08.solution -/
theorem proof_lines :
    (∀ (G : Type u) [Group G] (I : Type v) (N : I → Subgroup G), (∀ i, (N i).Normal) →
      (⨅ i, N i).Normal ∧ (⨆ i, N i).Normal ∧
      (⨆ i, N i) = Subgroup.closure (⋃ i, (N i : Set G))) ∧
    (∀ (G : Type u) [Group G] (M N : Subgroup G), M.Normal → N.Normal →
      ((M ⊔ N : Subgroup G) : Set G) = (M : Set G) * (N : Set G) ∧ (M ⊔ N).Normal) ∧
    (∀ (G : Type u) [Group G] (I : Type v) (s : Finset I) (N : I → Subgroup G),
      (∀ i, (N i).Normal) → (s.sup N).Normal) ∧
    (∃ M N : Subgroup (Multiplicative (ZMod 2 × ZMod 2)), M.Normal ∧ N.Normal ∧
      ¬ ∃ U : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
        (U : Set (Multiplicative (ZMod 2 × ZMod 2))) = (M : Set _) ∪ (N : Set _)) ∧
    (acceptedOrders.length = 7 ∧ acceptedOrders.Nodup ∧
      (∀ l ∈ acceptedOrders, l.Perm [0, 1, 2, 3, 4, 5]) ∧
      ∀ σ : Equiv.Perm (Fin 6),
        (σ.symm 0 < σ.symm 1 ∧ σ.symm 0 < σ.symm 3 ∧ σ.symm 2 < σ.symm 3 ∧
          σ.symm 3 < σ.symm 4 ∧ σ.symm 5 = 5) ↔ List.ofFn σ ∈ acceptedOrders) := by
  refine ⟨fun G _ I N h => ?_, fun G _ M N hM hN => ?_, fun G _ I s N h => ?_, ?_, ?_⟩
  · have := h
    exact ⟨normal_iInf_normal h, inferInstance, iSup_eq_closure N⟩
  · exact ⟨mul_normal M N, inferInstance⟩
  · classical
    induction s using Finset.induction with
    | empty => rw [Finset.sup_empty]; infer_instance
    | insert a s _ ih =>
      rw [Finset.sup_insert]
      have := h a
      have := ih
      infer_instance
  · obtain ⟨H, K, h⟩ := directed_union.{0, 0}.2
    exact ⟨H, K, inferInstance, inferInstance, h⟩
  · refine ⟨rfl, by decide, by decide, by decide +kernel⟩

/-! ## Exercise 09 -/

lemma coatom_above {G : Type*} [Group G] {N : Subgroup G} {n : ℕ} {R : Fin n → Fin n → Prop}
    (E : Fin n ≃ {H : Subgroup G // N ≤ H}) (hE : ∀ i j, E i ≤ E j ↔ R i j) (t : Fin n)
    (ht : (E t).1 = ⊤) (i : Fin n) :
    IsCoatom (E i).1 ↔ i ≠ t ∧ ∀ j, R i j → j = i ∨ j = t := by
  have top : ∀ j, (E j).1 = ⊤ ↔ j = t := fun j => by
    rw [← ht, ← Subtype.ext_iff, E.injective.eq_iff]
  constructor
  · intro h
    refine ⟨fun q => h.1 ((top i).2 q), fun j r => ?_⟩
    have le : (E i).1 ≤ (E j).1 := (hE i j).2 r
    rcases h.le_iff.1 le with q | q
    · exact Or.inr ((top j).1 q)
    · exact Or.inl (E.injective (Subtype.ext q))
  · rintro ⟨h1, h2⟩
    refine ⟨fun q => h1 ((top i).1 q), fun K hK => ?_⟩
    obtain ⟨j, hj⟩ := E.surjective ⟨K, (E i).2.trans hK.le⟩
    have q : (E j).1 = K := by rw [hj]
    have r : R i j := (hE i j).1 (show (E i).1 ≤ (E j).1 by rw [q]; exact hK.le)
    rcases h2 j r with c | c
    · rw [c] at q; exact absurd q hK.ne
    · rw [← q, c, ht]

lemma index_of_card {G : Type*} [Group G] [Finite G] (H : Subgroup G) (n c k : ℕ)
    (hn : Nat.card G = n) (hc : Nat.card H = c) (h : c * k = n) (pos : 0 < c) : H.index = k := by
  have := H.card_mul_index
  rw [hc, hn, ← h] at this
  exact Nat.eq_of_mul_eq_mul_left pos this

lemma q8_part : ∃ N : Subgroup (QuaternionGroup 2), N = center (QuaternionGroup 2) ∧
    (∀ x, x ∈ N ↔ x = 1 ∨ x = .a 2) ∧
    Nonempty (QuaternionGroup 2 ⧸ center (QuaternionGroup 2) ≃* V4) ∧
    Nat.card {H : Subgroup (QuaternionGroup 2) // N ≤ H} = 5 ∧
    ∃ E : Fin 5 ≃ {H : Subgroup (QuaternionGroup 2) // N ≤ H},
      (∀ i j, E i ≤ E j ↔ Diamond 3 i j) ∧ (E 0).1 = N ∧ (E 1).1 = zpowers (.a 1) ∧
      (E 2).1 = zpowers (.xa 0) ∧ (E 3).1 = zpowers (.xa 1) ∧ (E 4).1 = ⊤ ∧
      (∀ i, IsCoatom (E i).1 ↔ i = 1 ∨ i = 2 ∨ i = 3) ∧
      (∀ i, i = 1 ∨ i = 2 ∨ i = 3 → Nat.card (E i).1 = 4 ∧ (E i).1.index = 2) := by
  obtain ⟨-, N, hN, f, fs, fk, -, c, ⟨E, hE, e0, e1, e2, e3, e4⟩, -⟩ := above_centre_d4_and_q8
  have z : N = center (QuaternionGroup 2) := by
    ext x
    rw [hN, mem_center_iff]
    have h : ∀ x : QuaternionGroup 2, (∀ g, g * x = x * g) ↔ x = 1 ∨ x = .a 2 := by
      decide +kernel
    exact (h x).symm
  have cq : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨N, z, hN, ⟨(QuotientGroup.quotientMulEquivOfEq (z.symm.trans fk.symm)).trans
    (QuotientGroup.quotientKerEquivOfSurjective f fs)⟩, c, E, hE, e0, e1, e2, e3, e4, ?_, ?_⟩
  · intro i
    rw [coatom_above E hE 4 e4]
    revert i
    decide
  · intro i hi
    have a : Nat.card (E i).1 = 4 := by
      rcases hi with rfl | rfl | rfl
      · rw [e1, Nat.card_zpowers, QuaternionGroup.orderOf_a_one]
      · rw [e2, Nat.card_zpowers, QuaternionGroup.orderOf_xa]
      · rw [e3, Nat.card_zpowers, QuaternionGroup.orderOf_xa]
    exact ⟨a, index_of_card _ 8 4 2 cq a rfl (by decide)⟩

lemma a4_part : V.Normal ∧ (∀ H : Subgroup A4, V ≤ H ↔ H = V ∨ H = ⊤) ∧ V < ⊤ ∧
    IsCoatom V ∧ V.index = 3 := by
  have cA : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have cV : Nat.card V = 4 := by rw [cardOfFin hV]; decide
  have ne : V ≠ ⊤ := fun h => by
    rw [h, card_top, cA] at cV
    omega
  have key : ∀ H : Subgroup A4, V ≤ H → H = V ∨ H = ⊤ := by
    intro H h
    have a : 4 ∣ Nat.card H := by
      have := card_dvd_of_le h
      rwa [cV] at this
    have b : Nat.card H ∣ 12 := cA ▸ card_subgroup_dvd_card H
    have c : Nat.card H = 4 ∨ Nat.card H = 12 := by
      have le := Nat.le_of_dvd (by decide) b
      obtain ⟨k, hk⟩ := a
      rw [hk] at b le ⊢
      have : k ≤ 3 := by omega
      interval_cases k <;> omega
    rcases c with c | c
    · exact Or.inl (eq_of_le_of_card_ge h (by rw [c, cV])).symm
    · exact Or.inr (eq_top_of_card_eq H (c.trans cA.symm))
  refine ⟨joins_in_a4.1.1, fun H => ⟨key H, ?_⟩, lt_top_iff_ne_top.2 ne, ⟨ne, fun H h => ?_⟩,
    index_of_card V 12 4 3 cA cV rfl (by decide)⟩
  · rintro (rfl | rfl)
    · exact le_rfl
    · exact le_top
  · rcases key H h.le with q | q
    · exact absurd q h.ne'
    · exact q

lemma coatom_prime (p : ℕ) (hp : p.Prime) : IsCoatom (AddSubgroup.zmultiples (p : ℤ)) := by
  refine ⟨fun h => ?_, fun K hK => ?_⟩
  · have : (1 : ℤ) ∈ AddSubgroup.zmultiples (p : ℤ) := h ▸ AddSubgroup.mem_top _
    rw [Int.mem_zmultiples_iff] at this
    exact hp.not_dvd_one (by exact_mod_cast this)
  · obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq K).1 inferInstance
    rw [← Int.zmultiples_natAbs] at hg
    subst hg
    have d : g.natAbs ∣ p := by
      have := hK.le
      rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast] at this
      exact this
    rcases hp.eq_one_or_self_of_dvd _ d with q | q
    · rw [q, eq_top_iff]
      intro x _
      rw [Int.mem_zmultiples_iff]
      exact one_dvd _
    · rw [q] at hK
      exact absurd rfl hK.ne

lemma z_part : (∀ H : AddSubgroup ℤ, AddSubgroup.zmultiples (12 : ℤ) ≤ H →
      (IsCoatom H ↔ H = AddSubgroup.zmultiples 2 ∨ H = AddSubgroup.zmultiples 3)) ∧
    (∀ d : ℕ, d ∣ 12 ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12) ∧
    (AddSubgroup.zmultiples (2 : ℤ)).index = 2 ∧ (AddSubgroup.zmultiples (3 : ℤ)).index = 3 := by
  have c2 := coatom_prime 2 Nat.prime_two
  have c3 := coatom_prime 3 Nat.prime_three
  have le : ∀ a b : ℕ, AddSubgroup.zmultiples (a : ℤ) ≤ AddSubgroup.zmultiples (b : ℤ) ↔
      b ∣ a := by
    intro a b
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
  have divs : ∀ d : ℕ, d ∣ 12 ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12 := by
    intro d
    constructor
    · intro h
      have := Nat.le_of_dvd (by decide) h
      interval_cases d <;> omega
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  refine ⟨fun H hH => ⟨fun c => ?_, ?_⟩, divs, Int.index_zmultiples 2, Int.index_zmultiples 3⟩
  · obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
    rw [← Int.zmultiples_natAbs] at hg
    subst hg
    have d : g.natAbs ∣ 12 := (le 12 _).1 hH
    have one : g.natAbs ≠ 1 := fun q => c.1 (by
      rw [q, eq_top_iff]
      intro x _
      rw [Int.mem_zmultiples_iff]
      exact one_dvd _)
    have : 2 ∣ g.natAbs ∨ 3 ∣ g.natAbs := by
      rcases (divs _).1 d with q | q | q | q | q | q <;> omega
    rcases this with h | h
    · rcases c.le_iff.1 ((le _ 2).2 h) with q | q
      · exact absurd q c2.1
      · exact Or.inl q.symm
    · rcases c.le_iff.1 ((le _ 3).2 h) with q | q
      · exact absurd q c3.1
      · exact Or.inr q.symm
  · rintro (rfl | rfl)
    · exact c2
    · exact c3

def s12 : Perm (Fin 3) := swap 1 2

def f6 : DihedralGroup 6 →* Perm (Fin 3) where
  toFun x := match x with
    | .r i => r3 ^ i.val
    | .sr i => s12 * r3 ^ i.val
  map_one' := by decide
  map_mul' := by decide +kernel

lemma d6_part : ∃ N : Subgroup (DihedralGroup 6), N = zpowers (.r 3) ∧ N ≤ center _ ∧ N.Normal ∧
    (∃ f : DihedralGroup 6 →* Perm (Fin 3), Function.Surjective f ∧ f.ker = N) ∧
    Nat.card {H : Subgroup (DihedralGroup 6) // N ≤ H} = 6 ∧
    ∃ E : Fin 6 ≃ {H : Subgroup (DihedralGroup 6) // N ≤ H},
      (∀ i j, E i ≤ E j ↔ Diamond 4 i j) ∧ (E 0).1 = N ∧
      (E 1).1 = Subgroup.closure {.r 3, .sr 0} ∧ (E 2).1 = Subgroup.closure {.r 3, .sr 1} ∧
      (E 3).1 = Subgroup.closure {.r 3, .sr 2} ∧ (E 4).1 = zpowers (.r 1) ∧ (E 5).1 = ⊤ ∧
      (∀ i, IsCoatom (E i).1 ↔ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) ∧
      (∀ i, i = 1 ∨ i = 2 ∨ i = 3 → (E i).1.index = 3) ∧ (E 4).1.index = 2 := by
  have surj : Function.Surjective f6 := by
    unfold Function.Surjective; decide +kernel
  have ker : f6.ker = zpowers (.r 3) := by
    have h : ∀ x : DihedralGroup 6, f6 x = 1 ↔ x = 1 ∨ x = .r 3 := by decide +kernel
    ext x
    rw [MonoidHom.mem_ker, h, two_elems (.r 3 : DihedralGroup 6) (by decide)]
    simp
  obtain ⟨e, mem, le⟩ := classS3
  obtain ⟨c, E, hE, hE'⟩ := shape f6 surj ker e le
  have m : ∀ i x, x ∈ (E i).1 ↔ f6 x ∈ SS i := fun i x => by rw [hE', mem_comap, mem]
  have N0 : (E 0).1 = zpowers (.r 3) := by
    refine Eq.trans ?_ ker
    ext x
    rw [m, MonoidHom.mem_ker]
    simp [SS]
  have ab : ∀ (i : Fin 6) (b : DihedralGroup 6), f6 (.r 3) ∈ SS i → f6 b ∈ SS i →
      (∀ x, f6 x ∈ SS i → ∃ k : Fin 2, ∃ l : Fin 2, x = (.r 3) ^ k.val * b ^ l.val) →
      (E i).1 = Subgroup.closure {.r 3, b} := by
    intro i b h1 h2 h
    apply le_antisymm
    · intro x hx
      obtain ⟨k, l, q⟩ := h x ((m i x).1 hx)
      rw [q]
      exact mul_mem (pow_mem (subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (subset_closure (Set.mem_insert_of_mem _ rfl)) _)
    · rw [closure_le]
      rintro y (rfl | rfl)
      · exact (m i _).2 h1
      · exact (m i _).2 h2
  have e4 : (E 4).1 = zpowers (.r 1) := by
    apply le_antisymm
    · intro x hx
      have h : ∀ x : DihedralGroup 6, f6 x ∈ SS 4 →
          ∃ k : Fin 6, x = (DihedralGroup.r 1) ^ k.val := by decide +kernel
      obtain ⟨k, rfl⟩ := h x ((m 4 x).1 hx)
      exact npow_mem_zpowers _ _
    · rw [zpowers_le, m]; decide +kernel
  have e5 : (E 5).1 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [m]
    exact Finset.mem_univ _
  have e1 := ab 1 (.sr 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e2 := ab 2 (.sr 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e3 := ab 3 (.sr 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cd : Nat.card (DihedralGroup 6) = 12 := DihedralGroup.nat_card
  have cardE : ∀ (i : Fin 6) (n : ℕ),
      (Finset.univ.filter fun x => f6 x ∈ SS i).card = n → Nat.card (E i).1 = n := by
    intro i n h
    rw [cardOfFin (s := Finset.univ.filter fun x => f6 x ∈ SS i) (fun x => by rw [m]; simp)]
    exact h
  have cen : zpowers (.r 3) ≤ center (DihedralGroup 6) := by
    rw [zpowers_le, mem_center_iff]
    decide +kernel
  have nor : (zpowers (.r 3 : DihedralGroup 6)).Normal := ker ▸ inferInstance
  refine ⟨_, rfl, cen, nor, ⟨f6, surj, ker⟩, c, E, hE, N0, e1, e2, e3, e4, e5,
    ?_, ?_, ?_⟩
  · intro i
    rw [coatom_above E hE 5 e5]
    revert i
    decide
  · intro i hi
    have a : Nat.card (E i).1 = 4 := by
      rcases hi with rfl | rfl | rfl <;> exact cardE _ 4 (by decide +kernel)
    exact index_of_card _ 12 4 3 cd a rfl (by decide)
  · exact index_of_card _ 12 6 2 cd (cardE 4 6 (by decide +kernel)) rfl (by decide)

lemma correspondence {G : Type*} [Group G] {Q : Type*} [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (K : Subgroup Q) :
    (K.comap f).index = K.index ∧ (IsCoatom (K.comap f) ↔ IsCoatom K) := by
  refine ⟨index_comap_of_surjective K hf, ?_⟩
  have inj := comap_injective hf
  have lt : ∀ A B : Subgroup Q, A.comap f < B.comap f ↔ A < B := fun A B => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, comap_le_comap_of_surjective hf,
      comap_le_comap_of_surjective hf]
  have top : ∀ A : Subgroup Q, A.comap f = ⊤ ↔ A = ⊤ := fun A => by
    rw [← comap_top f, inj.eq_iff]
  constructor
  · intro h
    exact ⟨fun q => h.1 ((top K).2 q), fun B hB => (top B).1 (h.2 _ ((lt _ _).2 hB))⟩
  · intro h
    refine ⟨fun q => h.1 ((top K).1 q), fun H hH => ?_⟩
    have le : f.ker ≤ H := (ker_le_comap f K).trans hH.le
    have e : (H.map f).comap f = H := comap_map_eq_self le
    rw [← e, lt] at hH
    rw [← e, top]
    exact h.2 _ hH

/-- x.grp.order.subgroup-lattice.09.solution -/
theorem intervals_above_normal :
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      (∃ φ : Subgroup (G ⧸ N) ≃o {H : Subgroup G // N ≤ H},
        ∀ K, (φ K).1 = K.comap (QuotientGroup.mk' N)) ∧
      ∀ K : Subgroup (G ⧸ N), (K.comap (QuotientGroup.mk' N)).index = K.index ∧
        (IsCoatom (K.comap (QuotientGroup.mk' N)) ↔ IsCoatom K)) ∧
    (∃ N : Subgroup (QuaternionGroup 2), N = center (QuaternionGroup 2) ∧
      (∀ x, x ∈ N ↔ x = 1 ∨ x = .a 2) ∧
      Nonempty (QuaternionGroup 2 ⧸ center (QuaternionGroup 2) ≃* V4) ∧
      Nat.card {H : Subgroup (QuaternionGroup 2) // N ≤ H} = 5 ∧
      ∃ E : Fin 5 ≃ {H : Subgroup (QuaternionGroup 2) // N ≤ H},
        (∀ i j, E i ≤ E j ↔ Diamond 3 i j) ∧ (E 0).1 = N ∧ (E 1).1 = zpowers (.a 1) ∧
        (E 2).1 = zpowers (.xa 0) ∧ (E 3).1 = zpowers (.xa 1) ∧ (E 4).1 = ⊤ ∧
        (∀ i, IsCoatom (E i).1 ↔ i = 1 ∨ i = 2 ∨ i = 3) ∧
        (∀ i, i = 1 ∨ i = 2 ∨ i = 3 → Nat.card (E i).1 = 4 ∧ (E i).1.index = 2)) ∧
    (V.Normal ∧ (∀ H : Subgroup A4, V ≤ H ↔ H = V ∨ H = ⊤) ∧ V < ⊤ ∧
      IsCoatom V ∧ V.index = 3) ∧
    ((Nat.card {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H} = 6 ∧
      ∃ E : DivisorsOf 12 ≃ {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H},
        (∀ m, (E m).1 = AddSubgroup.zmultiples (m.val : ℤ)) ∧ ∀ m m', E m ≤ E m' ↔ m' ≤ m) ∧
      (∀ H : AddSubgroup ℤ, AddSubgroup.zmultiples (12 : ℤ) ≤ H →
        (IsCoatom H ↔ H = AddSubgroup.zmultiples 2 ∨ H = AddSubgroup.zmultiples 3)) ∧
      (∀ d : ℕ, d ∣ 12 ↔ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12) ∧
      (AddSubgroup.zmultiples (2 : ℤ)).index = 2 ∧
      (AddSubgroup.zmultiples (3 : ℤ)).index = 3) ∧
    (∃ N : Subgroup (DihedralGroup 6), N = zpowers (.r 3) ∧ N ≤ center _ ∧ N.Normal ∧
      (∃ f : DihedralGroup 6 →* Perm (Fin 3), Function.Surjective f ∧ f.ker = N) ∧
      Nat.card {H : Subgroup (DihedralGroup 6) // N ≤ H} = 6 ∧
      ∃ E : Fin 6 ≃ {H : Subgroup (DihedralGroup 6) // N ≤ H},
        (∀ i j, E i ≤ E j ↔ Diamond 4 i j) ∧ (E 0).1 = N ∧
        (E 1).1 = Subgroup.closure {.r 3, .sr 0} ∧ (E 2).1 = Subgroup.closure {.r 3, .sr 1} ∧
        (E 3).1 = Subgroup.closure {.r 3, .sr 2} ∧ (E 4).1 = zpowers (.r 1) ∧ (E 5).1 = ⊤ ∧
        (∀ i, IsCoatom (E i).1 ↔ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) ∧
        (∀ i, i = 1 ∨ i = 2 ∨ i = 3 → (E i).1.index = 3) ∧ (E 4).1.index = 2) := by
  refine ⟨fun G _ N _ => ⟨⟨aboveKer (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) N
      (QuotientGroup.ker_mk' N), fun _ => rfl⟩,
      correspondence _ (QuotientGroup.mk'_surjective N)⟩, q8_part, a4_part,
    ⟨?_, z_part⟩, d6_part⟩
  obtain ⟨-, -, h6, h, -⟩ := above_twelve.{0}
  exact ⟨h6, h⟩

end Arche.Lessons.Sol.L2.B31
