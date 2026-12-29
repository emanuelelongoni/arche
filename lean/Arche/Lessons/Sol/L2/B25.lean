import Mathlib
import Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors
import Arche.Lessons.Astra.ClassificationListUpTo1.Assembly

/-!
# Worked solutions: order isomorphisms (exercises 06 to 13)
-/

namespace Arche.Lessons.Sol.L2.B25

open Subgroup Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup

universe u v w

set_option synthInstance.maxSize 2000

/-! ## Exercise 06 -/

/-- The poset `P` of the counterexample: `0 < 2` is its only relation between distinct elements. -/
structure Vee where
  val : Fin 3

instance : PartialOrder Vee where
  le x y := x = y ∨ (x.val = 0 ∧ y.val = 2)
  le_refl _ := Or.inl rfl
  le_trans x y z h h' := by
    rcases h with rfl | ⟨a, b⟩
    · exact h'
    · rcases h' with rfl | ⟨c, _⟩
      · exact Or.inr ⟨a, b⟩
      · rw [b] at c; exact absurd c (by decide)
  le_antisymm x y h h' := by
    rcases h with rfl | ⟨a, b⟩
    · rfl
    · rcases h' with h' | ⟨c, _⟩
      · exact h'.symm
      · rw [b] at c; exact absurd c (by decide)

/-- x.grp.order.order-isomorphism.06.solution -/
theorem covers_transport :
    (∀ (P : Type u) (Q : Type v) [PartialOrder P] [PartialOrder Q] (f : P ≃o Q) (x y : P),
      x ⋖ y → f x ⋖ f y) ∧
    (∃ f : Vee ≃ Fin 3, (∀ x y, x ≤ y → f x ≤ f y) ∧ (⟨0⟩ : Vee) ⋖ ⟨2⟩ ∧
      ¬ f ⟨0⟩ ⋖ f ⟨2⟩) := by
  constructor
  · intro P Q _ _ f x y h
    refine ⟨f.strictMono h.lt, fun w h1 h2 => ?_⟩
    obtain ⟨z, rfl⟩ := f.surjective w
    exact h.2 (f.lt_iff_lt.1 h1) (f.lt_iff_lt.1 h2)
  · refine ⟨⟨Vee.val, Vee.mk, fun _ => rfl, fun _ => rfl⟩, ?_, ?_, ?_⟩
    · rintro x y (rfl | ⟨a, b⟩)
      · exact le_rfl
      · show x.val ≤ y.val
        rw [a, b]; decide
    · have h02 : (⟨0⟩ : Vee) ≤ ⟨2⟩ := Or.inr ⟨rfl, rfl⟩
      have hne : ¬ (⟨2⟩ : Vee) ≤ ⟨0⟩ := by
        rintro (h | ⟨h, _⟩)
        · exact absurd (congrArg Vee.val h) (by decide)
        · exact absurd h (show (2 : Fin 3) ≠ 0 by decide)
      refine ⟨lt_of_le_not_ge h02 hne, fun w h1 h2 => ?_⟩
      rcases h1.le with rfl | ⟨_, hw⟩
      · exact lt_irrefl _ h1
      · have : w = ⟨2⟩ := by cases w; simp_all
        subst this; exact lt_irrefl _ h2
    · intro h
      exact h.2 (c := (1 : Fin 3)) (show (0 : Fin 3) < 1 by decide)
        (show (1 : Fin 3) < 2 by decide)

/-! ## Exercise 07 -/

/-- x.grp.order.order-isomorphism.07.solution -/
theorem composite_embeddings :
    (∀ (P : Type u) (Q : Type v) (R : Type w) [PartialOrder P] [PartialOrder Q] [PartialOrder R]
      (f : P → Q) (g : Q → R), (∀ x y, x ≤ y ↔ f x ≤ f y) → (∀ x y, x ≤ y ↔ g x ≤ g y) →
      ∀ x y, (x ≤ y ↔ f x ≤ f y) ∧ (f x ≤ f y ↔ g (f x) ≤ g (f y)) ∧
        (x ≤ y ↔ (g ∘ f) x ≤ (g ∘ f) y)) ∧
    (∀ (P : Type u) (Q : Type v) (R : Type w) [PartialOrder P] [PartialOrder Q] [PartialOrder R]
      (f : P → Q) (g : Q → R), Function.Bijective f → Function.Bijective g →
      (∀ x y, x ≤ y ↔ f y ≤ f x) → (∀ x y, x ≤ y ↔ g y ≤ g x) →
      Function.Bijective (g ∘ f) ∧ ∀ x y, x ≤ y ↔ (g ∘ f) x ≤ (g ∘ f) y) := by
  constructor
  · intro P Q R _ _ _ f g hf hg x y
    exact ⟨hf x y, hg _ _, (hf x y).trans (hg _ _)⟩
  · intro P Q R _ _ _ f g bf bg hf hg
    exact ⟨bg.comp bf, fun x y => (hf x y).trans (hg _ _)⟩

/-! ## Exercise 08 -/

/-- x.grp.order.order-isomorphism.08.solution -/
theorem sum_and_intersection (a b : ℕ) :
    let A := AddSubgroup.zmultiples (a : ℤ)
    let B := AddSubgroup.zmultiples (b : ℤ)
    (((A ⊔ B : AddSubgroup ℤ) : Set ℤ) = {z | ∃ x y : ℤ, z = a * x + b * y}) ∧
    IsLUB {A, B} (A ⊔ B) ∧ IsGLB {A, B} (A ⊓ B) ∧
    ∃ d m : ℕ,
      (∀ c : ℕ, c ∣ d ↔ c ∣ a ∧ c ∣ b) ∧ (∀ c : ℕ, m ∣ c ↔ a ∣ c ∧ b ∣ c) ∧
      A ⊔ B = AddSubgroup.zmultiples (d : ℤ) ∧ A ⊓ B = AddSubgroup.zmultiples (m : ℤ) ∧
      (¬ (a = 0 ∧ b = 0) → IsGreatest {c : ℤ | c ∣ (a : ℤ) ∧ c ∣ (b : ℤ)} (d : ℤ)) ∧
      (0 < a → 0 < b → IsLeast {c : ℤ | 0 < c ∧ (a : ℤ) ∣ c ∧ (b : ℤ) ∣ c} (m : ℤ)) ∧
      (a = 12 → b = 18 → d = 6 ∧ m = 36) := by
  intro A B
  have hsup : A ⊔ B = AddSubgroup.zmultiples (Nat.gcd a b : ℤ) := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
        exact_mod_cast Nat.gcd_dvd_left a b
      · rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff]
        exact_mod_cast Nat.gcd_dvd_right a b
    · rw [AddSubgroup.zmultiples_le, Nat.gcd_eq_gcd_ab a b]
      refine AddSubgroup.add_mem_sup ?_ ?_
      · rw [Int.mem_zmultiples_iff]; exact dvd_mul_right _ _
      · rw [Int.mem_zmultiples_iff]; exact dvd_mul_right _ _
  have hinf : A ⊓ B = AddSubgroup.zmultiples (Nat.lcm a b : ℤ) := by
    ext z
    simp only [A, B, AddSubgroup.mem_inf, Int.mem_zmultiples_iff, Int.natCast_dvd]
    exact Nat.lcm_dvd_iff.symm
  refine ⟨?_, isLUB_pair, isGLB_pair, Nat.gcd a b, Nat.lcm a b,
    fun c => Nat.dvd_gcd_iff, fun c => Nat.lcm_dvd_iff, hsup, hinf, ?_, ?_, ?_⟩
  · ext z
    simp only [SetLike.mem_coe, AddSubgroup.mem_sup, Set.mem_ofPred_eq, A, B,
      AddSubgroup.mem_zmultiples_iff, smul_eq_mul]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
      exact ⟨x, y, by ring⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, by ring⟩
  · intro h
    have hd : 0 < Nat.gcd a b := by
      refine Nat.pos_of_ne_zero fun h0 => h ?_
      exact Nat.gcd_eq_zero_iff.1 h0
    refine ⟨⟨by exact_mod_cast Nat.gcd_dvd_left a b, by exact_mod_cast Nat.gcd_dvd_right a b⟩,
      fun c ⟨h1, h2⟩ => ?_⟩
    rw [Int.dvd_natCast] at h1 h2
    have := Nat.le_of_dvd hd (Nat.dvd_gcd h1 h2)
    omega
  · intro ha hb
    have hm : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
    refine ⟨⟨by exact_mod_cast hm, by exact_mod_cast Nat.dvd_lcm_left a b,
      by exact_mod_cast Nat.dvd_lcm_right a b⟩, fun c ⟨h0, h1, h2⟩ => ?_⟩
    rw [Int.natCast_dvd] at h1 h2
    have := Nat.le_of_dvd (by omega) (Nat.lcm_dvd h1 h2)
    omega
  · rintro rfl rfl
    decide

/-! ## Exercise 09 -/

section Nine

variable {G : Type*} [Group G] {Q : Type*} [Group Q]

/-- Subgroups above the kernel of a surjection are the subgroups of the target. -/
def aboveKer (f : G →* Q) (hf : Function.Surjective f) (N : Subgroup G) (hN : f.ker = N) :
    Subgroup Q ≃o {H : Subgroup G // N ≤ H} where
  toFun K := ⟨K.comap f, hN ▸ Subgroup.ker_le_comap f K⟩
  invFun H := H.1.map f
  left_inv K := Subgroup.map_comap_eq_self_of_surjective hf K
  right_inv H := Subtype.ext (Subgroup.comap_map_eq_self (hN ▸ H.2))
  map_rel_iff' := Subgroup.comap_le_comap_of_surjective hf

lemma classify [Fintype Q] [DecidableEq Q] {n : ℕ} (S : Fin n → Finset Q)
    (R : Fin n → Fin n → Prop) (h1 : ∀ i, 1 ∈ S i ∧ ∀ a ∈ S i, ∀ b ∈ S i, a * b ∈ S i)
    (h2 : ∀ s : Finset Q, 1 ∈ s → (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) → ∃ i, S i = s)
    (h3 : ∀ i j, S i ⊆ S j ↔ R i j) (h4 : Function.Injective S) :
    ∃ e : Fin n ≃ Subgroup Q, (∀ i x, x ∈ e i ↔ x ∈ S i) ∧ ∀ i j, e i ≤ e j ↔ R i j := by
  classical
  let E : Fin n → Subgroup Q := fun i =>
    subgroupOfIdempotent (S i) ⟨1, (h1 i).1⟩ (by
      rw [← Finset.coe_mul, Finset.coe_inj]
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 hx
        exact (h1 i).2 a ha b hb
      · exact Finset.card_le_card_mul_right ⟨1, (h1 i).1⟩)
  have mem : ∀ i x, x ∈ E i ↔ x ∈ S i := fun i x => Iff.rfl
  have le : ∀ i j, E i ≤ E j ↔ R i j := fun i j => by
    rw [← h3]; exact Iff.rfl
  have inj : Function.Injective E := fun i j h => h4 (by
    ext x; rw [← mem, ← mem, h])
  have surj : Function.Surjective E := fun H => by
    obtain ⟨i, hi⟩ := h2 (Finset.univ.filter (· ∈ H)) (by simp [H.one_mem]) (by
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
      exact H.mul_mem ha hb)
    exact ⟨i, by ext x; rw [mem, hi]; simp⟩
  exact ⟨Equiv.ofBijective E ⟨inj, surj⟩, mem, le⟩

/-- A least element, a greatest element and `k` pairwise incomparable elements between. -/
def Diamond (k : ℕ) (i j : Fin (k + 2)) : Prop := i = 0 ∨ j = Fin.last (k + 1) ∨ i = j

instance (k : ℕ) : DecidableRel (Diamond k) := fun i j => by unfold Diamond; infer_instance

abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

def v (a b : ZMod 2) : V4 := Multiplicative.ofAdd (a, b)

def SV : Fin 5 → Finset V4 :=
  ![{v 0 0}, {v 0 0, v 1 0}, {v 0 0, v 0 1}, {v 0 0, v 1 1}, Finset.univ]

lemma classV4 : ∃ e : Fin 5 ≃ Subgroup V4, (∀ i x, x ∈ e i ↔ x ∈ SV i) ∧
    ∀ i j, e i ≤ e j ↔ Diamond 3 i j :=
  classify SV _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def r3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

def SS : Fin 6 → Finset (Equiv.Perm (Fin 3)) :=
  ![{1}, {1, Equiv.swap 1 2}, {1, Equiv.swap 0 2}, {1, Equiv.swap 0 1}, {1, r3, r3 * r3},
    Finset.univ]

lemma classS3 : ∃ e : Fin 6 ≃ Subgroup (Equiv.Perm (Fin 3)), (∀ i x, x ∈ e i ↔ x ∈ SS i) ∧
    ∀ i j, e i ≤ e j ↔ Diamond 4 i j :=
  classify SS _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def fD : DihedralGroup 4 →* V4 :=
  MonoidHom.mk' (fun x => match x with
    | .r i => v (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i) 0
    | .sr i => v (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i) 1) (by decide +kernel)

def fQ : QuaternionGroup 2 →* V4 :=
  MonoidHom.mk' (fun x => match x with
    | .a i => v (ZMod.castHom (by decide : 2 ∣ 2 * 2) (ZMod 2) i) 0
    | .xa i => v (ZMod.castHom (by decide : 2 ∣ 2 * 2) (ZMod 2) i) 1) (by decide +kernel)

/-- The three splittings of four points into two pairs, as double transpositions. -/
def p : Fin 3 → Equiv.Perm (Fin 4) :=
  ![Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2]

def pidx (σ : Equiv.Perm (Fin 4)) : Fin 3 := if σ 0 = 1 then 0 else if σ 0 = 2 then 1 else 2

def act (g : Equiv.Perm (Fin 4)) (k : Fin 3) : Fin 3 := pidx (g * p k * g⁻¹)

lemma act_inv : ∀ g k, act g⁻¹ (act g k) = k ∧ act g (act g⁻¹ k) = k := by decide +kernel

lemma act_mul : ∀ g h k, act (g * h) k = act g (act h k) := by decide +kernel

def fS : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) :=
  MonoidHom.mk' (fun g => ⟨act g, act g⁻¹, fun k => (act_inv g k).1, fun k => (act_inv g k).2⟩)
    (fun g h => Equiv.ext fun k => act_mul g h k)

lemma fS_ker : ∀ g, fS g = 1 ↔ g = 1 ∨ g = p 0 ∨ g = p 1 ∨ g = p 2 := by decide +kernel

lemma fD_surj : Function.Surjective fD := by unfold Function.Surjective; decide +kernel
lemma fQ_surj : Function.Surjective fQ := by unfold Function.Surjective; decide +kernel
lemma fS_surj : Function.Surjective fS := by unfold Function.Surjective; decide +kernel

lemma fD_ker : fD.ker = center (DihedralGroup 4) := by
  have h : ∀ x : DihedralGroup 4, fD x = 1 ↔ ∀ y, y * x = x * y := by decide +kernel
  ext x
  rw [MonoidHom.mem_ker, mem_center_iff]
  exact h x

/-- Shape of the poset of subgroups above the kernel. -/
lemma shape {N : Subgroup G} (f : G →* Q) (hf : Function.Surjective f) (hN : f.ker = N) {n : ℕ}
    {R : Fin n → Fin n → Prop} (e : Fin n ≃ Subgroup Q) (he : ∀ i j, e i ≤ e j ↔ R i j) :
    Nat.card {H : Subgroup G // N ≤ H} = n ∧
    ∃ E : Fin n ≃ {H : Subgroup G // N ≤ H}, (∀ i j, E i ≤ E j ↔ R i j) ∧
      ∀ i, (E i).1 = (e i).comap f := by
  let E := e.trans (aboveKer f hf N hN).toEquiv
  refine ⟨(Nat.card_congr E.symm).trans (Nat.card_fin n), E, fun i j => ?_, fun i => rfl⟩
  exact ((aboveKer f hf N hN).le_iff_le).trans (he i j)

/-- Parts (a) and (d). -/
lemma above_centre_d4_and_q8 :
    (Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃* V4) ∧
      Nat.card {H : Subgroup (DihedralGroup 4) // center (DihedralGroup 4) ≤ H} = 5 ∧
      ∃ E : Fin 5 ≃ {H : Subgroup (DihedralGroup 4) // center (DihedralGroup 4) ≤ H},
        ∀ i j, E i ≤ E j ↔ Diamond 3 i j) ∧
    (∃ N : Subgroup (QuaternionGroup 2), (∀ x, x ∈ N ↔ x = 1 ∨ x = .a 2) ∧
      ∃ f : QuaternionGroup 2 →* V4, Function.Surjective f ∧ f.ker = N ∧
      (∀ x : QuaternionGroup 2, x * x ∈ N) ∧
      Nat.card {H : Subgroup (QuaternionGroup 2) // N ≤ H} = 5 ∧
      (∃ E : Fin 5 ≃ {H : Subgroup (QuaternionGroup 2) // N ≤ H},
        (∀ i j, E i ≤ E j ↔ Diamond 3 i j) ∧ (E 0).1 = N ∧ (E 1).1 = zpowers (.a 1) ∧
        (E 2).1 = zpowers (.xa 0) ∧ (E 3).1 = zpowers (.xa 1) ∧ (E 4).1 = ⊤) ∧
      (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → N ≤ H)) := by
  obtain ⟨e, mem, le⟩ := classV4
  refine ⟨?_, ?_⟩
  · obtain ⟨c, E, hE, -⟩ := shape fD fD_surj fD_ker e le
    exact ⟨⟨(QuotientGroup.quotientMulEquivOfEq fD_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective fD fD_surj)⟩, c, E, hE⟩
  · have hk : ∀ x, x ∈ fQ.ker ↔ x = 1 ∨ x = .a 2 := by
      have h : ∀ x, fQ x = 1 ↔ x = 1 ∨ x = .a 2 := by decide +kernel
      exact fun x => h x
    obtain ⟨c, E, hE, hE'⟩ := shape fQ fQ_surj rfl e le
    have gen : ∀ (i : Fin 5) (g : QuaternionGroup 2), fQ g ∈ SV i →
        (∀ x, fQ x ∈ SV i → ∃ k : Fin 4, x = g ^ k.val) → (E i).1 = zpowers g := by
      intro i g hg h
      rw [hE']
      apply le_antisymm
      · intro x hx
        obtain ⟨k, rfl⟩ := h x ((mem i _).1 hx)
        exact npow_mem_zpowers g _
      · rw [zpowers_le]; exact (mem i _).2 hg
    refine ⟨fQ.ker, hk, fQ, fQ_surj, rfl, ?_, c,
      ⟨E, hE, ?_, gen 1 _ (by decide +kernel) (by decide +kernel),
        gen 2 _ (by decide +kernel) (by decide +kernel),
        gen 3 _ (by decide +kernel) (by decide +kernel), ?_⟩, ?_⟩
    · have h : ∀ x : QuaternionGroup 2, fQ (x * x) = 1 := by decide +kernel
      exact h
    · rw [hE']
      ext x
      rw [mem_comap, mem, MonoidHom.mem_ker]
      simp [SV, v, Prod.mk_zero_zero]
    · rw [hE']
      ext x
      rw [mem_comap, mem]
      simp [SV]
    · intro H hH x hx
      obtain ⟨y, hy, hy1⟩ := (bot_or_exists_ne_one H).resolve_left hH
      have h : ∀ y : QuaternionGroup 2, y ≠ 1 → y = .a 2 ∨ y * y = .a 2 := by decide +kernel
      have h2 : (.a 2 : QuaternionGroup 2) ∈ H := by
        rcases h y hy1 with h | h
        · exact h ▸ hy
        · exact h ▸ H.mul_mem hy hy
      rcases (hk x).1 hx with rfl | rfl
      · exact H.one_mem
      · exact h2

/-- Part (c). -/
lemma above_v_in_s4 :
    ∃ N : Subgroup (Equiv.Perm (Fin 4)), (∀ g, g ∈ N ↔ g = 1 ∨ g = p 0 ∨ g = p 1 ∨ g = p 2) ∧
      ∃ f : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3), Function.Surjective f ∧ f.ker = N ∧
      (∀ g : Equiv.Perm (Fin 4), g 3 = 3 → g ∈ N → g = 1) ∧
      (∀ g : Equiv.Perm (Fin 4), ∃ h n, h 3 = 3 ∧ n ∈ N ∧ g = h * n) ∧
      Nat.card {H : Subgroup (Equiv.Perm (Fin 4)) // N ≤ H} = 6 ∧
      ∃ E : Fin 6 ≃ {H : Subgroup (Equiv.Perm (Fin 4)) // N ≤ H},
        (∀ i j, E i ≤ E j ↔ Diamond 4 i j) ∧ (E 0).1 = N ∧
        (∀ k : Fin 3, (∀ g : Equiv.Perm (Fin 4), g ∈ (E k.succ.castSucc.castSucc).1 ↔
            g * p k * g⁻¹ = p k) ∧ Nat.card (E k.succ.castSucc.castSucc).1 = 8) ∧
        (E 4).1 = alternatingGroup (Fin 4) ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
        (E 5).1 = ⊤ := by
  obtain ⟨e, mem, le⟩ := classS3
  obtain ⟨c, E, hE, hE'⟩ := shape fS fS_surj rfl e le
  refine ⟨fS.ker, fS_ker, fS, fS_surj, rfl, ?_, ?_, c, E, hE, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ∀ g : Equiv.Perm (Fin 4), g 3 = 3 → fS g = 1 → g = 1 := by decide +kernel
    exact h
  · have h : ∀ g : Equiv.Perm (Fin 4), ∃ h n : Equiv.Perm (Fin 4),
        h 3 = 3 ∧ fS n = 1 ∧ g = h * n := by decide +kernel
    exact h
  · rw [hE']
    ext x
    rw [mem_comap, mem, MonoidHom.mem_ker]
    simp [SS]
  · intro k
    have h : ∀ (k : Fin 3) (g : Equiv.Perm (Fin 4)),
        fS g ∈ SS k.succ.castSucc.castSucc ↔ g * p k * g⁻¹ = p k := by decide +kernel
    have hm : ∀ g, g ∈ (E k.succ.castSucc.castSucc).1 ↔ g * p k * g⁻¹ = p k := by
      intro g
      rw [hE', mem_comap, mem]
      exact h k g
    refine ⟨hm, ?_⟩
    have hc : ∀ k : Fin 3, Fintype.card {g : Equiv.Perm (Fin 4) // g * p k * g⁻¹ = p k} = 8 := by
      decide +kernel
    rw [Nat.card_congr (Equiv.subtypeEquivRight hm), Nat.card_eq_fintype_card]
    exact hc k
  · rw [hE']
    ext g
    have h : ∀ g : Equiv.Perm (Fin 4), fS g ∈ SS 4 ↔ Equiv.Perm.sign g = 1 := by decide +kernel
    rw [mem_comap, mem, Equiv.Perm.mem_alternatingGroup]
    exact h g
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [hE']
    ext x
    rw [mem_comap, mem]
    simp [SS]

/-- Part (b) and the correspondence used. -/
lemma above_twelve :
    (∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      ∃ φ : Subgroup (G ⧸ N) ≃o {H : Subgroup G // N ≤ H},
        ∀ H : {H : Subgroup G // N ≤ H}, φ.symm H = H.1.map (QuotientGroup.mk' N)) ∧
    IsAddCyclic (ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∧
    Nat.card {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H} = 6 ∧
    (∃ E : DivisorsOf 12 ≃ {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H},
      (∀ m, (E m).1 = AddSubgroup.zmultiples (m.val : ℤ)) ∧ ∀ m m', E m ≤ E m' ↔ m' ≤ m) ∧
    ∃ E : DivisorsOf 12 ≃o {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H}, True := by
  have le : ∀ a b : ℕ, AddSubgroup.zmultiples (a : ℤ) ≤ AddSubgroup.zmultiples (b : ℤ) ↔
      b ∣ a := by
    intro a b
    rw [AddSubgroup.zmultiples_le, Int.mem_zmultiples_iff, Int.natCast_dvd_natCast]
  let F : DivisorsOf 12 → {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H} :=
    fun m => ⟨AddSubgroup.zmultiples (m.val : ℤ), (le 12 m.val).2 m.dvd⟩
  have Fle : ∀ m m', F m ≤ F m' ↔ m' ≤ m := fun m m' => le m.val m'.val
  have Finj : Function.Injective F := fun a b h =>
    le_antisymm ((Fle b a).1 h.ge) ((Fle a b).1 h.le)
  have Fsurj : Function.Surjective F := by
    rintro ⟨H, hH⟩
    obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq H).1 inferInstance
    rw [← Int.zmultiples_natAbs] at hg
    subst hg
    exact ⟨⟨g.natAbs, (le 12 _).1 hH⟩, rfl⟩
  let E := Equiv.ofBijective F ⟨Finj, Fsurj⟩
  have card12 : Nat.card (DivisorsOf 12) = 6 := by
    have e : DivisorsOf 12 ≃ Nat.divisors 12 :=
      { toFun := fun d => ⟨d.val, Nat.mem_divisors.2 ⟨d.dvd, by decide⟩⟩
        invFun := fun d => ⟨d.1, (Nat.mem_divisors.1 d.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  refine ⟨?_, ?_, (Nat.card_congr E.symm).trans card12, ⟨E, fun _ => rfl, Fle⟩, ?_, trivial⟩
  · intro G _ N _
    exact ⟨aboveKer (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) N
      (QuotientGroup.ker_mk' N), fun _ => rfl⟩
  · exact isAddCyclic_of_surjective (QuotientAddGroup.mk' (AddSubgroup.zmultiples (12 : ℤ)))
      (QuotientAddGroup.mk'_surjective _)
  · have h12 : 0 < 12 := by decide
    let c : DivisorsOf 12 ≃ DivisorsOf 12 :=
      ⟨codivisor, codivisor, codivisor_codivisor h12, codivisor_codivisor h12⟩
    refine ⟨c.trans E, fun {a b} => ?_⟩
    refine (Fle (codivisor a) (codivisor b)).trans ⟨fun h => ?_, codivisor_le h12⟩
    have := codivisor_le h12 h
    rwa [codivisor_codivisor h12, codivisor_codivisor h12] at this

/-- x.grp.order.order-isomorphism.09.solution -/
theorem normal_intervals :
    ((Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃* V4) ∧
      Nat.card {H : Subgroup (DihedralGroup 4) // center (DihedralGroup 4) ≤ H} = 5 ∧
      ∃ E : Fin 5 ≃ {H : Subgroup (DihedralGroup 4) // center (DihedralGroup 4) ≤ H},
        ∀ i j, E i ≤ E j ↔ Diamond 3 i j) ∧
    (∃ N : Subgroup (QuaternionGroup 2), (∀ x, x ∈ N ↔ x = 1 ∨ x = .a 2) ∧
      ∃ f : QuaternionGroup 2 →* V4, Function.Surjective f ∧ f.ker = N ∧
      (∀ x : QuaternionGroup 2, x * x ∈ N) ∧
      Nat.card {H : Subgroup (QuaternionGroup 2) // N ≤ H} = 5 ∧
      (∃ E : Fin 5 ≃ {H : Subgroup (QuaternionGroup 2) // N ≤ H},
        (∀ i j, E i ≤ E j ↔ Diamond 3 i j) ∧ (E 0).1 = N ∧ (E 1).1 = zpowers (.a 1) ∧
        (E 2).1 = zpowers (.xa 0) ∧ (E 3).1 = zpowers (.xa 1) ∧ (E 4).1 = ⊤) ∧
      (∀ H : Subgroup (QuaternionGroup 2), H ≠ ⊥ → N ≤ H))) ∧
    (∃ N : Subgroup (Equiv.Perm (Fin 4)), (∀ g, g ∈ N ↔ g = 1 ∨ g = p 0 ∨ g = p 1 ∨ g = p 2) ∧
      ∃ f : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3), Function.Surjective f ∧ f.ker = N ∧
      (∀ g : Equiv.Perm (Fin 4), g 3 = 3 → g ∈ N → g = 1) ∧
      (∀ g : Equiv.Perm (Fin 4), ∃ h n, h 3 = 3 ∧ n ∈ N ∧ g = h * n) ∧
      Nat.card {H : Subgroup (Equiv.Perm (Fin 4)) // N ≤ H} = 6 ∧
      ∃ E : Fin 6 ≃ {H : Subgroup (Equiv.Perm (Fin 4)) // N ≤ H},
        (∀ i j, E i ≤ E j ↔ Diamond 4 i j) ∧ (E 0).1 = N ∧
        (∀ k : Fin 3, (∀ g : Equiv.Perm (Fin 4), g ∈ (E k.succ.castSucc.castSucc).1 ↔
            g * p k * g⁻¹ = p k) ∧ Nat.card (E k.succ.castSucc.castSucc).1 = 8) ∧
        (E 4).1 = alternatingGroup (Fin 4) ∧ Nat.card (alternatingGroup (Fin 4)) = 12 ∧
        (E 5).1 = ⊤) ∧
    ((∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal],
      ∃ φ : Subgroup (G ⧸ N) ≃o {H : Subgroup G // N ≤ H},
        ∀ H : {H : Subgroup G // N ≤ H}, φ.symm H = H.1.map (QuotientGroup.mk' N)) ∧
    IsAddCyclic (ℤ ⧸ AddSubgroup.zmultiples (12 : ℤ)) ∧
    Nat.card {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H} = 6 ∧
    (∃ E : DivisorsOf 12 ≃ {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H},
      (∀ m, (E m).1 = AddSubgroup.zmultiples (m.val : ℤ)) ∧ ∀ m m', E m ≤ E m' ↔ m' ≤ m) ∧
    ∃ E : DivisorsOf 12 ≃o {H : AddSubgroup ℤ // AddSubgroup.zmultiples (12 : ℤ) ≤ H}, True) :=
  ⟨above_centre_d4_and_q8, above_v_in_s4, above_twelve⟩

end Nine

/-! ## Subgroup lists of small finite groups

A subset of a group of order `n`, numbered by `f : Fin n → G`, is coded by the bits of a number.
A list of codes that contains the trivial subgroup, consists of subgroups and is closed under
adding one element and generating is the list of all subgroups. -/

section Lists

def elems (n m : ℕ) : List ℕ := (List.range n).filter m.testBit

def mulT (T : List (List ℕ)) (i j : ℕ) : ℕ := (T.getD i []).getD j 0

def step (n : ℕ) (T : List (List ℕ)) (m : ℕ) : ℕ :=
  (elems n m).foldl (fun a i => (elems n m).foldl (fun a j => a ||| 2 ^ mulT T i j) a) m

def cl (n : ℕ) (T : List (List ℕ)) (m : ℕ) : ℕ := (step n T)^[4] m

def Closed (n : ℕ) (T : List (List ℕ)) (L : List ℕ) : Prop :=
  1 ∈ L ∧ L.Nodup ∧ ∀ m ∈ L, m < 2 ^ n ∧ m.testBit 0 = true ∧ step n T m = m ∧
    ∀ g ∈ List.range n, cl n T (m ||| 2 ^ g) ∈ L

instance (n T L) : Decidable (Closed n T L) := by unfold Closed; infer_instance

structure Cert {n : ℕ} [NeZero n] {G : Type*} [Group G] (f : Fin n → G) (T : List (List ℕ))
    (L : List ℕ) : Prop where
  inj : Function.Injective f
  surj : Function.Surjective f
  one : f 0 = 1
  mul : ∀ i j : Fin n, ∃ k : Fin n, mulT T i.val j.val = k.val ∧ f k = f i * f j
  closed : Closed n T L

lemma foldl_bits (F : ℕ → ℕ → ℕ) (Q : ℕ → ℕ → Prop)
    (hF : ∀ a i k, (F a i).testBit k = true ↔ a.testBit k = true ∨ Q i k) (l : List ℕ) (k : ℕ) :
    ∀ a, (l.foldl F a).testBit k = true ↔ a.testBit k = true ∨ ∃ i ∈ l, Q i k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, ih, hF]
    simp [or_assoc]

lemma or_pow (a g k : ℕ) : (a ||| 2 ^ g).testBit k = true ↔ a.testBit k = true ∨ g = k := by
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_iff]

lemma step_bits (n T m k) : (step n T m).testBit k = true ↔
    m.testBit k = true ∨ ∃ i ∈ elems n m, ∃ j ∈ elems n m, mulT T i j = k := by
  unfold step
  refine foldl_bits _ (fun i k => ∃ j ∈ elems n m, mulT T i j = k) (fun a i k => ?_) _ _ _
  exact foldl_bits _ (fun j k => mulT T i j = k) (fun a j k => or_pow _ _ _) _ _ _

lemma bit_one (k : ℕ) : (1 : ℕ).testBit k = true ↔ k = 0 := by
  rw [← pow_zero 2, Nat.testBit_two_pow, decide_eq_true_iff, eq_comm]

lemma mem_elems (n m i : ℕ) : i ∈ elems n m ↔ i < n ∧ m.testBit i = true := by
  simp [elems, List.mem_filter]

lemma maskIso {n : ℕ} [NeZero n] {G : Type*} [Group G] {f : Fin n → G} {T : List (List ℕ)}
    {L : List ℕ} (C : Cert f T L) :
    ∃ e : {m // m ∈ L} ≃ Subgroup G,
      (∀ m x, x ∈ e m ↔ ∃ i : Fin n, m.1.testBit i.val = true ∧ f i = x) ∧
      (∀ a b, e a ≤ e b ↔ a.1 &&& b.1 = a.1) := by
  classical
  have : Finite G := Finite.of_surjective f C.surj
  obtain ⟨h1, -, h⟩ := C.closed
  have lt : ∀ m ∈ L, ∀ k, m.testBit k = true → k < n := by
    intro m hm k hk
    have := Nat.ge_two_pow_of_testBit hk
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (lt_of_le_of_lt this (h m hm).1)
  have prodmem : ∀ m ∈ L, ∀ i j : Fin n, m.testBit i.val = true → m.testBit j.val = true →
      ∃ k : Fin n, m.testBit k.val = true ∧ f k = f i * f j := by
    intro m hm i j hi hj
    obtain ⟨k, hk, e⟩ := C.mul i j
    refine ⟨k, ?_, e⟩
    rw [← hk, ← (h m hm).2.2.1, step_bits]
    exact Or.inr ⟨_, (mem_elems _ _ _).2 ⟨i.2, hi⟩, _, (mem_elems _ _ _).2 ⟨j.2, hj⟩, rfl⟩
  let S : {m // m ∈ L} → Submonoid G := fun m =>
    { carrier := {x | ∃ i : Fin n, m.1.testBit i.val = true ∧ f i = x}
      one_mem' := ⟨0, by simpa using (h m.1 m.2).2.1, C.one⟩
      mul_mem' := by
        rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
        exact prodmem m.1 m.2 i j hi hj }
  let E : {m // m ∈ L} → Subgroup G := fun m =>
    { S m with
      inv_mem' := fun {x} hx => by
        have : x⁻¹ = x ^ (orderOf x - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        show x⁻¹ ∈ S m
        rw [this]; exact pow_mem (show x ∈ S m from hx) _ }
  have mem : ∀ m x, x ∈ E m ↔ ∃ i : Fin n, m.1.testBit i.val = true ∧ f i = x :=
    fun m x => Iff.rfl
  have fmem : ∀ m (i : Fin n), f i ∈ E m ↔ m.1.testBit i.val = true := fun m i => by
    rw [mem]
    exact ⟨fun ⟨j, hj, q⟩ => C.inj q ▸ hj, fun q => ⟨i, q, rfl⟩⟩
  have le : ∀ a b, E a ≤ E b ↔ a.1 &&& b.1 = a.1 := by
    intro a b
    constructor
    · intro q
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_and]
      by_cases hk : a.1.testBit k = true
      · have := (fmem b ⟨k, lt _ a.2 _ hk⟩).1 (q ((fmem a ⟨k, lt _ a.2 _ hk⟩).2 hk))
        simp only at this
        rw [hk, this]; rfl
      · rw [Bool.not_eq_true] at hk
        rw [hk]; rfl
    · rintro q x ⟨i, hi, rfl⟩
      rw [fmem]
      rw [← q, Nat.testBit_and, Bool.and_eq_true] at hi
      exact hi.2
  have inj : Function.Injective E := by
    intro a b q
    have h1 := (le a b).1 q.le
    have h2 := (le b a).1 q.ge
    rw [Nat.and_comm] at h2
    exact Subtype.ext (h1.symm.trans h2)
  have surj : Function.Surjective E := by
    intro H
    have gen : ∀ m, (∀ i : Fin n, m.testBit i.val = true → f i ∈ H) →
        ∀ i : Fin n, (step n T m).testBit i.val = true → f i ∈ H := by
      intro m hm i hi
      rcases (step_bits _ _ _ _).1 hi with q | ⟨a, ha, b, hb, q⟩
      · exact hm i q
      · rw [mem_elems] at ha hb
        obtain ⟨k, hk, e⟩ := C.mul ⟨a, ha.1⟩ ⟨b, hb.1⟩
        have : k = i := Fin.ext (hk.symm.trans q)
        rw [← this, e]
        exact H.mul_mem (hm ⟨a, ha.1⟩ ha.2) (hm ⟨b, hb.1⟩ hb.2)
    have up : ∀ m (k : ℕ), m.testBit k = true → (cl n T m).testBit k = true := by
      intro m k hk
      have : ∀ t m, m.testBit k = true → ((step n T)^[t] m).testBit k = true := by
        intro t
        induction t with
        | zero => exact fun _ q => q
        | succ t ih => exact fun m q => ih _ ((step_bits _ _ _ _).2 (Or.inl q))
      exact this 4 m hk
    have down : ∀ m, (∀ i : Fin n, m.testBit i.val = true → f i ∈ H) →
        ∀ i : Fin n, (cl n T m).testBit i.val = true → f i ∈ H := by
      intro m hm
      have : ∀ t m, (∀ i : Fin n, m.testBit i.val = true → f i ∈ H) →
          ∀ i : Fin n, ((step n T)^[t] m).testBit i.val = true → f i ∈ H := by
        intro t
        induction t with
        | zero => exact fun _ q => q
        | succ t ih => exact fun m q => ih _ (gen m q)
      exact this 4 m hm
    let A := Finset.univ.filter fun m : {m // m ∈ L} => E m ≤ H
    have ne : A.Nonempty := by
      refine ⟨⟨1, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rintro x ⟨i, hi, rfl⟩
      rw [bit_one] at hi
      have : i = 0 := Fin.ext (by simpa using hi)
      rw [this, C.one]; exact H.one_mem
    obtain ⟨m, hm, max⟩ := Finset.exists_max_image A (fun m => Nat.card (E m)) ne
    rw [Finset.mem_filter] at hm
    refine ⟨m, le_antisymm hm.2 fun x hx => ?_⟩
    obtain ⟨g, rfl⟩ := C.surj x
    by_contra hg
    have mem' := (h m.1 m.2).2.2.2 g.val (List.mem_range.2 g.2)
    let m' : {m // m ∈ L} := ⟨_, mem'⟩
    have big : E m ≤ E m' := by
      rintro x ⟨i, hi, rfl⟩
      exact (fmem m' i).2 (up _ _ ((or_pow _ _ _).2 (Or.inl hi)))
    have gin : f g ∈ E m' := (fmem m' g).2 (up _ _ ((or_pow _ _ _).2 (Or.inr rfl)))
    have small : E m' ≤ H := by
      rintro x ⟨i, hi, rfl⟩
      refine down _ (fun j hj => ?_) i hi
      rcases (or_pow _ _ _).1 hj with q | q
      · exact hm.2 ((fmem m j).2 q)
      · rw [show j = g from Fin.ext q.symm]; exact hx
    have c1 := max m' (Finset.mem_filter.2 ⟨Finset.mem_univ _, small⟩)
    have c2 : Nat.card (E m) < Nat.card (E m') := by
      have : (E m : Set G) ⊂ (E m' : Set G) := ⟨big, fun q => hg (q gin)⟩
      exact Set.ncard_lt_ncard this (Set.toFinite _)
    omega
  exact ⟨Equiv.ofBijective E ⟨inj, surj⟩, mem, le⟩

def atomB (L : List ℕ) (m : ℕ) : Bool :=
  m != 1 && L.all fun t => t &&& m != t || t == 1 || t == m

def coatomB (n : ℕ) (L : List ℕ) (m : ℕ) : Bool :=
  m != 2 ^ n - 1 && L.all fun t => m &&& t != m || t == 2 ^ n - 1 || t == m

lemma counts {n : ℕ} [NeZero n] {G : Type*} [Group G] {f : Fin n → G} {T : List (List ℕ)}
    {L : List ℕ} (C : Cert f T L) (hfull : 2 ^ n - 1 ∈ L) :
    Nat.card (Subgroup G) = L.length ∧
    Nat.card {H : Subgroup G // IsAtom H} = (L.filter (atomB L)).length ∧
    Nat.card {H : Subgroup G // IsCoatom H} = (L.filter (coatomB n L)).length ∧
    (∀ k, (∀ m ∈ L, atomB L m = true ↔ (elems n m).length = k) →
      ∀ H : Subgroup G, IsAtom H ↔ Nat.card H = k) ∧
    (∀ k, (∀ m ∈ L, coatomB n L m = true ↔ (elems n m).length = k) →
      ∀ H : Subgroup G, IsCoatom H ↔ Nat.card H = k) := by
  classical
  obtain ⟨e, mem, le⟩ := maskIso C
  obtain ⟨h1, nd, h⟩ := C.closed
  have card : ∀ m, Nat.card (e m) = (elems n m.1).length := fun m => by
    have q : Nat.card (e m) = Nat.card {i : Fin n // m.1.testBit i.val = true} := by
      refine (Nat.card_congr (Equiv.ofBijective
        (fun i : {i : Fin n // m.1.testBit i.val = true} =>
          (⟨f i.1, (mem _ _).2 ⟨i.1, i.2, rfl⟩⟩ : e m)) ⟨?_, ?_⟩)).symm
      · exact fun a b q => Subtype.ext (C.inj (congrArg Subtype.val q))
      · rintro ⟨x, hx⟩
        obtain ⟨i, hi, q⟩ := (mem _ _).1 hx
        exact ⟨⟨i, hi⟩, Subtype.ext q⟩
    rw [q, Nat.card_eq_fintype_card, Fintype.card_subtype, elems,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_) (fun a _ b _ q => Fin.ext q)
      (fun b hb => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [List.mem_filter, hi]
    · simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by simp [hb.2], rfl⟩
  have eb : e ⟨1, h1⟩ = ⊥ := by
    ext x
    rw [mem, mem_bot]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [bit_one] at hi
      rw [show i = 0 from Fin.ext (by simpa using hi), C.one]
    · rintro rfl
      exact ⟨0, by simp, C.one⟩
  have et : e ⟨_, hfull⟩ = ⊤ := by
    ext x
    rw [mem]
    obtain ⟨i, rfl⟩ := C.surj x
    exact iff_of_true ⟨i, by simp [Nat.testBit_two_pow_sub_one], rfl⟩ (mem_top _)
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
  have transfer : ∀ (P : Subgroup G → Prop) (Q : ℕ → Bool),
      (∀ m, P (e m) ↔ Q m.1 = true) → Nat.card {H // P H} = (L.filter Q).length := by
    intro P Q q
    let F : {H // P H} ≃ (L.filter Q).toFinset :=
      { toFun := fun H => ⟨(e.symm H.1).1, List.mem_toFinset.2 (List.mem_filter.2
          ⟨(e.symm H.1).2, (q _).1 (by rw [e.apply_symm_apply]; exact H.2)⟩)⟩
        invFun := fun s => ⟨e ⟨s.1, (List.mem_filter.1 (List.mem_toFinset.1 s.2)).1⟩,
          (q _).2 (List.mem_filter.1 (List.mem_toFinset.1 s.2)).2⟩
        left_inv := fun H => Subtype.ext (e.apply_symm_apply _)
        right_inv := fun s => Subtype.ext (by simp) }
    rw [Nat.card_congr F, Nat.card_eq_fintype_card, Fintype.card_coe,
      List.toFinset_card_of_nodup (nd.filter _)]
  refine ⟨?_, transfer _ _ atom, transfer _ _ coatom, fun k q H => ?_, fun k q H => ?_⟩
  · rw [Nat.card_congr (e.symm.trans (Equiv.subtypeEquivRight fun m =>
      (List.mem_toFinset (l := L) (a := m)).symm)), Nat.card_eq_fintype_card, Fintype.card_coe,
      List.toFinset_card_of_nodup nd]
  · obtain ⟨m, rfl⟩ := e.surjective H
    rw [atom, card]; exact q _ m.2
  · obtain ⟨m, rfl⟩ := e.surjective H
    rw [coatom, card]; exact q _ m.2

end Lists

/-! ## Exercise 10 -/

abbrev Cy (n : ℕ) : Type := Multiplicative (ZMod n)
abbrev C42 : Type := Multiplicative (ZMod 4 × ZMod 2)
abbrev C222 : Type := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

def fC8 : Fin 8 → Cy 8 :=
  fun i => Multiplicative.ofAdd (i.val : ZMod 8)

def tC8 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7, 0], [2, 3, 4, 5, 6, 7, 0, 1], [3, 4, 5, 6, 7, 0, 1, 2], [4, 5, 6, 7, 0, 1, 2, 3], [5, 6, 7, 0, 1, 2, 3, 4], [6, 7, 0, 1, 2, 3, 4, 5], [7, 0, 1, 2, 3, 4, 5, 6]]

def lC8 : List ℕ := [1, 17, 85, 255]

lemma okC8 : Cert fC8 tC8 lC8 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC42 : Fin 8 → C42 :=
  fun i => Multiplicative.ofAdd ((i.val : ZMod 4), ((i.val / 4 : ℕ) : ZMod 2))

def tC42 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 5, 6, 7, 4], [2, 3, 0, 1, 6, 7, 4, 5], [3, 0, 1, 2, 7, 4, 5, 6], [4, 5, 6, 7, 0, 1, 2, 3], [5, 6, 7, 4, 1, 2, 3, 0], [6, 7, 4, 5, 2, 3, 0, 1], [7, 4, 5, 6, 3, 0, 1, 2]]

def lC42 : List ℕ := [1, 5, 15, 17, 65, 85, 165, 255]

lemma okC42 : Cert fC42 tC42 lC42 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC222 : Fin 8 → C222 :=
  fun i => Multiplicative.ofAdd ((i.val : ZMod 2), ((i.val / 2 : ℕ) : ZMod 2), ((i.val / 4 : ℕ) : ZMod 2))

def tC222 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7], [1, 0, 3, 2, 5, 4, 7, 6], [2, 3, 0, 1, 6, 7, 4, 5], [3, 2, 1, 0, 7, 6, 5, 4], [4, 5, 6, 7, 0, 1, 2, 3], [5, 4, 7, 6, 1, 0, 3, 2], [6, 7, 4, 5, 2, 3, 0, 1], [7, 6, 5, 4, 3, 2, 1, 0]]

def lC222 : List ℕ := [1, 3, 5, 9, 15, 17, 33, 51, 65, 85, 105, 129, 153, 165, 195, 255]

lemma okC222 : Cert fC222 tC222 lC222 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fD4 : Fin 8 → DihedralGroup 4 :=
  fun i => if i.val < 4 then .r (i.val : ZMod 4) else .sr ((i.val - 4 : ℕ) : ZMod 4)

def tD4 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 7, 4, 5, 6], [2, 3, 0, 1, 6, 7, 4, 5], [3, 0, 1, 2, 5, 6, 7, 4], [4, 5, 6, 7, 0, 1, 2, 3], [5, 6, 7, 4, 3, 0, 1, 2], [6, 7, 4, 5, 2, 3, 0, 1], [7, 4, 5, 6, 1, 2, 3, 0]]

def lD4 : List ℕ := [1, 5, 15, 17, 33, 65, 85, 129, 165, 255]

lemma okD4 : Cert fD4 tD4 lD4 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fQ2 : Fin 8 → QuaternionGroup 2 :=
  fun i => if i.val < 4 then .a (i.val : ZMod (2 * 2)) else .xa ((i.val - 4 : ℕ) : ZMod (2 * 2))

def tQ2 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7], [1, 2, 3, 0, 7, 4, 5, 6], [2, 3, 0, 1, 6, 7, 4, 5], [3, 0, 1, 2, 5, 6, 7, 4], [4, 5, 6, 7, 2, 3, 0, 1], [5, 6, 7, 4, 1, 2, 3, 0], [6, 7, 4, 5, 0, 1, 2, 3], [7, 4, 5, 6, 3, 0, 1, 2]]

def lQ2 : List ℕ := [1, 5, 15, 85, 165, 255]

lemma okQ2 : Cert fQ2 tQ2 lQ2 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def Data (G : Type) [Group G] (n a c : ℕ) : Prop :=
  Nat.card (Subgroup G) = n ∧ Nat.card {H : Subgroup G // IsAtom H} = a ∧
  Nat.card {H : Subgroup G // IsCoatom H} = c ∧
  (∀ H : Subgroup G, IsAtom H ↔ Nat.card H = 2) ∧ (∀ H : Subgroup G, IsCoatom H ↔ Nat.card H = 4)

lemma mkData {n : ℕ} [NeZero n] {G : Type} [Group G] {f : Fin n → G} {T : List (List ℕ)}
    {L : List ℕ} (C : Cert f T L) (s a c : ℕ)
    (h : 2 ^ n - 1 ∈ L ∧ L.length = s ∧ (L.filter (atomB L)).length = a ∧
      (L.filter (coatomB n L)).length = c ∧
      (∀ m ∈ L, atomB L m = true ↔ (elems n m).length = 2) ∧
      (∀ m ∈ L, coatomB n L m = true ↔ (elems n m).length = 4)) : Data G s a c := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨c1, c2, c3, c4, c5⟩ := counts C g
  exact ⟨c1.trans h1, c2.trans h2, c3.trans h3, c4 2 h4, c5 4 h5⟩

lemma dC8 : Data (Cy 8) 4 1 1 := mkData okC8 _ _ _ (by decide +kernel)
lemma dC42 : Data (C42) 8 3 3 := mkData okC42 _ _ _ (by decide +kernel)
lemma dC222 : Data (C222) 16 7 7 := mkData okC222 _ _ _ (by decide +kernel)
lemma dD4 : Data (DihedralGroup 4) 10 5 3 := mkData okD4 _ _ _ (by decide +kernel)
lemma dQ8 : Data (QuaternionGroup 2) 6 1 3 := mkData okQ2 _ _ _ (by decide +kernel)

lemma apart {G H : Type} [Group G] [Group H] (h : Nat.card (Subgroup G) ≠ Nat.card (Subgroup H)) :
    IsEmpty (Subgroup G ≃o Subgroup H) ∧ IsEmpty (G ≃* H) :=
  ⟨⟨fun e => h (Nat.card_congr e.toEquiv)⟩,
    ⟨fun e => h (Nat.card_congr e.mapSubgroup.toEquiv)⟩⟩

/-- x.grp.order.order-isomorphism.10.solution -/
theorem groups_of_order_eight :
    Data (Cy 8) 4 1 1 ∧ Data C42 8 3 3 ∧ Data C222 16 7 7 ∧ Data (DihedralGroup 4) 10 5 3 ∧
    Data (QuaternionGroup 2) 6 1 3 ∧
    (IsEmpty (Subgroup (Cy 8) ≃o Subgroup C42) ∧ IsEmpty (Cy 8 ≃* C42)) ∧
    (IsEmpty (Subgroup (Cy 8) ≃o Subgroup C222) ∧ IsEmpty (Cy 8 ≃* C222)) ∧
    (IsEmpty (Subgroup (Cy 8) ≃o Subgroup (DihedralGroup 4)) ∧
      IsEmpty (Cy 8 ≃* DihedralGroup 4)) ∧
    (IsEmpty (Subgroup (Cy 8) ≃o Subgroup (QuaternionGroup 2)) ∧
      IsEmpty (Cy 8 ≃* QuaternionGroup 2)) ∧
    (IsEmpty (Subgroup C42 ≃o Subgroup C222) ∧ IsEmpty (C42 ≃* C222)) ∧
    (IsEmpty (Subgroup C42 ≃o Subgroup (DihedralGroup 4)) ∧ IsEmpty (C42 ≃* DihedralGroup 4)) ∧
    (IsEmpty (Subgroup C42 ≃o Subgroup (QuaternionGroup 2)) ∧
      IsEmpty (C42 ≃* QuaternionGroup 2)) ∧
    (IsEmpty (Subgroup C222 ≃o Subgroup (DihedralGroup 4)) ∧ IsEmpty (C222 ≃* DihedralGroup 4)) ∧
    (IsEmpty (Subgroup C222 ≃o Subgroup (QuaternionGroup 2)) ∧
      IsEmpty (C222 ≃* QuaternionGroup 2)) ∧
    (IsEmpty (Subgroup (DihedralGroup 4) ≃o Subgroup (QuaternionGroup 2)) ∧
      IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2)) := by
  refine ⟨dC8, dC42, dC222, dD4, dQ8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply apart <;>
    simp only [dC8.1, dC42.1, dC222.1, dD4.1, dQ8.1] <;> decide

/-! ## Exercise 11 -/

section Eleven

open Arche.Drills.Items.TwentyEightGroups Arche.Lessons.Astra.ClassificationListUpTo1

def Counts (G : Type*) [Group G] (n a : ℕ) : Prop :=
  Nat.card (Subgroup G) = n ∧ Nat.card {H : Subgroup G // IsAtom H} = a

lemma mkInv {n : ℕ} [NeZero n] {G : Type*} [Group G] {f : Fin n → G} {T : List (List ℕ)}
    {L : List ℕ} (C : Cert f T L) (s a : ℕ)
    (h : 2 ^ n - 1 ∈ L ∧ L.length = s ∧ (L.filter (atomB L)).length = a) : Counts G s a := by
  obtain ⟨g, h1, h2⟩ := h
  obtain ⟨c1, c2, -⟩ := counts C g
  exact ⟨c1.trans h1, c2.trans h2⟩

def fC4 : Fin 4 → Cy 4 :=
  fun i => Multiplicative.ofAdd (i.val : ZMod 4)

def tC4 : List (List ℕ) := [[0, 1, 2, 3], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 1, 2]]

def lC4 : List ℕ := [1, 5, 15]

lemma okC4 : Cert fC4 tC4 lC4 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC2x2 : Fin 4 → Cy 2 × Cy 2 :=
  fun i => (Multiplicative.ofAdd (i.val : ZMod 2), Multiplicative.ofAdd ((i.val / 2 : ℕ) : ZMod 2))

def tC2x2 : List (List ℕ) := [[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]]

def lC2x2 : List ℕ := [1, 3, 5, 9, 15]

lemma okC2x2 : Cert fC2x2 tC2x2 lC2x2 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC6 : Fin 6 → Cy 6 :=
  fun i => Multiplicative.ofAdd (i.val : ZMod 6)

def tC6 : List (List ℕ) := [[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 0], [2, 3, 4, 5, 0, 1], [3, 4, 5, 0, 1, 2], [4, 5, 0, 1, 2, 3], [5, 0, 1, 2, 3, 4]]

def lC6 : List ℕ := [1, 9, 21, 63]

lemma okC6 : Cert fC6 tC6 lC6 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fS3 : Fin 6 → Equiv.Perm (Fin 3) :=
  ![(1 : Equiv.Perm (Fin 3)), (Equiv.swap 0 1 : Equiv.Perm (Fin 3)), (Equiv.swap 0 2 : Equiv.Perm (Fin 3)), (Equiv.swap 1 2 : Equiv.Perm (Fin 3)), (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)), (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3))]

def tS3 : List (List ℕ) := [[0, 1, 2, 3, 4, 5], [1, 0, 5, 4, 3, 2], [2, 4, 0, 5, 1, 3], [3, 5, 4, 0, 2, 1], [4, 2, 3, 1, 5, 0], [5, 3, 1, 2, 0, 4]]

def lS3 : List ℕ := [1, 3, 5, 9, 49, 63]

lemma okS3 : Cert fS3 tS3 lS3 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC9 : Fin 9 → Cy 9 :=
  fun i => Multiplicative.ofAdd (i.val : ZMod 9)

def tC9 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 3, 4, 5, 6, 7, 8, 0], [2, 3, 4, 5, 6, 7, 8, 0, 1], [3, 4, 5, 6, 7, 8, 0, 1, 2], [4, 5, 6, 7, 8, 0, 1, 2, 3], [5, 6, 7, 8, 0, 1, 2, 3, 4], [6, 7, 8, 0, 1, 2, 3, 4, 5], [7, 8, 0, 1, 2, 3, 4, 5, 6], [8, 0, 1, 2, 3, 4, 5, 6, 7]]

def lC9 : List ℕ := [1, 73, 511]

lemma okC9 : Cert fC9 tC9 lC9 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC3x3 : Fin 9 → Cy 3 × Cy 3 :=
  fun i => (Multiplicative.ofAdd (i.val : ZMod 3), Multiplicative.ofAdd ((i.val / 3 : ℕ) : ZMod 3))

def tC3x3 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8], [1, 2, 0, 4, 5, 3, 7, 8, 6], [2, 0, 1, 5, 3, 4, 8, 6, 7], [3, 4, 5, 6, 7, 8, 0, 1, 2], [4, 5, 3, 7, 8, 6, 1, 2, 0], [5, 3, 4, 8, 6, 7, 2, 0, 1], [6, 7, 8, 0, 1, 2, 3, 4, 5], [7, 8, 6, 1, 2, 0, 4, 5, 3], [8, 6, 7, 2, 0, 1, 5, 3, 4]]

def lC3x3 : List ℕ := [1, 7, 73, 161, 273, 511]

lemma okC3x3 : Cert fC3x3 tC3x3 lC3x3 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC10 : Fin 10 → Cy 10 :=
  fun i => Multiplicative.ofAdd (i.val : ZMod 10)

def tC10 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 2, 3, 4, 5, 6, 7, 8, 9, 0], [2, 3, 4, 5, 6, 7, 8, 9, 0, 1], [3, 4, 5, 6, 7, 8, 9, 0, 1, 2], [4, 5, 6, 7, 8, 9, 0, 1, 2, 3], [5, 6, 7, 8, 9, 0, 1, 2, 3, 4], [6, 7, 8, 9, 0, 1, 2, 3, 4, 5], [7, 8, 9, 0, 1, 2, 3, 4, 5, 6], [8, 9, 0, 1, 2, 3, 4, 5, 6, 7], [9, 0, 1, 2, 3, 4, 5, 6, 7, 8]]

def lC10 : List ℕ := [1, 33, 341, 1023]

lemma okC10 : Cert fC10 tC10 lC10 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fD5 : Fin 10 → DihedralGroup 5 :=
  fun i => if i.val < 5 then .r (i.val : ZMod 5) else .sr ((i.val - 5 : ℕ) : ZMod 5)

def tD5 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 2, 3, 4, 0, 9, 5, 6, 7, 8], [2, 3, 4, 0, 1, 8, 9, 5, 6, 7], [3, 4, 0, 1, 2, 7, 8, 9, 5, 6], [4, 0, 1, 2, 3, 6, 7, 8, 9, 5], [5, 6, 7, 8, 9, 0, 1, 2, 3, 4], [6, 7, 8, 9, 5, 4, 0, 1, 2, 3], [7, 8, 9, 5, 6, 3, 4, 0, 1, 2], [8, 9, 5, 6, 7, 2, 3, 4, 0, 1], [9, 5, 6, 7, 8, 1, 2, 3, 4, 0]]

def lD5 : List ℕ := [1, 31, 33, 65, 129, 257, 513, 1023]

lemma okD5 : Cert fD5 tD5 lD5 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC12 : Fin 12 → Cy 12 :=
  fun i => Multiplicative.ofAdd (i.val : ZMod 12)

def tC12 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1], [3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2], [4, 5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4], [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [11, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]]

def lC12 : List ℕ := [1, 65, 273, 585, 1365, 4095]

lemma okC12 : Cert fC12 tC12 lC12 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC6x2 : Fin 12 → Cy 6 × Cy 2 :=
  fun i => (Multiplicative.ofAdd (i.val : ZMod 6), Multiplicative.ofAdd ((i.val / 6 : ℕ) : ZMod 2))

def tC6x2 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 3, 4, 5, 0, 7, 8, 9, 10, 11, 6], [2, 3, 4, 5, 0, 1, 8, 9, 10, 11, 6, 7], [3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8], [4, 5, 0, 1, 2, 3, 10, 11, 6, 7, 8, 9], [5, 0, 1, 2, 3, 4, 11, 6, 7, 8, 9, 10], [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 6, 1, 2, 3, 4, 5, 0], [8, 9, 10, 11, 6, 7, 2, 3, 4, 5, 0, 1], [9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 1, 2], [10, 11, 6, 7, 8, 9, 4, 5, 0, 1, 2, 3], [11, 6, 7, 8, 9, 10, 5, 0, 1, 2, 3, 4]]

def lC6x2 : List ℕ := [1, 9, 21, 63, 65, 513, 585, 1365, 2709, 4095]

lemma okC6x2 : Cert fC6x2 tC6x2 lC6x2 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fA4 : Fin 12 → alternatingGroup (Fin 4) :=
  ![⟨1, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 1 * Equiv.swap 0 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 2 * Equiv.swap 0 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 1 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩, ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩]

def tA4 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 3, 9, 0, 10, 11, 2, 4, 5, 6, 7, 8], [2, 7, 4, 11, 0, 10, 5, 8, 1, 3, 6, 9], [3, 0, 6, 1, 7, 8, 9, 10, 11, 2, 4, 5], [4, 8, 0, 9, 2, 6, 10, 1, 7, 11, 5, 3], [5, 6, 8, 10, 11, 0, 1, 9, 2, 7, 3, 4], [6, 10, 7, 5, 3, 4, 8, 11, 0, 1, 9, 2], [7, 11, 3, 2, 6, 9, 4, 0, 10, 5, 8, 1], [8, 9, 11, 4, 5, 3, 0, 2, 6, 10, 1, 7], [9, 4, 10, 8, 1, 7, 11, 5, 3, 0, 2, 6], [10, 5, 1, 6, 9, 2, 7, 3, 4, 8, 11, 0], [11, 2, 5, 7, 8, 1, 3, 6, 9, 4, 0, 10]]

def lA4 : List ℕ := [1, 11, 21, 33, 129, 321, 513, 673, 3073, 4095]

lemma okA4 : Cert fA4 tA4 lA4 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fD6 : Fin 12 → DihedralGroup 6 :=
  fun i => if i.val < 6 then .r (i.val : ZMod 6) else .sr ((i.val - 6 : ℕ) : ZMod 6)

def tD6 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 3, 4, 5, 0, 11, 6, 7, 8, 9, 10], [2, 3, 4, 5, 0, 1, 10, 11, 6, 7, 8, 9], [3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8], [4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 6, 7], [5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 6], [6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 6, 5, 0, 1, 2, 3, 4], [8, 9, 10, 11, 6, 7, 4, 5, 0, 1, 2, 3], [9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 1, 2], [10, 11, 6, 7, 8, 9, 2, 3, 4, 5, 0, 1], [11, 6, 7, 8, 9, 10, 1, 2, 3, 4, 5, 0]]

def lD6 : List ℕ := [1, 9, 21, 63, 65, 129, 257, 513, 585, 1025, 1161, 1365, 2049, 2313, 2709, 4095]

lemma okD6 : Cert fD6 tD6 lD6 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fQ3 : Fin 12 → QuaternionGroup 3 :=
  fun i => if i.val < 6 then .a (i.val : ZMod (2 * 3)) else .xa ((i.val - 6 : ℕ) : ZMod (2 * 3))

def tQ3 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [1, 2, 3, 4, 5, 0, 11, 6, 7, 8, 9, 10], [2, 3, 4, 5, 0, 1, 10, 11, 6, 7, 8, 9], [3, 4, 5, 0, 1, 2, 9, 10, 11, 6, 7, 8], [4, 5, 0, 1, 2, 3, 8, 9, 10, 11, 6, 7], [5, 0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 6], [6, 7, 8, 9, 10, 11, 3, 4, 5, 0, 1, 2], [7, 8, 9, 10, 11, 6, 2, 3, 4, 5, 0, 1], [8, 9, 10, 11, 6, 7, 1, 2, 3, 4, 5, 0], [9, 10, 11, 6, 7, 8, 0, 1, 2, 3, 4, 5], [10, 11, 6, 7, 8, 9, 5, 0, 1, 2, 3, 4], [11, 6, 7, 8, 9, 10, 4, 5, 0, 1, 2, 3]]

def lQ3 : List ℕ := [1, 9, 21, 63, 585, 1161, 2313, 4095]

lemma okQ3 : Cert fQ3 tQ3 lQ3 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fC14 : Fin 14 → Cy 14 :=
  fun i => Multiplicative.ofAdd (i.val : ZMod 14)

def tC14 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2], [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3], [5, 6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4], [6, 7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5], [7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8], [10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [11, 12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], [12, 13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], [13, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]]

def lC14 : List ℕ := [1, 129, 5461, 16383]

lemma okC14 : Cert fC14 tC14 lC14 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fD7 : Fin 14 → DihedralGroup 7 :=
  fun i => if i.val < 7 then .r (i.val : ZMod 7) else .sr ((i.val - 7 : ℕ) : ZMod 7)

def tD7 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13], [1, 2, 3, 4, 5, 6, 0, 13, 7, 8, 9, 10, 11, 12], [2, 3, 4, 5, 6, 0, 1, 12, 13, 7, 8, 9, 10, 11], [3, 4, 5, 6, 0, 1, 2, 11, 12, 13, 7, 8, 9, 10], [4, 5, 6, 0, 1, 2, 3, 10, 11, 12, 13, 7, 8, 9], [5, 6, 0, 1, 2, 3, 4, 9, 10, 11, 12, 13, 7, 8], [6, 0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 7], [7, 8, 9, 10, 11, 12, 13, 0, 1, 2, 3, 4, 5, 6], [8, 9, 10, 11, 12, 13, 7, 6, 0, 1, 2, 3, 4, 5], [9, 10, 11, 12, 13, 7, 8, 5, 6, 0, 1, 2, 3, 4], [10, 11, 12, 13, 7, 8, 9, 4, 5, 6, 0, 1, 2, 3], [11, 12, 13, 7, 8, 9, 10, 3, 4, 5, 6, 0, 1, 2], [12, 13, 7, 8, 9, 10, 11, 2, 3, 4, 5, 6, 0, 1], [13, 7, 8, 9, 10, 11, 12, 1, 2, 3, 4, 5, 6, 0]]

def lD7 : List ℕ := [1, 127, 129, 257, 513, 1025, 2049, 4097, 8193, 16383]

lemma okD7 : Cert fD7 tD7 lD7 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

lemma iC4 : Counts (Cy 4) 3 1 := mkInv okC4 _ _ (by decide +kernel)
lemma iV4 : Counts (Cy 2 × Cy 2) 5 3 := mkInv okC2x2 _ _ (by decide +kernel)
lemma iC6 : Counts (Cy 6) 4 2 := mkInv okC6 _ _ (by decide +kernel)
lemma iS3 : Counts (Equiv.Perm (Fin 3)) 6 4 := mkInv okS3 _ _ (by decide +kernel)
lemma iC9 : Counts (Cy 9) 3 1 := mkInv okC9 _ _ (by decide +kernel)
lemma iC33 : Counts (Cy 3 × Cy 3) 6 4 := mkInv okC3x3 _ _ (by decide +kernel)
lemma iC10 : Counts (Cy 10) 4 2 := mkInv okC10 _ _ (by decide +kernel)
lemma iD5 : Counts (DihedralGroup 5) 8 6 := mkInv okD5 _ _ (by decide +kernel)
lemma iC12 : Counts (Cy 12) 6 2 := mkInv okC12 _ _ (by decide +kernel)
lemma iC62 : Counts (Cy 6 × Cy 2) 10 4 := mkInv okC6x2 _ _ (by decide +kernel)
lemma iA4 : Counts (alternatingGroup (Fin 4)) 10 7 := mkInv okA4 _ _ (by decide +kernel)
lemma iD6 : Counts (DihedralGroup 6) 16 8 := mkInv okD6 _ _ (by decide +kernel)
lemma iQ3 : Counts (QuaternionGroup 3) 8 2 := mkInv okQ3 _ _ (by decide +kernel)
lemma iC14 : Counts (Cy 14) 4 2 := mkInv okC14 _ _ (by decide +kernel)
lemma iD7 : Counts (DihedralGroup 7) 10 8 := mkInv okD7 _ _ (by decide +kernel)

def shared : List (Fin 28) := [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23,
  25, 26]

def table : Fin 28 → ℕ × ℕ :=
  ![(0,0), (0,0), (0,0), (3,1), (5,3), (0,0), (4,2), (6,4), (0,0), (4,1), (8,3), (16,7), (10,5),
    (6,1), (3,1), (6,4), (4,2), (8,6), (0,0), (6,2), (10,4), (10,7), (16,8), (8,2), (0,0), (4,2),
    (10,8), (0,0)]

lemma table_ok : ∀ i ∈ shared, Counts (Shared.M i) (table i).1 (table i).2 := by
  intro i hi
  simp only [shared, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iC4
  · exact iV4
  · exact iC6
  · exact iS3
  · exact ⟨dC8.1, dC8.2.1⟩
  · exact ⟨dC42.1, dC42.2.1⟩
  · exact ⟨dC222.1, dC222.2.1⟩
  · exact ⟨dD4.1, dD4.2.1⟩
  · exact ⟨dQ8.1, dQ8.2.1⟩
  · exact iC9
  · exact iC33
  · exact iC10
  · exact iD5
  · exact iC12
  · exact iC62
  · exact iA4
  · exact iD6
  · exact iQ3
  · exact iC14
  · exact iD7

lemma separated : ∀ i j : Fin 28, Shared.size i = Shared.size j → i ≠ j →
    i ∈ shared ∧ j ∈ shared ∧ table i ≠ table j := by
  unfold Shared.size shared table
  decide +kernel

lemma no_smaller (G H : Type u) [Group G] [Group H] [Finite G] [Finite H]
    (hGH : Nat.card G = Nat.card H) (h16 : Nat.card G < 16)
    (f : Subgroup G ≃o Subgroup H) : Nonempty (G ≃* H) := by
  obtain ⟨i, ⟨a⟩, -⟩ := Assembly.certificate.{u}.2.1 G (by omega)
  obtain ⟨j, ⟨b⟩, -⟩ := Assembly.certificate.{u}.2.1 H (by omega)
  by_cases hij : i = j
  · subst hij; exact ⟨a.trans b.symm⟩
  · have hs : Shared.size i = Shared.size j := by
      rw [← Shared.card, ← Shared.card, ← Nat.card_congr a.toEquiv, ← Nat.card_congr b.toEquiv,
        hGH]
    obtain ⟨si, sj, ne⟩ := separated i j hs hij
    let g : Subgroup (Shared.M i) ≃o Subgroup (Shared.M j) :=
      (a.mapSubgroup.symm.trans f).trans b.mapSubgroup
    have h1 := table_ok i si
    have h2 := table_ok j sj
    refine absurd (Prod.ext ?_ ?_) ne
    · rw [← h1.1, ← h2.1]; exact Nat.card_congr g.toEquiv
    · rw [← h1.2, ← h2.2]
      exact Nat.card_congr (g.toEquiv.subtypeEquiv fun x => (g.isAtom_iff x).symm)

/-- The modular group of order 16: `⟨k, e⟩` stands for `a ^ k * b ^ e`. -/
@[ext] structure M16 where
  k : ZMod 8
  e : ZMod 2
  deriving DecidableEq

instance : Fintype M16 :=
  Fintype.ofEquiv (ZMod 8 × ZMod 2)
    ⟨fun p => ⟨p.1, p.2⟩, fun x => (x.k, x.e), fun _ => rfl, fun _ => rfl⟩

def tw (e : ZMod 2) (l : ZMod 8) : ZMod 8 := if e = 0 then l else 5 * l

instance : Mul M16 := ⟨fun x y => ⟨x.k + tw x.e y.k, x.e + y.e⟩⟩
instance : One M16 := ⟨⟨0, 0⟩⟩
instance : Inv M16 := ⟨fun x => ⟨-tw x.e x.k, x.e⟩⟩

lemma M16.assoc : ∀ a b c : M16, a * b * c = a * (b * c) := by decide +kernel
lemma M16.one_mul' : ∀ a : M16, 1 * a = a := by decide +kernel
lemma M16.inv_mul' : ∀ a : M16, a⁻¹ * a = 1 := by decide +kernel

lemma M16.mul_one' : ∀ a : M16, a * 1 = a := by decide +kernel

instance : Group M16 where
  mul_assoc := M16.assoc
  one_mul := M16.one_mul'
  mul_one := M16.mul_one'
  inv_mul_cancel := M16.inv_mul'

abbrev A16 : Type := Cy 8 × Cy 2

def mkA (p : ZMod 8 × ZMod 2) : A16 := (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2)

def mkM (p : ZMod 8 × ZMod 2) : M16 := ⟨p.1, p.2⟩

def PL : Fin 11 → Finset (ZMod 8 × ZMod 2) :=
  ![{(0,0)}, {(0,0), (4,0)}, {(0,0), (0,1)}, {(0,0), (4,1)},
    {(0,0), (2,0), (4,0), (6,0)}, {(0,0), (2,1), (4,0), (6,1)}, {(0,0), (4,0), (0,1), (4,1)},
    {(0,0), (1,0), (2,0), (3,0), (4,0), (5,0), (6,0), (7,0)},
    {(0,0), (1,1), (2,0), (3,1), (4,0), (5,1), (6,0), (7,1)},
    {(0,0), (2,0), (4,0), (6,0), (0,1), (2,1), (4,1), (6,1)}, Finset.univ]

def coverList : List (Fin 11 × Fin 11) :=
  [(0,1), (0,2), (0,3), (1,4), (1,5), (1,6), (2,6), (3,6), (4,7), (4,8), (4,9), (5,9), (6,9),
    (7,10), (8,10), (9,10)]

lemma PL_covers : ∀ i j : Fin 11,
    (PL i ⊂ PL j ∧ ∀ k, ¬ (PL i ⊂ PL k ∧ PL k ⊂ PL j)) ↔ (i, j) ∈ coverList := by
  decide +kernel

/-- What the answer says about either of the two groups of order 16, with `g (k, e) = a^k b^e`. -/
def Sixteen (G : Type) [Group G] (g : ZMod 8 × ZMod 2 → G) (e : Fin 11 ≃ Subgroup G) : Prop :=
  Function.Bijective g ∧ Nat.card (Subgroup G) = 11 ∧
  (∀ i x, x ∈ e i ↔ ∃ p ∈ PL i, g p = x) ∧
  (∀ i j, e i ≤ e j ↔ PL i ⊆ PL j) ∧
  (∀ i j, e i ⋖ e j ↔ (i, j) ∈ coverList) ∧
  e 1 = zpowers (g (4,0)) ∧ e 2 = zpowers (g (0,1)) ∧ e 3 = zpowers (g (4,1)) ∧
  e 4 = zpowers (g (2,0)) ∧ e 5 = zpowers (g (2,1)) ∧ e 7 = zpowers (g (1,0)) ∧
  e 8 = zpowers (g (1,1)) ∧
  (∀ p, orderOf (g p) = 2 ↔ p = (4,0) ∨ p = (0,1) ∨ p = (4,1)) ∧
  (∀ p, orderOf (g p) = 4 ↔ p = (2,0) ∨ p = (6,0) ∨ p = (2,1) ∨ p = (6,1)) ∧
  (∀ p, orderOf (g p) = 8 ↔ p.1 = 1 ∨ p.1 = 3 ∨ p.1 = 5 ∨ p.1 = 7) ∧
  (∀ x : G, x ∈ e 9 ↔ x ^ 4 = 1) ∧
  (∀ H : Subgroup G, Nat.card H = 4 → ((∀ x ∈ H, x ^ 2 = 1) ↔ H = e 6)) ∧
  (∀ H : Subgroup G, Nat.card H = 8 → ((∀ x ∈ H, x ^ 4 = 1) ↔ H = e 9))

def fA16 : Fin 16 → A16 :=
  fun i => mkA ((i.val : ZMod 8), ((i.val / 8 : ℕ) : ZMod 2))

def tA16 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8], [2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9], [3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10], [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11], [5, 6, 7, 0, 1, 2, 3, 4, 13, 14, 15, 8, 9, 10, 11, 12], [6, 7, 0, 1, 2, 3, 4, 5, 14, 15, 8, 9, 10, 11, 12, 13], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14], [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7], [9, 10, 11, 12, 13, 14, 15, 8, 1, 2, 3, 4, 5, 6, 7, 0], [10, 11, 12, 13, 14, 15, 8, 9, 2, 3, 4, 5, 6, 7, 0, 1], [11, 12, 13, 14, 15, 8, 9, 10, 3, 4, 5, 6, 7, 0, 1, 2], [12, 13, 14, 15, 8, 9, 10, 11, 4, 5, 6, 7, 0, 1, 2, 3], [13, 14, 15, 8, 9, 10, 11, 12, 5, 6, 7, 0, 1, 2, 3, 4], [14, 15, 8, 9, 10, 11, 12, 13, 6, 7, 0, 1, 2, 3, 4, 5], [15, 8, 9, 10, 11, 12, 13, 14, 7, 0, 1, 2, 3, 4, 5, 6]]

def lA16 : List ℕ := [1, 17, 257, 4097, 85, 17425, 4369, 255, 43605, 21845, 65535]

lemma okA16 : Cert fA16 tA16 lA16 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def fM16 : Fin 16 → M16 :=
  fun i => mkM ((i.val : ZMod 8), ((i.val / 8 : ℕ) : ZMod 2))

def tM16 : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8], [2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9], [3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10], [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11], [5, 6, 7, 0, 1, 2, 3, 4, 13, 14, 15, 8, 9, 10, 11, 12], [6, 7, 0, 1, 2, 3, 4, 5, 14, 15, 8, 9, 10, 11, 12, 13], [7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14], [8, 13, 10, 15, 12, 9, 14, 11, 0, 5, 2, 7, 4, 1, 6, 3], [9, 14, 11, 8, 13, 10, 15, 12, 1, 6, 3, 0, 5, 2, 7, 4], [10, 15, 12, 9, 14, 11, 8, 13, 2, 7, 4, 1, 6, 3, 0, 5], [11, 8, 13, 10, 15, 12, 9, 14, 3, 0, 5, 2, 7, 4, 1, 6], [12, 9, 14, 11, 8, 13, 10, 15, 4, 1, 6, 3, 0, 5, 2, 7], [13, 10, 15, 12, 9, 14, 11, 8, 5, 2, 7, 4, 1, 6, 3, 0], [14, 11, 8, 13, 10, 15, 12, 9, 6, 3, 0, 5, 2, 7, 4, 1], [15, 12, 9, 14, 11, 8, 13, 10, 7, 4, 1, 6, 3, 0, 5, 2]]

def lM16 : List ℕ := [1, 17, 257, 4097, 85, 17425, 4369, 255, 43605, 21845, 65535]

lemma okM16 : Cert fM16 tM16 lM16 :=
  ⟨by unfold Function.Injective; decide +kernel, by unfold Function.Surjective; decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def maskOf : Fin 11 → ℕ := ![1, 17, 257, 4097, 85, 17425, 4369, 255, 43605, 21845, 65535]

lemma sixteen {G : Type} [Group G] [DecidableEq G] (g : ZMod 8 × ZMod 2 → G)
    (hg : Function.Bijective g) {f : Fin 16 → G} {T : List (List ℕ)} {L : List ℕ}
    (C : Cert f T L) (hL : L = List.ofFn maskOf)
    (hb : ∀ (i : Fin 11) (x : G), (∃ k : Fin 16, (maskOf i).testBit k.val = true ∧ f k = x) ↔
      x ∈ (PL i).image g)
    (hsub : ∀ i j, maskOf i &&& maskOf j = maskOf i ↔ PL i ⊆ PL j)
    (hinj : Function.Injective maskOf)
    (cyc : ∀ c ∈ [((1 : Fin 11), ((4,0) : ZMod 8 × ZMod 2)), (2, (0,1)), (3, (4,1)), (4, (2,0)),
        (5, (2,1)), (7, (1,0)), (8, (1,1))],
      g c.2 ∈ (PL c.1).image g ∧ ∀ x ∈ (PL c.1).image g, ∃ k : Fin 8, x = g c.2 ^ k.val)
    (o2 : ∀ p, (g p ^ 2 = 1 ∧ g p ≠ 1) ↔ p = (4,0) ∨ p = (0,1) ∨ p = (4,1))
    (o4 : ∀ p, (g p ^ 4 = 1 ∧ g p ^ 2 ≠ 1) ↔ p = (2,0) ∨ p = (6,0) ∨ p = (2,1) ∨ p = (6,1))
    (o8 : ∀ p, (g p ^ 8 = 1 ∧ g p ^ 4 ≠ 1) ↔ p.1 = 1 ∨ p.1 = 3 ∨ p.1 = 5 ∨ p.1 = 7)
    (w : ∀ x : G, x ∈ (PL 9).image g ↔ x ^ 4 = 1)
    (four : ∀ i, ((PL i).image g).card = 4 → ((∀ x ∈ (PL i).image g, x ^ 2 = 1) ↔ i = 6))
    (eight : ∀ i, ((PL i).image g).card = 8 → ((∀ x ∈ (PL i).image g, x ^ 4 = 1) ↔ i = 9)) :
    ∃ e : Fin 11 ≃ Subgroup G, Sixteen G g e := by
  obtain ⟨e0, mem0, le0⟩ := maskIso C
  have hL : ∀ m, m ∈ L ↔ ∃ i, maskOf i = m := fun m => by rw [hL, List.mem_ofFn]
  let F : Fin 11 → {m // m ∈ L} := fun i => ⟨maskOf i, (hL _).2 ⟨i, rfl⟩⟩
  have bij : Function.Bijective F := by
    refine ⟨fun i j q => hinj (congrArg Subtype.val q), fun ⟨m, hm⟩ => ?_⟩
    obtain ⟨i, q⟩ := (hL m).1 hm
    exact ⟨i, Subtype.ext q⟩
  let e : Fin 11 ≃ Subgroup G := (Equiv.ofBijective F bij).trans e0
  have mem : ∀ i x, x ∈ e i ↔ x ∈ (PL i).image g := fun i x => (mem0 (F i) x).trans (hb i x)
  have le' : ∀ i j, e i ≤ e j ↔ PL i ⊆ PL j := fun i j => (le0 (F i) (F j)).trans (hsub i j)
  have lt' : ∀ i j, e i < e j ↔ PL i ⊂ PL j := fun i j => by
    rw [lt_iff_le_not_ge, le', le']; rfl
  have card : ∀ i, Nat.card (e i) = ((PL i).image g).card := fun i => by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (mem i)), Nat.card_eq_fintype_card,
      Fintype.card_coe]
  have z : ∀ c ∈ [((1 : Fin 11), ((4,0) : ZMod 8 × ZMod 2)), (2, (0,1)), (3, (4,1)), (4, (2,0)),
      (5, (2,1)), (7, (1,0)), (8, (1,1))], e c.1 = zpowers (g c.2) := by
    intro c hc
    apply le_antisymm
    · intro x hx
      obtain ⟨k, rfl⟩ := (cyc c hc).2 x ((mem _ _).1 hx)
      exact npow_mem_zpowers _ _
    · rw [zpowers_le]; exact (mem _ _).2 (cyc c hc).1
  refine ⟨e, hg, (Nat.card_congr e.symm).trans (Nat.card_fin _), fun i x => ?_, le', fun i j => ?_,
    z (1, (4,0)) (by simp), z (2, (0,1)) (by simp), z (3, (4,1)) (by simp),
    z (4, (2,0)) (by simp), z (5, (2,1)) (by simp), z (7, (1,0)) (by simp),
    z (8, (1,1)) (by simp), fun p => ?_, fun p => ?_, fun p => ?_,
    fun x => (mem 9 x).trans (w x), fun H hH => ?_, fun H hH => ?_⟩
  · rw [mem, Finset.mem_image]
  · rw [← PL_covers]
    constructor
    · intro c
      refine ⟨(lt' _ _).1 c.1, fun k hk => ?_⟩
      exact c.2 ((lt' _ _).2 hk.1) ((lt' _ _).2 hk.2)
    · intro c
      refine ⟨(lt' _ _).2 c.1, fun H h1 h2 => ?_⟩
      obtain ⟨k, rfl⟩ := e.surjective H
      exact c.2 k ⟨(lt' _ _).1 h1, (lt' _ _).1 h2⟩
  · rw [← o2, orderOf_eq_prime_iff]
  · rw [← o4]
    constructor
    · intro q
      refine ⟨q ▸ pow_orderOf_eq_one _, fun c => ?_⟩
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one c)
      omega
    · rintro ⟨a, b⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 1) b a
  · rw [← o8]
    constructor
    · intro q
      refine ⟨q ▸ pow_orderOf_eq_one _, fun c => ?_⟩
      have := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one c)
      omega
    · rintro ⟨a, b⟩
      exact orderOf_eq_prime_pow (p := 2) (n := 2) b a
  · obtain ⟨i, rfl⟩ := e.surjective H
    rw [card] at hH
    rw [e.injective.eq_iff, ← four i hH]
    simp only [mem]
  · obtain ⟨i, rfl⟩ := e.surjective H
    rw [card] at hH
    rw [e.injective.eq_iff, ← eight i hH]
    simp only [mem]

lemma sixteenA : ∃ e : Fin 11 ≃ Subgroup A16, Sixteen A16 mkA e :=
  sixteen mkA (by unfold Function.Bijective Function.Injective Function.Surjective; decide +kernel)
    okA16 (by unfold lA16 maskOf; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

lemma sixteenM : ∃ e : Fin 11 ≃ Subgroup M16, Sixteen M16 mkM e :=
  sixteen mkM (by unfold Function.Bijective Function.Injective Function.Surjective; decide +kernel)
    okM16 (by unfold lM16 maskOf; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by unfold Function.Injective; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 8, FreeGroup.of 1 ^ 2,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 5)⁻¹}

lemma presented : Nonempty (PresentedGroup rels ≃* M16) := by
  let f : Fin 2 → M16 := ![⟨1, 0⟩, ⟨0, 1⟩]
  have hf : ∀ r ∈ rels, FreeGroup.lift f r = 1 := by
    intro r hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of] <;> decide +kernel
  let t : PresentedGroup rels →* M16 := PresentedGroup.toGroup hf
  set a : PresentedGroup rels := PresentedGroup.of 0 with ha
  set b : PresentedGroup rels := PresentedGroup.of 1 with hb
  have a8 : a ^ 8 = 1 := PresentedGroup.one_of_mem (rels := rels) (Set.mem_insert _ _)
  have b2 : b ^ 2 = 1 :=
    PresentedGroup.one_of_mem (rels := rels) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have conj : b * a * b⁻¹ = a ^ 5 := by
    have : b * a * b⁻¹ * (a ^ 5)⁻¹ = 1 := PresentedGroup.one_of_mem (rels := rels)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    exact mul_inv_eq_one.1 this
  have pa : ∀ n : ℕ, a ^ n = a ^ (n % 8) := fun n => pow_eq_pow_mod n a8
  have pb : ∀ n : ℕ, b ^ n = b ^ (n % 2) := fun n => pow_eq_pow_mod n b2
  have addA : ∀ u v : ZMod 8, a ^ (u + v).val = a ^ u.val * a ^ v.val := fun u v => by
    rw [ZMod.val_add, ← pa, pow_add]
  have addB : ∀ u v : ZMod 2, b ^ (u + v).val = b ^ u.val * b ^ v.val := fun u v => by
    rw [ZMod.val_add, ← pb, pow_add]
  have move : ∀ (e : ZMod 2) (l : ZMod 8), b ^ e.val * a ^ l.val = a ^ (tw e l).val * b ^ e.val := by
    intro e l
    have he : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
    rcases he e with rfl | rfl
    · simp [tw]
    · have h5 : (tw 1 l).val = (5 * l.val) % 8 := by
        revert l; decide
      rw [h5, ← pa, pow_mul, ← conj, conj_pow, show (1 : ZMod 2).val = 1 from rfl, pow_one,
        inv_mul_cancel_right]
  let h : M16 →* PresentedGroup rels := MonoidHom.mk' (fun x => a ^ x.k.val * b ^ x.e.val)
    (fun x y => by
      change a ^ (x.k + tw x.e y.k).val * b ^ (x.e + y.e).val =
        a ^ x.k.val * b ^ x.e.val * (a ^ y.k.val * b ^ y.e.val)
      rw [addA, addB, mul_assoc, mul_assoc, ← mul_assoc (b ^ x.e.val) (a ^ y.k.val), move,
        mul_assoc])
  have ta : t a = ⟨1, 0⟩ := PresentedGroup.toGroup.of hf
  have tb : t b = ⟨0, 1⟩ := PresentedGroup.toGroup.of hf
  have th : ∀ x, t (h x) = x := by
    intro x
    change t (a ^ x.k.val * b ^ x.e.val) = x
    rw [map_mul, map_pow, map_pow, ta, tb]
    revert x; decide +kernel
  have ht : h.comp t = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    fin_cases i
    · show h (t a) = a
      rw [ta]
      change a ^ (1 : ZMod 8).val * b ^ (0 : ZMod 2).val = a
      rw [show (1 : ZMod 8).val = 1 from rfl, ZMod.val_zero, pow_one, pow_zero, mul_one]
    · show h (t b) = b
      rw [tb]
      change a ^ (0 : ZMod 8).val * b ^ (1 : ZMod 2).val = b
      rw [show (1 : ZMod 2).val = 1 from rfl, ZMod.val_zero, pow_one, pow_zero, one_mul]
  exact ⟨⟨⟨t, h, fun x => DFunLike.congr_fun ht x, th⟩, t.map_mul⟩⟩

/-- x.grp.order.order-isomorphism.11.solution -/
theorem smallest_pair :
    (∀ (G H : Type u) [Group G] [Group H] [Finite G] [Finite H], Nat.card G = Nat.card H →
      Nat.card G < 16 → Nonempty (Subgroup G ≃o Subgroup H) → Nonempty (G ≃* H)) ∧
    (Counts (Cy 4) 3 1 ∧ Counts (Cy 2 × Cy 2) 5 3 ∧ Counts (Cy 6) 4 2 ∧ Counts (Equiv.Perm (Fin 3)) 6 4 ∧
      Counts (Cy 8) 4 1 ∧ Counts C42 8 3 ∧ Counts C222 16 7 ∧ Counts (DihedralGroup 4) 10 5 ∧
      Counts (QuaternionGroup 2) 6 1 ∧ Counts (Cy 9) 3 1 ∧ Counts (Cy 3 × Cy 3) 6 4 ∧ Counts (Cy 10) 4 2 ∧
      Counts (DihedralGroup 5) 8 6 ∧ Counts (Cy 12) 6 2 ∧ Counts (Cy 6 × Cy 2) 10 4 ∧
      Counts (DihedralGroup 6) 16 8 ∧ Counts (alternatingGroup (Fin 4)) 10 7 ∧
      Counts (QuaternionGroup 3) 8 2 ∧ Counts (Cy 14) 4 2 ∧ Counts (DihedralGroup 7) 10 8) ∧
    Nonempty (PresentedGroup rels ≃* M16) ∧
    Nat.card A16 = 16 ∧ Nat.card M16 = 16 ∧ IsEmpty (A16 ≃* M16) ∧
    (∀ p : ZMod 8 × ZMod 2, mkA p = mkA (1,0) ^ p.1.val * mkA (0,1) ^ p.2.val ∧
      mkM p = mkM (1,0) ^ p.1.val * mkM (0,1) ^ p.2.val) ∧
    (∀ x y : A16, x * y = y * x) ∧ mkM (0,1) * mkM (1,0) = mkM (5,1) ∧
    mkM (0,1) * mkM (1,0) ≠ mkM (1,0) * mkM (0,1) ∧
    (∀ k : ZMod 8, mkA (k,1) ^ 2 = mkA (2 * k, 0) ∧ mkM (k,1) ^ 2 = mkM (6 * k, 0)) ∧
    ∃ (eA : Fin 11 ≃ Subgroup A16) (eM : Fin 11 ≃ Subgroup M16),
      Sixteen A16 mkA eA ∧ Sixteen M16 mkM eM ∧
      ∃ φ : Subgroup A16 ≃o Subgroup M16, ∀ i, φ (eA i) = eM i := by
  obtain ⟨eA, hA⟩ := sixteenA
  obtain ⟨eM, hM⟩ := sixteenM
  have nc : mkM (0,1) * mkM (1,0) ≠ mkM (1,0) * mkM (0,1) := by decide +kernel
  have comm : ∀ x y : A16, x * y = y * x := fun x y => mul_comm x y
  refine ⟨fun G H _ _ _ _ h1 h2 ⟨f⟩ => no_smaller G H h1 h2 f,
    ⟨iC4, iV4, iC6, iS3, ⟨dC8.1, dC8.2.1⟩, ⟨dC42.1, dC42.2.1⟩, ⟨dC222.1, dC222.2.1⟩,
      ⟨dD4.1, dD4.2.1⟩, ⟨dQ8.1, dQ8.2.1⟩, iC9, iC33, iC10, iD5, iC12, iC62, iD6, iA4, iQ3,
      iC14, iD7⟩, presented, ?_, ?_, ⟨fun f => ?_⟩, by decide +kernel, comm, by decide +kernel, nc,
    by decide +kernel, eA, eM, hA, hM, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · apply nc
    apply f.symm.injective
    rw [map_mul, map_mul]
    exact comm _ _
  · refine ⟨⟨eA.symm.trans eM, fun {x y} => ?_⟩, fun i => by simp⟩
    obtain ⟨i, rfl⟩ := eA.surjective x
    obtain ⟨j, rfl⟩ := eA.surjective y
    show eM (eA.symm (eA i)) ≤ eM (eA.symm (eA j)) ↔ eA i ≤ eA j
    rw [eA.symm_apply_apply, eA.symm_apply_apply, hM.2.2.2.1, hA.2.2.2.1]

end Eleven

/-! ## Exercise 12 -/

def E (n : ℕ) : Multiset ℕ := n.primeFactors.val.map fun p => n.factorization p

lemma atom_iff {n : ℕ} (a : DivisorsOf n) : IsMin a ↔ a.val = 1 := by
  constructor
  · intro h
    have h1 : (⟨1, one_dvd n⟩ : DivisorsOf n) ≤ a := one_dvd a.val
    exact Nat.dvd_one.1 (h h1)
  · intro h b _
    show a.val ∣ b.val
    rw [h]; exact one_dvd _

/-- The elements other than the least one whose only atom below is `a`. -/
def T {P : Type*} [PartialOrder P] (a : P) : Set P :=
  {x | ¬ IsMin x ∧ ∀ b, (¬ IsMin b ∧ ∀ c < b, IsMin c) → b ≤ x → b = a}

def Atm {P : Type*} [PartialOrder P] (a : P) : Prop := ¬ IsMin a ∧ ∀ c < a, IsMin c

lemma isMin_map {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q) (x : P) :
    IsMin (f x) ↔ IsMin x := by
  constructor
  · intro h b hb
    exact f.le_iff_le.1 (h (f.monotone hb))
  · intro h b hb
    have := h (show f.symm b ≤ x by rw [← f.le_iff_le, f.apply_symm_apply]; exact hb)
    have := f.monotone this
    rwa [f.apply_symm_apply] at this

lemma atm_map {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q) (x : P) (h : Atm x) :
    Atm (f x) := by
  refine ⟨fun q => h.1 ((isMin_map f x).1 q), fun c hc => ?_⟩
  obtain ⟨d, rfl⟩ := f.surjective c
  exact (isMin_map f d).2 (h.2 d (f.lt_iff_lt.1 hc))

lemma T_map {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q) (a x : P) (h : x ∈ T a) :
    f x ∈ T (f a) := by
  refine ⟨fun q => h.1 ((isMin_map f x).1 q), fun b hb hbx => ?_⟩
  obtain ⟨d, rfl⟩ := f.surjective b
  have hd : Atm d := by
    have := atm_map f.symm _ hb
    rwa [f.symm_apply_apply] at this
  rw [h.2 d hd (f.le_iff_le.1 hbx)]

lemma atm_iff {n : ℕ} (hn : n ≠ 0) (a : DivisorsOf n) : Atm a ↔ a.val.Prime := by
  have ha0 : a.val ≠ 0 := fun h => hn (by have := a.dvd; rw [h] at this; exact zero_dvd_iff.1 this)
  constructor
  · rintro ⟨h1, h2⟩
    rw [atom_iff] at h1
    have hq := Nat.minFac_prime h1
    have hle : (⟨a.val.minFac, (Nat.minFac_dvd _).trans a.dvd⟩ : DivisorsOf n) ≤ a :=
      Nat.minFac_dvd _
    rcases eq_or_lt_of_le hle with h | h
    · exact (congrArg DivisorsOf.val h) ▸ hq
    · have := (atom_iff _).1 (h2 _ h)
      exact absurd this hq.ne_one
  · intro h
    refine ⟨fun q => h.ne_one ((atom_iff a).1 q), fun c hc => (atom_iff c).2 ?_⟩
    rcases h.eq_one_or_self_of_dvd c.val hc.le with q | q
    · exact q
    · exact absurd (DivisorsOf.ext q) hc.ne

lemma card_T {n : ℕ} (hn : n ≠ 0) (a : DivisorsOf n) (ha : a.val.Prime) :
    Nat.card (T a) = n.factorization a.val := by
  set p := a.val with hp
  have dv : ∀ k : Fin (n.factorization p), p ^ (k.val + 1) ∣ n := fun k =>
    (Nat.Prime.pow_dvd_iff_le_factorization ha hn).2 k.2
  have mem : ∀ k : Fin (n.factorization p), (⟨p ^ (k.val + 1), dv k⟩ : DivisorsOf n) ∈ T a := by
    intro k
    refine ⟨fun q => ?_, fun b hb hle => DivisorsOf.ext ?_⟩
    · have := (atom_iff _).1 q
      exact (Nat.one_lt_pow (Nat.succ_ne_zero _) ha.one_lt).ne' this
    · have hb' := (atm_iff hn b).1 hb
      exact (Nat.prime_dvd_prime_iff_eq hb' ha).1 (hb'.dvd_of_dvd_pow hle)
  let F : Fin (n.factorization p) → T a := fun k => ⟨_, mem k⟩
  have inj : Function.Injective F := by
    intro i j h
    have := congrArg (fun x : T a => x.1.val) h
    have := Nat.pow_right_injective ha.two_le this
    exact Fin.ext (by omega)
  have surj : Function.Surjective F := by
    rintro ⟨x, h1, h2⟩
    have hx0 : x.val ≠ 0 := fun h => hn (by
      have := x.dvd; rw [h] at this; exact zero_dvd_iff.1 this)
    have only : ∀ {d : ℕ}, d.Prime → d ∣ x.val → d = p := by
      intro d hd hdx
      have := h2 ⟨d, hdx.trans x.dvd⟩ ((atm_iff hn _).2 hd) hdx
      exact congrArg DivisorsOf.val this
    have eq := Nat.eq_prime_pow_of_unique_prime_dvd hx0 only
    set k := x.val.primeFactorsList.length
    have hk : k ≠ 0 := by
      intro h
      rw [h, pow_zero] at eq
      exact h1 ((atom_iff x).2 eq)
    have hk' : k ≤ n.factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization ha hn).1 (eq ▸ x.dvd)
    refine ⟨⟨k - 1, by omega⟩, Subtype.ext (DivisorsOf.ext ?_)⟩
    show p ^ (k - 1 + 1) = x.val
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), eq]
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨inj, surj⟩), Nat.card_fin]

lemma only_if {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (f : DivisorsOf m ≃o DivisorsOf n) :
    E m = E n := by
  have dv : ∀ p ∈ m.primeFactors, p ∣ m := fun p h => Nat.dvd_of_mem_primeFactors h
  let g : m.primeFactors → ℕ := fun p => (f ⟨p.1, dv p.1 p.2⟩).val
  have gprime : ∀ p, (g p).Prime := fun p => (atm_iff hn _).1
    (atm_map f _ ((atm_iff hm _).2 (Nat.prime_of_mem_primeFactors p.2)))
  have gexp : ∀ p, n.factorization (g p) = m.factorization p.1 := by
    intro p
    have hp := Nat.prime_of_mem_primeFactors p.2
    rw [← card_T hn (f ⟨p.1, dv p.1 p.2⟩) (gprime p), ← card_T hm ⟨p.1, dv p.1 p.2⟩ hp]
    refine (Nat.card_congr (f.toEquiv.subtypeEquiv fun x => ?_)).symm
    refine ⟨T_map f _ x, fun h => ?_⟩
    have := T_map f.symm _ _ h
    rwa [show f.symm (f.toEquiv x) = x from f.symm_apply_apply x, f.symm_apply_apply] at this
  have ginj : Function.Injective g := by
    intro p q h
    exact Subtype.ext (congrArg DivisorsOf.val (f.injective (DivisorsOf.ext h)))
  have img : m.primeFactors.attach.map ⟨g, ginj⟩ = n.primeFactors := by
    ext q
    simp only [Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨p, rfl⟩
      exact Nat.mem_primeFactors.2 ⟨gprime p, (f _).dvd, hn⟩
    · intro h
      obtain ⟨hq, hqn, -⟩ := Nat.mem_primeFactors.1 h
      have hb := (atm_iff hm _).1 (atm_map f.symm _ ((atm_iff hn ⟨q, hqn⟩).2 hq))
      refine ⟨⟨_, Nat.mem_primeFactors.2 ⟨hb, (f.symm ⟨q, hqn⟩).dvd, hm⟩⟩, ?_⟩
      exact congrArg DivisorsOf.val (f.apply_symm_apply ⟨q, hqn⟩)
  unfold E
  rw [← img, Finset.map_val, Multiset.map_map]
  conv_lhs => rw [← Finset.attach_map_val (s := m.primeFactors)]
  rw [Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun p _ => (gexp p).symm

lemma if_part {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : E m = E n) :
    Nonempty (DivisorsOf m ≃o DivisorsOf n) := by
  classical
  have fib : ∀ k, Fintype.card {p : m.primeFactors // m.factorization p.1 = k} =
      Fintype.card {p : n.primeFactors // n.factorization p.1 = k} := by
    have key : ∀ t : ℕ, ∀ k,
        Fintype.card {p : t.primeFactors // t.factorization p.1 = k} = (E t).count k := by
      intro t k
      rw [Fintype.card_subtype, E, Multiset.count_map]
      have : t.primeFactors.val = t.primeFactors.attach.val.map Subtype.val := by
        rw [Finset.attach_val, Multiset.attach_map_val]
      conv_rhs => rw [this, Multiset.filter_map, Multiset.card_map]
      rw [Finset.card_def, Finset.filter_val, Finset.univ_eq_attach]
      exact congrArg _ (Multiset.filter_congr fun x _ => eq_comm)
    intro k
    rw [key, key, h]
  let σ : m.primeFactors ≃ n.primeFactors :=
    Equiv.ofFiberEquiv (f := fun p => m.factorization p.1) (g := fun p => n.factorization p.1)
      fun k => Fintype.equivOfCardEq (fib k)
  have hσ : ∀ p, n.factorization (σ p).1 = m.factorization p.1 := fun p =>
    Equiv.ofFiberEquiv_map (f := fun p : m.primeFactors => m.factorization p.1)
      (g := fun p : n.primeFactors => n.factorization p.1)
      (fun k => Fintype.equivOfCardEq (fib k)) p
  -- transport exponent vectors along a matching of the primes
  have transport : ∀ (s t : ℕ) (hs : s ≠ 0) (ht : t ≠ 0) (τ : s.primeFactors ≃ t.primeFactors)
      (hτ : ∀ p, t.factorization (τ p).1 = s.factorization p.1),
      ∃ F : DivisorsOf s → DivisorsOf t,
        ∀ d p, (F d).val.factorization (τ p).1 = d.val.factorization p.1 := by
    intro s t hs ht τ hτ
    let G : ℕ → ℕ := fun d => ∏ p : s.primeFactors, (τ p).1 ^ d.factorization p.1
    have Gf : ∀ d (q : ℕ), (G d).factorization q =
        ∑ p : s.primeFactors, if (τ p).1 = q then d.factorization p.1 else 0 := by
      intro d q
      rw [Nat.factorization_prod fun p _ => pow_ne_zero _
        (Nat.prime_of_mem_primeFactors (τ p).2).ne_zero, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Nat.Prime.factorization_pow (Nat.prime_of_mem_primeFactors (τ p).2),
        Finsupp.single_apply]
      by_cases hq : (τ p).1 = q
      · simp [hq]
      · simp [hq, Ne.symm hq]
    have G1 : ∀ d p, (G d).factorization (τ p).1 = d.factorization p.1 := by
      intro d p
      rw [Gf, Finset.sum_eq_single p]
      · simp
      · intro b _ hb
        rw [if_neg]
        exact fun q => hb (τ.injective (Subtype.ext q))
      · simp
    have G0 : ∀ d ≠ 0, G d ≠ 0 := fun d _ => Finset.prod_ne_zero_iff.2 fun p _ =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (τ p).2).ne_zero
    have Gd : ∀ d : DivisorsOf s, G d.val ∣ t := by
      intro d
      have d0 : d.val ≠ 0 := ne_zero_of_dvd_ne_zero hs d.dvd
      rw [← Nat.factorization_le_iff_dvd (G0 _ d0) ht]
      intro q
      by_cases hq : ∃ p, (τ p).1 = q
      · obtain ⟨p, rfl⟩ := hq
        rw [G1, hτ]
        exact (Nat.factorization_le_iff_dvd d0 hs).2 d.dvd _
      · rw [Gf, Finset.sum_eq_zero fun p _ => if_neg fun h => hq ⟨p, h⟩]
        exact Nat.zero_le _
    exact ⟨fun d => ⟨G d.val, Gd d⟩, fun d p => G1 _ p⟩
  obtain ⟨F, hF⟩ := transport m n hm hn σ hσ
  obtain ⟨F', hF'⟩ := transport n m hn hm σ.symm fun q => by
    have := hσ (σ.symm q)
    rw [σ.apply_symm_apply] at this
    exact this.symm
  have le : ∀ (s : ℕ), s ≠ 0 → ∀ c d : DivisorsOf s,
      c ≤ d ↔ ∀ p : s.primeFactors, c.val.factorization p.1 ≤ d.val.factorization p.1 := by
    intro s hs c d
    have c0 : c.val ≠ 0 := ne_zero_of_dvd_ne_zero hs c.dvd
    have d0 : d.val ≠ 0 := ne_zero_of_dvd_ne_zero hs d.dvd
    rw [Arche.Lessons.GroupProofs.Foundations.LatticeOfCyclicGroup.le_iff,
      ← Nat.factorization_le_iff_dvd c0 d0]
    refine ⟨fun h p => h _, fun h q => ?_⟩
    by_cases hq : q ∈ s.primeFactors
    · exact h ⟨q, hq⟩
    · have : c.val.factorization q = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact fun hc => hq (Nat.primeFactors_mono c.dvd hs hc)
      omega
  have eqv : ∀ (s : ℕ), s ≠ 0 → ∀ c d : DivisorsOf s,
      (∀ p : s.primeFactors, c.val.factorization p.1 = d.val.factorization p.1) → c = d :=
    fun s hs c d h => le_antisymm ((le s hs c d).2 fun p => (h p).le)
      ((le s hs d c).2 fun p => (h p).ge)
  have left : ∀ d, F' (F d) = d := fun d => eqv m hm _ _ fun p => by
    have := hF' (F d) (σ p)
    rw [σ.symm_apply_apply] at this
    rw [this, hF]
  have right : ∀ d, F (F' d) = d := fun d => eqv n hn _ _ fun q => by
    have := hF (F' d) (σ.symm q)
    rw [σ.apply_symm_apply] at this
    rw [this, hF']
  refine ⟨⟨⟨F, F', left, right⟩, fun {c d} => ?_⟩⟩
  show F c ≤ F d ↔ c ≤ d
  rw [le n hn, le m hm]
  constructor
  · intro h p
    simpa [hF] using h (σ p)
  · intro h q
    have := h (σ.symm q)
    rwa [← hF c, ← hF d, σ.apply_symm_apply] at this

lemma sub_iff (G : Type u) (H : Type v) [Group G] [Group H] [IsCyclic G] [IsCyclic H] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hG : Nat.card G = m) (hH : Nat.card H = n) :
    Nonempty (Subgroup G ≃o Subgroup H) ↔ E m = E n := by
  obtain ⟨φ, -⟩ := Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors.subgroups_as_divisors.{u, 0, 0}.1
    G m hm hG
  obtain ⟨ψ, -⟩ := Arche.Lessons.GroupProofs.Order.CyclicSubgroupsAsDivisors.subgroups_as_divisors.{v, 0, 0}.1
    H n hn hH
  constructor
  · rintro ⟨f⟩
    exact only_if (by omega) (by omega) ((φ.trans f).trans ψ.symm)
  · intro h
    obtain ⟨f⟩ := if_part (by omega) (by omega) h
    exact ⟨(φ.symm.trans f).trans ψ⟩

lemma E_of {n : ℕ} (s : Finset ℕ) (f : ℕ → ℕ) (hs : ∀ p ∈ s, p.Prime) (hf : ∀ p ∈ s, f p ≠ 0)
    (h : n = ∏ p ∈ s, p ^ f p) : E n = s.val.map f := by
  have n0 : n ≠ 0 := h ▸ Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hs p hp).ne_zero
  have fac : ∀ q, n.factorization q = if q ∈ s then f q else 0 := by
    intro q
    rw [h, Nat.factorization_prod fun p hp => pow_ne_zero _ (hs p hp).ne_zero,
      Finsupp.finsetSum_apply, ← Finset.sum_ite_eq' s q f]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.Prime.factorization_pow (hs p hp), Finsupp.single_apply]
    by_cases hq : p = q
    · simp [hq]
    · simp [hq, Ne.symm hq]
  have sup : n.primeFactors = s := by
    ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, fac]
    split
    · rename_i hq; exact iff_of_true (hf q hq) hq
    · rename_i hq; exact iff_of_false (by simp) hq
  unfold E
  rw [sup]
  exact Multiset.map_congr rfl fun p hp => by rw [fac, if_pos (show p ∈ s from hp)]

/-- x.grp.order.order-isomorphism.12.solution -/
theorem cyclic_posets :
    (∀ (G : Type u) (H : Type v) [Group G] [Group H] [IsCyclic G] [IsCyclic H] (m n : ℕ),
      1 ≤ m → 1 ≤ n → Nat.card G = m → Nat.card H = n →
      (Nonempty (Subgroup G ≃o Subgroup H) ↔ E m = E n)) ∧
    E 12 = {2, 1} ∧ E 18 = {2, 1} ∧ E 20 = {2, 1} ∧ E 30 = {1, 1, 1} ∧ E 36 = {2, 2} ∧
    E 8 = {3} ∧
    ([({2, 1} : Multiset ℕ), {1, 1, 1}, {2, 2}, {3}].Pairwise (· ≠ ·)) ∧
    E 60 = {2, 1, 1} ∧ Nat.card (DivisorsOf 60) = 12 := by
  refine ⟨fun G H _ _ _ _ m n hm hn hG hH => sub_iff G H hm hn hG hH, ?_, ?_, ?_, ?_, ?_, ?_,
    by decide, ?_, ?_⟩
  · rw [E_of {2, 3} (fun p => if p = 2 then 2 else 1) (by simp; norm_num) (by simp) (by decide)]
    rfl
  · rw [E_of {3, 2} (fun p => if p = 3 then 2 else 1) (by simp; norm_num) (by simp) (by decide)]
    rfl
  · rw [E_of {2, 5} (fun p => if p = 2 then 2 else 1) (by simp; norm_num) (by simp) (by decide)]
    rfl
  · rw [E_of {2, 3, 5} (fun _ => 1) (by simp; norm_num) (by simp) (by decide)]
    rfl
  · rw [E_of {2, 3} (fun _ => 2) (by simp; norm_num) (by simp) (by decide)]
    rfl
  · rw [E_of {2} (fun _ => 3) (by simp; norm_num) (by simp) (by decide)]
    rfl
  · rw [E_of {2, 3, 5} (fun p => if p = 2 then 2 else 1) (by simp; norm_num) (by simp)
      (by decide)]
    rfl
  · have e : DivisorsOf 60 ≃ Nat.divisors 60 :=
      { toFun := fun d => ⟨d.val, Nat.mem_divisors.2 ⟨d.dvd, by decide⟩⟩
        invFun := fun d => ⟨d.1, (Nat.mem_divisors.1 d.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    decide

/-! ## Exercise 13 -/

lemma lower_card {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q) (x : P) :
    Nat.card {y // y ≤ f x} = Nat.card {y // y ≤ x} :=
  (Nat.card_congr (f.toEquiv.subtypeEquiv (p := fun y => y ≤ x) (q := fun y => y ≤ f x)
    fun _ => f.le_iff_le.symm)).symm

lemma upper_card {P Q : Type*} [PartialOrder P] [PartialOrder Q] (f : P ≃o Q) (x : P) :
    Nat.card {y // f x ≤ y} = Nat.card {y // x ≤ y} :=
  (Nat.card_congr (f.toEquiv.subtypeEquiv (p := fun y => x ≤ y) (q := fun y => f x ≤ y)
    fun _ => f.le_iff_le.symm)).symm

/-- x.grp.order.order-isomorphism.13.solution -/
theorem automorphisms :
    (∀ (C : Type u) [LinearOrder C] [Finite C] (f : C ≃o C) (x : C), f x = x) ∧
    (∀ (X : Type v) [Finite X], ∃ Φ : Equiv.Perm X ≃* (Set X ≃o Set X),
      ∀ (σ : Equiv.Perm X) (A : Set X), Φ σ A = σ '' A) ∧
    Nat.card (DivisorsOf 30 ≃o DivisorsOf 30) = 6 ∧
    Nat.card (DivisorsOf 12 ≃o DivisorsOf 12) = 1 := by
  have partb : ∀ (X : Type v) [Finite X], ∃ Φ : Equiv.Perm X ≃* (Set X ≃o Set X),
      ∀ (σ : Equiv.Perm X) (A : Set X), Φ σ A = σ '' A := by
    intro X _
    let Φ : Equiv.Perm X →* (Set X ≃o Set X) :=
      MonoidHom.mk' (fun σ => σ.toOrderIsoSet) fun σ τ =>
        DFunLike.ext _ _ fun A => (Set.image_image σ τ A).symm
    have inj : Function.Injective Φ := by
      intro σ τ h
      ext x
      have : σ '' {x} = τ '' {x} := DFunLike.congr_fun h {x}
      simpa using this
    have surj : Function.Surjective Φ := by
      intro f
      have sing : ∀ x : X, ∃ y, f {x} = {y} := fun x =>
        Set.isAtom_iff.1 ((f.isAtom_iff _).2 (Set.isAtom_singleton x))
      choose σ hσ using sing
      have σinj : Function.Injective σ := by
        intro a b h
        have : f {a} = f {b} := by rw [hσ, hσ, h]
        exact Set.singleton_injective (f.injective this)
      let s : Equiv.Perm X := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 σinj)
      refine ⟨s, DFunLike.ext _ _ fun A => ?_⟩
      show σ '' A = f A
      have sup : A = ⨆ x ∈ A, ({x} : Set X) := by simp
      conv_rhs => rw [sup]
      simp only [OrderIso.map_iSup, hσ]
      ext y
      simp [eq_comm]
    exact ⟨MulEquiv.ofBijective Φ ⟨inj, surj⟩, fun σ A => rfl⟩
  refine ⟨fun C _ _ f x => ?_, partb, ?_, ?_⟩
  · have : f = OrderIso.refl C := Subsingleton.elim _ _
    rw [this]; rfl
  · let g : Finset (Fin 3) → DivisorsOf 30 := fun s =>
      ⟨∏ i ∈ s, ![2, 3, 5] i, (show ∀ s : Finset (Fin 3), ∏ i ∈ s, ![2, 3, 5] i ∣ 30 by
        decide) s⟩
    let h : ℕ → Finset (Fin 3) := fun d => Finset.univ.filter fun i => ![2, 3, 5] i ∣ d
    have hg : ∀ s, h (g s).val = s := by
      show ∀ s : Finset (Fin 3), h (∏ i ∈ s, ![2, 3, 5] i) = s
      decide
    have gh : ∀ d : DivisorsOf 30, g (h d.val) = d := by
      intro d
      have key : ∀ x ∈ Nat.divisors 30, ∏ i ∈ h x, ![2, 3, 5] i = x := by decide
      exact DivisorsOf.ext (key _ (Nat.mem_divisors.2 ⟨d.dvd, by decide⟩))
    have gle : ∀ s t, g s ≤ g t ↔ s ≤ t := by
      show ∀ s t : Finset (Fin 3), (∏ i ∈ s, ![2, 3, 5] i) ∣ (∏ i ∈ t, ![2, 3, 5] i) ↔ s ⊆ t
      decide
    let e : Set (ULift.{v} (Fin 3)) ≃o DivisorsOf 30 :=
      (Equiv.ulift.{v}.toOrderIsoSet).trans <|
      (Fintype.finsetOrderIsoSet (α := Fin 3)).symm.trans
        ⟨⟨g, fun d => h d.val, hg, gh⟩, fun {s t} => gle s t⟩
    have c : (DivisorsOf 30 ≃o DivisorsOf 30) ≃
        (Set (ULift.{v} (Fin 3)) ≃o Set (ULift.{v} (Fin 3))) :=
      { toFun := fun f => (e.trans f).trans e.symm
        invFun := fun f => (e.symm.trans f).trans e
        left_inv := fun f => DFunLike.ext _ _ fun x => by simp
        right_inv := fun f => DFunLike.ext _ _ fun x => by simp }
    obtain ⟨Φ, -⟩ := partb (ULift.{v} (Fin 3))
    rw [Nat.card_congr (c.trans Φ.symm.toEquiv), Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  · have val : ∀ d : DivisorsOf 12, d.val ∈ Nat.divisors 12 := fun d =>
      Nat.mem_divisors.2 ⟨d.dvd, by decide⟩
    have cnt : ∀ (R : ℕ → Prop) [DecidablePred R],
        Nat.card {y : DivisorsOf 12 // R y.val} = ((Nat.divisors 12).filter R).card := by
      intro R _
      have e : {y : DivisorsOf 12 // R y.val} ≃ (Nat.divisors 12).filter R :=
        { toFun := fun y => ⟨y.1.val, Finset.mem_filter.2 ⟨val _, y.2⟩⟩
          invFun := fun y => ⟨⟨y.1, (Nat.mem_divisors.1 (Finset.mem_filter.1 y.2).1).1⟩,
            (Finset.mem_filter.1 y.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    have fix : ∀ (f : DivisorsOf 12 ≃o DivisorsOf 12) x, f x = x := by
      intro f x
      have l : ((Nat.divisors 12).filter (· ∣ (f x).val)).card =
          ((Nat.divisors 12).filter (· ∣ x.val)).card := by
        rw [← cnt, ← cnt]; exact lower_card f x
      have u : ((Nat.divisors 12).filter ((f x).val ∣ ·)).card =
          ((Nat.divisors 12).filter (x.val ∣ ·)).card := by
        rw [← cnt, ← cnt]; exact upper_card f x
      have key : ∀ a ∈ Nat.divisors 12, ∀ b ∈ Nat.divisors 12,
          ((Nat.divisors 12).filter (· ∣ a)).card = ((Nat.divisors 12).filter (· ∣ b)).card →
          ((Nat.divisors 12).filter (a ∣ ·)).card = ((Nat.divisors 12).filter (b ∣ ·)).card →
          a = b := by decide
      exact DivisorsOf.ext (key _ (val _) _ (val _) l u)
    have : Subsingleton (DivisorsOf 12 ≃o DivisorsOf 12) :=
      ⟨fun f g => DFunLike.ext _ _ fun x => (fix f x).trans (fix g x).symm⟩
    have : Nonempty (DivisorsOf 12 ≃o DivisorsOf 12) := ⟨OrderIso.refl _⟩
    exact Nat.card_of_subsingleton (OrderIso.refl _)

end Arche.Lessons.Sol.L2.B25
