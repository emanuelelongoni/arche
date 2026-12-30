import Mathlib

/-! Certificates for worked solutions of exercises on cosets, products of subgroups and the
quotient by the centre (lane 1, batch 45). -/

namespace Arche.Lessons.Sol.L1.B45

open Subgroup
open scoped Pointwise

set_option maxRecDepth 20000

/-- If the product set `HK` is the subgroup `P`, then `[P : K] = [H : H ∩ K]`. -/
lemma relIndex_of_mul {G : Type*} [Group G] (H K P : Subgroup G)
    (hP : (P : Set G) = (H : Set G) * (K : Set G)) : K.relIndex P = K.relIndex H := by
  have hHP : H ≤ P := fun x hx => by
    show x ∈ (P : Set G)
    rw [hP]; exact ⟨x, hx, 1, K.one_mem, mul_one x⟩
  let f : H ⧸ K.subgroupOf H → P ⧸ K.subgroupOf P :=
    Quotient.map' (Subgroup.inclusion hHP) (fun a b hab => by
      rw [QuotientGroup.leftRel_apply] at hab ⊢
      exact hab)
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      induction x using QuotientGroup.induction_on with
      | _ x =>
        induction y using QuotientGroup.induction_on with
        | _ y =>
          intro h
          have h' : (QuotientGroup.mk (Subgroup.inclusion hHP x) : P ⧸ K.subgroupOf P)
              = QuotientGroup.mk (Subgroup.inclusion hHP y) := h
          rw [QuotientGroup.eq] at h' ⊢
          exact h'
    · intro y
      induction y using QuotientGroup.induction_on with
      | _ y =>
        have hy : (y : G) ∈ (H : Set G) * (K : Set G) := hP ▸ y.2
        obtain ⟨h, hh, k, hk, e⟩ := hy
        refine ⟨QuotientGroup.mk ⟨h, hh⟩, ?_⟩
        show (QuotientGroup.mk (Subgroup.inclusion hHP ⟨h, hh⟩) : P ⧸ K.subgroupOf P)
          = QuotientGroup.mk y
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        have : h⁻¹ * (y : G) = k := by rw [← e]; simp
        simpa [this] using hk
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

lemma index_mul {G : Type*} [Group G] (H K P : Subgroup G)
    (hP : (P : Set G) = (H : Set G) * (K : Set G)) :
    H.index * K.index = (H ⊓ K).index * P.index := by
  have hKP : K ≤ P := fun x hx => by
    show x ∈ (P : Set G)
    rw [hP]; exact ⟨1, H.one_mem, x, hx, one_mul x⟩
  have h1 := Subgroup.relIndex_mul_index hKP
  have h2 := Subgroup.relIndex_mul_index (inf_le_left : H ⊓ K ≤ H)
  rw [Subgroup.inf_relIndex_left] at h2
  rw [relIndex_of_mul H K P hP] at h1
  rw [← h1, ← h2]; ring

/-- x.grp.cosets.poincare.12.solution -/
theorem poincare12 {G : Type*} [Group G] (A B C : Subgroup G)
    (hA : A.index ≠ 0) (hB : B.index ≠ 0) (hC : C.index ≠ 0) :
    (∀ P Q : Subgroup G, (P : Set G) = (A : Set G) * (B : Set G) → (Q : Set G) = ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) →
      A.index * B.index * C.index = (A ⊓ B ⊓ C).index * P.index * Q.index ∧
      (A ⊓ B ⊓ C).index ∣ A.index * B.index * C.index) ∧
    ((A : Set G) * (B : Set G) = (B : Set G) * (A : Set G) → C.Normal →
      (A ⊓ B ⊓ C).index ∣ A.index * B.index * C.index) := by
  have main : ∀ P Q : Subgroup G, (P : Set G) = (A : Set G) * (B : Set G) →
      (Q : Set G) = ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) →
      A.index * B.index * C.index = (A ⊓ B ⊓ C).index * P.index * Q.index ∧
      (A ⊓ B ⊓ C).index ∣ A.index * B.index * C.index := by
    intro P Q hP hQ
    have e : A.index * B.index * C.index = (A ⊓ B ⊓ C).index * P.index * Q.index := by
      rw [index_mul A B P hP, mul_right_comm, index_mul (A ⊓ B) C Q hQ]; ring
    exact ⟨e, P.index * Q.index, by rw [e, mul_assoc]⟩
  refine ⟨main, fun hAB hCn => ?_⟩
  let P : Subgroup G :=
    { carrier := (A : Set G) * (B : Set G)
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
      mul_mem' := by
        intro x y hx hy
        have : x * y ∈ ((A : Set G) * (B : Set G)) * ((A : Set G) * (B : Set G)) := Set.mul_mem_mul hx hy
        have e : ((A : Set G) * (B : Set G)) * ((A : Set G) * (B : Set G)) = (A : Set G) * (B : Set G) := by
          rw [mul_assoc, ← mul_assoc (B : Set G), ← hAB, mul_assoc (A : Set G), coe_mul_coe,
            ← mul_assoc, coe_mul_coe]
        rwa [e] at this
      inv_mem' := by
        intro x hx
        have : x⁻¹ ∈ ((A : Set G) * (B : Set G))⁻¹ := Set.inv_mem_inv.mpr hx
        rwa [mul_inv_rev, inv_coe_set, inv_coe_set, ← hAB] at this }
  exact (main P ((A ⊓ B) ⊔ C) rfl (Subgroup.mul_normal _ _)).2

/-- Every pair of left cosets has a common element exactly when `KH = G`, and so on. -/
lemma two_cosets {G : Type*} [Group G] (H K : Subgroup G) :
    (∀ x y : G, ∃ g : G, x⁻¹ * g ∈ H ∧ y⁻¹ * g ∈ K) ↔ (H : Set G) * (K : Set G) = Set.univ := by
  constructor
  · intro h
    refine Set.eq_univ_of_forall (fun z => ?_)
    obtain ⟨g, h1, h2⟩ := h 1 z
    rw [inv_one, one_mul] at h1
    exact ⟨g, h1, g⁻¹ * z, by simpa using K.inv_mem h2, by group⟩
  · intro h x y
    have : x⁻¹ * y ∈ (H : Set G) * (K : Set G) := by rw [h]; trivial
    obtain ⟨a, ha, b, hb, e⟩ := this
    have e' : a * b = x⁻¹ * y := e
    refine ⟨x * a, by simpa using ha, ?_⟩
    have : y⁻¹ * (x * a) = b⁻¹ := by
      have hy : y = x * a * b := by rw [mul_assoc, e']; group
      rw [hy]; group
    rw [this]; exact K.inv_mem hb

lemma two_index {G : Type*} [Group G] (H K : Subgroup G) (hH : H.index ≠ 0) (hK : K.index ≠ 0) :
    (H ⊓ K).index = H.index * K.index ↔ (H : Set G) * (K : Set G) = Set.univ := by
  rw [← two_cosets H K]
  have hD : (H ⊓ K).index ≠ 0 := Subgroup.index_inf_ne_zero hH hK
  have : (H ⊓ K).FiniteIndex := ⟨hD⟩
  have : H.FiniteIndex := ⟨hH⟩
  have : K.FiniteIndex := ⟨hK⟩
  let f : G ⧸ (H ⊓ K) → (G ⧸ H) × (G ⧸ K) := fun q =>
    (Subgroup.quotientMapOfLE inf_le_left q, Subgroup.quotientMapOfLE inf_le_right q)
  have hf : Function.Injective f := by
    intro p q
    induction p using QuotientGroup.induction_on with
    | _ p =>
      induction q using QuotientGroup.induction_on with
      | _ q =>
        intro h
        have h1 : (p : G ⧸ H) = q := congrArg Prod.fst h
        have h2 : (p : G ⧸ K) = q := congrArg Prod.snd h
        rw [QuotientGroup.eq] at h1 h2 ⊢
        exact ⟨h1, h2⟩
  have key : (∀ x y : G, ∃ g : G, x⁻¹ * g ∈ H ∧ y⁻¹ * g ∈ K) ↔ Function.Surjective f := by
    constructor
    · rintro h ⟨p, q⟩
      induction p using QuotientGroup.induction_on with
      | _ x =>
        induction q using QuotientGroup.induction_on with
        | _ y =>
          obtain ⟨g, h1, h2⟩ := h x y
          refine ⟨(g : G ⧸ (H ⊓ K)), Prod.ext ?_ ?_⟩
          · exact (QuotientGroup.eq.mpr h1).symm
          · exact (QuotientGroup.eq.mpr h2).symm
    · intro h x y
      obtain ⟨q, hq⟩ := h ((x : G ⧸ H), (y : G ⧸ K))
      induction q using QuotientGroup.induction_on with
      | _ g =>
        have h1 : (g : G ⧸ H) = x := congrArg Prod.fst hq
        have h2 : (g : G ⧸ K) = y := congrArg Prod.snd hq
        exact ⟨g, QuotientGroup.eq.mp h1.symm, QuotientGroup.eq.mp h2.symm⟩
  rw [key]
  have c : Nat.card ((G ⧸ H) × (G ⧸ K)) = H.index * K.index := Nat.card_prod _ _
  constructor
  · intro h
    exact (hf.bijective_of_nat_card_le (by rw [c, ← h]; exact le_of_eq rfl)).2
  · intro h
    rw [← c]; exact Nat.card_congr (Equiv.ofBijective f ⟨hf, h⟩)

/-- The criterion for several subgroups: each one times the intersection of the later ones is `G`. -/
def Chain {G : Type*} [Group G] : List (Subgroup G) → Prop
  | [] => True
  | H :: t => (H : Set G) * ((t.foldr (· ⊓ ·) ⊤ : Subgroup G) : Set G) = Set.univ ∧ Chain t

lemma several {G : Type*} [Group G] (L : List (Subgroup G)) (hL : ∀ H ∈ L, H.index ≠ 0) :
    (L.foldr (· ⊓ ·) ⊤ : Subgroup G).index ≠ 0 ∧
    (L.foldr (· ⊓ ·) ⊤ : Subgroup G).index ≤ (L.map Subgroup.index).prod ∧
    ((L.foldr (· ⊓ ·) ⊤ : Subgroup G).index = (L.map Subgroup.index).prod ↔ Chain L) := by
  induction L with
  | nil => simp [Chain]
  | cons H t ih =>
    obtain ⟨i0, ile, iiff⟩ := ih (fun K hK => hL K (List.mem_cons_of_mem _ hK))
    have hH : H.index ≠ 0 := hL H List.mem_cons_self
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, Chain]
    set I : Subgroup G := t.foldr (· ⊓ ·) ⊤ with hI
    have h0 := Subgroup.index_inf_ne_zero hH i0
    have hle : (H ⊓ I).index ≤ H.index * I.index := Subgroup.index_inf_le
    have hle2 : H.index * I.index ≤ H.index * (t.map Subgroup.index).prod :=
      Nat.mul_le_mul_left _ ile
    refine ⟨h0, hle.trans hle2, ?_⟩
    rw [← iiff, ← two_index H I hH i0]
    constructor
    · intro h
      have e1 : (H ⊓ I).index = H.index * I.index := le_antisymm hle (h ▸ hle2)
      exact ⟨e1, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hH) (e1.symm.trans h)⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]

/-- "Every three cosets have a common element". -/
def Three {G : Type*} [Group G] (A B C : Subgroup G) : Prop :=
  ∀ x y z : G, ∃ g : G, x⁻¹ * g ∈ A ∧ y⁻¹ * g ∈ B ∧ z⁻¹ * g ∈ C

lemma three_iff {G : Type*} [Group G] (A B C : Subgroup G) :
    Three A B C ↔ (A : Set G) * (B : Set G) = Set.univ ∧ ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) = Set.univ := by
  rw [← two_cosets A B, ← two_cosets (A ⊓ B) C]
  constructor
  · intro h
    constructor
    · intro x y
      obtain ⟨g, h1, h2, _⟩ := h x y 1
      exact ⟨g, h1, h2⟩
    · intro x z
      obtain ⟨g, h1, h2, h3⟩ := h x x z
      exact ⟨g, ⟨h1, h2⟩, h3⟩
  · rintro ⟨h1, h2⟩ x y z
    obtain ⟨g, a, b⟩ := h1 x y
    obtain ⟨g', ⟨c, d⟩, e⟩ := h2 g z
    refine ⟨g', ?_, ?_, e⟩
    · have := A.mul_mem a c; simpa [mul_assoc] using this
    · have := B.mul_mem b d; simpa [mul_assoc] using this

lemma three_index {G : Type*} [Group G] (A B C : Subgroup G)
    (hA : A.index ≠ 0) (hB : B.index ≠ 0) (hC : C.index ≠ 0) :
    (A ⊓ B ⊓ C).index = A.index * B.index * C.index ↔ Three A B C := by
  rw [three_iff]
  have h0 := Subgroup.index_inf_ne_zero hA hB
  have hle : (A ⊓ B ⊓ C).index ≤ (A ⊓ B).index * C.index := Subgroup.index_inf_le
  have hle2 : (A ⊓ B).index * C.index ≤ A.index * B.index * C.index :=
    Nat.mul_le_mul_right _ (Subgroup.index_inf_le)
  rw [← two_index A B hA hB, ← two_index (A ⊓ B) C h0 hC]
  constructor
  · intro h
    have e1 : (A ⊓ B ⊓ C).index = (A ⊓ B).index * C.index := le_antisymm hle (h ▸ hle2)
    exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hC) (e1.symm.trans h), e1⟩
  · rintro ⟨h1, h2⟩
    rw [h2, h1]

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
abbrev va : V4 := Multiplicative.ofAdd (1, 0)
abbrev vb : V4 := Multiplicative.ofAdd (0, 1)

def two {G : Type*} [Group G] (x : G) (hx : x * x = 1) [DecidableEq G] : Subgroup G where
  carrier := {g | g = 1 ∨ g = x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hx]
  inv_mem' := by
    rintro a (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_left hx)

def VA : Subgroup V4 := two va (by decide)
def VB : Subgroup V4 := two vb (by decide)
def VC : Subgroup V4 := two (va * vb) (by decide)

instance : DecidablePred (· ∈ VA) := fun g => inferInstanceAs (Decidable (g = 1 ∨ g = va))
instance : DecidablePred (· ∈ VB) := fun g => inferInstanceAs (Decidable (g = 1 ∨ g = vb))
instance : DecidablePred (· ∈ VC) := fun g => inferInstanceAs (Decidable (g = 1 ∨ g = va * vb))

lemma v4_facts :
    (VA : Set V4) * (VB : Set V4) = Set.univ ∧ (VB : Set V4) * (VC : Set V4) = Set.univ ∧ (VC : Set V4) * (VA : Set V4) = Set.univ ∧
    (VA : Set V4) * (VC : Set V4) = Set.univ ∧ (VB : Set V4) * (VC : Set V4) = Set.univ ∧
    VA ⊓ VB ⊓ VC = ⊥ ∧ (VA ⊓ VB ⊓ VC).index = 4 ∧ VA.index = 2 ∧ VB.index = 2 ∧ VC.index = 2 ∧
    (¬ ∃ g : V4, g ∈ VA ∧ g ∈ VB ∧ va⁻¹ * g ∈ VC) ∧
    ((VA ⊓ VB : Subgroup V4) : Set V4) * (VC : Set V4) = VC ∧ VC ≠ ⊤ ∧
    ((VA : Set V4) * (VC : Set V4)) ∩ ((VB : Set V4) * (VC : Set V4)) = Set.univ := by
  have prod : ∀ (H K : Subgroup V4) [DecidablePred (· ∈ H)] [DecidablePred (· ∈ K)],
      (∀ g : V4, ∃ h, h ∈ H ∧ ∃ k, k ∈ K ∧ h * k = g) → (H : Set V4) * (K : Set V4) = Set.univ := by
    intro H K _ _ h
    refine Set.eq_univ_of_forall (fun g => ?_)
    obtain ⟨a, ha, b, hb, e⟩ := h g
    exact ⟨a, ha, b, hb, e⟩
  have h1 : (VA : Set V4) * (VB : Set V4) = Set.univ := prod _ _ (by decide)
  have h2 : (VB : Set V4) * (VC : Set V4) = Set.univ := prod _ _ (by decide)
  have h3 : (VC : Set V4) * (VA : Set V4) = Set.univ := prod _ _ (by decide)
  have h4 : (VA : Set V4) * (VC : Set V4) = Set.univ := prod _ _ (by decide)
  have bab : VA ⊓ VB = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have : ∀ g : V4, g ∈ VA → g ∈ VB → g = 1 := by decide
    exact this g hg.1 hg.2
  have b : VA ⊓ VB ⊓ VC = ⊥ := by rw [bab, bot_inf_eq]
  have idx : ∀ (x : V4) (hx : x * x = 1), x ≠ 1 → (two x hx).index = 2 := by
    intro x hx h1'
    have c : Nat.card (two x hx) = 2 := by
      have : ((two x hx : Subgroup V4) : Set V4) = {1, x} := by
        ext g; rfl
      show Nat.card ((two x hx : Subgroup V4) : Set V4) = 2
      rw [this, Nat.card_coe_set_eq, Set.ncard_pair (Ne.symm h1')]
    have := (two x hx).card_mul_index
    rw [c, show Nat.card V4 = 4 by rw [Nat.card_eq_fintype_card]; rfl] at this
    omega
  refine ⟨h1, h2, h3, h4, h2, b, ?_, idx _ _ (by decide), idx _ _ (by decide),
    idx _ _ (by decide), by decide, ?_, ?_, ?_⟩
  · rw [b, index_bot, Nat.card_eq_fintype_card]; rfl
  · rw [bab, coe_bot, Set.singleton_one, one_mul]
  · intro h
    have : ∀ g : V4, g ∈ VC := fun g => h ▸ mem_top g
    exact absurd (this va) (by decide)
  · rw [h4, h2, Set.inter_self]

abbrev Q8 := QuaternionGroup 2
open QuaternionGroup in
abbrev qi : Q8 := a 1
open QuaternionGroup in
abbrev qj : Q8 := xa 0
open QuaternionGroup in
abbrev qk : Q8 := xa 1

/-- A subgroup given by a list of elements closed under products. -/
def ofF {G : Type*} [Group G] [Finite G] (S : Finset G) (h1 : (1 : G) ∈ S)
    (hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) : Subgroup G :=
  subgroupOfIdempotent (S : Set G) ⟨1, h1⟩ (by
    refine Set.Subset.antisymm ?_ (fun x hx => ⟨x, hx, 1, h1, mul_one x⟩)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hm a ha b hb)

lemma coe_ofF {G : Type*} [Group G] [Finite G] (S : Finset G) (h1 hm) :
    ((ofF S h1 hm : Subgroup G) : Set G) = S := rfl

lemma zp_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) (S : Finset G) (n : ℕ)
    (hn : x ^ n = 1) (hn0 : 0 < n)
    (h1 : ∀ k ∈ Finset.range n, x ^ k ∈ S) (h2 : ∀ y ∈ S, ∃ k ∈ Finset.range n, x ^ k = y) :
    ((zpowers x : Subgroup G) : Set G) = S := by
  ext y
  rw [SetLike.mem_coe, Finset.mem_coe]
  constructor
  · intro hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hy
    have hk : x ^ k = x ^ (k % (n : ℤ)).toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
      conv_lhs => rw [← Int.emod_add_mul_ediv k n]
      rw [zpow_add, zpow_mul, zpow_natCast x n, hn, one_zpow, mul_one]
    rw [hk]
    refine h1 _ (Finset.mem_range.mpr ?_)
    have := Int.emod_lt_of_pos k (show (0:ℤ) < n by omega)
    omega
  · intro hy
    obtain ⟨k, _, rfl⟩ := h2 y hy
    exact npow_mem_zpowers x k

open QuaternionGroup in
lemma q8_i : ((zpowers qi : Subgroup Q8) : Set Q8) = ({a 0, a 1, a 2, a 3} : Finset Q8) :=
  zp_eq _ _ 4 (by decide) (by decide) (by decide) (by decide)
open QuaternionGroup in
lemma q8_j : ((zpowers qj : Subgroup Q8) : Set Q8) = ({a 0, xa 0, a 2, xa 2} : Finset Q8) :=
  zp_eq _ _ 4 (by decide) (by decide) (by decide) (by decide)
open QuaternionGroup in
lemma q8_k : ((zpowers qk : Subgroup Q8) : Set Q8) = ({a 0, xa 1, a 2, xa 3} : Finset Q8) :=
  zp_eq _ _ 4 (by decide) (by decide) (by decide) (by decide)

lemma prodF {G : Type*} [Group G] [DecidableEq G] [Fintype G] (H K : Set G) (S T : Finset G)
    (hH : H = S) (hK : K = T) (h : S * T = Finset.univ) : H * K = Set.univ := by
  rw [hH, hK, ← Finset.coe_mul, h, Finset.coe_univ]

open QuaternionGroup in
lemma q8_facts :
    (zpowers qi).index = 2 ∧ (zpowers qj).index = 2 ∧ (zpowers qk).index = 2 ∧
    Nat.card (zpowers qi) = 4 ∧ Nat.card (zpowers qj) = 4 ∧ Nat.card (zpowers qk) = 4 ∧
    ((zpowers qi : Subgroup Q8) : Set Q8) * ((zpowers qj : Subgroup Q8) : Set Q8) = Set.univ ∧
    ((zpowers qj : Subgroup Q8) : Set Q8) * ((zpowers qk : Subgroup Q8) : Set Q8) = Set.univ ∧
    ((zpowers qk : Subgroup Q8) : Set Q8) * ((zpowers qi : Subgroup Q8) : Set Q8) = Set.univ ∧ Nat.card Q8 = 8 ∧
    ((zpowers qi ⊓ zpowers qj ⊓ zpowers qk : Subgroup Q8) : Set Q8) = {1, a 2} ∧
    (zpowers qi ⊓ zpowers qj ⊓ zpowers qk).index = 4 := by
  have c8 : Nat.card Q8 = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have card : ∀ (x : Q8) (S : Finset Q8), ((zpowers x : Subgroup Q8) : Set Q8) = S → S.card = 4 →
      Nat.card (zpowers x) = 4 ∧ (zpowers x).index = 2 := by
    intro x S h hs
    have c : Nat.card (zpowers x) = 4 := by
      show Nat.card ((zpowers x : Subgroup Q8) : Set Q8) = 4
      rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset, hs]
    have := (zpowers x).card_mul_index
    rw [c, c8] at this
    exact ⟨c, by omega⟩
  have ci := card _ _ q8_i (by decide)
  have cj := card _ _ q8_j (by decide)
  have ck := card _ _ q8_k (by decide)
  have inter : ((zpowers qi ⊓ zpowers qj ⊓ zpowers qk : Subgroup Q8) : Set Q8) = {1, a 2} := by
    rw [coe_inf, coe_inf, q8_i, q8_j, q8_k, ← Finset.coe_inter, ← Finset.coe_inter,
      show ({1, a 2} : Set Q8) = (({1, a 2} : Finset Q8) : Set Q8) by simp]
    congr 1
  refine ⟨ci.2, cj.2, ck.2, ci.1, cj.1, ck.1, prodF _ _ _ _ q8_i q8_j (by decide +kernel),
    prodF _ _ _ _ q8_j q8_k (by decide +kernel), prodF _ _ _ _ q8_k q8_i (by decide +kernel), c8, inter, ?_⟩
  have c : Nat.card (zpowers qi ⊓ zpowers qj ⊓ zpowers qk : Subgroup Q8) = 2 := by
    show Nat.card ((zpowers qi ⊓ zpowers qj ⊓ zpowers qk : Subgroup Q8) : Set Q8) = 2
    rw [inter, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  have := (zpowers qi ⊓ zpowers qj ⊓ zpowers qk).card_mul_index
  rw [c, c8] at this
  omega

lemma mem_zm (a x : ℤ) : x ∈ AddSubgroup.zmultiples a ↔ a ∣ x := Int.mem_zmultiples_iff

lemma sup_top (a b : ℤ) :
    AddSubgroup.zmultiples a ⊔ AddSubgroup.zmultiples b = ⊤ ↔ IsCoprime a b := by
  rw [eq_top_iff]
  constructor
  · intro h
    obtain ⟨y, hy, z, hz, e⟩ := AddSubgroup.mem_sup.mp (h (AddSubgroup.mem_top 1))
    obtain ⟨u, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    obtain ⟨v, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    exact ⟨u, v, by simpa using e⟩
  · rintro ⟨u, v, e⟩ x _
    refine AddSubgroup.mem_sup.mpr ⟨(x * u) • a, AddSubgroup.zsmul_mem_zmultiples _ _,
      (x * v) • b, AddSubgroup.zsmul_mem_zmultiples _ _, ?_⟩
    simp only [smul_eq_mul]
    linear_combination x * e

lemma inf_lcm (a b : ℕ) :
    AddSubgroup.zmultiples (a : ℤ) ⊓ AddSubgroup.zmultiples (b : ℤ)
      = AddSubgroup.zmultiples (Nat.lcm a b : ℤ) := by
  ext x
  rw [AddSubgroup.mem_inf, mem_zm, mem_zm, mem_zm, Int.natCast_dvd, Int.natCast_dvd,
    Int.natCast_dvd, Nat.lcm_dvd_iff]

lemma sup_gcd (a b : ℕ) :
    AddSubgroup.zmultiples (a : ℤ) ⊔ AddSubgroup.zmultiples (b : ℤ)
      = AddSubgroup.zmultiples (Nat.gcd a b : ℤ) := by
  apply le_antisymm
  · refine sup_le ?_ ?_ <;> rw [AddSubgroup.zmultiples_le, mem_zm]
    · exact_mod_cast Nat.gcd_dvd_left a b
    · exact_mod_cast Nat.gcd_dvd_right a b
  · rw [AddSubgroup.zmultiples_le]
    refine AddSubgroup.mem_sup.mpr ⟨(Nat.gcdA a b) • (a : ℤ), AddSubgroup.zsmul_mem_zmultiples _ _,
      (Nat.gcdB a b) • (b : ℤ), AddSubgroup.zsmul_mem_zmultiples _ _, ?_⟩
    rw [Nat.gcd_eq_gcd_ab]; simp [mul_comm]

lemma int_part (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    let A := AddSubgroup.zmultiples (a : ℤ)
    let B := AddSubgroup.zmultiples (b : ℤ)
    let C := AddSubgroup.zmultiples (c : ℤ)
    (((A ⊓ B ⊓ C).index = A.index * B.index * C.index) ↔ (A ⊔ B = ⊤ ∧ (A ⊓ B) ⊔ C = ⊤)) ∧
    ((A ⊔ B = ⊤ ∧ (A ⊓ B) ⊔ C = ⊤) ↔
      (Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a)) ∧
    ((Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a) ↔
      (A ⊔ B = ⊤ ∧ B ⊔ C = ⊤ ∧ C ⊔ A = ⊤)) ∧
    (A ⊓ B) ⊔ C = (A ⊔ C) ⊓ (B ⊔ C) ∧
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  intro A B C
  have cop : ∀ m n : ℕ, AddSubgroup.zmultiples (m : ℤ) ⊔ AddSubgroup.zmultiples (n : ℤ) = ⊤ ↔
      Nat.Coprime m n := fun m n => by rw [sup_top, Nat.isCoprime_iff_coprime]
  have dist : Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp [Nat.lcm_eq_left (Nat.gcd_dvd_right b c)]
    rcases eq_or_ne b 0 with rfl | hb
    · simp [Nat.lcm_eq_right (Nat.gcd_dvd_right a c)]
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have g1 : Nat.gcd a c ≠ 0 := Nat.gcd_ne_zero_right hc
    have g2 : Nat.gcd b c ≠ 0 := Nat.gcd_ne_zero_right hc
    have l := Nat.lcm_ne_zero ha hb
    refine Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right hc) (Nat.lcm_ne_zero g1 g2) (fun p => ?_)
    rw [Nat.factorization_gcd l hc, Nat.factorization_lcm ha hb, Nat.factorization_lcm g1 g2,
      Nat.factorization_gcd ha hc, Nat.factorization_gcd hb hc]
    simp only [Finsupp.inf_apply, Finsupp.sup_apply]
    exact inf_sup_right _ _ _
  have h2 : (A ⊔ B = ⊤ ∧ (A ⊓ B) ⊔ C = ⊤) ↔
      (Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a) := by
    show (AddSubgroup.zmultiples (a : ℤ) ⊔ AddSubgroup.zmultiples (b : ℤ) = ⊤ ∧
      (AddSubgroup.zmultiples (a : ℤ) ⊓ AddSubgroup.zmultiples (b : ℤ)) ⊔
        AddSubgroup.zmultiples (c : ℤ) = ⊤) ↔ _
    rw [inf_lcm, cop, cop]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Nat.Coprime.coprime_dvd_left (Nat.dvd_lcm_right a b) h2,
        (Nat.Coprime.coprime_dvd_left (Nat.dvd_lcm_left a b) h2).symm⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_⟩
      show Nat.gcd (Nat.lcm a b) c = 1
      rw [dist, h3.symm, h2]; rfl
  refine ⟨?_, h2, ?_, ?_, dist⟩
  · have ia : ∀ m : ℕ, (AddSubgroup.zmultiples (m : ℤ)).index = m := fun m => by
      rw [Int.index_zmultiples]; rfl
    rw [h2]
    show (AddSubgroup.zmultiples (a : ℤ) ⊓ AddSubgroup.zmultiples (b : ℤ) ⊓
      AddSubgroup.zmultiples (c : ℤ)).index = _ * _ * _ ↔ _
    rw [inf_lcm, inf_lcm, ia, show A.index = a from ia a, show B.index = b from ia b,
      show C.index = c from ia c]
    constructor
    · intro h
      have l1 : Nat.lcm (Nat.lcm a b) c ≤ Nat.lcm a b * c :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.lcm_pos ha hb) hc) (Nat.lcm_dvd_mul _ _)
      have l2 : Nat.lcm a b ≤ a * b := Nat.le_of_dvd (Nat.mul_pos ha hb) (Nat.lcm_dvd_mul _ _)
      have e1 : Nat.lcm a b = a * b :=
        le_antisymm l2 (Nat.le_of_mul_le_mul_right (h ▸ l1) hc)
      have cab : Nat.Coprime a b := by
        have := Nat.gcd_mul_lcm a b
        rw [e1] at this
        exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ha hb) (by rw [this, one_mul])
      have e2 : Nat.Coprime (a * b) c := by
        have h' : Nat.lcm (Nat.lcm a b) c = Nat.lcm a b * c := by rw [h, e1]
        have := Nat.gcd_mul_lcm (Nat.lcm a b) c
        rw [h'] at this
        have g : Nat.gcd (Nat.lcm a b) c = 1 :=
          Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.lcm_pos ha hb) hc) (by rw [this, one_mul])
        rwa [e1] at g
      rw [Nat.coprime_mul_iff_left] at e2
      exact ⟨cab, e2.2, e2.1.symm⟩
    · rintro ⟨h1, h2, h3⟩
      rw [h1.lcm_eq_mul, (Nat.Coprime.mul_left h3.symm h2).lcm_eq_mul]
  · show _ ↔ (AddSubgroup.zmultiples (a : ℤ) ⊔ AddSubgroup.zmultiples (b : ℤ) = ⊤ ∧
      AddSubgroup.zmultiples (b : ℤ) ⊔ AddSubgroup.zmultiples (c : ℤ) = ⊤ ∧
      AddSubgroup.zmultiples (c : ℤ) ⊔ AddSubgroup.zmultiples (a : ℤ) = ⊤)
    rw [cop, cop, cop]
  · show (AddSubgroup.zmultiples (a : ℤ) ⊓ AddSubgroup.zmultiples (b : ℤ)) ⊔
        AddSubgroup.zmultiples (c : ℤ) =
      (AddSubgroup.zmultiples (a : ℤ) ⊔ AddSubgroup.zmultiples (c : ℤ)) ⊓
      (AddSubgroup.zmultiples (b : ℤ) ⊔ AddSubgroup.zmultiples (c : ℤ))
    rw [inf_lcm, sup_gcd, sup_gcd, sup_gcd, inf_lcm, dist]

/-- A witness needs three different proper subgroups, so order at least four. -/
lemma small_witness {G : Type*} [Group G] (A B C : Subgroup G)
    (hA : A.index ≠ 0) (hB : B.index ≠ 0) (hC : C.index ≠ 0)
    (ab : (A : Set G) * (B : Set G) = Set.univ) (bc : (B : Set G) * (C : Set G) = Set.univ)
    (ca : (C : Set G) * (A : Set G) = Set.univ)
    (bad : (A ⊓ B ⊓ C).index ≠ A.index * B.index * C.index) :
    (A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤) ∧ (A ≠ B ∧ B ≠ C ∧ C ≠ A) ∧ (Finite G → 4 ≤ Nat.card G) := by
  have key : ∀ X Y Z : Subgroup G, Y.index ≠ 0 → Z.index ≠ 0 → (Y : Set G) * (Z : Set G) = Set.univ →
      X = ⊤ → (X ⊓ Y ⊓ Z).index = X.index * Y.index * Z.index := by
    intro X Y Z hY hZ h e
    subst e
    rw [top_inf_eq, index_top, one_mul]
    exact (two_index Y Z hY hZ).mpr h
  have nA : A ≠ ⊤ := fun e => bad (key A B C hB hC bc e)
  have nB : B ≠ ⊤ := fun e => bad (by
    have := key B C A hC hA ca e
    rw [show A ⊓ B ⊓ C = B ⊓ C ⊓ A by ac_rfl, this]; ring)
  have nC : C ≠ ⊤ := fun e => bad (by
    have := key C A B hA hB ab e
    rw [show A ⊓ B ⊓ C = C ⊓ A ⊓ B by ac_rfl, this]; ring)
  have ne : ∀ X Y : Subgroup G, (X : Set G) * (Y : Set G) = Set.univ → X ≠ ⊤ → X ≠ Y := by
    intro X Y h nX e
    subst e
    rw [coe_mul_coe] at h
    exact nX (coe_eq_univ.mp h)
  have dAB := ne A B ab nA
  have dBC := ne B C bc nB
  have dCA := ne C A ca nC
  refine ⟨⟨nA, nB, nC⟩, ⟨dAB, dBC, dCA⟩, fun _ => ?_⟩
  by_contra h
  have h0 : 0 < Nat.card G := Nat.card_pos
  have bot : ∀ X : Subgroup G, X ≠ ⊤ → X = ⊥ := by
    intro X hX
    have d := X.card_subgroup_dvd_card
    have lt : Nat.card X ≠ Nat.card G := fun e => hX (eq_top_of_card_eq X e)
    have : Nat.card X = 1 := by
      have le := Nat.le_of_dvd h0 d
      have pos : 0 < Nat.card X := Nat.card_pos
      have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
      rcases this with e | e | e
      · omega
      · rw [e] at d le lt; omega
      · rw [e] at d le lt
        rcases (Nat.dvd_prime Nat.prime_three).mp d with h' | h' <;> omega
    exact eq_bot_of_card_eq X this
  exact dAB ((bot A nA).trans (bot B nB).symm)

/-- x.grp.cosets.poincare.13.solution -/
theorem poincare13 :
    (∀ (G : Type*) [Group G] (A B C : Subgroup G), A.index ≠ 0 → B.index ≠ 0 → C.index ≠ 0 →
      ((A ⊓ B ⊓ C).index = A.index * B.index * C.index ↔
        ∀ x y z : G, ∃ g : G, x⁻¹ * g ∈ A ∧ y⁻¹ * g ∈ B ∧ z⁻¹ * g ∈ C)) ∧
    (∀ (G : Type*) [Group G] (A B C : Subgroup G),
      ((∀ x y z : G, ∃ g : G, x⁻¹ * g ∈ A ∧ y⁻¹ * g ∈ B ∧ z⁻¹ * g ∈ C) ↔
        ((A : Set G) * (B : Set G) = Set.univ ∧ ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) = Set.univ)) ∧
      (((A : Set G) * (B : Set G) = Set.univ ∧ ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) = Set.univ) ↔
        ((A : Set G) * (C : Set G) = Set.univ ∧ ((A ⊓ C : Subgroup G) : Set G) * (B : Set G) = Set.univ)) ∧
      (((A : Set G) * (B : Set G) = Set.univ ∧ ((A ⊓ B : Subgroup G) : Set G) * (C : Set G) = Set.univ) ↔
        ((B : Set G) * (C : Set G) = Set.univ ∧ ((B ⊓ C : Subgroup G) : Set G) * (A : Set G) = Set.univ))) ∧
    (∃ A B C : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      Nat.card A = 2 ∧ Nat.card B = 2 ∧ Nat.card C = 2 ∧
      (A : Set (Multiplicative (ZMod 2 × ZMod 2))) * (B : Set (Multiplicative (ZMod 2 × ZMod 2))) = Set.univ ∧
      (B : Set (Multiplicative (ZMod 2 × ZMod 2))) * (C : Set (Multiplicative (ZMod 2 × ZMod 2))) = Set.univ ∧
      (C : Set (Multiplicative (ZMod 2 × ZMod 2))) * (A : Set (Multiplicative (ZMod 2 × ZMod 2))) = Set.univ ∧
      A ⊓ B ⊓ C = ⊥ ∧ (A ⊓ B ⊓ C).index = 4 ∧ A.index * B.index * C.index = 8 ∧
      (∃ a ∈ A, ¬ ∃ g, g ∈ A ∧ g ∈ B ∧ a⁻¹ * g ∈ C) ∧
      ((A ⊓ B : Subgroup _) : Set (Multiplicative (ZMod 2 × ZMod 2))) * (C : Set (Multiplicative (ZMod 2 × ZMod 2))) = C ∧ C ≠ ⊤ ∧
      ((A : Set (Multiplicative (ZMod 2 × ZMod 2))) * (C : Set (Multiplicative (ZMod 2 × ZMod 2)))) ∩ ((B : Set _) * (C : Set _)) = Set.univ) ∧
    (∃ I J K : Subgroup (QuaternionGroup 2),
      I = zpowers (QuaternionGroup.a 1) ∧ J = zpowers (QuaternionGroup.xa 0) ∧
      K = zpowers (QuaternionGroup.xa 1) ∧
      Nat.card I = 4 ∧ Nat.card J = 4 ∧ Nat.card K = 4 ∧ I.index = 2 ∧ J.index = 2 ∧ K.index = 2 ∧
      (I : Set (QuaternionGroup 2)) * (J : Set (QuaternionGroup 2)) = Set.univ ∧ (J : Set (QuaternionGroup 2)) * (K : Set (QuaternionGroup 2)) = Set.univ ∧
      (K : Set (QuaternionGroup 2)) * (I : Set (QuaternionGroup 2)) = Set.univ ∧
      ((I ⊓ J ⊓ K : Subgroup (QuaternionGroup 2)) : Set (QuaternionGroup 2))
        = {1, QuaternionGroup.a 2} ∧
      (I ⊓ J ⊓ K).index = 4 ∧ (I ⊓ J ⊓ K).index < I.index * J.index * K.index) ∧
    (∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      let A := AddSubgroup.zmultiples (a : ℤ);
      let B := AddSubgroup.zmultiples (b : ℤ);
      let C := AddSubgroup.zmultiples (c : ℤ);
      (((A ⊓ B ⊓ C).index = A.index * B.index * C.index) ↔ (A ⊔ B = ⊤ ∧ (A ⊓ B) ⊔ C = ⊤)) ∧
      ((A ⊔ B = ⊤ ∧ (A ⊓ B) ⊔ C = ⊤) ↔
        (Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a)) ∧
      ((Nat.Coprime a b ∧ Nat.Coprime b c ∧ Nat.Coprime c a) ↔
        (A ⊔ B = ⊤ ∧ B ⊔ C = ⊤ ∧ C ⊔ A = ⊤)) ∧
      (A ⊓ B) ⊔ C = (A ⊔ C) ⊓ (B ⊔ C) ∧
      Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c)) ∧
    (∀ (G : Type*) [Group G] (L : List (Subgroup G)), (∀ H ∈ L, H.index ≠ 0) →
      ((L.foldr (· ⊓ ·) ⊤ : Subgroup G).index = (L.map Subgroup.index).prod ↔ Chain L)) ∧
    (∀ (G : Type*) [Group G] (A B C : Subgroup G), A.index ≠ 0 → B.index ≠ 0 → C.index ≠ 0 →
      (A : Set G) * (B : Set G) = Set.univ → (B : Set G) * (C : Set G) = Set.univ → (C : Set G) * (A : Set G) = Set.univ →
      (A ⊓ B ⊓ C).index ≠ A.index * B.index * C.index →
      (A ≠ ⊤ ∧ B ≠ ⊤ ∧ C ≠ ⊤) ∧ (A ≠ B ∧ B ≠ C ∧ C ≠ A) ∧ (Finite G → 4 ≤ Nat.card G)) := by
  refine ⟨fun G _ A B C hA hB hC => three_index A B C hA hB hC, ?_, ?_, ?_, int_part,
    fun G _ L hL => (several L hL).2.2, fun G _ => small_witness⟩
  · intro G _ A B C
    have swap : ∀ X Y Z : Subgroup G, Three X Y Z → Three X Z Y ∧ Three Y Z X := by
      intro X Y Z h
      constructor
      · intro x y z
        obtain ⟨g, a, b, c⟩ := h x z y
        exact ⟨g, a, c, b⟩
      · intro x y z
        obtain ⟨g, a, b, c⟩ := h z x y
        exact ⟨g, b, c, a⟩
    refine ⟨three_iff A B C, ?_, ?_⟩
    · rw [← three_iff, ← three_iff]
      exact ⟨fun h => (swap _ _ _ h).1, fun h => (swap _ _ _ h).1⟩
    · rw [← three_iff, ← three_iff]
      exact ⟨fun h => (swap _ _ _ h).2, fun h => (swap _ _ _ (swap _ _ _ h).2).2⟩
  · obtain ⟨h1, h2, h3, _, _, h6, h7, i1, i2, i3, h8, h9, h10, h11⟩ := v4_facts
    have c : ∀ X : Subgroup V4, X.index = 2 → Nat.card X = 2 := by
      intro X hX
      have := X.card_mul_index
      rw [hX, show Nat.card V4 = 4 by rw [Nat.card_eq_fintype_card]; rfl] at this
      omega
    exact ⟨VA, VB, VC, c _ i1, c _ i2, c _ i3, h1, h2, h3, h6, h7, by rw [i1, i2, i3],
      ⟨va, Or.inr rfl, h8⟩, h9, h10, h11⟩
  · obtain ⟨a1, a2, a3, b1, b2, b3, p1, p2, p3, _, q, r⟩ := q8_facts
    exact ⟨_, _, _, rfl, rfl, rfl, b1, b2, b3, a1, a2, a3, p1, p2, p3, q, r,
      by rw [r, a1, a2, a3]; decide⟩

lemma partA : ∀ (G : Type*) [Group G] (r : ℕ) (g : Fin r → G), closure (Set.range g) = ⊤ →
    ∀ n : ℕ, 1 ≤ n → {H : Subgroup G | H.index = n}.Finite ∧
      {H : Subgroup G | H.index = n}.ncard ≤ (n.factorial) ^ r := by
  intro G _ r g hg n hn
  have : ∀ H : {H : Subgroup G | H.index = n}, ∃ ρ : G →* Equiv.Perm (Fin n),
      ∀ x, x ∈ H.1 ↔ ρ x ⟨0, hn⟩ = ⟨0, hn⟩ := by
    rintro ⟨H, hH⟩
    have hH' : H.index = n := hH
    have : H.FiniteIndex := ⟨by omega⟩
    let e0 : G ⧸ H ≃ Fin n := Finite.equivFinOfCardEq hH'
    let e : G ⧸ H ≃ Fin n := e0.trans (Equiv.swap (e0 ((1 : G) : G ⧸ H)) ⟨0, hn⟩)
    have e1 : e ((1 : G) : G ⧸ H) = ⟨0, hn⟩ := by simp [e]
    refine ⟨(e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ H)), fun x => ?_⟩
    have : ((e.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ H))) x ⟨0, hn⟩
        = e (x • ((1 : G) : G ⧸ H)) := by
      show e (MulAction.toPermHom G (G ⧸ H) x (e.symm ⟨0, hn⟩)) = _
      rw [← e1, e.symm_apply_apply]; rfl
    rw [this, ← e1, e.apply_eq_iff_eq]
    show x ∈ H ↔ ((x * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    rw [QuotientGroup.eq]
    simp
  choose ρ hρ using this
  let F : {H : Subgroup G | H.index = n} → (Fin r → Equiv.Perm (Fin n)) := fun H i => ρ H (g i)
  have inj : Function.Injective F := by
    intro H K h
    have e : ρ H = ρ K := MonoidHom.eq_of_eqOn_dense hg (by
      rintro _ ⟨i, rfl⟩
      exact congrFun h i)
    apply Subtype.ext
    ext x
    rw [hρ H, hρ K, e]
  have fin : Finite {H : Subgroup G | H.index = n} := Finite.of_injective F inj
  refine ⟨Set.toFinite _, ?_⟩
  have := Nat.card_le_card_of_injective F inj
  rw [Nat.card_fun, Nat.card_perm] at this
  simpa using this

/-- x.grp.cosets.poincare.16.solution -/
theorem poincare16 :
    (∀ (G : Type*) [Group G] (r : ℕ) (g : Fin r → G), closure (Set.range g) = ⊤ → ∀ n : ℕ, 1 ≤ n →
      ({H : Subgroup G | H.index = n}.Finite ∧
        {H : Subgroup G | H.index = n}.ncard ≤ (n.factorial) ^ r) ∧
      (sInf {H : Subgroup G | H.index ≠ 0 ∧ H.index ≤ n}).Normal ∧
      (sInf {H : Subgroup G | H.index ≠ 0 ∧ H.index ≤ n}).index ≠ 0) ∧
    ({H : Subgroup (Multiplicative (ℕ → ZMod 2)) | H.index = 2}.Infinite ∧
      sInf {H : Subgroup (Multiplicative (ℕ → ZMod 2)) | H.index ≠ 0 ∧ H.index ≤ 2} = ⊥ ∧
      (⊥ : Subgroup (Multiplicative (ℕ → ZMod 2))).index = 0 ∧
      Infinite (Multiplicative (ℕ → ZMod 2)) ∧ ¬ Group.FG (Multiplicative (ℕ → ZMod 2))) := by
  constructor
  · intro G _ r g hg n hn
    refine ⟨partA G r g hg n hn, ?_, ?_⟩
    · constructor
      intro m hm x
      rw [mem_sInf] at hm ⊢
      intro H hH
      let c : G ≃* G := MulAut.conj x
      have h1 : (H.comap c.toMonoidHom).index = H.index :=
        index_comap_of_surjective H c.surjective
      have := hm (H.comap c.toMonoidHom) ⟨by rw [h1]; exact hH.1, by rw [h1]; exact hH.2⟩
      simpa [c] using this
    · have fin : {H : Subgroup G | H.index ≠ 0 ∧ H.index ≤ n}.Finite := by
        refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_Icc 1 n)
          (fun k hk => (partA G r g hg k hk.1).1)) (fun H hH => ?_)
        simp only [Set.mem_iUnion]
        exact ⟨H.index, ⟨Nat.one_le_iff_ne_zero.mpr hH.1, hH.2⟩, rfl⟩
      have := fin.to_subtype
      rw [sInf_eq_iInf']
      exact index_iInf_ne_zero (fun H => H.2.1)
  · let E : ℕ → Multiplicative (ℕ → ZMod 2) →* Multiplicative (ZMod 2) := fun i =>
      AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ZMod 2) i)
    have surj : ∀ i, Function.Surjective (E i) := fun i y =>
      ⟨Multiplicative.ofAdd (fun _ => y.toAdd), rfl⟩
    have idx : ∀ i, (E i).ker.index = 2 := by
      intro i
      rw [index_ker, MonoidHom.range_eq_top.mpr (surj i), card_top, Nat.card_eq_fintype_card]
      rfl
    have memk : ∀ i x, x ∈ (E i).ker ↔ x.toAdd i = 0 := fun i x => Iff.rfl
    have inj : Function.Injective (fun i => (E i).ker) := by
      intro i j h
      by_contra ne
      have h1 : Multiplicative.ofAdd (Pi.single j 1 : ℕ → ZMod 2) ∈ (E i).ker := by
        rw [memk]; simp [ne]
      have h' : (E i).ker = (E j).ker := h
      rw [h', memk] at h1
      simp at h1
    have inf : sInf {H : Subgroup (Multiplicative (ℕ → ZMod 2)) | H.index ≠ 0 ∧ H.index ≤ 2}
        = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [mem_sInf] at hx
      rw [mem_bot]
      apply Multiplicative.toAdd.injective
      funext i
      exact (memk i x).mp (hx _ ⟨by rw [idx i]; decide, by rw [idx i]⟩)
    have infin : Infinite (Multiplicative (ℕ → ZMod 2)) :=
      inferInstanceAs (Infinite (ℕ → ZMod 2))
    have many : {H : Subgroup (Multiplicative (ℕ → ZMod 2)) | H.index = 2}.Infinite :=
      Set.infinite_of_injective_forall_mem inj idx
    refine ⟨many, inf, ?_, infin, ?_⟩
    · rw [index_bot]; exact Nat.card_eq_zero_of_infinite
    · intro h
      obtain ⟨T, hT, fin⟩ := Group.fg_iff.mp h
      let S : Finset _ := fin.toFinset
      have hS : Subgroup.closure (S : Set (Multiplicative (ℕ → ZMod 2))) = ⊤ := by
        rw [show (S : Set _) = T from fin.coe_toFinset]; exact hT
      let g : Fin S.card → Multiplicative (ℕ → ZMod 2) := fun i => (S.equivFin.symm i).1
      have hr : Set.range g = (S : Set _) := by
        ext x
        constructor
        · rintro ⟨i, rfl⟩; exact (S.equivFin.symm i).2
        · intro hx; exact ⟨S.equivFin ⟨x, hx⟩, by simp [g]⟩
      exact many (partA _ _ g (by rw [hr]; exact hS) 2 (by decide)).1

abbrev S3 := Equiv.Perm (Fin 3)
abbrev t12 : S3 := Equiv.swap 0 1
abbrev t13 : S3 := Equiv.swap 0 2
abbrev t23 : S3 := Equiv.swap 1 2

lemma zp2 {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) (h : x ^ 2 = 1) :
    ((zpowers x : Subgroup G) : Set G) = ({1, x} : Finset G) :=
  zp_eq x _ 2 h (by decide)
    (fun k hk => by
      have : k = 0 ∨ k = 1 := by simp at hk; omega
      rcases this with rfl | rfl <;> simp)
    (fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact ⟨0, by simp, pow_zero x⟩
      · rw [Finset.mem_singleton] at hy
        exact ⟨1, by simp, by rw [pow_one, hy]⟩)

lemma prod_zp {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x y : G) (hx : x ^ 2 = 1)
    (hy : y ^ 2 = 1) :
    ((zpowers x : Subgroup G) : Set G) * ((zpowers y : Subgroup G) : Set G)
      = (({1, x} * {1, y} : Finset G) : Set G) := by
  rw [zp2 x hx, zp2 y hy, Finset.coe_mul]

lemma no_sub_of_card {G : Type*} [Group G] [Finite G] (S : Finset G) (h : ¬ S.card ∣ Nat.card G) :
    ¬ ∃ P : Subgroup G, (P : Set G) = (S : Set G) := by
  rintro ⟨P, hP⟩
  have c : Nat.card P = S.card := by
    show Nat.card (P : Set G) = _
    rw [hP, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact h (c ▸ P.card_subgroup_dvd_card)

lemma card_S3 : Nat.card S3 = 6 := by
  rw [Nat.card_eq_fintype_card]; rfl

lemma s3_pair (x y : S3) (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (h4 : ({1, x} * {1, y} : Finset S3).card = 4) :
    (((zpowers x : Subgroup S3) : Set S3) * ((zpowers y : Subgroup S3) : Set S3)).ncard = 4 ∧
    ¬ ∃ P : Subgroup S3, (P : Set S3) =
      ((zpowers x : Subgroup S3) : Set S3) * ((zpowers y : Subgroup S3) : Set S3) := by
  rw [prod_zp x y hx hy]
  refine ⟨by rw [Set.ncard_coe_finset, h4], no_sub_of_card _ ?_⟩
  rw [h4, card_S3]; decide

lemma comm_of_card_le_five (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 5) :
    ∀ a b : G, a * b = b * a := by
  have h0 : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → ∀ a b : G, a * b = b * a := by
    intro p hp e a b
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic G := isCyclic_of_prime_card e
    let := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with e | e | e | e | e
  · have := (Nat.card_eq_one_iff_unique.mp e).1
    intro a b; exact Subsingleton.elim _ _
  · exact cyc 2 Nat.prime_two e
  · exact cyc 3 Nat.prime_three e
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    intro a b
    exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G)
      (by rw [e]; rfl)).is_comm.comm a b
  · exact cyc 5 Nat.prime_five e

lemma permute_of_comm {G : Type*} [Group G] (h : ∀ a b : G, a * b = b * a) (H K : Set G) :
    H * K = K * H := by
  ext g
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, h b a⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, h b a⟩

lemma sub_of_permute {G : Type*} [Group G] (A B : Subgroup G)
    (hAB : (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G)) :
    ∃ P : Subgroup G, (P : Set G) = (A : Set G) * (B : Set G) :=
  ⟨{ carrier := (A : Set G) * (B : Set G)
     one_mem' := ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
     mul_mem' := by
        intro x y hx hy
        have : x * y ∈ ((A : Set G) * (B : Set G)) * ((A : Set G) * (B : Set G)) :=
          Set.mul_mem_mul hx hy
        have e : ((A : Set G) * (B : Set G)) * ((A : Set G) * (B : Set G))
            = (A : Set G) * (B : Set G) := by
          rw [mul_assoc, ← mul_assoc (B : Set G), ← hAB, mul_assoc (A : Set G), coe_mul_coe,
            ← mul_assoc, coe_mul_coe]
        rwa [e] at this
     inv_mem' := by
        intro x hx
        have : x⁻¹ ∈ ((A : Set G) * (B : Set G))⁻¹ := Set.inv_mem_inv.mpr hx
        rwa [mul_inv_rev, inv_coe_set, inv_coe_set, ← hAB] at this }, rfl⟩

/-- x.grp.cosets.product-of-subgroups.02.solution -/
theorem prod02 :
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      ∃ H K : Subgroup (Equiv.Perm (Fin 3)), H = zpowers (Equiv.swap 0 1) ∧
        K = zpowers (Equiv.swap 0 2) ∧
        (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))
          = {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 1 * Equiv.swap 0 2} ∧
        ((H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))).ncard = 4 ∧
        ¬ ∃ P : Subgroup (Equiv.Perm (Fin 3)), (P : Set (Equiv.Perm (Fin 3)))
          = (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 5 → (∀ a b : G, a * b = b * a) ∧
      ∀ H K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) ∧
        ∃ P : Subgroup G, (P : Set G) = (H : Set G) * (K : Set G)) := by
  constructor
  · refine ⟨card_S3, _, _, rfl, rfl, ?_, s3_pair t12 t13 (by decide) (by decide) (by decide)⟩
    rw [prod_zp t12 t13 (by decide) (by decide),
      show ({1, t12} * {1, t13} : Finset S3) = {1, t12, t13, t12 * t13} by decide]
    simp
  · intro G _ _ h
    have c := comm_of_card_le_five G h
    exact ⟨c, fun H K => ⟨permute_of_comm c _ _, sub_of_permute H K (permute_of_comm c _ _)⟩⟩

/-- x.grp.cosets.product-of-subgroups.03.solution -/
theorem prod03 {G : Type*} [Group G] (H K : Subgroup G)
    (h : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ((H : Set G) * (K : Set G))⁻¹ = (K : Set G)⁻¹ * (H : Set G)⁻¹ ∧
    (K : Set G)⁻¹ * (H : Set G)⁻¹ = (K : Set G) * (H : Set G) ∧
    (K : Set G) * (H : Set G) = (H : Set G) * (K : Set G) ∧
    ((H : Set G) * (K : Set G))⁻¹ = (H : Set G) * (K : Set G) ∧
    ∃ P : Subgroup G, (P : Set G) = (H : Set G) * (K : Set G) := by
  have a : ((H : Set G) * (K : Set G))⁻¹ = (K : Set G)⁻¹ * (H : Set G)⁻¹ := mul_inv_rev _ _
  have b : (K : Set G)⁻¹ * (H : Set G)⁻¹ = (K : Set G) * (H : Set G) := by
    rw [inv_coe_set, inv_coe_set]
  exact ⟨a, b, h.symm, a.trans (b.trans h.symm), sub_of_permute H K h⟩

lemma order_dvd_of_sub {G : Type*} [Group G] (H K P : Subgroup G) [Finite H] [Finite K]
    (hP : (P : Set G) = (H : Set G) * (K : Set G)) (h k : G) (hh : h ∈ H) (hk : k ∈ K) :
    orderOf (h * k) ∣ Nat.card H * Nat.card K := by
  have mem : h * k ∈ P := by
    show h * k ∈ (P : Set G)
    rw [hP]; exact Set.mul_mem_mul hh hk
  have d1 : orderOf (h * k) ∣ Nat.card P := by
    have := orderOf_dvd_natCard (⟨h * k, mem⟩ : P)
    rwa [orderOf_mk] at this
  have hKP : K ≤ P := fun x hx => by
    show x ∈ (P : Set G)
    rw [hP]; exact ⟨1, H.one_mem, x, hx, one_mul x⟩
  have cardrel : ∀ A B : Subgroup G, A ≤ B → Nat.card A * A.relIndex B = Nat.card B := by
    intro A B hAB
    have := (A.subgroupOf B).card_mul_index
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAB).toEquiv] at this
  have c1 := cardrel K P hKP
  rw [relIndex_of_mul H K P hP] at c1
  have c2 := cardrel (H ⊓ K) H inf_le_left
  rw [Subgroup.inf_relIndex_left] at c2
  refine d1.trans ⟨Nat.card (H ⊓ K : Subgroup G), ?_⟩
  rw [← c1, ← c2]; ring

lemma order_cyc {G : Type*} [Group G] (h k : G) (P : Subgroup G) [Finite P]
    (hP : (P : Set G) = ((zpowers h : Subgroup G) : Set G) * ((zpowers k : Subgroup G) : Set G)) :
    Finite (zpowers h) ∧ Finite (zpowers k) ∧ orderOf (h * k) ∣ orderOf h * orderOf k := by
  have h1 : zpowers h ≤ P := fun x hx => by
    show x ∈ (P : Set G)
    rw [hP]; exact ⟨x, hx, 1, one_mem _, mul_one x⟩
  have h2 : zpowers k ≤ P := fun x hx => by
    show x ∈ (P : Set G)
    rw [hP]; exact ⟨1, one_mem _, x, hx, one_mul x⟩
  have f1 : Finite (zpowers h) := Finite.of_injective _ (Subgroup.inclusion_injective h1)
  have f2 : Finite (zpowers k) := Finite.of_injective _ (Subgroup.inclusion_injective h2)
  refine ⟨f1, f2, ?_⟩
  have := order_dvd_of_sub _ _ P hP h k (mem_zpowers h) (mem_zpowers k)
  rwa [Nat.card_zpowers, Nat.card_zpowers] at this

/-- x.grp.cosets.product-of-subgroups.06.solution -/
theorem prod06 :
    (∀ (G : Type*) [Group G] (H K : Subgroup G) [Finite H] [Finite K],
      (∃ P : Subgroup G, (P : Set G) = (H : Set G) * (K : Set G)) →
      ∀ h ∈ H, ∀ k ∈ K, orderOf (h * k) ∣ Nat.card H * Nat.card K) ∧
    (orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 ∧
      orderOf (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = 2 ∧
      orderOf (Equiv.swap 0 1 * Equiv.swap 0 2 : Equiv.Perm (Fin 3)) = 3 ∧ ¬ (3 ∣ 2 * 2) ∧
      ¬ ∀ (G : Type) [Group G] (h k : G), IsOfFinOrder h → IsOfFinOrder k →
        orderOf (h * k) ∣ orderOf h * orderOf k) ∧
    (∀ (G : Type*) [Group G] (h k : G),
      (∃ P : Subgroup G, Finite P ∧
        (P : Set G) = ((zpowers h : Subgroup G) : Set G) * ((zpowers k : Subgroup G) : Set G)) →
      orderOf (h * k) ∣ orderOf h * orderOf k) := by
  have a : orderOf t12 = 2 := orderOf_eq_prime (by decide) (by decide)
  have b : orderOf t13 = 2 := orderOf_eq_prime (by decide) (by decide)
  have c : orderOf (t12 * t13) = 3 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨?_, ⟨a, b, c, by decide, ?_⟩, ?_⟩
  · rintro G _ H K _ _ ⟨P, hP⟩ h hh k hk
    exact order_dvd_of_sub H K P hP h k hh hk
  · intro H
    have := H S3 t12 t13 (isOfFinOrder_of_finite _) (isOfFinOrder_of_finite _)
    rw [a, b, c] at this
    exact absurd this (by decide)
  · rintro G _ h k ⟨P, _, hP⟩
    exact (order_cyc h k P hP).2.2

/-- x.grp.cosets.product-of-subgroups.07.solution -/
theorem prod07 :
    (∀ (G : Type*) [Group G] (H K : Subgroup G), (H : Set G) * (K : Set G) = Set.univ →
      (K : Set G) * (H : Set G) = Set.univ ∧ (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
    (∃ H K L : Subgroup (Equiv.Perm (Fin 3)), H = zpowers (Equiv.swap 0 1) ∧
      K = zpowers (Equiv.swap 0 2) ∧ L = zpowers (Equiv.swap 1 2) ∧
      Nat.card H = 2 ∧ Nat.card K = 2 ∧ Nat.card L = 2 ∧ H ≠ K ∧ H ≠ L ∧ K ≠ L ∧
      (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))
        * (L : Set (Equiv.Perm (Fin 3))) = Set.univ ∧
      (∀ A B : Subgroup (Equiv.Perm (Fin 3)), (A = H ∧ B = K) ∨ (A = H ∧ B = L) ∨ (A = K ∧ B = L) →
        (A : Set (Equiv.Perm (Fin 3))) * (B : Set (Equiv.Perm (Fin 3)))
          ≠ (B : Set (Equiv.Perm (Fin 3))) * (A : Set (Equiv.Perm (Fin 3))) ∧
        ((A : Set (Equiv.Perm (Fin 3))) * (B : Set (Equiv.Perm (Fin 3)))).ncard = 4 ∧
        ¬ ∃ P : Subgroup (Equiv.Perm (Fin 3)), (P : Set (Equiv.Perm (Fin 3)))
          = (A : Set (Equiv.Perm (Fin 3))) * (B : Set (Equiv.Perm (Fin 3))))) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G), (H : Set G) * (K : Set G) ≠ (K : Set G) * (H : Set G) →
      (H : Set G) * (K : Set G) * ((⊤ : Subgroup G) : Set G) = Set.univ) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 5 →
      ∀ H K : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G),
      (H : Set G) * (K : Set G) * (L : Set G) = Set.univ →
      (L : Set G) * (K : Set G) * (H : Set G) = Set.univ) := by
  have np : ∀ x y : S3, x ^ 2 = 1 → y ^ 2 = 1 →
      ({1, x} * {1, y} : Finset S3) ≠ {1, y} * {1, x} →
      ((zpowers x : Subgroup S3) : Set S3) * ((zpowers y : Subgroup S3) : Set S3) ≠
      ((zpowers y : Subgroup S3) : Set S3) * ((zpowers x : Subgroup S3) : Set S3) := by
    intro x y hx hy h e
    rw [prod_zp x y hx hy, prod_zp y x hy hx, Finset.coe_inj] at e
    exact h e
  have c2 : ∀ x : S3, x ^ 2 = 1 → x ≠ 1 → Nat.card (zpowers x) = 2 := by
    intro x hx h1
    rw [Nat.card_zpowers]
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime hx h1
  have ne : ∀ x y : S3, y ^ 2 = 1 → x ∉ ({1, y} : Finset S3) → zpowers x ≠ zpowers y := by
    intro x y hy h e
    have : x ∈ ((zpowers y : Subgroup S3) : Set S3) := e ▸ mem_zpowers x
    rw [zp2 y hy] at this
    exact h this
  refine ⟨?_, ⟨_, _, _, rfl, rfl, rfl, c2 t12 (by decide) (by decide),
    c2 t13 (by decide) (by decide), c2 t23 (by decide) (by decide),
    ne t12 t13 (by decide) (by decide), ne t12 t23 (by decide) (by decide),
    ne t13 t23 (by decide) (by decide), ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro G _ H K h
    have : (K : Set G) * (H : Set G) = Set.univ := by
      have e := congrArg Inv.inv h
      rwa [mul_inv_rev, inv_coe_set, inv_coe_set, Set.inv_univ] at e
    exact ⟨this, h.trans this.symm⟩
  · rw [zp2 t12 (by decide), zp2 t13 (by decide), zp2 t23 (by decide), ← Finset.coe_mul,
      ← Finset.coe_mul, show ({1, t12} * {1, t13} * {1, t23} : Finset S3) = Finset.univ by decide,
      Finset.coe_univ]
  · rintro A B (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨np t12 t13 (by decide) (by decide) (by decide),
        s3_pair t12 t13 (by decide) (by decide) (by decide)⟩
    · exact ⟨np t12 t23 (by decide) (by decide) (by decide),
        s3_pair t12 t23 (by decide) (by decide) (by decide)⟩
    · exact ⟨np t13 t23 (by decide) (by decide) (by decide),
        s3_pair t13 t23 (by decide) (by decide) (by decide)⟩
  · intro G _ H K _
    refine Set.eq_univ_of_forall (fun g => ?_)
    have : (1 : G) ∈ (H : Set G) * (K : Set G) := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
    exact ⟨1, this, g, mem_top g, one_mul g⟩
  · intro G _ _ h H K
    exact permute_of_comm (comm_of_card_le_five G h) _ _
  · intro G _ H K L h
    have e := congrArg Inv.inv h
    rwa [mul_inv_rev, mul_inv_rev, inv_coe_set, inv_coe_set, inv_coe_set, Set.inv_univ,
      ← mul_assoc] at e

/-- x.grp.cosets.product-of-subgroups.09.solution -/
theorem prod09 :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (∀ h h' : H, (((h : G) : G ⧸ K) = ((h' : G) : G ⧸ K) ↔ (h : G)⁻¹ * h' ∈ K) ∧
        ((h : G)⁻¹ * h' ∈ K ↔ (h : G)⁻¹ * h' ∈ H ⊓ K) ∧
        ((h : G)⁻¹ * h' ∈ H ⊓ K ↔ (h : H ⧸ K.subgroupOf H) = (h' : H ⧸ K.subgroupOf H))) ∧
      (∃ φ : H ⧸ K.subgroupOf H →
          {C : G ⧸ K // ∃ h ∈ H, ∃ k ∈ K, ((h * k : G) : G ⧸ K) = C},
        (∀ h : H, (φ h).1 = ((h : G) : G ⧸ K)) ∧ Function.Bijective φ)) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 3)), ¬ ∃ P : Subgroup (Equiv.Perm (Fin 3)),
      (P : Set (Equiv.Perm (Fin 3)))
        = (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3)))) ∧
    (∀ (G : Type*) [Group G] (K : Subgroup G) (h h' : G),
      (MulOpposite.op h • (K : Set G) = MulOpposite.op h' • (K : Set G) ↔ h * h'⁻¹ ∈ K)) ∧
    (¬ ∀ (G : Type) [Group G] (K : Subgroup G) (h h' : G),
      ((h : G ⧸ K) = (h' : G ⧸ K) ↔ h * h'⁻¹ ∈ K)) := by
  refine ⟨?_, ⟨_, _, (s3_pair t12 t13 (by decide) (by decide) (by decide)).2⟩, ?_, ?_⟩
  · intro G _ H K
    have key : ∀ h h' : H, (((h : G) : G ⧸ K) = ((h' : G) : G ⧸ K) ↔ (h : G)⁻¹ * h' ∈ K) ∧
        ((h : G)⁻¹ * h' ∈ K ↔ (h : G)⁻¹ * h' ∈ H ⊓ K) ∧
        ((h : G)⁻¹ * h' ∈ H ⊓ K ↔ (h : H ⧸ K.subgroupOf H) = (h' : H ⧸ K.subgroupOf H)) := by
      intro h h'
      have m : (h : G)⁻¹ * h' ∈ H := H.mul_mem (H.inv_mem h.2) h'.2
      refine ⟨QuotientGroup.eq, ⟨fun x => ⟨m, x⟩, fun x => x.2⟩, ?_⟩
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact ⟨fun x => x.2, fun x => ⟨m, x⟩⟩
    refine ⟨key, ?_⟩
    let φ : H ⧸ K.subgroupOf H → {C : G ⧸ K // ∃ h ∈ H, ∃ k ∈ K, ((h * k : G) : G ⧸ K) = C} :=
      Quotient.lift (s := QuotientGroup.leftRel (K.subgroupOf H))
        (fun h : H => ⟨((h : G) : G ⧸ K), h, h.2, 1, K.one_mem, by rw [mul_one]⟩)
        (fun a b hab => by
          have hab' := QuotientGroup.leftRel_apply.mp hab
          rw [Subgroup.mem_subgroupOf] at hab'
          exact Subtype.ext ((key a b).1.mpr hab'))
    refine ⟨φ, fun h => rfl, ?_, ?_⟩
    · intro x y e
      induction x using QuotientGroup.induction_on with
      | _ x =>
        induction y using QuotientGroup.induction_on with
        | _ y =>
          have e' : ((x : G) : G ⧸ K) = ((y : G) : G ⧸ K) := congrArg Subtype.val e
          exact (key x y).2.2.mp ((key x y).2.1.mp ((key x y).1.mp e'))
    · rintro ⟨C, h, hh, k, hk, rfl⟩
      refine ⟨((⟨h, hh⟩ : H) : H ⧸ K.subgroupOf H), Subtype.ext ?_⟩
      show ((h : G) : G ⧸ K) = ((h * k : G) : G ⧸ K)
      rw [QuotientGroup.eq]
      simpa using hk
  · intro G _ K h h'
    rw [eq_comm, rightCoset_eq_iff]
  · intro H
    have := (H S3 (zpowers t12) t13 (t13 * t12))
    rw [QuotientGroup.eq, show t13⁻¹ * (t13 * t12) = t12 by group] at this
    have m := this.mp (mem_zpowers _)
    have : t13 * (t13 * t12)⁻¹ ∈ ((zpowers t12 : Subgroup S3) : Set S3) := m
    rw [zp2 t12 (by decide)] at this
    exact absurd (Finset.mem_coe.mp this) (by decide)

lemma index_two_sq (G : Type*) [Group G] [Finite G] (H : Subgroup G) (h : H.index = 2) :
    (H : Set G).ncard + (H : Set G).ncard = Nat.card G ∧ (H : Set G) * (H : Set G) = H ∧
    (H : Set G) ≠ Set.univ := by
  refine ⟨?_, coe_mul_coe H, fun e => ?_⟩
  · rw [← Nat.card_coe_set_eq, ← H.card_mul_index, h, mul_two]
    rfl
  · rw [coe_eq_univ.mp e, index_top] at h
    exact absurd h (by decide)

/-- x.grp.cosets.product-of-subgroups.11.solution -/
theorem prod11 :
    (∀ (G : Type*) [Group G] [Finite G] (S T : Set G), Nat.card G < S.ncard + T.ncard →
      S * T = Set.univ) ∧
    (∃ S : Set (Equiv.Perm (Fin 3)), S = (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) ∧
      S.ncard = 3 ∧ S.ncard + S.ncard = Nat.card (Equiv.Perm (Fin 3)) ∧ S * S = S ∧
      S * S ≠ Set.univ) ∧
    (∀ (G : Type*) [Group G] [Finite G] (H : Subgroup G), H.index = 2 →
      (H : Set G).ncard + (H : Set G).ncard = Nat.card G ∧ (H : Set G) * (H : Set G) = H ∧
      (H : Set G) ≠ Set.univ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ S T h
    refine Set.eq_univ_of_forall (fun g => ?_)
    have inj : Function.Injective (fun t : G => g * t⁻¹) :=
      fun a b e => inv_injective (mul_left_cancel e)
    have c : ((fun t : G => g * t⁻¹) '' T).ncard = T.ncard := Set.ncard_image_of_injective _ inj
    have : ¬ Disjoint S ((fun t : G => g * t⁻¹) '' T) := by
      intro d
      have u := Set.ncard_union_eq d (Set.toFinite _) (Set.toFinite _)
      have le := Set.ncard_le_card (S ∪ (fun t : G => g * t⁻¹) '' T)
      omega
    obtain ⟨s, hs, t, ht, e⟩ := Set.not_disjoint_iff.mp this
    have e' : g * t⁻¹ = s := e
    exact ⟨s, hs, t, ht, by show s * t = g; rw [← e']; group⟩
  · have idx : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
    obtain ⟨a, b, c⟩ := index_two_sq S3 (alternatingGroup (Fin 3)) idx
    refine ⟨_, rfl, ?_, a, b, by rw [b]; exact c⟩
    rw [card_S3] at a
    omega
  · exact index_two_sq

/-- A finite set containing `1` and closed under products is one of the listed ones. -/
def Closed {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : Prop :=
  1 ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S

instance {G : Type*} [Group G] [DecidableEq G] (S : Finset G) : Decidable (Closed S) :=
  inferInstanceAs (Decidable (_ ∧ _))

lemma subs_of_list {G : Type*} [Group G] [Fintype G] [DecidableEq G] (L : List (Finset G))
    (h : ∀ S ∈ (Finset.univ : Finset G).powerset, Closed S → S ∈ L)
    (c : ∀ S ∈ L, Closed S) (X : Set G) :
    (∃ H : Subgroup G, (H : Set G) = X) ↔ ∃ S ∈ L, (S : Set G) = X := by
  classical
  constructor
  · rintro ⟨H, rfl⟩
    refine ⟨(H : Set G).toFinset, h _ (Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_, by simp⟩
    refine ⟨by simp, fun a ha b hb => ?_⟩
    simp only [Set.mem_toFinset, SetLike.mem_coe] at *
    exact H.mul_mem ha hb
  · rintro ⟨S, hS, rfl⟩
    exact ⟨ofF S (c S hS).1 (c S hS).2, rfl⟩

open QuaternionGroup in
def qList : List (Finset Q8) :=
  [{a 0}, {a 0, a 2}, {a 0, a 1, a 2, a 3}, {a 0, xa 0, a 2, xa 2}, {a 0, xa 1, a 2, xa 3},
    Finset.univ]

lemma q_all : ∀ S ∈ (Finset.univ : Finset Q8).powerset, Closed S → S ∈ qList := by
  decide +kernel

lemma q_closed : ∀ S ∈ qList, Closed S := by decide +kernel

lemma q_perm : ∀ S ∈ qList, ∀ T ∈ qList, S * T = T * S := by decide +kernel

open DihedralGroup in
def dList : List (Finset (DihedralGroup 4)) :=
  [{r 0}, {r 0, r 2}, {r 0, sr 0}, {r 0, sr 1}, {r 0, sr 2}, {r 0, sr 3},
    {r 0, r 1, r 2, r 3}, {r 0, r 2, sr 0, sr 2}, {r 0, r 2, sr 1, sr 3}, Finset.univ]

lemma d_all : ∀ S ∈ (Finset.univ : Finset (DihedralGroup 4)).powerset, Closed S → S ∈ dList := by
  decide +kernel

lemma d_closed : ∀ S ∈ dList, Closed S := by decide +kernel

open DihedralGroup in
lemma d_perm : ∀ S ∈ dList, ∀ T ∈ dList, S ≠ T → S * T ≠ T * S →
    ∃ k : ZMod 4, (S = {1, sr k} ∧ T = {1, sr (k + 1)}) ∨ (S = {1, sr (k + 1)} ∧ T = {1, sr k}) := by
  decide +kernel

open DihedralGroup in
lemma d_refl : ∀ k : ZMod 4, ({1, sr k} : Finset (DihedralGroup 4)) ≠ {1, sr (k + 1)} ∧
    ({1, sr k} : Finset (DihedralGroup 4)) * {1, sr (k + 1)} ≠ {1, sr (k + 1)} * {1, sr k} := by
  decide +kernel

open DihedralGroup in
lemma d_zp (k : ZMod 4) : ((zpowers (sr k) : Subgroup (DihedralGroup 4)) : Set (DihedralGroup 4))
    = (({1, sr k} : Finset (DihedralGroup 4)) : Set (DihedralGroup 4)) :=
  zp2 _ (by rw [pow_two]; exact sr_mul_self k)

/-- x.grp.cosets.product-of-subgroups.15.solution -/
theorem prod15 :
    (∀ H K : Subgroup (QuaternionGroup 2),
      (H : Set (QuaternionGroup 2)) * (K : Set (QuaternionGroup 2))
        = (K : Set (QuaternionGroup 2)) * (H : Set (QuaternionGroup 2))) ∧
    (∀ X : Set (QuaternionGroup 2), (∃ H : Subgroup (QuaternionGroup 2), (H : Set _) = X) ↔
      X = {1} ∨ X = {1, QuaternionGroup.a 2} ∨
      X = ((zpowers (QuaternionGroup.a 1) : Subgroup (QuaternionGroup 2)) : Set _) ∨
      X = ((zpowers (QuaternionGroup.xa 0) : Subgroup (QuaternionGroup 2)) : Set _) ∨
      X = ((zpowers (QuaternionGroup.xa 1) : Subgroup (QuaternionGroup 2)) : Set _) ∨
      X = Set.univ) ∧
    (∀ H K : Subgroup (DihedralGroup 4),
      (H ≠ K ∧ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))
          ≠ (K : Set (DihedralGroup 4)) * (H : Set (DihedralGroup 4))) ↔
        ∃ k : ZMod 4,
          (H = zpowers (DihedralGroup.sr k) ∧ K = zpowers (DihedralGroup.sr (k + 1))) ∨
          (H = zpowers (DihedralGroup.sr (k + 1)) ∧ K = zpowers (DihedralGroup.sr k))) ∧
    (Function.Injective (fun k : ZMod 4 =>
      ({zpowers (DihedralGroup.sr k), zpowers (DihedralGroup.sr (k + 1))} :
        Set (Subgroup (DihedralGroup 4))))) ∧
    Nat.card (Subgroup (DihedralGroup 4)) = 10 ∧
    (∀ X : Set (DihedralGroup 4), (∃ H : Subgroup (DihedralGroup 4), (H : Set _) = X) ↔
      X = {1} ∨ X = {1, .r 2} ∨
      X = {1, .sr 0} ∨ X = {1, .sr 1} ∨ X = {1, .sr 2} ∨ X = {1, .sr 3} ∨
      X = {1, .r 1, .r 2, .r 3} ∨
      X = {1, .r 2, .sr 0, .sr 2} ∨ X = {1, .r 2, .sr 1, .sr 3} ∨
      X = Set.univ) := by
  have qs : ∀ H : Subgroup Q8, ∃ S ∈ qList, (S : Set Q8) = H := fun H =>
    (subs_of_list qList q_all q_closed _).mp ⟨H, rfl⟩
  have ds : ∀ H : Subgroup (DihedralGroup 4), ∃ S ∈ dList, (S : Set (DihedralGroup 4)) = H :=
    fun H => (subs_of_list dList d_all d_closed _).mp ⟨H, rfl⟩
  have dchar : ∀ (H : Subgroup (DihedralGroup 4)) (k : ZMod 4),
      H = zpowers (DihedralGroup.sr k) ↔
        (H : Set (DihedralGroup 4)) = (({1, DihedralGroup.sr k} : Finset _) : Set _) := by
    intro H k
    rw [← d_zp, SetLike.coe_set_eq]
  have part : ∀ H K : Subgroup (DihedralGroup 4),
      (H ≠ K ∧ (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))
          ≠ (K : Set (DihedralGroup 4)) * (H : Set (DihedralGroup 4))) ↔
        ∃ k : ZMod 4,
          (H = zpowers (DihedralGroup.sr k) ∧ K = zpowers (DihedralGroup.sr (k + 1))) ∨
          (H = zpowers (DihedralGroup.sr (k + 1)) ∧ K = zpowers (DihedralGroup.sr k)) := by
    intro H K
    obtain ⟨S, hS, eS⟩ := ds H
    obtain ⟨T, hT, eT⟩ := ds K
    have e1 : H = K ↔ S = T := by
      rw [← SetLike.coe_set_eq, ← eS, ← eT, Finset.coe_inj]
    have e2 : (H : Set (DihedralGroup 4)) * (K : Set (DihedralGroup 4))
          = (K : Set (DihedralGroup 4)) * (H : Set (DihedralGroup 4)) ↔ S * T = T * S := by
      rw [← eS, ← eT, ← Finset.coe_mul, ← Finset.coe_mul, Finset.coe_inj]
    simp only [dchar, ne_eq, e1, e2]
    simp only [← eS, ← eT, Finset.coe_inj]
    constructor
    · rintro ⟨h1, h2⟩
      exact d_perm S hS T hT h1 h2
    · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact d_refl k
      · exact ⟨(d_refl k).1.symm, (d_refl k).2.symm⟩
  refine ⟨?_, ?_, part, ?_, ?_, ?_⟩
  · intro H K
    obtain ⟨S, hS, eS⟩ := qs H
    obtain ⟨T, hT, eT⟩ := qs K
    rw [← eS, ← eT, ← Finset.coe_mul, ← Finset.coe_mul, q_perm S hS T hT]
  · intro X
    rw [subs_of_list qList q_all q_closed X, q8_i, q8_j, q8_k]
    have h0 : (1 : Q8) = QuaternionGroup.a 0 := rfl
    simp only [qList, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      Finset.coe_insert, Finset.coe_singleton, Finset.coe_univ, h0, eq_comm]
  · have inj : ∀ a b : ZMod 4, zpowers (DihedralGroup.sr a) = zpowers (DihedralGroup.sr b) → a = b := by
      intro a b h
      rw [dchar, d_zp, Finset.coe_inj] at h
      revert h
      revert a b
      decide
    intro k l h
    have h1 : zpowers (DihedralGroup.sr k) ∈
        ({zpowers (DihedralGroup.sr l), zpowers (DihedralGroup.sr (l + 1))} :
          Set (Subgroup (DihedralGroup 4))) := by
      have e : ({zpowers (DihedralGroup.sr k), zpowers (DihedralGroup.sr (k + 1))} :
          Set (Subgroup (DihedralGroup 4)))
          = {zpowers (DihedralGroup.sr l), zpowers (DihedralGroup.sr (l + 1))} := h
      rw [← e]; exact Set.mem_insert _ _
    have h2 : zpowers (DihedralGroup.sr (k + 1)) ∈
        ({zpowers (DihedralGroup.sr l), zpowers (DihedralGroup.sr (l + 1))} :
          Set (Subgroup (DihedralGroup 4))) := by
      have e : ({zpowers (DihedralGroup.sr k), zpowers (DihedralGroup.sr (k + 1))} :
          Set (Subgroup (DihedralGroup 4)))
          = {zpowers (DihedralGroup.sr l), zpowers (DihedralGroup.sr (l + 1))} := h
      rw [← e]; exact Set.mem_insert_of_mem _ rfl
    rcases h1 with h1 | h1
    · exact inj _ _ h1
    · have a := inj _ _ h1
      rcases h2 with h2 | h2
      · have b := inj _ _ h2
        rw [a] at b
        exact absurd b ((show ∀ l : ZMod 4, l + 1 + 1 ≠ l by decide) l)
      · have b := inj _ _ h2
        rw [a] at b
        exact absurd b ((show ∀ l : ZMod 4, l + 1 + 1 ≠ l + 1 by decide) l)
  · have e : Subgroup (DihedralGroup 4) ≃ {S : Finset (DihedralGroup 4) // S ∈ dList.toFinset} :=
      Equiv.ofBijective (fun H => ⟨(ds H).choose, List.mem_toFinset.mpr (ds H).choose_spec.1⟩) (by
        constructor
        · intro H K h
          have h' : (ds H).choose = (ds K).choose := congrArg Subtype.val h
          apply SetLike.coe_injective
          rw [← (ds H).choose_spec.2, ← (ds K).choose_spec.2, h']
        · rintro ⟨S, hS⟩
          have hS' := List.mem_toFinset.mp hS
          let H := ofF S (d_closed S hS').1 (d_closed S hS').2
          refine ⟨H, Subtype.ext ?_⟩
          have := (ds H).choose_spec.2
          exact Finset.coe_injective this)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    decide +kernel
  · intro X
    have h : ∀ S ∈ dList, S = {1} ∨ S = {1, .r 2} ∨
        S = {1, .sr 0} ∨ S = {1, .sr 1} ∨ S = {1, .sr 2} ∨ S = {1, .sr 3} ∨
        S = {1, .r 1, .r 2, .r 3} ∨
        S = {1, .r 2, .sr 0, .sr 2} ∨ S = {1, .r 2, .sr 1, .sr 3} ∨
        S = Finset.univ := by decide +kernel
    have h' : ∀ S : Finset (DihedralGroup 4), (S = {1} ∨ S = {1, .r 2} ∨
        S = {1, .sr 0} ∨ S = {1, .sr 1} ∨ S = {1, .sr 2} ∨ S = {1, .sr 3} ∨
        S = {1, .r 1, .r 2, .r 3} ∨
        S = {1, .r 2, .sr 0, .sr 2} ∨ S = {1, .r 2, .sr 1, .sr 3} ∨
        S = Finset.univ) → S ∈ dList := by
      intro S hS
      rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    rw [subs_of_list dList d_all d_closed X]
    constructor
    · rintro ⟨S, hS, rfl⟩
      rcases h S hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp
    · intro hX
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{1}, h' _ (by simp), by simp⟩
      · exact ⟨{1, .r 2}, h' _ (by simp), by simp⟩
      · exact ⟨{1, .sr 0}, h' _ (by simp), by simp⟩
      · exact ⟨{1, .sr 1}, h' _ (by simp), by simp⟩
      · exact ⟨{1, .sr 2}, h' _ (by simp), by simp⟩
      · exact ⟨{1, .sr 3}, h' _ (by simp), by simp⟩
      · exact ⟨{1, .r 1, .r 2, .r 3}, h' _ (by simp), by simp⟩
      · exact ⟨{1, .r 2, .sr 0, .sr 2}, h' _ (by simp), by simp⟩
      · exact ⟨{1, .r 2, .sr 1, .sr 3}, h' _ (by simp), by simp⟩
      · exact ⟨Finset.univ, h' _ (by simp), by simp⟩

lemma join_permutes {G : Type*} [Group G] (H : Subgroup G) {ι : Sort*} (K : ι → Subgroup G)
    (hK : ∀ i, (H : Set G) * (K i : Set G) = (K i : Set G) * (H : Set G)) :
    (H : Set G) * ((⨆ i, K i : Subgroup G) : Set G)
      = ((⨆ i, K i : Subgroup G) : Set G) * (H : Set G) := by
  set J : Subgroup G := ⨆ i, K i with hJ
  have step : ∀ x ∈ J, ∀ h ∈ H, ∃ j ∈ J, ∃ h' ∈ H, h * x = j * h' := by
    intro x hx
    refine Subgroup.iSup_induction K (C := fun x => ∀ h ∈ H, ∃ j ∈ J, ∃ h' ∈ H, h * x = j * h')
      hx ?_ ?_ ?_
    · intro i x hx h hh
      have : h * x ∈ (H : Set G) * (K i : Set G) := Set.mul_mem_mul hh hx
      rw [hK i] at this
      obtain ⟨k, hk, h', hh', e⟩ := this
      exact ⟨k, le_iSup K i hk, h', hh', e.symm⟩
    · intro h hh
      exact ⟨1, J.one_mem, h, hh, by rw [mul_one, one_mul]⟩
    · intro x y hx hy h hh
      obtain ⟨j, hj, h', hh', e⟩ := hx h hh
      obtain ⟨j', hj', h'', hh'', e'⟩ := hy h' hh'
      exact ⟨j * j', J.mul_mem hj hj', h'', hh'', by
        rw [← mul_assoc, e, mul_assoc, e', ← mul_assoc]⟩
  have sub : (H : Set G) * (J : Set G) ⊆ (J : Set G) * (H : Set G) := by
    rintro _ ⟨h, hh, x, hx, rfl⟩
    obtain ⟨j, hj, h', hh', e⟩ := step x hx h hh
    exact ⟨j, hj, h', hh', e.symm⟩
  refine sub.antisymm ?_
  have := Set.inv_subset_inv.mpr sub
  rwa [mul_inv_rev, mul_inv_rev, inv_coe_set, inv_coe_set] at this

/-- x.grp.cosets.product-of-subgroups.16.solution -/
theorem prod16 {G : Type*} [Group G] (H : Subgroup G) :
    (∀ K L : Subgroup G, (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) →
      (H : Set G) * (L : Set G) = (L : Set G) * (H : Set G) →
      (H : Set G) * ((K ⊔ L : Subgroup G) : Set G) = ((K ⊔ L : Subgroup G) : Set G) * (H : Set G)) ∧
    (∀ (ι : Sort _) (K : ι → Subgroup G),
      (∀ i, (H : Set G) * (K i : Set G) = (K i : Set G) * (H : Set G)) →
      (H : Set G) * ((⨆ i, K i : Subgroup G) : Set G)
        = ((⨆ i, K i : Subgroup G) : Set G) * (H : Set G)) := by
  refine ⟨fun K L hK hL => ?_, fun ι K hK => join_permutes H K hK⟩
  have := join_permutes H (fun b : Bool => cond b K L) (fun b => by cases b <;> assumption)
  rwa [sup_eq_iSup]

open DihedralGroup

lemma d_refl_zp {n : ℕ} [NeZero n] (a : ZMod n) :
    ((zpowers (sr a) : Subgroup (DihedralGroup n)) : Set (DihedralGroup n)) = {1, sr a} := by
  rw [zp2 (sr a) (by rw [pow_two]; exact sr_mul_self a)]
  simp

lemma d_prod {n : ℕ} [NeZero n] (a b : ZMod n) :
    ((zpowers (sr a) : Subgroup (DihedralGroup n)) : Set (DihedralGroup n))
      * ((zpowers (sr b) : Subgroup (DihedralGroup n)) : Set (DihedralGroup n))
      = {1, sr a, sr b, r (b - a)} := by
  rw [d_refl_zp, d_refl_zp]
  simp only [Set.insert_eq, Set.union_mul, Set.mul_union, Set.singleton_mul_singleton,
    one_mul, mul_one, sr_mul_sr]
  ext x
  simp only [Set.mem_union, Set.mem_singleton_iff]
  tauto

lemma two_mul_eq_zero_iff {n : ℕ} [NeZero n] (d : ZMod n) (hd : d ≠ 0) :
    2 * d = 0 ↔ Even n ∧ d = ((n / 2 : ℕ) : ZMod n) := by
  constructor
  · intro h
    have h1 : ((2 * d.val : ℕ) : ZMod n) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact h
    rw [ZMod.natCast_eq_zero_iff] at h1
    obtain ⟨t, ht⟩ := h1
    have lt := ZMod.val_lt d
    have pos : 0 < d.val := Nat.pos_of_ne_zero (fun e => hd ((ZMod.val_eq_zero d).mp e))
    have t1 : t = 1 := by
      have t0 : t ≠ 0 := by rintro rfl; omega
      have : t < 2 := by
        by_contra c
        have := Nat.mul_le_mul_left n (not_lt.mp c)
        omega
      omega
    subst t1
    refine ⟨⟨d.val, by omega⟩, ?_⟩
    rw [show n / 2 = d.val by omega, ZMod.natCast_zmod_val]
  · rintro ⟨⟨m, hm⟩, rfl⟩
    have : ((2 * (n / 2) : ℕ) : ZMod n) = 0 := by
      rw [show 2 * (n / 2) = n by omega, ZMod.natCast_self]
    exact_mod_cast this

lemma d_sub_iff {n : ℕ} [NeZero n] (a b : ZMod n) (hab : a ≠ b) :
    (∃ P : Subgroup (DihedralGroup n), (P : Set (DihedralGroup n))
      = ((zpowers (sr a) : Subgroup (DihedralGroup n)) : Set (DihedralGroup n))
        * ((zpowers (sr b) : Subgroup (DihedralGroup n)) : Set (DihedralGroup n))) ↔
      Even n ∧ b - a = ((n / 2 : ℕ) : ZMod n) := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [← two_mul_eq_zero_iff _ hd]
  have key : 2 * (b - a) = 0 ↔ b - a = a - b := by
    constructor
    · intro h; linear_combination h
    · intro h; linear_combination h
  rw [key]
  constructor
  · rintro ⟨P, hP⟩
    have e := congrArg Inv.inv hP
    rw [inv_coe_set, mul_inv_rev, inv_coe_set, inv_coe_set, hP, d_prod, d_prod] at e
    have : (r (b - a) : DihedralGroup n) ∈ ({1, sr b, sr a, r (a - b)} : Set (DihedralGroup n)) := by
      rw [← e]; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h | h
    · rw [one_def] at h; exact absurd (r.inj h) hd
    · cases h
    · cases h
    · exact r.inj h
  · intro h
    refine sub_of_permute _ _ ?_
    rw [d_prod, d_prod, ← h]
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

/-- The reflection of the plane that represents `sr a`, rotations being by `2πk/n`. -/
noncomputable def refl (n k : ℕ) (a : ZMod n) (z : ℂ) : ℂ :=
  (starRingEnd ℂ) (Complex.exp (2 * Real.pi * k / n * Complex.I) ^ a.val * z)

/-- A nonzero point of the mirror of `sr a`, at directed angle `-πka/n`. -/
noncomputable def mpt (n k : ℕ) (a : ZMod n) : ℂ :=
  Complex.exp (((-(Real.pi * k * a.val / n) : ℝ) : ℂ) * Complex.I)

lemma refl_mpt (n k : ℕ) (a : ZMod n) : refl n k a (mpt n k a) = mpt n k a := by
  unfold refl mpt
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add, ← Complex.exp_conj]
  congr 1
  simp only [map_add, map_mul, map_div₀, map_natCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring

lemma mirror_eq (n k : ℕ) (a : ZMod n) (z : ℂ) :
    refl n k a z = z ↔ ∃ t : ℝ, z = t * mpt n k a := by
  have h0 : mpt n k a ≠ 0 := Complex.exp_ne_zero _
  have m := refl_mpt n k a
  have lin : ∀ w : ℂ, refl n k a (mpt n k a * w) = mpt n k a * (starRingEnd ℂ) w := by
    intro w
    conv_rhs => rw [← m]
    unfold refl
    simp only [map_mul]; ring
  have e : z = mpt n k a * (z / mpt n k a) := by field_simp
  constructor
  · intro h
    rw [e, lin] at h
    have := mul_left_cancel₀ h0 h
    obtain ⟨t, ht⟩ := Complex.conj_eq_iff_real.mp this
    exact ⟨t, by rw [e, ht, mul_comm]⟩
  · rintro ⟨t, rfl⟩
    rw [mul_comm, lin, Complex.conj_ofReal]

/-- The mirrors of `sr a` and `sr b` are perpendicular. -/
def Perp (n k : ℕ) (a b : ZMod n) : Prop :=
  ∀ z w : ℂ, refl n k a z = z → refl n k b w = w → (z * (starRingEnd ℂ) w).re = 0

lemma perp_iff (n k : ℕ) [NeZero n] (a b : ZMod n) :
    Perp n k a b ↔ ∃ m : ℤ, 2 * (k : ℤ) * ((b.val : ℤ) - a.val) = (2 * m + 1) * n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have v : (mpt n k a * (starRingEnd ℂ) (mpt n k b)).re
      = Real.cos (Real.pi * k * ((b.val : ℝ) - a.val) / n) := by
    unfold mpt
    rw [← Complex.exp_conj, ← Complex.exp_add]
    rw [show ((-(Real.pi * k * a.val / n) : ℝ) : ℂ) * Complex.I
        + (starRingEnd ℂ) (((-(Real.pi * k * b.val / n) : ℝ) : ℂ) * Complex.I)
        = ((Real.pi * k * ((b.val : ℝ) - a.val) / n : ℝ) : ℂ) * Complex.I by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re _
  have h1 : Perp n k a b ↔ Real.cos (Real.pi * k * ((b.val : ℝ) - a.val) / n) = 0 := by
    rw [← v]
    constructor
    · intro h
      exact h _ _ (refl_mpt n k a) (refl_mpt n k b)
    · intro h z w hz hw
      obtain ⟨t, rfl⟩ := (mirror_eq n k a z).mp hz
      obtain ⟨u, rfl⟩ := (mirror_eq n k b w).mp hw
      rw [map_mul, Complex.conj_ofReal,
        show (t : ℂ) * mpt n k a * ((u : ℂ) * (starRingEnd ℂ) (mpt n k b))
          = ((t * u : ℝ) : ℂ) * (mpt n k a * (starRingEnd ℂ) (mpt n k b)) by push_cast; ring,
        Complex.re_ofReal_mul, h, mul_zero]
  rw [h1, Real.cos_eq_zero_iff]
  refine exists_congr (fun m => ?_)
  have p := Real.pi_ne_zero
  rw [div_eq_iff hn]
  constructor
  · intro h
    have : (2 * (k : ℝ) * ((b.val : ℝ) - a.val)) = (2 * m + 1) * n := by
      apply mul_left_cancel₀ p
      linear_combination 2 * h
    exact_mod_cast this
  · intro h
    have : (2 * (k : ℝ) * ((b.val : ℝ) - a.val)) = (2 * m + 1) * n := by exact_mod_cast h
    linear_combination (Real.pi / 2) * this

lemma perp_iff_half {n k : ℕ} [NeZero n] (hk : Nat.Coprime k n) (a b : ZMod n) (hab : a ≠ b) :
    Perp n k a b ↔ 2 * (b - a) = 0 := by
  have n0 : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have cast : (((b.val : ℤ) - a.val : ℤ) : ZMod n) = b - a := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [perp_iff]
  constructor
  · rintro ⟨m, h⟩
    have h' := congrArg (fun x : ℤ => (x : ZMod n)) h
    simp only [Int.cast_mul, cast] at h'
    simp only [Int.cast_ofNat, Int.cast_natCast, ZMod.natCast_self, mul_zero] at h'
    have u : IsUnit (k : ZMod n) := (ZMod.isUnit_iff_coprime k n).mpr hk
    refine u.mul_left_cancel ?_
    rw [mul_zero, ← h']; ring
  · intro h
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have ev := ((two_mul_eq_zero_iff _ hd).mp h).1
    have kodd : Odd (k : ℤ) := by
      have : Odd k := by
        rcases Nat.even_or_odd k with he | ho
        · have := Nat.dvd_gcd he.two_dvd ev.two_dvd
          rw [hk] at this; omega
        · exact ho
      exact_mod_cast this
    have h1 : (((2 * ((b.val : ℤ) - a.val)) : ℤ) : ZMod n) = 0 := by
      rw [Int.cast_mul, cast]; exact_mod_cast h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    obtain ⟨t, ht⟩ := h1
    have va := ZMod.val_lt a
    have vb := ZMod.val_lt b
    have ne : b.val ≠ a.val := fun e => hab (ZMod.val_injective n e).symm
    have t0 : t ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ht
      exact ne (by exact_mod_cast (show (b.val : ℤ) = a.val by linarith))
    have aa : (a.val : ℤ) < n := by exact_mod_cast va
    have bb : (b.val : ℤ) < n := by exact_mod_cast vb
    have tlt : t < 2 := by
      by_contra c
      push Not at c
      nlinarith
    have tgt : -2 < t := by
      by_contra c
      push Not at c
      nlinarith
    have : t = 1 ∨ t = -1 := by omega
    have : Odd ((k : ℤ) * t) := kodd.mul (by
      rcases this with rfl | rfl <;> decide)
    obtain ⟨m, hm⟩ := this
    refine ⟨m, ?_⟩
    rw [← hm]; linear_combination (k : ℤ) * ht

lemma refl_refl {n k : ℕ} (a b : ZMod n) (z : ℂ) (m : ℤ) [NeZero n]
    (h : 2 * (k : ℤ) * ((b.val : ℤ) - a.val) = (2 * m + 1) * n) :
    refl n k a (refl n k b z) = -z := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h' : 2 * (k : ℂ) * ((b.val : ℂ) - a.val) = (2 * m + 1) * n := by exact_mod_cast h
  have : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * k / n * Complex.I) ^ a.val)
      * Complex.exp (2 * Real.pi * k / n * Complex.I) ^ b.val = -1 := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_conj, ← Complex.exp_add]
    have : (starRingEnd ℂ) ((a.val : ℂ) * (2 * Real.pi * k / n * Complex.I))
        + (b.val : ℂ) * (2 * Real.pi * k / n * Complex.I)
        = (m : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I := by
      simp only [map_mul, map_div₀, map_natCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      field_simp
      linear_combination h'
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  unfold refl
  simp only [map_mul, Complex.conj_conj]
  rw [← mul_assoc, this, neg_one_mul]

lemma join_dih {n : ℕ} [NeZero n] (a b : ZMod n) :
    (zpowers (sr a) ⊔ zpowers (sr b) : Subgroup (DihedralGroup n)) = closure {sr a, r (b - a)} ∧
    Nat.card (zpowers (sr a) ⊔ zpowers (sr b) : Subgroup (DihedralGroup n))
      = 2 * (n / Nat.gcd n (b - a).val) ∧
    Nonempty (DihedralGroup (n / Nat.gcd n (b - a).val) ≃*
      (zpowers (sr a) ⊔ zpowers (sr b) : Subgroup (DihedralGroup n))) := by
  set d := b - a with hd
  set m := n / Nat.gcd n d.val with hm
  have om : addOrderOf d = m := by
    have := ZMod.addOrderOf_coe d.val (NeZero.ne n)
    rwa [ZMod.natCast_zmod_val] at this
  have m0 : m ≠ 0 := by rw [← om]; exact (addOrderOf_pos d).ne'
  have : NeZero m := ⟨m0⟩
  have md : zmultiplesHom (ZMod n) d (m : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, ← om]; exact addOrderOf_nsmul_eq_zero d
  let f : ZMod m →+ ZMod n := ZMod.lift m ⟨zmultiplesHom (ZMod n) d, md⟩
  have fz : ∀ t : ℤ, f (t : ZMod m) = t • d := fun t => by
    simp [f, ZMod.lift_coe]
  have finj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective x
    rw [fz, ← addOrderOf_dvd_iff_zsmul_eq_zero, om] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  let F : DihedralGroup m →* DihedralGroup n :=
    MonoidHom.mk' (fun x => match x with
      | .r i => r (f i)
      | .sr i => sr (a + f i)) (by
      rintro (i | i) (j | j)
      · simp [r_mul_r, map_add]
      · simp [r_mul_sr, map_sub, add_sub_assoc]
      · simp [sr_mul_r, map_add, add_assoc]
      · simp [sr_mul_sr, map_sub])
  have Fr : ∀ i, F (r i) = r (f i) := fun _ => rfl
  have Fs : ∀ i, F (sr i) = sr (a + f i) := fun _ => rfl
  have Finj : Function.Injective F := by
    rintro (i | i) (j | j) h
    · rw [Fr, Fr] at h; rw [finj (r.inj h)]
    · rw [Fr, Fs] at h; cases h
    · rw [Fs, Fr] at h; cases h
    · rw [Fs, Fs] at h; rw [finj (add_left_cancel (sr.inj h))]
  have J : (zpowers (sr a) ⊔ zpowers (sr b) : Subgroup (DihedralGroup n)) = closure {sr a, r d} := by
    have m1 : (sr b : DihedralGroup n) = sr a * r d := by rw [sr_mul_r, hd]; congr 1; ring
    have m2 : (r d : DihedralGroup n) = sr a * sr b := by rw [sr_mul_sr]
    apply le_antisymm
    · refine sup_le (zpowers_le.mpr (subset_closure (by simp))) (zpowers_le.mpr ?_)
      rw [m1]
      exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact Subgroup.mem_sup_left (mem_zpowers _)
      · rw [m2]
        exact mul_mem (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))
  have R : F.range = closure {sr a, r d} := by
    apply le_antisymm
    · have rm : ∀ i, (r (f i) : DihedralGroup n) ∈ closure {sr a, r d} := by
        intro i
        obtain ⟨t, rfl⟩ := ZMod.intCast_surjective i
        rw [fz, show (r (t • d) : DihedralGroup n) = r d ^ t by
          rw [r_zpow]; congr 1; rw [zsmul_eq_mul, mul_comm]]
        exact zpow_mem (subset_closure (by simp)) t
      rintro _ ⟨(i | i), rfl⟩
      · exact rm i
      · rw [Fs, show (sr (a + f i) : DihedralGroup n) = sr a * r (f i) by rw [sr_mul_r]]
        exact mul_mem (subset_closure (by simp)) (rm i)
    · rw [closure_le]
      rintro x (rfl | rfl)
      · exact ⟨sr 0, by rw [Fs, map_zero, add_zero]⟩
      · refine ⟨r 1, ?_⟩
        have := fz 1
        rw [Int.cast_one, one_zsmul] at this
        rw [Fr, this]
  have e : DihedralGroup m ≃* (zpowers (sr a) ⊔ zpowers (sr b) : Subgroup (DihedralGroup n)) :=
    (MonoidHom.ofInjective Finj).trans (MulEquiv.subgroupCongr (R.trans J.symm))
  exact ⟨J, by rw [← Nat.card_congr e.toEquiv, DihedralGroup.nat_card], ⟨e⟩⟩

/-- x.grp.cosets.product-of-subgroups.18.solution -/
theorem prod18 :
    (∀ n : ℕ, 3 ≤ n → ∀ a b : ZMod n, a ≠ b →
      let H : Subgroup (DihedralGroup n) := zpowers (sr a);
      let K : Subgroup (DihedralGroup n) := zpowers (sr b);
      (H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n)) = {1, sr a, sr b, r (b - a)} ∧
      (K : Set (DihedralGroup n)) * (H : Set (DihedralGroup n)) = {1, sr a, sr b, r (a - b)} ∧
      ((H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))).ncard = 4 ∧
      ((∃ P : Subgroup (DihedralGroup n), (P : Set (DihedralGroup n))
          = (H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))) ↔
        Even n ∧ b - a = ((n / 2 : ℕ) : ZMod n)) ∧
      (Even n ∧ b - a = ((n / 2 : ℕ) : ZMod n) →
        (H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))
          = {1, r ((n / 2 : ℕ) : ZMod n), sr a, sr (a + ((n / 2 : ℕ) : ZMod n))} ∧
        ∀ x ∈ (H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n)), x * x = 1) ∧
      (∀ k : ℕ, Nat.Coprime k n →
        (∀ c : ZMod n, mpt n k c ≠ 0 ∧ ∀ z : ℂ, refl n k c z = z ↔ ∃ t : ℝ, z = t * mpt n k c) ∧
        ((∃ P : Subgroup (DihedralGroup n), (P : Set (DihedralGroup n))
            = (H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))) ↔ Perp n k a b) ∧
        (Perp n k a b → (∀ z : ℂ, refl n k a (refl n k b z) = -z) ∧
          sr a * sr b = r ((n / 2 : ℕ) : ZMod n) ∧
          Commute (sr a * sr b) (sr a) ∧ Commute (sr a * sr b) (sr b))) ∧
      H ⊔ K = closure {sr a, r (b - a)} ∧
      Nat.card (H ⊔ K : Subgroup (DihedralGroup n)) = 2 * (n / Nat.gcd n (b - a).val) ∧
      Nonempty (DihedralGroup (n / Nat.gcd n (b - a).val) ≃* (H ⊔ K : Subgroup (DihedralGroup n))) ∧
      ((H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))
          = ((H ⊔ K : Subgroup (DihedralGroup n)) : Set (DihedralGroup n)) ↔
        2 * (n / Nat.gcd n (b - a).val) = 4)) ∧
    (∀ n : ℕ, 3 ≤ n → Odd n → ∀ a b : ZMod n, a ≠ b → ¬ ∃ P : Subgroup (DihedralGroup n),
      (P : Set (DihedralGroup n))
        = ((zpowers (sr a) : Subgroup (DihedralGroup n)) : Set (DihedralGroup n))
          * ((zpowers (sr b) : Subgroup (DihedralGroup n)) : Set (DihedralGroup n))) ∧
    (∀ a b : ZMod 4, (a ≠ b ∧ b - a = 2) ↔ (a, b) ∈ [(0, 2), (2, 0), (1, 3), (3, 1)]) ∧
    (∀ a b : ZMod 6, (a ≠ b ∧ b - a = 3) ↔
      (a, b) ∈ [(0, 3), (3, 0), (1, 4), (4, 1), (2, 5), (5, 2)]) := by
  refine ⟨?_, ?_, by decide, by decide⟩
  · intro n hn a b hab H K
    have : NeZero n := ⟨by omega⟩
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    have p1 := d_prod a b
    have p2 := d_prod b a
    rw [show ({1, sr b, sr a, r (a - b)} : Set (DihedralGroup n)) = {1, sr a, sr b, r (a - b)} by
      rw [Set.insert_comm (sr b)]] at p2
    have card4 : ((H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))).ncard = 4 := by
      rw [p1]
      have h1 : (sr a : DihedralGroup n) ≠ sr b := fun e => hab (sr.inj e)
      have h2 : (r (b - a) : DihedralGroup n) ≠ 1 := fun e => by
        rw [one_def] at e; exact hd (r.inj e)
      have h3 : (sr a : DihedralGroup n) ≠ 1 := by rw [one_def]; intro e; cases e
      have h4 : (sr b : DihedralGroup n) ≠ 1 := by rw [one_def]; intro e; cases e
      have h5 : ∀ c : ZMod n, (sr c : DihedralGroup n) ≠ r (b - a) := fun c e => by cases e
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair (h5 b)]
      · simp [h1, h5]
      · simp [h3.symm, h4.symm, h2.symm]
    have sub := d_sub_iff a b hab
    obtain ⟨J, Jc, Ji⟩ := join_dih a b
    refine ⟨p1, p2, card4, sub, ?_, ?_, J, Jc, Ji, ?_⟩
    · rintro ⟨_, e⟩
      have e' : (H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))
          = {1, r ((n / 2 : ℕ) : ZMod n), sr a, sr (a + ((n / 2 : ℕ) : ZMod n))} := by
        rw [p1, ← e, add_sub_cancel]
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      refine ⟨e', fun x hx => ?_⟩
      rw [p1] at hx
      have two : 2 * (b - a) = 0 := (two_mul_eq_zero_iff _ hd).mpr ⟨‹_›, e⟩
      rcases hx with rfl | rfl | rfl | rfl
      · rw [one_mul]
      · exact sr_mul_self a
      · exact sr_mul_self b
      · rw [r_mul_r, ← two_mul, two, one_def]
    · intro k hk
      have pi := perp_iff_half hk a b hab
      have s2 : (∃ P : Subgroup (DihedralGroup n), (P : Set (DihedralGroup n))
          = (H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))) ↔ Perp n k a b := by
        rw [sub, pi, two_mul_eq_zero_iff _ hd]
      refine ⟨fun c => ⟨Complex.exp_ne_zero _, mirror_eq n k c⟩, s2, fun hp => ?_⟩
      have two := pi.mp hp
      obtain ⟨_, e⟩ := (two_mul_eq_zero_iff _ hd).mp two
      obtain ⟨m, hm⟩ := (perp_iff n k a b).mp hp
      have neg : -(b - a) = b - a := by linear_combination -two
      have ab : a - b = b - a := by rw [← neg_sub]; exact neg
      refine ⟨fun z => refl_refl a b z m hm, by rw [sr_mul_sr, e], ?_, ?_⟩
      · show sr a * sr b * sr a = sr a * (sr a * sr b)
        rw [sr_mul_sr, r_mul_sr, sr_mul_r]
        congr 1
        linear_combination -two
      · show sr a * sr b * sr b = sr b * (sr a * sr b)
        rw [sr_mul_sr, r_mul_sr, sr_mul_r]
        congr 1
        linear_combination -two
    · have sj : (H : Set (DihedralGroup n)) * (K : Set (DihedralGroup n))
          ⊆ ((H ⊔ K : Subgroup (DihedralGroup n)) : Set (DihedralGroup n)) := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)
      have cj : ((H ⊔ K : Subgroup (DihedralGroup n)) : Set (DihedralGroup n)).ncard
          = 2 * (n / Nat.gcd n (b - a).val) := by
        rw [← Nat.card_coe_set_eq]; exact Jc
      constructor
      · intro h
        rw [← cj, ← h]; exact card4
      · intro h
        exact Set.eq_of_subset_of_ncard_le sj (by rw [cj, card4, h]) (Set.toFinite _)
  · intro n hn ho a b hab h
    have : NeZero n := ⟨by omega⟩
    exact (Nat.not_even_iff_odd.mpr ho) ((d_sub_iff a b hab).mp h).1

/-- The conjugacy class of `x`, as a finite set. -/
def cl {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x : G) : Finset G :=
  Finset.univ.image (fun g => g * x * g⁻¹)

lemma counts (G : Type*) [Group G] [Fintype G] [DecidableEq G] (o c p : ℕ)
    (ho : Fintype.card G = o) (ho0 : 0 < o)
    (hz : ∀ x : G, (∀ g : G, g * x = x * g) → x = 1)
    (hp : Fintype.card {q : G × G // q.1 * q.2 = q.2 * q.1} = p) (hc : p = c * o) :
    Nat.card G = o ∧ Nat.card (center G) = 1 ∧ Nat.card (ConjClasses G) = c ∧
    Nat.card {q : G × G // Commute q.1 q.2} = p := by
  have h1 : Nat.card G = o := by rw [Nat.card_eq_fintype_card, ho]
  have h2 : center G = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    exact mem_bot.mpr (hz x (fun g => mem_center_iff.mp hx g))
  have h3 : Nat.card {q : G × G // Commute q.1 q.2} = p := by
    rw [← hp, ← Nat.card_eq_fintype_card]; rfl
  have h4 := card_comm_eq_card_conjClasses_mul_card G
  rw [h3, h1, hc] at h4
  exact ⟨h1, by rw [h2, card_bot], (Nat.eq_of_mul_eq_mul_right ho0 h4).symm, h3⟩

abbrev A4 := alternatingGroup (Fin 4)
abbrev S4 := Equiv.Perm (Fin 4)

/-- x.grp.cosets.quotient-by-centre.01.solution -/
theorem qbc01 :
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧ Nat.card (center (alternatingGroup (Fin 4))) = 1 ∧
      Nat.card (ConjClasses (alternatingGroup (Fin 4))) = 4 ∧
      Nat.card {q : alternatingGroup (Fin 4) × alternatingGroup (Fin 4) // Commute q.1 q.2} = 48 ∧
      (48 : ℚ) / 12 ^ 2 = 1 / 3 ∧
      cl (1 : alternatingGroup (Fin 4)) = {1} ∧
      (Finset.univ.filter (fun x : alternatingGroup (Fin 4) => x ^ 2 = 1 ∧ x ≠ 1)).card = 3 ∧
      (∀ x : alternatingGroup (Fin 4), x ^ 2 = 1 → x ≠ 1 →
        cl x = Finset.univ.filter (fun x => x ^ 2 = 1 ∧ x ≠ 1)) ∧
      (Finset.univ.filter (fun x : alternatingGroup (Fin 4) => x ^ 3 = 1 ∧ x ≠ 1)).card = 8 ∧
      (∀ x : alternatingGroup (Fin 4), x ^ 3 = 1 → x ≠ 1 → (cl x).card = 4)) ∧
    (Nat.card (DihedralGroup 5) = 10 ∧ Nat.card (center (DihedralGroup 5)) = 1 ∧
      Nat.card (ConjClasses (DihedralGroup 5)) = 4 ∧
      Nat.card {q : DihedralGroup 5 × DihedralGroup 5 // Commute q.1 q.2} = 40 ∧
      (40 : ℚ) / 10 ^ 2 = 2 / 5 ∧
      cl (1 : DihedralGroup 5) = {1} ∧ cl (r 1 : DihedralGroup 5) = {r 1, r 4} ∧
      cl (r 2 : DihedralGroup 5) = {r 2, r 3} ∧
      cl (sr 0 : DihedralGroup 5) = {sr 0, sr 1, sr 2, sr 3, sr 4}) ∧
    (Nat.card (Equiv.Perm (Fin 4)) = 24 ∧ Nat.card (center (Equiv.Perm (Fin 4))) = 1 ∧
      Nat.card (ConjClasses (Equiv.Perm (Fin 4))) = 5 ∧
      Nat.card {q : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) // Commute q.1 q.2} = 120 ∧
      (120 : ℚ) / 24 ^ 2 = 5 / 24 ∧
      (cl (1 : Equiv.Perm (Fin 4))).card = 1 ∧
      (cl (Equiv.swap 0 1 : Equiv.Perm (Fin 4))).card = 6 ∧
      (cl (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))).card = 3 ∧
      (cl (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))).card = 8 ∧
      (cl (finRotate 4)).card = 6 ∧
      (∀ x : Equiv.Perm (Fin 4), x ∈ cl 1 ∨ x ∈ cl (Equiv.swap 0 1) ∨
        x ∈ cl (Equiv.swap 0 1 * Equiv.swap 2 3) ∨ x ∈ cl (Equiv.swap 0 1 * Equiv.swap 1 2) ∨
        x ∈ cl (finRotate 4))) ∧
    ((1 : ℚ) / 3 < 5 / 8 ∧ (2 : ℚ) / 5 < 5 / 8 ∧ (5 : ℚ) / 24 < 5 / 8) := by
  obtain ⟨a1, a2, a3, a4⟩ := counts A4 12 4 48 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide)
  obtain ⟨d1, d2, d3, d4⟩ := counts (DihedralGroup 5) 10 4 40 (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
  obtain ⟨s1, s2, s3, s4⟩ := counts S4 24 5 120 (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide)
  refine ⟨⟨a1, a2, a3, a4, by norm_num, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩,
    ⟨d1, d2, d3, d4, by norm_num, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩,
    ⟨s1, s2, s3, s4, by norm_num, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by norm_num⟩

lemma quot_equiv {G K : Type*} [Group G] [Group K] (f : G →* K) (hf : Function.Surjective f)
    (hk : f.ker = center G) : Nonempty (G ⧸ center G ≃* K) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩

lemma cyc_center (G : Type*) [Group G] (h : IsCyclic (G ⧸ center G)) :
    Nat.card (G ⧸ center G) = 1 := by
  have c : ∀ a b : G, a * b = b * a := by
    let := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (center G))
      (by rw [QuotientGroup.ker_mk'])
    exact fun a b => mul_comm a b
  have t : center G = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact mem_center_iff.mpr (fun g => c g x)
  have : Subsingleton (G ⧸ center G) := by
    rw [QuotientGroup.subsingleton_iff]; exact t
  exact Nat.card_of_subsingleton (1 : G ⧸ center G)

def fD4 : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) :=
  MonoidHom.mk' (fun x => match x with
    | .r i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 0)
    | .sr i => Multiplicative.ofAdd (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) i, 1))
    (by decide +kernel)

/-- x.grp.cosets.quotient-by-centre.02.solution -/
theorem qbc02 :
    (∀ (G : Type*) [Group G], ¬ Nonempty (G ⧸ center G ≃* Multiplicative (ZMod 4))) ∧
    Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
    (center (Equiv.Perm (Fin 3)) = ⊥ ∧
      Nonempty (Equiv.Perm (Fin 3) ⧸ center (Equiv.Perm (Fin 3)) ≃* Equiv.Perm (Fin 3))) ∧
    (∃ N : Subgroup (Multiplicative (ZMod 4)),
      (N : Set (Multiplicative (ZMod 4))) = {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2} ∧
      ∃ _ : N.Normal, N ≤ center (Multiplicative (ZMod 4)) ∧
        center (Multiplicative (ZMod 4)) = ⊤ ∧ Nat.card (Multiplicative (ZMod 4) ⧸ N) = 2 ∧
        IsCyclic (Multiplicative (ZMod 4) ⧸ N) ∧ N ≠ center (Multiplicative (ZMod 4))) ∧
    (∀ (G : Type*) [Group G], IsCyclic (G ⧸ center G) → Nat.card (G ⧸ center G) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, fun G _ => cyc_center G⟩
  · intro G _ ⟨e⟩
    have : IsCyclic (G ⧸ center G) := isCyclic_of_surjective e.symm e.symm.surjective
    have := cyc_center G this
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card] at this
    exact absurd this (by decide)
  · refine quot_equiv fD4 (by unfold Function.Surjective; decide +kernel) ?_
    ext x
    rw [MonoidHom.mem_ker, mem_center_iff]
    revert x
    decide +kernel
  · have z : center S3 = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have : ∀ x : S3, (∀ g : S3, g * x = x * g) → x = 1 := by decide
      exact mem_bot.mpr (this x (fun g => mem_center_iff.mp hx g))
    exact ⟨z, ⟨(QuotientGroup.quotientMulEquivOfEq z).trans QuotientGroup.quotientBot⟩⟩
  · let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd 2
    have hx : x ^ 2 = 1 := by decide
    have set : ((zpowers x : Subgroup _) : Set (Multiplicative (ZMod 4)))
        = {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2} := by
      rw [zp2 x hx]; simp [x]
    have t : center (Multiplicative (ZMod 4)) = ⊤ := CommGroup.center_eq_top
    have c : Nat.card (zpowers x) = 2 := by
      rw [Nat.card_zpowers]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime hx (by decide)
    have q : Nat.card (Multiplicative (ZMod 4) ⧸ zpowers x) = 2 := by
      have := (zpowers x).card_mul_index
      rw [c, show Nat.card (Multiplicative (ZMod 4)) = 4 by rw [Nat.card_eq_fintype_card]; rfl]
        at this
      change (zpowers x).index = 2
      omega
    refine ⟨zpowers x, set, inferInstance, by rw [t]; exact le_top, t, q, inferInstance, ?_⟩
    intro e
    rw [e, t, card_top, Nat.card_eq_fintype_card] at c
    exact absurd c (by decide)

def rot3 (i : ZMod 3) : Equiv.Perm (Fin 3) := (finRotate 3) ^ i.val

def fD6 : DihedralGroup 6 →* Equiv.Perm (Fin 3) :=
  MonoidHom.mk' (fun x => match x with
    | .r i => rot3 (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) i)
    | .sr i => Equiv.swap 1 2 * rot3 (ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3) i))
    (by decide +kernel)

/-- x.grp.cosets.quotient-by-centre.04.solution -/
theorem qbc04 :
    (center (DihedralGroup 6) : Set (DihedralGroup 6)) = {1, r 3} ∧
    (∀ k ∈ ({0, 1, 2} : Finset (ZMod 6)),
      (r k : DihedralGroup 6) • (center (DihedralGroup 6) : Set (DihedralGroup 6))
        = {r k, r (k + 3)} ∧
      (r k * sr 0 : DihedralGroup 6) • (center (DihedralGroup 6) : Set (DihedralGroup 6))
        = {r k * sr 0, r (k + 3) * sr 0}) ∧
    (∀ g : DihedralGroup 6, ∃ k ∈ ({0, 1, 2} : Finset (ZMod 6)),
      (g : DihedralGroup 6 ⧸ center (DihedralGroup 6)) = (r k : DihedralGroup 6) ∨
      (g : DihedralGroup 6 ⧸ center (DihedralGroup 6)) = (r k * sr 0 : DihedralGroup 6)) ∧
    (center (DihedralGroup 6)).index = 6 ∧
    orderOf (QuotientGroup.mk' (center (DihedralGroup 6)) (r 1)) = 3 ∧
    orderOf (QuotientGroup.mk' (center (DihedralGroup 6)) (sr 0)) = 2 ∧
    ¬ Commute (QuotientGroup.mk' (center (DihedralGroup 6)) (sr 0))
      (QuotientGroup.mk' (center (DihedralGroup 6)) (r 1)) ∧
    (¬ ∀ x y : DihedralGroup 6 ⧸ center (DihedralGroup 6), x * y = y * x) ∧
    Nonempty (DihedralGroup 6 ⧸ center (DihedralGroup 6) ≃* Equiv.Perm (Fin 3)) ∧
    center (DihedralGroup 6 ⧸ center (DihedralGroup 6)) = ⊥ := by
  have mem : ∀ x : DihedralGroup 6, x ∈ center (DihedralGroup 6) ↔ x = 1 ∨ x = r 3 := by
    intro x
    rw [mem_center_iff]
    revert x
    decide +kernel
  have zs : (center (DihedralGroup 6) : Set (DihedralGroup 6))
      = (({1, r 3} : Finset (DihedralGroup 6)) : Set (DihedralGroup 6)) := by
    ext x
    rw [SetLike.mem_coe, mem]
    simp
  have ker : fD6.ker = center (DihedralGroup 6) := by
    ext x
    rw [MonoidHom.mem_ker, mem]
    revert x
    decide +kernel
  obtain ⟨e⟩ := quot_equiv fD6 (by unfold Function.Surjective; decide +kernel) ker
  have idx : (center (DihedralGroup 6)).index = 6 := by
    show Nat.card (DihedralGroup 6 ⧸ center (DihedralGroup 6)) = 6
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]; rfl
  have nc : ¬ Commute (QuotientGroup.mk' (center (DihedralGroup 6)) (sr 0))
      (QuotientGroup.mk' (center (DihedralGroup 6)) (r 1)) := by
    intro h
    have h' := h.eq
    rw [← map_mul, ← map_mul] at h'
    have := (QuotientGroup.eq.mp h')
    rw [mem] at this
    exact absurd this (by decide)
  have o : ∀ (x : DihedralGroup 6) (p : ℕ), p.Prime → x ^ p ∈ center (DihedralGroup 6) →
      x ∉ center (DihedralGroup 6) → orderOf (QuotientGroup.mk' (center (DihedralGroup 6)) x) = p := by
    intro x p hp h1 h2
    have : Fact p.Prime := ⟨hp⟩
    refine orderOf_eq_prime ?_ ?_
    · rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr h1
    · intro h; exact h2 ((QuotientGroup.eq_one_iff _).mp h)
  have cz : center S3 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : ∀ x : S3, (∀ g : S3, g * x = x * g) → x = 1 := by decide
    exact mem_bot.mpr (this x (fun g => mem_center_iff.mp hx g))
  refine ⟨by rw [zs]; simp, ?_, ?_, idx,
    o _ 3 Nat.prime_three (by rw [mem]; decide) (by rw [mem]; decide),
    o _ 2 Nat.prime_two (by rw [mem]; decide) (by rw [mem]; decide), nc,
    fun h => nc (h _ _), ⟨e⟩, ?_⟩
  · have c : ∀ g : DihedralGroup 6, g • (center (DihedralGroup 6) : Set (DihedralGroup 6))
        = {g, g * r 3} := by
      intro g
      rw [zs]
      simp [Set.smul_set_insert]
    intro k hk
    have a : ∀ k ∈ ({0, 1, 2} : Finset (ZMod 6)), (r k : DihedralGroup 6) * r 3 = r (k + 3) ∧
        (r k * sr 0 : DihedralGroup 6) * r 3 = r (k + 3) * sr 0 := by decide
    rw [c, c, (a k hk).1, (a k hk).2]
    exact ⟨rfl, rfl⟩
  · have : ∀ g : DihedralGroup 6, ∃ k ∈ ({0, 1, 2} : Finset (ZMod 6)),
        (g⁻¹ * r k = 1 ∨ g⁻¹ * r k = r 3) ∨
        (g⁻¹ * (r k * sr 0) = 1 ∨ g⁻¹ * (r k * sr 0) = r 3) := by decide +kernel
    intro g
    obtain ⟨k, hk, h⟩ := this g
    refine ⟨k, hk, ?_⟩
    rcases h with h | h
    · exact Or.inl (QuotientGroup.eq.mpr ((mem _).mpr h))
    · exact Or.inr (QuotientGroup.eq.mpr ((mem _).mpr h))
  · rw [eq_bot_iff]
    intro x hx
    have : e x ∈ center S3 := by
      rw [mem_center_iff]
      intro g
      have := congrArg e (mem_center_iff.mp hx (e.symm g))
      simpa using this
    rw [cz, mem_bot] at this
    exact mem_bot.mpr (e.injective (by rw [this, map_one]))

end Arche.Lessons.Sol.L1.B45
