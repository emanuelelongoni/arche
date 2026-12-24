import Arche.Lessons.Cosets.ClassSize
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic

/-! Finite sharply 2-transitive groups (`grp.permutation-groups.sharply-two-transitive`). -/

namespace Arche.Lessons.PermutationAlgorithms.SharplyTwoTransitive

open MulAction

/-- A near-field (`grp.permutation-groups.near-field`): `(F, +)` is an abelian group, the elements
different from `0` form a group under multiplication, `0 ≠ 1`, `0 a = a 0 = 0`, and
`a (b + c) = a b + a c`. -/
class NearField (F : Type*) extends AddCommGroup F, GroupWithZero F where
  left_distrib : ∀ a b c : F, a * (b + c) = a * b + a * c

/-- An action is sharply 2-transitive if for `x ≠ y` and `u ≠ v` exactly one element carries `x` to
`u` and `y` to `v`. -/
def Sharp (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∀ x y u v : X, x ≠ y → u ≠ v → ∃! g : G, g • x = u ∧ g • y = v

section Count
variable {G X : Type*} [Group G] [MulAction G X] (hS : Sharp G X)
include hS

/-- An element with two fixed points is `1`. -/
lemma eq_one {g : G} {x y : X} (h : x ≠ y) (hx : g • x = x) (hy : g • y = y) : g = 1 :=
  (hS x y x y h h).unique ⟨hx, hy⟩ ⟨one_smul _ _, one_smul _ _⟩

variable (G X) in
/-- The elements of `G` that fix no point. -/
def D : Set G := {g | ∀ x : X, g • x ≠ x}

lemma inj_pair {x y : X} (h : x ≠ y) {g k : G} (hx : g • x = k • x) (hy : g • y = k • y) : g = k := by
  have h1 : (k⁻¹ * g) • x = x := by rw [mul_smul, hx, inv_smul_smul]
  have h2 : (k⁻¹ * g) • y = y := by rw [mul_smul, hy, inv_smul_smul]
  exact (inv_mul_eq_one.mp (eq_one hS h h1 h2)).symm

variable [Finite X] (h2 : 2 ≤ Nat.card X)
include h2

omit hS in
lemma other (x : X) : ∃ y, x ≠ y := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp h2
  obtain ⟨y, hy⟩ := exists_ne x; exact ⟨y, hy.symm⟩

lemma finite_G : Finite G := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨y, h⟩ := other h2 (Classical.arbitrary X)
  exact Finite.of_injective (fun g : G => (g • Classical.arbitrary X, g • y)) fun g k e =>
    inj_pair hS h (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- Each stabiliser has the order `n - 1`. -/
lemma card_stab (x : X) : Nat.card (stabilizer G x) = Nat.card X - 1 := by
  obtain ⟨y, h⟩ := other h2 x
  have e : stabilizer G x ≃ {z : X // z ≠ x} := Equiv.ofBijective
    (fun g => ⟨g.1 • y, fun e => h (smul_left_cancel g.1 (e.trans g.2.symm)).symm⟩)
    ⟨fun g k e => Subtype.ext (inj_pair hS h (g.2.trans k.2.symm) (congrArg Subtype.val e)),
     fun z => by
      obtain ⟨g, ⟨h1, h3⟩, -⟩ := hS x y x z.1 h z.2.symm
      exact ⟨⟨g, h1⟩, Subtype.ext h3⟩⟩
  rw [Nat.card_congr e]
  have := Fintype.ofFinite X
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simp

/-- `|G| = n (n - 1)`: the number of pairs of different points. -/
lemma card_G : Nat.card G = Nat.card X * (Nat.card X - 1) := by
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨y, h⟩ := other h2 (Classical.arbitrary X)
  have e : G ≃ {q : X × X // q.1 ≠ q.2} := Equiv.ofBijective
    (fun g => ⟨(g • Classical.arbitrary X, g • y), fun e => h (smul_left_cancel g e)⟩)
    ⟨fun g k e => inj_pair hS h (congrArg (fun q => q.1.1) e) (congrArg (fun q => q.1.2) e),
     fun ⟨⟨u, v⟩, huv⟩ => by
      obtain ⟨g, ⟨h1, h3⟩, -⟩ := hS _ y u v h huv
      exact ⟨g, Subtype.ext (Prod.ext h1 h3)⟩⟩
  rw [Nat.card_congr e]
  have := Fintype.ofFinite X
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have := Finset.offDiag_card (Finset.univ : Finset X)
  rw [Finset.card_univ] at this
  rw [Nat.mul_sub_one, ← this]
  congr 1; ext q; simp

/-- **Step 1.** Exactly `n - 1` elements fix no point: the stabilisers have the order `n - 1`, and
only `1` lies in two of them. -/
lemma card_D : (D G X).ncard = Nat.card X - 1 := by
  classical
  have := finite_G hS h2
  have := Fintype.ofFinite G
  have := Fintype.ofFinite X
  let S : X → Finset G := fun x => Finset.univ.filter fun g => g • x = x ∧ g ≠ 1
  have hSc : ∀ x, (S x).card = Nat.card X - 2 := fun x => by
    have h := card_stab hS h2 x
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have e : S x = (Finset.univ.filter fun g => g ∈ stabilizer G x).erase 1 := by
      ext g; simp [S, and_comm]
    rw [e, Finset.card_erase_of_mem (by simp), h]; omega
  have hd : Set.PairwiseDisjoint (Finset.univ : Finset X) S := by
    intro x _ y _ hxy
    refine Finset.disjoint_left.mpr fun g h1 h3 => ?_
    simp only [S, Finset.mem_filter] at h1 h3
    exact h1.2.2 (eq_one hS hxy h1.2.1 h3.2.1)
  have hfix : (Finset.univ.biUnion S).card = Nat.card X * (Nat.card X - 2) := by
    rw [Finset.card_biUnion hd, Finset.sum_congr rfl fun x _ => hSc x]
    simp
  let F := insert (1 : G) (Finset.univ.biUnion S)
  have hF : F.card = Nat.card X * (Nat.card X - 2) + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [S]), hfix]
  have hD : D G X = (Fᶜ : Finset G) := by
    have : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
    ext g
    simp only [D, Set.mem_ofPred_eq, F, S, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro h (rfl | ⟨x, hx, -⟩)
      · exact h (Classical.arbitrary X) (one_smul _ _)
      · exact h x hx
    · intro h x hx
      by_cases h1 : g = 1
      · exact h (Or.inl h1)
      · exact h (Or.inr ⟨x, hx, h1⟩)
  rw [hD, Set.ncard_coe_finset, Finset.card_compl, hF, ← Nat.card_eq_fintype_card, card_G hS h2]
  obtain ⟨m, hm⟩ : ∃ m, Nat.card X = m + 2 := ⟨Nat.card X - 2, by omega⟩
  rw [hm]
  have : (m + 2) * (m + 2 - 1) = (m + 2) * (m + 2 - 2) + (m + 2) := by
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]; ring
  omega

/-- **Step 2.** Part (a). The set `N` of `1` and the elements without fixed points is a normal
subgroup, elementary abelian for a prime `p`, and regular. -/
theorem partA : ∃ N : Subgroup G, (N : Set G) = {g | g = 1 ∨ ∀ x : X, g • x ≠ x} ∧ N.Normal ∧
    (∃ p : ℕ, p.Prime ∧ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧ (∀ a ∈ N, a ^ p = 1) ∧
      ∃ k, Nat.card X = p ^ k) ∧
    ∀ x y : X, ∃! g : G, g ∈ N ∧ g • x = y := by
  have := finite_G hS h2
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show Nat.card X ≠ 1 by omega)
  have := Fact.mk hp
  -- an element `g` of order `p`
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) p
    (by rw [card_G hS h2]; exact hpn.mul_right _)
  have hg1 : g ≠ 1 := fun h => hp.one_lt.ne' (by rw [← hg, h, orderOf_one])
  -- `g` fixes no point
  have hgD : g ∈ D G X := fun x hx => by
    have h1 : p ∣ Nat.card X - 1 := by
      rw [← card_stab hS h2 x, ← hg, ← Subgroup.orderOf_mk g (show g ∈ stabilizer G x from hx)]
      exact orderOf_dvd_natCard _
    have h3 : p ∣ 1 := by
      have := Nat.dvd_sub hpn h1
      rwa [show Nat.card X - (Nat.card X - 1) = 1 by omega] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp h3)
  have one_D : (1 : G) ∉ D G X := fun h => by
    have : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
    exact h (Classical.arbitrary X) (one_smul _ _)
  -- all elements `≠ 1` of the centraliser fix no point
  let C := Subgroup.centralizer ({g} : Set G)
  have hC : (C : Set G) ⊆ insert 1 (D G X) := by
    intro h hh
    by_cases h1 : h = 1
    · exact Or.inl h1
    · refine Or.inr fun x hx => h1 ?_
      refine eq_one hS (hgD x).symm hx ?_
      rw [← mul_smul, Subgroup.mem_centralizer_singleton_iff.mp hh, mul_smul, hx]
  have cardN : (insert 1 (D G X)).ncard = Nat.card X := by
    rw [Set.ncard_insert_of_notMem one_D (Set.toFinite _), card_D hS h2]; omega
  have hC1 : Nat.card C ≤ Nat.card X := by
    rw [← cardN]; exact Set.ncard_le_ncard hC (Set.toFinite _)
  -- the conjugacy class of `g` lies in `N \ {1}`
  let K : Set G := Set.range fun x : G => x * g * x⁻¹
  have conjD : ∀ a ∈ D G X, ∀ k : G, k * a * k⁻¹ ∈ D G X := fun a ha k x hx => by
    apply ha (k⁻¹ • x)
    rw [mul_smul, mul_smul] at hx
    exact eq_inv_smul_iff.mpr hx
  have hK : K ⊆ D G X := by rintro _ ⟨k, rfl⟩; exact conjD g hgD k
  have hK1 : Nat.card K ≤ Nat.card X - 1 := by
    rw [← card_D hS h2]; exact Set.ncard_le_ncard hK (Set.toFinite _)
  have hprod : Nat.card K * Nat.card C = Nat.card X * (Nat.card X - 1) := by
    rw [← card_G hS h2]; exact (Cosets.ClassSize.finiteClassSizeByOrbitStabiliser g).2.1
  -- so both inequalities are equalities
  have hC2 : Nat.card C = Nat.card X := by
    refine le_antisymm hC1 ?_
    by_contra! hlt
    have h1 : 0 < Nat.card X - 1 := by omega
    have : Nat.card K * Nat.card C < Nat.card X * (Nat.card X - 1) :=
      calc _ ≤ (Nat.card X - 1) * Nat.card C := Nat.mul_le_mul_right _ hK1
        _ < (Nat.card X - 1) * Nat.card X := Nat.mul_lt_mul_of_pos_left hlt h1
        _ = _ := mul_comm _ _
    omega
  have hK2 : Nat.card K = Nat.card X - 1 := by
    rw [hC2, mul_comm] at hprod
    exact Nat.eq_of_mul_eq_mul_left (by omega) hprod
  have hKD : K = D G X := Set.eq_of_subset_of_ncard_le hK
    (by rw [card_D hS h2]; exact hK2.ge) (Set.toFinite _)
  have hCN : (C : Set G) = insert 1 (D G X) := Set.eq_of_subset_of_ncard_le hC
    (by rw [cardN]; exact hC2.ge) (Set.toFinite _)
  have memC : ∀ a, a ∈ C ↔ a = 1 ∨ a ∈ D G X := fun a => by
    rw [← SetLike.mem_coe, hCN]; rfl
  -- `N` is normal, being a union of classes
  have hn : C.Normal := ⟨fun a ha k => by
    rcases (memC a).mp ha with rfl | h
    · rw [mul_one, mul_inv_cancel]; exact one_mem _
    · exact (memC _).mpr (Or.inr (conjD a h k))⟩
  have hpow : ∀ a ∈ C, a ^ p = 1 := fun a ha => by
    rcases (memC a).mp ha with rfl | h
    · exact one_pow p
    · rw [← hKD] at h
      obtain ⟨k, rfl⟩ := h
      rw [conj_pow, ← hg, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  refine ⟨C, hCN, hn, ⟨p, hp, fun a ha b hb => ?_, hpow, ?_⟩, fun x y => ?_⟩
  · -- the centraliser of `b ≠ 1` is conjugate to `N`, that is, equal to `N`
    rcases (memC b).mp hb with rfl | h
    · rw [mul_one, one_mul]
    · rw [← hKD] at h
      obtain ⟨k, rfl⟩ := h
      have h3 : k⁻¹ * a * k ∈ C := by simpa using hn.conj_mem a ha k⁻¹
      have h4 : k⁻¹ * a * k * g = g * (k⁻¹ * a * k) := Subgroup.mem_centralizer_singleton_iff.mp h3
      calc a * (k * g * k⁻¹) = k * (k⁻¹ * a * k * g) * k⁻¹ := by group
        _ = k * (g * (k⁻¹ * a * k)) * k⁻¹ := by rw [h4]
        _ = _ := by group
  · have hP : IsPGroup p C := fun a => ⟨1, Subtype.ext (by simpa using hpow a a.2)⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    exact ⟨k, by rw [← hC2, hk]⟩
  · -- `N` is regular
    have free : ∀ a ∈ C, ∀ z : X, a • z = z → a = 1 := fun a ha z hz =>
      ((memC a).mp ha).resolve_right fun h => h z hz
    have inj : Function.Injective fun a : C => a.1 • x := fun a b e => by
      have : (b⁻¹ * a : C).1 = 1 := free _ (b⁻¹ * a).2 x (by
        change (b.1⁻¹ * a.1) • x = x
        rw [mul_smul, show a.1 • x = b.1 • x from e, inv_smul_smul])
      exact (inv_mul_eq_one.mp (Subtype.ext this)).symm
    have bij := (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, hC2⟩
    obtain ⟨a, ha⟩ := bij.2 y
    exact ⟨a, ⟨a.2, ha⟩, fun b hb => congrArg Subtype.val (inj (a₁ := ⟨b, hb.1⟩) (hb.2.trans ha.symm))⟩

end Count

section Field
/-! Step 3. The operations on `X`, for two different points `o` and `e`. -/

variable {G X : Type*} [Group G] [MulAction G X] {N : Subgroup G} {o e : X}
  {τ μ : X → G}

/-- What is used about the elements `τ_b` and `μ_a`. -/
structure Data (N : Subgroup G) (o e : X) (τ μ : X → G) : Prop where
  ne : o ≠ e
  normal : N.Normal
  comm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a
  uniqN : ∀ a ∈ N, ∀ b ∈ N, a • o = b • o → a = b
  uniq0 : ∀ a b : G, a • o = o → b • o = o → a • e = b • e → a = b
  τ_mem : ∀ b, τ b ∈ N
  τ_o : ∀ b, τ b • o = b
  μ_o : ∀ a, a ≠ o → μ a • o = o
  μ_e : ∀ a, a ≠ o → μ a • e = a

variable (d : Data N o e τ μ)
include d

lemma Data.τ_add (b c : X) : τ b * τ c = τ (τ b • c) :=
  d.uniqN _ (mul_mem (d.τ_mem b) (d.τ_mem c)) _ (d.τ_mem _) (by
    rw [mul_smul, d.τ_o, d.τ_o])

lemma Data.τ_zero : τ o = 1 := d.uniqN _ (d.τ_mem _) _ (one_mem _) (by rw [d.τ_o, one_smul])

lemma Data.μ_ne {a b : X} (ha : a ≠ o) (hb : b ≠ o) : μ a • b ≠ o := fun h =>
  hb (smul_left_cancel (μ a) (h.trans (d.μ_o a ha).symm))

lemma Data.μ_mul {a b : X} (ha : a ≠ o) (hb : b ≠ o) : μ a * μ b = μ (μ a • b) :=
  d.uniq0 _ _ (by rw [mul_smul, d.μ_o b hb, d.μ_o a ha]) (d.μ_o _ (d.μ_ne ha hb))
    (by rw [mul_smul, d.μ_e b hb, d.μ_e _ (d.μ_ne ha hb)])

lemma Data.μ_one : μ e = 1 :=
  d.uniq0 _ _ (d.μ_o e d.ne.symm) (one_smul _ _) (by rw [d.μ_e e d.ne.symm, one_smul])

/-- `μ_a τ_b μ_a⁻¹ = τ_{ab}`. -/
lemma Data.conj {a : X} (ha : a ≠ o) (b : X) : μ a * τ b * (μ a)⁻¹ = τ (μ a • b) :=
  d.uniqN _ (d.normal.conj_mem _ (d.τ_mem b) _) _ (d.τ_mem _) (by
    have h : (μ a)⁻¹ • o = o := inv_smul_eq_iff.mpr (d.μ_o a ha).symm
    rw [mul_smul, h, mul_smul, d.τ_o, d.τ_o])

open Classical in
/-- **Step 3.** `b + c = τ_b(c)`, `a b = μ_a(b)` for `a ≠ 0` and `0 b = 0` make `X` a near-field. -/
@[reducible] noncomputable def Data.nearField : NearField X :=
  { add := fun b c => τ b • c
    zero := o
    neg := fun b => (τ b)⁻¹ • o
    nsmul := @nsmulRec X ⟨o⟩ ⟨fun b c => τ b • c⟩
    zsmul := @zsmulRec X ⟨o⟩ ⟨fun b c => τ b • c⟩ ⟨fun b => (τ b)⁻¹ • o⟩
      (@nsmulRec X ⟨o⟩ ⟨fun b c => τ b • c⟩)
    mul := fun a b => if a = o then o else μ a • b
    one := e
    inv := fun a => if a = o then o else (μ a)⁻¹ • e
    add_assoc := fun a b c => by
      change τ (τ a • b) • c = τ a • τ b • c
      rw [← d.τ_add, mul_smul]
    zero_add := fun a => by change τ o • a = a; rw [d.τ_zero, one_smul]
    add_zero := fun a => d.τ_o a
    add_comm := fun a b => by
      change τ a • b = τ b • a
      calc τ a • b = (τ a * τ b) • o := by rw [mul_smul, d.τ_o]
        _ = (τ b * τ a) • o := by rw [d.comm _ (d.τ_mem a) _ (d.τ_mem b)]
        _ = _ := by rw [mul_smul, d.τ_o]
    neg_add_cancel := fun a => by
      change τ ((τ a)⁻¹ • o) • a = o
      have : τ ((τ a)⁻¹ • o) = (τ a)⁻¹ :=
        d.uniqN _ (d.τ_mem _) _ (inv_mem (d.τ_mem a)) (d.τ_o _)
      rw [this, inv_smul_eq_iff, d.τ_o]
    mul_assoc := fun a b c => by
      change (if (if a = o then o else μ a • b) = o then o else μ (if a = o then o else μ a • b) • c)
        = if a = o then o else μ a • (if b = o then o else μ b • c)
      by_cases ha : a = o
      · simp [ha]
      · by_cases hb : b = o
        · simp [ha, hb, d.μ_o a ha]
        · simp only [ha, hb, ite_false, d.μ_ne ha hb]
          rw [← d.μ_mul ha hb, mul_smul]
    one_mul := fun a => by
      change (if e = o then o else μ e • a) = a
      rw [ite_eq_right d.ne.symm, d.μ_one, one_smul]
    mul_one := fun a => by
      change (if a = o then o else μ a • e) = a
      by_cases ha : a = o
      · rw [ite_eq_left ha, ha]
      · rw [ite_eq_right ha, d.μ_e a ha]
    zero_mul := fun a => ite_eq_left rfl
    mul_zero := fun a => by
      change (if a = o then o else μ a • o) = o
      by_cases ha : a = o
      · rw [ite_eq_left ha]
      · rw [ite_eq_right ha, d.μ_o a ha]
    exists_pair_ne := ⟨o, e, d.ne⟩
    inv_zero := ite_eq_left rfl
    mul_inv_cancel := fun a ha => by
      have ha : a ≠ o := ha
      change (if a = o then o else μ a • (if a = o then o else (μ a)⁻¹ • e)) = e
      rw [ite_eq_right ha, ite_eq_right ha, smul_inv_smul]
    left_distrib := fun a b c => by
      change (if a = o then o else μ a • τ b • c) =
        τ (if a = o then o else μ a • b) • (if a = o then o else μ a • c)
      by_cases ha : a = o
      · simp only [ha, ite_true]; exact (d.τ_o o).symm
      · simp only [ha, ite_false]
        rw [← d.conj ha, ← mul_smul, ← mul_smul, inv_mul_cancel_right] }

end Field

/-- The affine group of a near-field is sharply 2-transitive (the converse, shown in
`grp.permutation-groups.near-field`). -/
lemma affine_sharp {F : Type*} [NearField F] (x y u v : F) (hxy : x ≠ y) (huv : u ≠ v) :
    ∃! q : F × F, q.1 ≠ 0 ∧ q.1 * x + q.2 = u ∧ q.1 * y + q.2 = v := by
  have mul_neg' : ∀ a b : F, a * -b = -(a * b) := fun a b => by
    rw [eq_neg_iff_add_eq_zero, ← NearField.left_distrib, neg_add_cancel, mul_zero]
  have mul_sub' : ∀ a b c : F, a * (b - c) = a * b - a * c := fun a b c => by
    rw [sub_eq_add_neg, NearField.left_distrib, mul_neg', ← sub_eq_add_neg]
  have h1 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h2 : u - v ≠ 0 := sub_ne_zero.mpr huv
  refine ⟨((u - v) * (x - y)⁻¹, u - (u - v) * (x - y)⁻¹ * x),
    ⟨mul_ne_zero h2 (inv_ne_zero h1), add_sub_cancel _ _, ?_⟩, ?_⟩
  · have h3 : (u - v) * (x - y)⁻¹ * x - (u - v) * (x - y)⁻¹ * y = u - v := by
      rw [← mul_sub', inv_mul_cancel_right₀ h1]
    change (u - v) * (x - y)⁻¹ * y + (u - (u - v) * (x - y)⁻¹ * x) = v
    generalize (u - v) * (x - y)⁻¹ = c at h3 ⊢
    have : c * y = c * x - (u - v) := by rw [← h3]; abel
    rw [this]; abel
  · rintro ⟨a, b⟩ ⟨-, ha, hb⟩
    simp only at ha hb
    have h3 : a * (x - y) = u - v := by rw [mul_sub', ← ha, ← hb]; abel
    have h4 : a = (u - v) * (x - y)⁻¹ := by rw [← h3, mul_inv_cancel_right₀ h1]
    subst h4
    exact Prod.ext rfl (eq_sub_of_add_eq' ha)

/-- **`grp.permutation-groups.sharply-two-transitive.proof`.** Let `G` act sharply 2-transitively on
a finite set `X` with at least two points. (a) `1` and the elements without fixed points form a
normal elementary abelian `p`-subgroup that is regular on `X`, and `|X|` is a power of `p`.
(b) There are a near-field `F` and a bijection from `X` to `F` that carries `G` to the group of the
maps `x ↦ a x + b` with `a ≠ 0`, and each stabiliser is isomorphic to `F \ {0}`. The converse
is `affine_sharp`. -/
theorem sharplyTwoTransitive.{u, v} {G : Type u} {X : Type v} [Group G] [MulAction G X] [Finite X]
    (h2 : 2 ≤ Nat.card X) (hS : Sharp G X) :
    (∃ N : Subgroup G, (N : Set G) = {g | g = 1 ∨ ∀ x : X, g • x ≠ x} ∧ N.Normal ∧
      (∃ p : ℕ, p.Prime ∧ (∀ a ∈ N, ∀ b ∈ N, a * b = b * a) ∧ (∀ a ∈ N, a ^ p = 1) ∧
        ∃ k, Nat.card X = p ^ k) ∧
      ∀ x y : X, ∃! g : G, g ∈ N ∧ g • x = y) ∧
    ∃ (F : Type v) (_ : NearField F) (φ : X ≃ F),
      (∀ g : G, ∃ a b : F, a ≠ 0 ∧ ∀ x, φ (g • x) = a * φ x + b) ∧
      (∀ a b : F, a ≠ 0 → ∃ g : G, ∀ x, φ (g • x) = a * φ x + b) ∧
      ∀ x : X, Nonempty (stabilizer G x ≃* Fˣ) := by
  refine ⟨partA hS h2, ?_⟩
  obtain ⟨N, -, hn, ⟨p, -, hc, -, -⟩, hreg⟩ := partA hS h2
  have : Nonempty X := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨o⟩ := this
  obtain ⟨e, hne⟩ := other h2 o
  have hμ : ∀ a : X, ∃ g : G, a ≠ o → g • o = o ∧ g • e = a := fun a => by
    by_cases ha : a = o
    · exact ⟨1, fun h => absurd ha h⟩
    · obtain ⟨g, hg, -⟩ := hS o e o a hne (Ne.symm ha); exact ⟨g, fun _ => hg⟩
  choose μ hμ using hμ
  choose τ hτ using fun b : X => (hreg o b).exists
  have d : Data N o e τ μ :=
    { ne := hne, normal := hn, comm := hc
      uniqN := fun a ha b hb h => (hreg o (b • o)).unique ⟨ha, h⟩ ⟨hb, rfl⟩
      uniq0 := fun a b ha hb h => inj_pair hS hne (ha.trans hb.symm) h
      τ_mem := fun b => (hτ b).1, τ_o := fun b => (hτ b).2
      μ_o := fun a ha => (hμ a ha).1, μ_e := fun a ha => (hμ a ha).2 }
  let inst : NearField X := d.nearField
  have hadd : ∀ b c : X, b + c = τ b • c := fun _ _ => rfl
  have hmul : ∀ a b : X, a ≠ o → a * b = μ a • b := fun a b ha => ite_eq_right ha
  have aff : ∀ (a b : X), a ≠ o → ∀ x, (τ b * μ a) • x = a * x + b := fun a b ha x => by
    rw [add_comm, hadd, hmul a x ha, mul_smul]
  -- Step 4
  have hG : ∀ g : G, ∃ a b, a ≠ o ∧ g = τ b * μ a := fun g => by
    -- `(τ_b)⁻¹ g` with `b = g 0` is in the stabiliser of `0`
    have h0 : ((τ (g • o))⁻¹ * g) • o = o := by rw [mul_smul, inv_smul_eq_iff, d.τ_o]
    have hne' : ((τ (g • o))⁻¹ * g) • e ≠ o := fun h => hne (smul_left_cancel _ (h0.trans h.symm))
    refine ⟨((τ (g • o))⁻¹ * g) • e, g • o, hne', ?_⟩
    rw [← inv_mul_eq_iff_eq_mul]
    exact d.uniq0 _ _ h0 (d.μ_o _ hne') (d.μ_e _ hne').symm
  refine ⟨X, inst, Equiv.refl X, fun g => ?_, fun a b ha => ⟨τ b * μ a, aff a b ha⟩, fun x => ?_⟩
  · obtain ⟨a, b, ha, rfl⟩ := hG g
    exact ⟨a, b, ha, aff a b ha⟩
  · -- the stabiliser of `0` consists of the `μ_a`, and all stabilisers are conjugate
    let ψ : Xˣ →* stabilizer G o :=
      { toFun := fun a => ⟨μ a, d.μ_o a a.ne_zero⟩
        map_one' := Subtype.ext d.μ_one
        map_mul' := fun a b => Subtype.ext (by
          change μ ((a : X) * b) = μ a * μ b
          rw [hmul _ _ a.ne_zero, d.μ_mul a.ne_zero b.ne_zero]) }
    have hψ : Function.Bijective ψ := by
      constructor
      · intro a b h
        have h' : μ a = μ b := congrArg Subtype.val h
        exact Units.ext (by rw [← d.μ_e a a.ne_zero, h', d.μ_e b b.ne_zero])
      · intro g
        have h0 : g.1 • o = o := g.2
        have hne' : g.1 • e ≠ o := fun h => hne (smul_left_cancel _ (h0.trans h.symm))
        exact ⟨Units.mk0 (g.1 • e) hne', Subtype.ext
          (d.uniq0 _ _ (d.μ_o _ hne') h0 (d.μ_e _ hne'))⟩
    obtain ⟨g, hg, -⟩ := hreg o x
    exact ⟨(stabilizerEquivStabilizer hg.2.symm).symm.trans (MulEquiv.ofBijective ψ hψ).symm⟩

end Arche.Lessons.PermutationAlgorithms.SharplyTwoTransitive
