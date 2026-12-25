import Arche.Lessons.Nilpotent.CentralModuloN
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace Arche.Lessons.Nilpotent.MaximalAbelianNormal

open Subgroup Arche.Lessons.Nilpotent.CentralModuloN

variable {G : Type*} [Group G]

/-- `A` is maximal among the abelian normal subgroups of `G`. -/
abbrev IsMaximalAbelianNormal (A : Subgroup G) : Prop :=
  Maximal (fun B : Subgroup G => B.Normal ∧ ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) A

/-- The remark in the statement: such a subgroup exists in every group, by Zorn's lemma. -/
theorem exists_isMaximalAbelianNormal (G : Type*) [Group G] :
    ∃ A : Subgroup G, IsMaximalAbelianNormal A := by
  refine zorn_le₀ {B : Subgroup G | B.Normal ∧ ∀ x ∈ B, ∀ y ∈ B, x * y = y * x} fun c hc chain => ?_
  rcases c.eq_empty_or_nonempty with rfl | ne
  · refine ⟨⊥, ⟨inferInstance, ?_⟩, by simp⟩
    simp
  · have mem (x : G) : x ∈ sSup c ↔ ∃ B ∈ c, x ∈ B := mem_sSup_of_directedOn ne chain.directedOn
    refine ⟨sSup c, ⟨⟨fun x hx g => ?_⟩, fun x hx y hy => ?_⟩, fun B hB => le_sSup hB⟩
    · obtain ⟨B, hB, h⟩ := (mem x).1 hx
      exact (mem _).2 ⟨B, hB, (hc hB).1.conj_mem x h g⟩
    · obtain ⟨B, hB, h⟩ := (mem x).1 hx
      obtain ⟨C, hC, h'⟩ := (mem y).1 hy
      rcases chain.total hB hC with l | l
      · exact (hc hC).2 x (l h) y h'
      · exact (hc hB).2 x h y (l h')

/-- A normal subgroup `C` that is not contained in the normal subgroup `A` has an element outside `A`
that is central modulo `A`, if `G` is nilpotent. -/
theorem exists_central_mod [Group.IsNilpotent G] (A C : Subgroup G) [A.Normal] [C.Normal]
    (h : ¬ C ≤ A) : ∃ x ∈ C, x ∉ A ∧ (x : G ⧸ A) ∈ center (G ⧸ A) := by
  have hC : (C.map (QuotientGroup.mk' A)).Normal :=
    Normal.map inferInstance _ (QuotientGroup.mk'_surjective A)
  have ne : C.map (QuotientGroup.mk' A) ≠ ⊥ := by
    rwa [Ne, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have := Group.IsNilpotent.inf_center_ne_bot_of_normal ne
  obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 this
  obtain ⟨x, hx, e⟩ := hz.1
  refine ⟨x, hx, fun hA => hz1 (Subtype.ext ?_), ?_⟩
  · change z = 1
    rw [← e]
    exact (QuotientGroup.eq_one_iff x).2 hA
  · exact (show (x : G ⧸ A) = z from e) ▸ hz.2

/-- Part 1. -/
theorem centralizer_eq [Group.IsNilpotent G] {A : Subgroup G} (hA : IsMaximalAbelianNormal A) :
    centralizer (A : Set G) = A := by
  have : A.Normal := hA.prop.1
  have ab := hA.prop.2
  have le : A ≤ centralizer (A : Set G) := fun a ha =>
    mem_centralizer_iff.2 fun y hy => ab y hy a ha
  by_contra ne
  obtain ⟨x, hxC, hxA, hx⟩ := exists_central_mod A (centralizer (A : Set G))
    fun h => ne (le_antisymm h le)
  have cx (a : G) (ha : a ∈ A) : a * x = x * a := mem_centralizer_iff.1 hxC a ha
  -- `B = A⟨x⟩`
  have memB (b : G) : b ∈ A ⊔ zpowers x ↔ ∃ a ∈ A, ∃ k : ℤ, a * x ^ k = b := by
    rw [mem_sup_of_normal_left]
    simp [mem_zpowers_iff]
  have hB : (A ⊔ zpowers x).Normal ∧
      ∀ b ∈ A ⊔ zpowers x, ∀ c ∈ A ⊔ zpowers x, b * c = c * b := by
    constructor
    · rw [← normalizer_eq_top_iff, eq_top_iff]
      have conj (g b : G) (hb : b ∈ A ⊔ zpowers x) : g * b * g⁻¹ ∈ A ⊔ zpowers x := by
        obtain ⟨a, ha, k, rfl⟩ := (memB b).1 hb
        have h1 : x⁻¹ * g * x * g⁻¹ ∈ A := by
          simpa using (coset_central_iff A x).1 hx g⁻¹
        have h2 : g * x * g⁻¹ ∈ A ⊔ zpowers x := by
          have e : g * x * g⁻¹ = x * (x⁻¹ * g * x * g⁻¹) := by group
          rw [e]
          exact mul_mem (mem_sup_right (mem_zpowers x)) (mem_sup_left h1)
        have e : g * (a * x ^ k) * g⁻¹ = g * a * g⁻¹ * (g * x * g⁻¹) ^ k := by
          rw [conj_zpow]; group
        rw [e]
        exact mul_mem (mem_sup_left (this.conj_mem a ha g)) (zpow_mem h2 k)
      intro g _
      rw [mem_normalizer_iff]
      refine fun b => ⟨conj g b, fun h => ?_⟩
      simpa [mul_assoc] using conj g⁻¹ _ h
    · intro b hb c hc
      obtain ⟨a, ha, k, rfl⟩ := (memB b).1 hb
      obtain ⟨a', ha', l, rfl⟩ := (memB c).1 hc
      have c1 : Commute a x := cx a ha
      have c2 : Commute a' x := cx a' ha'
      have c3 : Commute a a' := ab a ha a' ha'
      exact ((c3.mul_right (c1.zpow_right l)).mul_left
        ((c2.zpow_right k).symm.mul_right ((Commute.refl x).zpow_zpow k l))).eq
  exact hxA (hA.le_of_ge hB le_sup_left (mem_sup_right (mem_zpowers x)))

/-- Conjugation `g ↦ (y ↦ g y g⁻¹)` on a normal subgroup has the centraliser as its kernel. -/
theorem ker_conjNormal (A : Subgroup G) [A.Normal] :
    (MulAut.conjNormal : G →* MulAut A).ker = centralizer (A : Set G) := by
  ext g
  rw [MonoidHom.mem_ker, mem_centralizer_iff, DFunLike.ext_iff]
  constructor
  · intro h y hy
    have := congrArg Subtype.val (h ⟨y, hy⟩)
    rw [MulAut.conjNormal_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul] at this
    exact this.symm
  · intro h y
    ext
    rw [MulAut.conjNormal_apply, MulAut.one_apply, mul_inv_eq_iff_eq_mul]
    exact (h y y.2).symm

section count
variable [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- One step of the chain: a normal `B < A` is contained in a normal `B' ≤ A` with
`|B'| = p|B|` and `[B', G] ≤ B`. -/
theorem chain_step (hG : IsPGroup p G) (A : Subgroup G) [A.Normal] (B : Subgroup G) [B.Normal]
    (hB : B < A) : ∃ B' : Subgroup G, B'.Normal ∧ B' ≤ A ∧ B ≤ B' ∧ ⁅B', (⊤ : Subgroup G)⁆ ≤ B ∧
      Nat.card B' = p * Nat.card B := by
  have := hG.isNilpotent
  obtain ⟨y, hyA, hyB, hy⟩ := exists_central_mod B A (not_le_of_gt hB)
  -- a power of the central element of order `p ^ m` has order `p`
  obtain ⟨m, hm⟩ := IsPGroup.iff_orderOf.1 (hG.to_quotient B) (y : G ⧸ B)
  have m0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hm
    exact hyB ((QuotientGroup.eq_one_iff y).1 hm)
  let z := y ^ p ^ (m - 1)
  have hz : (z : G ⧸ B) ∈ center (G ⧸ B) := pow_mem hy _
  have oz : orderOf (z : G ⧸ B) = p := by
    change orderOf ((y : G ⧸ B) ^ p ^ (m - 1)) = p
    rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.out.ne_zero) (hm ▸ pow_dvd_pow p (Nat.sub_le m 1)), hm,
      Nat.pow_div (Nat.sub_le m 1) hp.out.pos, Nat.sub_sub_self (Nat.one_le_iff_ne_zero.2 m0),
      pow_one]
  let Z := zpowers (z : G ⧸ B)
  have hZ : Z ≤ center (G ⧸ B) := (zpowers_le).2 hz
  have ZN : Z.Normal := ⟨fun x hx g => by
    rwa [mem_center_iff.1 (hZ hx) g, mul_inv_cancel_right]⟩
  have BB' : B ≤ Z.comap (QuotientGroup.mk' B) := by
    simpa using (QuotientGroup.mk' B).ker_le_comap Z
  refine ⟨Z.comap (QuotientGroup.mk' B), ZN.comap _, ?_, BB', ?_, ?_⟩
  · rintro x hx
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (mem_comap.1 hx)
    have : (z ^ k)⁻¹ * x ∈ B := QuotientGroup.eq.1 hk
    rw [← mul_inv_cancel_left (z ^ k) x]
    exact mul_mem (zpow_mem (pow_mem hyA _) k) (hB.le this)
  · exact ((centralModuloN B).2 _).1.1 fun h hh => hZ hh
  · have h1 := card_mul_index (Z.comap (QuotientGroup.mk' B))
    rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective B)] at h1
    have h2 := card_mul_index Z
    rw [Nat.card_zpowers, oz] at h2
    have h3 := card_eq_card_quotient_mul_card_subgroup B
    have pos : 0 < Z.index := Nat.pos_of_ne_zero index_ne_zero_of_finite
    refine Nat.eq_of_mul_eq_mul_right pos ?_
    rw [h1, h3, ← h2]
    ring

/-- Step 1: the chain `1 = A_0 < A_1 < ⋯ < A_a = A`. -/
theorem exists_chain (A : Subgroup G) [A.Normal] (hG : IsPGroup p G) {a : ℕ}
    (ha : Nat.card A = p ^ a) :
    ∃ B : ℕ → Subgroup G, B 0 = ⊥ ∧ B a = A ∧ (∀ j, (B j).Normal) ∧ (∀ j, B j ≤ A) ∧
      (∀ j, B j ≤ B (j + 1)) ∧ (∀ j, ⁅B (j + 1), (⊤ : Subgroup G)⁆ ≤ B j) ∧
      ∀ j ≤ a, Nat.card (B j) = p ^ j := by
  have step (B : {B : Subgroup G // B.Normal ∧ B ≤ A}) : ∃ B' : {B : Subgroup G // B.Normal ∧ B ≤ A},
      B.1 ≤ B'.1 ∧ ⁅B'.1, (⊤ : Subgroup G)⁆ ≤ B.1 ∧
        (B.1 ≠ A → Nat.card B'.1 = p * Nat.card B.1) := by
    obtain ⟨B, hB, hBA⟩ := B
    by_cases e : B = A
    · exact ⟨⟨B, hB, hBA⟩, le_rfl, commutator_le_left _ _, fun h => absurd e h⟩
    · obtain ⟨B', h1, h2, h3, h4, h5⟩ := chain_step hG A B (lt_of_le_of_ne hBA e)
      exact ⟨⟨B', h1, h2⟩, h3, h4, fun _ => h5⟩
  choose f f1 f2 f3 using step
  let S (j : ℕ) := f^[j] ⟨⊥, inferInstance, bot_le⟩
  have succ (j : ℕ) : S (j + 1) = f (S j) := Function.iterate_succ_apply' f j _
  have card (j : ℕ) (hj : j ≤ a) : Nat.card (S j).1 = p ^ j := by
    induction j with
    | zero => exact card_bot
    | succ j ih =>
      have ih := ih (by omega)
      rw [succ, f3 _ fun e => ?_, ih, pow_succ']
      rw [e, ha] at ih
      have := Nat.pow_right_injective hp.out.two_le ih
      omega
  refine ⟨fun j => (S j).1, rfl, ?_, fun j => (S j).2.1, fun j => (S j).2.2, fun j => ?_,
    fun j => ?_, card⟩
  · exact eq_of_le_of_card_ge (S a).2.2 (by rw [card a le_rfl, ha])
  · change _ ≤ (S (j + 1)).1
    rw [succ]; exact f1 _
  · change ⁅(S (j + 1)).1, _⁆ ≤ _
    rw [succ]; exact f2 _

/-- Part 3. -/
theorem order_bound {A : Subgroup G} (hA : IsMaximalAbelianNormal A) {n a : ℕ}
    (hn : Nat.card G = p ^ n) (ha : Nat.card A = p ^ a) : n ≤ a * (a + 1) / 2 := by
  have hG : IsPGroup p G := IsPGroup.of_card hn
  have := hG.isNilpotent
  have AN : A.Normal := hA.prop.1
  have self := centralizer_eq hA
  obtain ⟨B, B0, Ba, -, BA, mono, comm, card⟩ := exists_chain A hG ha
  -- Step 2: `x_j` in `A_{j+1}` outside `A_j`, for `j < a`
  have ex (j : Fin a) : ∃ x ∈ B (j + 1), x ∉ B j := by
    refine not_le_iff_exists_mem_notMem.1 fun h => ?_
    have := Nat.card_mono (Set.toFinite _) h
    change Nat.card (B (j + 1)) ≤ Nat.card (B j) at this
    rw [card _ j.2, card _ j.2.le] at this
    exact absurd this (not_le_of_gt (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self j)))
  choose x hx hx' using ex
  have gen (j : ℕ) (hj : j ≤ a) : B j ≤ closure (Set.range x) := by
    induction j with
    | zero => rw [B0]; exact bot_le
    | succ j ih =>
      have ih := ih (by omega)
      let K := B (j + 1) ⊓ closure (Set.range x)
      have h1 : B j ≤ K := le_inf (mono j) ih
      have h2 : K ≤ B (j + 1) := inf_le_left
      have xK : x ⟨j, hj⟩ ∈ K := ⟨hx ⟨j, hj⟩, subset_closure ⟨_, rfl⟩⟩
      -- the index of `A_j` in `A_{j+1}` is `p`
      have idx : (B j).relIndex (B (j + 1)) = p := by
        have := relIndex_mul_relIndex ⊥ (B j) (B (j + 1)) bot_le (mono j)
        rw [relIndex_bot_left, relIndex_bot_left, card _ hj, card _ (by omega), pow_succ] at this
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos j) this
      have mul := relIndex_mul_relIndex _ _ _ h1 h2
      rw [idx] at mul
      rcases hp.out.eq_one_or_self_of_dvd _ (Dvd.intro _ mul) with e | e
      · exact absurd (relIndex_eq_one.1 e xK) (hx' ⟨j, hj⟩)
      · rw [e] at mul
        have : K.relIndex (B (j + 1)) = 1 :=
          Nat.eq_of_mul_eq_mul_left hp.out.pos (by rw [mul, mul_one])
        exact (relIndex_eq_one.1 this).trans inf_le_right
  -- Step 3: the coset of `g` is sent to the tuple of the `x_j^g`, recorded by `[x_j, g]` in `A_j`
  have mem (j : Fin a) (g : G) : (x j)⁻¹ * g⁻¹ * x j * g ∈ B j :=
    (commutator_top_le_iff _ _).1 (comm j) _ (hx j) g
  let T (q : G ⧸ A) (j : Fin a) : B j := ⟨_, mem j q.out⟩
  have inj : Function.Injective T := by
    intro q r h
    have e (j : Fin a) : q.out⁻¹ * x j * q.out = r.out⁻¹ * x j * r.out := by
      have := congrArg Subtype.val (congrFun h j)
      change (x j)⁻¹ * q.out⁻¹ * x j * q.out = (x j)⁻¹ * r.out⁻¹ * x j * r.out at this
      simpa [mul_assoc] using this
    have : r.out * q.out⁻¹ ∈ A := by
      have h1 : r.out * q.out⁻¹ ∈ centralizer (closure (Set.range x) : Set G) := by
        rw [centralizer_closure, mem_centralizer_iff]
        rintro _ ⟨j, rfl⟩
        calc x j * (r.out * q.out⁻¹) = r.out * (r.out⁻¹ * x j * r.out) * q.out⁻¹ := by group
          _ = r.out * (q.out⁻¹ * x j * q.out) * q.out⁻¹ := by rw [e]
          _ = _ := by group
      exact self.le (centralizer_le (show (A : Set G) ⊆ closure (Set.range x) from
        Ba.ge.trans (gen a le_rfl)) h1)
    have : q.out⁻¹ * r.out ∈ A := AN.mem_comm_iff.1 this
    rw [← q.out_eq, ← r.out_eq]
    exact QuotientGroup.eq.2 this
  have le := Nat.card_le_card_of_injective T inj
  have c1 : Nat.card (∀ j : Fin a, B j) = p ^ ∑ j ∈ Finset.range a, j := by
    rw [Nat.card_pi, Finset.prod_congr rfl fun (j : Fin a) _ => card j j.2.le,
      Fin.prod_univ_eq_prod_range (fun j => p ^ j) a, Finset.prod_pow_eq_pow_sum]
  have c2 := card_eq_card_quotient_mul_card_subgroup A
  rw [hn, ha] at c2
  rw [c1] at le
  have : p ^ n ≤ p ^ (∑ j ∈ Finset.range a, j + a) := by
    rw [c2, pow_add]; exact Nat.mul_le_mul_right _ le
  have := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 this
  rwa [← Finset.sum_range_succ, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm] at this

end count

/-- Certificate for
`grp.nilpotent.abelian-normal-self-centralising.proof-central-element-of-the-quotient`. -/
theorem maximalAbelianNormal (G : Type*) [Group G] :
    (∃ A : Subgroup G, IsMaximalAbelianNormal A) ∧
    ∀ [Group.IsNilpotent G] (A : Subgroup G), IsMaximalAbelianNormal A →
      centralizer (A : Set G) = A ∧
      (∃ φ : G →* MulAut A, (∀ g (y : A), (φ g y : G) = g * y * g⁻¹) ∧
        φ.ker = centralizer (A : Set G) ∧ φ.ker = A ∧
        ∃ _ : A.Normal, Nonempty (G ⧸ A ≃* φ.range)) ∧
      ∀ p n a : ℕ, p.Prime → Nat.card G = p ^ n → Nat.card A = p ^ a → n ≤ a * (a + 1) / 2 := by
  refine ⟨exists_isMaximalAbelianNormal G, fun A hA => ?_⟩
  have AN : A.Normal := hA.prop.1
  have self := centralizer_eq hA
  have ker := ker_conjNormal A
  refine ⟨self, ⟨MulAut.conjNormal, MulAut.conjNormal_apply, ker, ker.trans self, AN,
    ⟨(QuotientGroup.quotientMulEquivOfEq (ker.trans self).symm).trans
      (QuotientGroup.quotientKerEquivRange _)⟩⟩, fun p n a hp hn ha => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Finite G := Nat.finite_of_card_ne_zero (hn ▸ pow_ne_zero _ hp.ne_zero)
  exact order_bound hA hn ha

end Arche.Lessons.Nilpotent.MaximalAbelianNormal
