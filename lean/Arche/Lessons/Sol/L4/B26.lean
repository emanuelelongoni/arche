import Mathlib

/-!
Certificates for the worked solutions `x.grp.linear.iwasawa.13` to `.19` and
`x.grp.linear.order-of-gl.01`.
-/

namespace Arche.Lessons.Sol.L4.B26

open Equiv Equiv.Perm MulAction Set
open scoped Pointwise commutatorElement

theorem center_perm_bot {α : Type*} [DecidableEq α] [Finite α] (h : 3 ≤ Nat.card α) :
    Subgroup.center (Perm α) = ⊥ := by
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at h
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  refine Equiv.ext fun a => ?_
  rw [Perm.one_apply]
  by_contra hb
  obtain ⟨c, hc⟩ : ∃ c : α, c ∉ ({a, x a} : Finset α) := by
    by_contra hc
    simp only [not_exists, not_not] at hc
    have le := Finset.card_le_card (s := Finset.univ) (t := {a, x a}) fun c _ => hc c
    have := Finset.card_le_two (a := a) (b := x a)
    rw [Finset.card_univ] at le
    omega
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have := congrArg (fun f : Perm α => f a) (Subgroup.mem_center_iff.1 hx (swap (x a) c))
  simp only [Perm.mul_apply, swap_apply_left,
    swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm hc.1)] at this
  exact hc.2 this

/-! ## Exercise 13: the affine group of `F_7` -/

section E13

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The group of the maps `x ↦ c x + k` of `F_7`, `c ≠ 0`. -/
def aff : Subgroup (Perm (ZMod 7)) where
  carrier := {g | ∃ c : (ZMod 7)ˣ, ∃ k : ZMod 7, ∀ x, g x = c * x + k}
  one_mem' := ⟨1, 0, fun x => by simp⟩
  mul_mem' := by
    rintro g h ⟨c, k, hg⟩ ⟨d, l, hh⟩
    refine ⟨c * d, c * l + k, fun x => ?_⟩
    rw [Perm.mul_apply, hg, hh, Units.val_mul]; ring
  inv_mem' := by
    rintro g ⟨c, k, hg⟩
    refine ⟨c⁻¹, -(c⁻¹ : (ZMod 7)ˣ) * k, fun x => ?_⟩
    apply g.injective
    rw [show g (g⁻¹ x) = x from g.apply_symm_apply x, hg]
    have h1 : (c : ZMod 7) * (c⁻¹ : (ZMod 7)ˣ) = 1 := c.mul_inv
    linear_combination (k - x) * h1

theorem slope_ne (g : aff) : (g : Perm (ZMod 7)) 1 - (g : Perm (ZMod 7)) 0 ≠ 0 :=
  sub_ne_zero.2 fun h => one_ne_zero (g.1.injective h)

def proj : aff →* (ZMod 7)ˣ where
  toFun g := Units.mk0 _ (slope_ne g)
  map_one' := by ext; simp
  map_mul' g h := by
    obtain ⟨c, k, hg⟩ := g.2
    obtain ⟨d, l, hh⟩ := h.2
    ext
    simp only [Units.val_mk0, Units.val_mul, Subgroup.coe_mul, Perm.mul_apply, hg, hh]
    ring

def mk (c : (ZMod 7)ˣ) (k : ZMod 7) : aff :=
  ⟨(Units.mulLeft c).trans (Equiv.addRight k), c, k, fun _ => rfl⟩

theorem mk_apply (c k x) : (mk c k : Perm (ZMod 7)) x = c * x + k := rfl

theorem proj_mk (c k) : proj (mk c k) = c := by
  ext; simp [proj, mk_apply]

theorem proj_surj : Function.Surjective proj := fun c => ⟨mk c 0, proj_mk c 0⟩

theorem card_ker : Nat.card proj.ker = 7 := by
  have : Function.Bijective (fun k : ZMod 7 => (⟨mk 1 k, proj_mk 1 k⟩ : proj.ker)) := by
    constructor
    · intro a b h
      have := congrArg (fun g : proj.ker => ((g : aff) : Perm (ZMod 7)) 0) h
      simpa [mk_apply] using this
    · rintro ⟨g, hg⟩
      obtain ⟨c, k, hk⟩ := g.2
      have hc : c = 1 := by
        have : proj g = c := by
          ext; simp [proj, hk]
        rw [← this]; exact hg
      refine ⟨k, Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
      simp [mk_apply, hk, hc]
  rw [← Nat.card_congr (Equiv.ofBijective _ this), Nat.card_zmod]

theorem card_units7 : Nat.card (ZMod 7)ˣ = 6 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

theorem card_comap (H : Subgroup (ZMod 7)ˣ) :
    Nat.card (H.comap proj) = 7 * Nat.card H := by
  have h1 := (H.comap proj).card_mul_index
  have h2 := H.card_mul_index
  have h3 := proj.ker.card_mul_index
  rw [H.index_comap_of_surjective proj_surj] at h1
  rw [card_units7] at h2
  rw [card_ker, Subgroup.index_ker, proj.range_eq_top.2 proj_surj, Subgroup.card_top,
    card_units7] at h3
  have : H.index ≠ 0 := fun h => by rw [h] at h2; simp at h2
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero this)
  rw [h1, ← h3, mul_assoc, h2]

theorem ker_le (N : Subgroup aff) [N.Normal] (hN : N ≠ ⊥) : proj.ker ≤ N := by
  obtain ⟨g, hg, hg1⟩ := N.bot_or_exists_ne_one.resolve_left hN
  have key : ∃ z ∈ N, z ∈ proj.ker ∧ z ≠ 1 := by
    by_cases h : proj g = 1
    · exact ⟨g, hg, h, hg1⟩
    · refine ⟨g * (mk 1 1 * g⁻¹ * (mk 1 1)⁻¹), N.mul_mem hg
        ((inferInstance : N.Normal).conj_mem _ (N.inv_mem hg) _), ?_, ?_⟩
      · rw [MonoidHom.mem_ker]; simp [proj_mk]
      · intro h0
        apply h
        have h1 : g * mk 1 1 = mk 1 1 * g := by
          have := congrArg (fun w => w * (mk 1 1 * g)) h0
          simpa [mul_assoc] using this
        have h2 := congrArg (fun w : aff => (w : Perm (ZMod 7)) 0) h1
        simp only [Subgroup.coe_mul, Perm.mul_apply, mk_apply, Units.val_one, one_mul,
          mul_zero, zero_add] at h2
        ext
        simp [proj, h2]
  obtain ⟨z, hzN, hzK, hz1⟩ := key
  have : Fact (Nat.card proj.ker).Prime := ⟨by rw [card_ker]; norm_num⟩
  rcases (N.subgroupOf proj.ker).eq_bot_or_eq_top_of_prime_card with h | h
  · have : (⟨z, hzK⟩ : proj.ker) ∈ N.subgroupOf proj.ker := hzN
    rw [h, Subgroup.mem_bot] at this
    exact absurd (congrArg Subtype.val this) hz1
  · exact Subgroup.subgroupOf_eq_top.1 h

theorem subgroups_units (H : Subgroup (ZMod 7)ˣ) :
    H = Subgroup.zpowers 1 ∨ H = Subgroup.zpowers (-1) ∨
      H = Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)) ∨
      H = Subgroup.zpowers (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7)) := by
  obtain ⟨u, rfl⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H).1 inferInstance |> fun h =>
    (show ∃ u, H = Subgroup.zpowers u by
      obtain ⟨g, hg⟩ := (inferInstance : IsCyclic H).exists_generator
      refine ⟨g.1, le_antisymm (fun x hx => ?_) (Subgroup.zpowers_le.2 g.2)⟩
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨x, hx⟩)
      exact Subgroup.mem_zpowers_iff.2 ⟨n, by simpa using congrArg Subtype.val hn⟩)
  have aux : ∀ a b : (ZMod 7)ˣ, (∃ n : ℕ, b ^ n = a) → (∃ m : ℕ, a ^ m = b) →
      Subgroup.zpowers a = Subgroup.zpowers b := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine le_antisymm (Subgroup.zpowers_le.2 ?_) (Subgroup.zpowers_le.2 ?_)
    · rw [← hn]; exact pow_mem (Subgroup.mem_zpowers b) n
    · rw [← hm]; exact pow_mem (Subgroup.mem_zpowers a) m
  have cases : ∀ u : (ZMod 7)ˣ, u = 1 ∨ u = -1 ∨
      ((∃ n : Fin 7, (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)) ^ n.val = u) ∧
        (∃ m : Fin 7, u ^ m.val = ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7))) ∨
      ((∃ n : Fin 7, (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7)) ^ n.val = u) ∧
        (∃ m : Fin 7, u ^ m.val = ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7))) := by
    decide
  rcases cases u with h | h | ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ | ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
  · left; rw [h]
  · right; left; rw [h]
  · right; right; left; exact aux _ _ ⟨_, hn⟩ ⟨_, hm⟩
  · right; right; right; exact aux _ _ ⟨_, hn⟩ ⟨_, hm⟩

/-- x.grp.linear.iwasawa.13.solution -/
theorem iwasawa13 :
    Nat.card aff = 42 ∧
    {N : Subgroup aff | N.Normal}.ncard = 5 ∧
    (fun N : Subgroup aff => Nat.card N) '' {N | N.Normal} = {1, 7, 14, 21, 42} ∧
    commutator aff = proj.ker ∧ Nat.card proj.ker = 7 := by
  have c2 : orderOf (-1 : (ZMod 7)ˣ) = 2 := orderOf_eq_prime (by decide) (by decide)
  have c3 : orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7)) = 3 :=
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    orderOf_eq_prime (by decide) (by decide)
  have c6 : orderOf (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7)) = 6 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm hm0 => ?_⟩
    interval_cases m <;> decide
  set A : Subgroup aff := (Subgroup.zpowers (1 : (ZMod 7)ˣ)).comap proj with hA
  set B : Subgroup aff := (Subgroup.zpowers (-1 : (ZMod 7)ˣ)).comap proj with hB
  set C : Subgroup aff :=
    (Subgroup.zpowers (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 7))).comap proj with hC
  set D : Subgroup aff :=
    (Subgroup.zpowers (ZMod.unitOfCoprime 3 (by decide : Nat.Coprime 3 7))).comap proj with hD
  have a1 : Nat.card A = 7 := by
    rw [hA, card_comap, Nat.card_zpowers, orderOf_one]
  have a2 : Nat.card B = 14 := by rw [hB, card_comap, Nat.card_zpowers, c2]
  have a3 : Nat.card C = 21 := by rw [hC, card_comap, Nat.card_zpowers, c3]
  have a4 : Nat.card D = 42 := by rw [hD, card_comap, Nat.card_zpowers, c6]
  have a0 : Nat.card (⊥ : Subgroup aff) = 1 := Subgroup.card_bot
  have hset : {N : Subgroup aff | N.Normal} = {⊥, A, B, C, D} := by
    ext N
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hN
      by_cases h : N = ⊥
      · exact Or.inl h
      right
      have e : N = (N.map proj).comap proj :=
        (Subgroup.comap_map_eq_self (ker_le N h)).symm
      rcases subgroups_units (N.map proj) with h' | h' | h' | h' <;> rw [h'] at e
      exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr (Or.inl e)),
        Or.inr (Or.inr (Or.inr e))]
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> infer_instance
  have himg : (fun N : Subgroup aff => Nat.card N) '' {N | N.Normal} = {1, 7, 14, 21, 42} := by
    rw [hset]
    simp only [image_insert_eq, image_singleton, a0, a1, a2, a3, a4]
  have h42 : Nat.card aff = 42 := by
    have := proj.ker.card_mul_index
    rw [card_ker, Subgroup.index_ker, proj.range_eq_top.2 proj_surj, Subgroup.card_top,
      card_units7] at this
    omega
  refine ⟨h42, ?_, himg, ?_, card_ker⟩
  · have hle : {N : Subgroup aff | N.Normal}.ncard ≤ 5 := by
      rw [hset]
      refine (ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (ncard_insert_le _ _).trans (Nat.succ_le_succ ?_)
      simp
    have hge := ncard_image_le (s := {N : Subgroup aff | N.Normal})
      (f := fun N => Nat.card N)
    rw [himg] at hge
    have : ({1, 7, 14, 21, 42} : Set ℕ).ncard = 5 := by
      rw [ncard_insert_of_notMem (by simp), ncard_insert_of_notMem (by simp),
        ncard_insert_of_notMem (by simp), ncard_insert_of_notMem (by simp), ncard_singleton]
    omega
  · have hle : commutator aff ≤ proj.ker := Abelianization.commutator_subset_ker proj
    have hne : commutator aff ≠ ⊥ := by
      intro h
      have hm : ⁅mk (-1) 0, mk 1 1⁆ ∈ commutator aff :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hm
      have := congrArg (fun w : aff => (w : Perm (ZMod 7)) 0) hm
      simp only [Subgroup.coe_mul, Perm.mul_apply, mk_apply] at this
      revert this; decide
    exact le_antisymm hle (ker_le _ hne)

end E13

/-! ## Exercise 14: an imprimitive action satisfying (i)-(iii) -/

section E14

open DihedralGroup

variable {n : ℕ}

instance : MulAction (DihedralGroup n) (ZMod n) where
  smul g x := match g with
    | .r i => x - i
    | .sr i => i - x
  one_smul x := show x - 0 = x by simp
  mul_smul a b x := by
    cases a with
    | r i =>
      cases b with
      | r j => change x - (i + j) = (x - j) - i; ring
      | sr j => change (j - i) - x = (j - x) - i; ring
    | sr i =>
      cases b with
      | r j => change (i + j) - x = i - (x - j); ring
      | sr j => change x - (j - i) = i - (j - x); ring

theorem r_smul (i x : ZMod n) : (r i : DihedralGroup n) • x = x - i := rfl
theorem sr_smul (i x : ZMod n) : (sr i : DihedralGroup n) • x = i - x := rfl

/-- x.grp.linear.iwasawa.14.solution (the dihedral examples, `n` odd with a proper divisor `d`;
`n = 9`, `d = 3` is the example of the answer) -/
theorem iwasawa14_dihedral (n d : ℕ) (hn : Odd n) (hd : d ∣ n) (h1 : 1 < d) (h2 : d < n) :
    FaithfulSMul (DihedralGroup n) (ZMod n) ∧
    IsPretransitive (DihedralGroup n) (ZMod n) ∧
    (∀ x : ZMod n, IsMulCommutative (stabilizer (DihedralGroup n) x) ∧
      Nat.card (stabilizer (DihedralGroup n) x) = 2 ∧
      Subgroup.normalClosure (stabilizer (DihedralGroup n) x : Set (DihedralGroup n)) = ⊤) ∧
    commutator (DihedralGroup n) = Subgroup.zpowers (r 1) ∧
    Nat.card (commutator (DihedralGroup n)) = n ∧
    (Subgroup.zpowers (r (d : ZMod n))).Normal ∧
    Subgroup.zpowers (r (d : ZMod n)) ≠ ⊥ ∧
    Nat.card (Subgroup.zpowers (r (d : ZMod n))) = n / d ∧
    ¬ commutator (DihedralGroup n) ≤ Subgroup.zpowers (r (d : ZMod n)) ∧
    (∀ x : ZMod n, IsBlock (DihedralGroup n) (orbit (Subgroup.zpowers (r (d : ZMod n))) x)) ∧
    ¬ IsPreprimitive (DihedralGroup n) (ZMod n) := by
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  have h2u : IsUnit (2 : ZMod n) := by
    have := (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.2 hn)).isUnit
    simpa using this
  have half : ∀ i : ZMod n, ∃ t : ZMod n, 2 * t = i := fun i => by
    obtain ⟨u, hu⟩ := h2u
    exact ⟨(u⁻¹ : (ZMod n)ˣ) * i, by rw [← hu, ← mul_assoc, u.mul_inv, one_mul]⟩
  have h20 : (2 : ZMod n) ≠ 0 := by
    intro h
    have : (n : ℕ) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).1 (by simpa using h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have faith : FaithfulSMul (DihedralGroup n) (ZMod n) := by
    rw [faithfulSMul_iff]
    intro g hg
    cases g with
    | r i =>
      have := hg 0
      rw [r_smul, zero_sub, neg_eq_zero] at this
      rw [this]; rfl
    | sr i =>
      have h0 := hg 0
      have h1' := hg 1
      rw [sr_smul, sub_zero] at h0
      rw [sr_smul, h0, zero_sub] at h1'
      exact absurd (by linear_combination -h1') h20
  have trans : IsPretransitive (DihedralGroup n) (ZMod n) :=
    ⟨fun x y => ⟨r (x - y), by rw [r_smul]; ring⟩⟩
  have stab_eq : ∀ x : ZMod n, (stabilizer (DihedralGroup n) x : Set (DihedralGroup n)) =
      {r 0, sr (2 * x)} := by
    intro x
    ext g
    simp only [SetLike.mem_coe, mem_stabilizer_iff, mem_insert_iff, mem_singleton_iff]
    cases g with
    | r i =>
      simp [r_smul]
      exact ⟨fun h => by rw [h]; rfl, fun h => by rw [DihedralGroup.one_def] at h; injection h⟩
    | sr i =>
      have : i - x = x ↔ i = 2 * x := by rw [sub_eq_iff_eq_add, two_mul]
      simp [sr_smul, this]
      intro h
      rw [DihedralGroup.one_def] at h
      cases h
  have hr0 : (r 0 : DihedralGroup n) = 1 := rfl
  have stab : ∀ x : ZMod n, IsMulCommutative (stabilizer (DihedralGroup n) x) ∧
      Nat.card (stabilizer (DihedralGroup n) x) = 2 ∧
      Subgroup.normalClosure (stabilizer (DihedralGroup n) x : Set (DihedralGroup n)) = ⊤ := by
    intro x
    have mem : ∀ g : stabilizer (DihedralGroup n) x, g.1 = 1 ∨ g.1 = sr (2 * x) := by
      intro g
      have : g.1 ∈ (stabilizer (DihedralGroup n) x : Set (DihedralGroup n)) := g.2
      rw [stab_eq] at this
      simpa [hr0] using this
    refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, ?_, ?_⟩
    · change a.1 * b.1 = b.1 * a.1
      rcases mem a with ha | ha <;> rcases mem b with hb | hb <;> simp [ha, hb]
    · change Nat.card (stabilizer (DihedralGroup n) x : Set (DihedralGroup n)) = 2
      rw [stab_eq, Nat.card_coe_set_eq, ncard_pair]
      intro h
      cases h
    · set K := Subgroup.normalClosure (stabilizer (DihedralGroup n) x : Set (DihedralGroup n))
        with hK
      have hsr : ∀ i : ZMod n, sr i ∈ K := by
        intro i
        obtain ⟨y, hy⟩ := half i
        obtain ⟨g, hg⟩ := exists_smul_eq (DihedralGroup n) x y
        have hm : sr i ∈ stabilizer (DihedralGroup n) y := by
          rw [mem_stabilizer_iff, sr_smul, ← hy]; ring
        rw [← hg, stabilizer_smul_eq_stabilizer_map_conj] at hm
        obtain ⟨z, hz, hzz⟩ := Subgroup.mem_map.1 hm
        rw [← hzz]
        exact (Subgroup.normalClosure_normal).conj_mem z (Subgroup.subset_normalClosure hz) g
      rw [eq_top_iff]
      intro g _
      cases g with
      | r i =>
        have : r i = sr 0 * sr i := by rw [sr_mul_sr, sub_zero]
        rw [this]
        exact K.mul_mem (hsr 0) (hsr i)
      | sr i => exact hsr i
  have hr : ∀ i : ZMod n, r i ∈ Subgroup.zpowers (r (1 : ZMod n)) := by
    intro i
    refine Subgroup.mem_zpowers_iff.2 ⟨(i.val : ℤ), ?_⟩
    rw [zpow_natCast, r_one_pow, ZMod.natCast_zmod_val]
  have com : commutator (DihedralGroup n) = Subgroup.zpowers (r 1) := by
    apply le_antisymm
    · rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [commutatorElement_def]
      cases a <;> cases b <;> simp only [inv_r, inv_sr, r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
        exact hr _
    · rw [Subgroup.zpowers_le]
      obtain ⟨t, ht⟩ := half 1
      have : (r 1 : DihedralGroup n) = ⁅(r t : DihedralGroup n), sr 0⁆ := by
        rw [commutatorElement_def]
        simp only [inv_r, inv_sr, r_mul_sr, sr_mul_r, sr_mul_sr]
        congr 1
        linear_combination -ht
      rw [this]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have normal : (Subgroup.zpowers (r (d : ZMod n))).Normal := by
    refine ⟨fun a ha g => ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    rw [r_zpow]
    cases g with
    | r i =>
      have : r i * r ((d : ZMod n) * (k : ZMod n)) * (r i)⁻¹ = (r (d : ZMod n)) ^ k := by
        rw [r_zpow, inv_r, r_mul_r, r_mul_r]; congr 1; ring
      rw [this]; exact zpow_mem (Subgroup.mem_zpowers _) _
    | sr i =>
      have : sr i * r ((d : ZMod n) * (k : ZMod n)) * (sr i)⁻¹ = (r (d : ZMod n)) ^ (-k) := by
        rw [r_zpow, inv_sr, sr_mul_r, sr_mul_sr]; congr 1; push_cast; ring
      rw [this]; exact zpow_mem (Subgroup.mem_zpowers _) _
  have hdval : (d : ZMod n).val = d := ZMod.val_natCast_of_lt h2
  have hd0 : (d : ZMod n) ≠ 0 := fun h => by
    rw [h, ZMod.val_zero] at hdval; omega
  have hdiv : ∀ k : ℤ, (d : ZMod n) * (k : ZMod n) ≠ 1 := by
    intro k h
    have : Fact (1 < d) := ⟨h1⟩
    have := congrArg (ZMod.castHom hd (ZMod d)) h
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul, map_one] at this
    exact zero_ne_one this
  have nle : ¬ commutator (DihedralGroup n) ≤ Subgroup.zpowers (r (d : ZMod n)) := by
    intro h
    rw [com, Subgroup.zpowers_le] at h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h
    rw [r_zpow] at hk
    exact hdiv k (by injection hk)
  have blocks : ∀ x : ZMod n,
      IsBlock (DihedralGroup n) (orbit (Subgroup.zpowers (r (d : ZMod n))) x) :=
    fun x => IsBlock.orbit_of_normal x
  refine ⟨faith, trans, stab, com, ?_, normal, ?_, ?_, nle, blocks, ?_⟩
  · rw [com, Nat.card_zpowers, orderOf_r_one]
  · rw [ne_eq, Subgroup.zpowers_eq_bot, DihedralGroup.one_def]
    intro h
    exact hd0 (by injection h)
  · rw [Nat.card_zpowers, orderOf_r, hdval, Nat.gcd_eq_right hd]
  · intro hp
    rcases hp.isTrivialBlock_of_isBlock (blocks 0) with h | h
    · have m1 : (0 : ZMod n) ∈ orbit (Subgroup.zpowers (r (d : ZMod n))) (0 : ZMod n) :=
        mem_orbit_self _
      have m2 : -(d : ZMod n) ∈ orbit (Subgroup.zpowers (r (d : ZMod n))) (0 : ZMod n) := by
        refine ⟨⟨r d, Subgroup.mem_zpowers _⟩, ?_⟩
        change (0 : ZMod n) - d = -d
        rw [zero_sub]
      exact hd0 (neg_eq_zero.1 (h m2 m1))
    · have : (1 : ZMod n) ∈ orbit (Subgroup.zpowers (r (d : ZMod n))) (0 : ZMod n) := by
        rw [h]; exact mem_univ _
      obtain ⟨⟨g, hg⟩, hg'⟩ := this
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
      change (r (d : ZMod n)) ^ k • (0 : ZMod n) = 1 at hg'
      rw [r_zpow, r_smul, zero_sub] at hg'
      exact hdiv (-k) (by push_cast; rw [mul_neg]; exact hg')

/-- x.grp.linear.iwasawa.14.solution (the subgroup of order 6 above the stabiliser in `D_9`) -/
theorem iwasawa14_not_maximal :
    ∃ M : Subgroup (DihedralGroup 9),
      M = Subgroup.closure {r 3, sr 0} ∧ Nat.card M = 6 ∧
      stabilizer (DihedralGroup 9) (0 : ZMod 9) < M ∧ M < ⊤ := by
  let M : Subgroup (DihedralGroup 9) :=
    { carrier := {g | g ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9))}
      one_mem' := by change _ ∈ _; decide
      mul_mem' := by
        intro a b ha hb
        have : ∀ a ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)),
            ∀ b ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)),
            a * b ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)) := by decide
        exact this a ha b hb
      inv_mem' := by
        intro a ha
        have : ∀ a ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)),
            a⁻¹ ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)) := by decide
        exact this a ha }
  have mem : ∀ g, g ∈ M ↔ g ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)) :=
    fun _ => Iff.rfl
  have e : M = Subgroup.closure {r 3, sr 0} := by
    apply le_antisymm
    · intro g hg
      have h3 : (r 3 : DihedralGroup 9) ∈ Subgroup.closure {r 3, sr 0} :=
        Subgroup.subset_closure (mem_insert _ _)
      have hs : (sr 0 : DihedralGroup 9) ∈ Subgroup.closure {r 3, sr 0} :=
        Subgroup.subset_closure (mem_insert_of_mem _ rfl)
      rw [mem] at hg
      have : ∀ g ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)),
          g = 1 ∨ g = r 3 ∨ g = r 3 * r 3 ∨ g = sr 0 ∨ g = sr 0 * r 3 ∨
            g = sr 0 * (r 3 * r 3) := by decide
      rcases this g hg with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [one_mem _, h3, mul_mem h3 h3, hs, mul_mem hs h3, mul_mem hs (mul_mem h3 h3)]
    · rw [Subgroup.closure_le]
      intro g hg
      rcases hg with rfl | rfl
      · rw [SetLike.mem_coe, mem]; decide
      · rw [SetLike.mem_coe, mem]; decide
  refine ⟨M, e, ?_, ?_, ?_⟩
  · change Nat.card {g // g ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9))} = 6
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    decide
  · rw [SetLike.lt_iff_le_and_exists]
    refine ⟨fun g hg => ?_, r 3, by rw [mem]; decide, ?_⟩
    · rw [mem]
      rw [mem_stabilizer_iff] at hg
      cases g with
      | r i =>
        rw [r_smul] at hg
        have : ∀ i : ZMod 9, (0 : ZMod 9) - i = 0 →
            r i ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)) := by decide
        exact this i hg
      | sr i =>
        rw [sr_smul] at hg
        have : ∀ i : ZMod 9, i - 0 = 0 →
            sr i ∈ ({r 0, r 3, r 6, sr 0, sr 3, sr 6} : Finset (DihedralGroup 9)) := by decide
        exact this i hg
    · rw [mem_stabilizer_iff, r_smul]; decide
  · rw [lt_top_iff_ne_top]
    intro h
    have : r 1 ∈ M := h ▸ Subgroup.mem_top _
    rw [mem] at this
    revert this; decide

open Matrix

variable {F : Type*} [Field F]

abbrev V (F : Type*) [Field F] := {v : Fin 2 → F // v ≠ 0}

instance : MulAction (SpecialLinearGroup (Fin 2) F) (V F) where
  smul g v := ⟨g.1 *ᵥ v.1, fun h => v.2 (by
    have h1 : (g⁻¹ : SpecialLinearGroup (Fin 2) F).1 * g.1 = (1 : Matrix (Fin 2) (Fin 2) F) :=
      congrArg Subtype.val (inv_mul_cancel g)
    have := congrArg (fun w => (g⁻¹ : SpecialLinearGroup (Fin 2) F).1 *ᵥ w) h
    simp only [mulVec_mulVec, h1, one_mulVec, mulVec_zero] at this
    exact this)⟩
  one_smul v := Subtype.ext (one_mulVec _)
  mul_smul a b v := Subtype.ext
    (show (a.1 * b.1) *ᵥ v.1 = a.1 *ᵥ (b.1 *ᵥ v.1) from (mulVec_mulVec _ _ _).symm)

theorem sl_smul (g : SpecialLinearGroup (Fin 2) F) (v : V F) : (g • v).1 = g.1 *ᵥ v.1 := rfl

def sl (a b c d : F) (h : a * d - b * c = 1) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![a, b; c, d], by rw [det_fin_two_of]; exact h⟩

/-- x.grp.linear.iwasawa.14.solution (the other answers `SL_2(F_3)`, `SL_2(F_5)`, over any field
with `2 ≠ 0`) -/
theorem iwasawa14_sl (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    FaithfulSMul (SpecialLinearGroup (Fin 2) F) (V F) ∧
    IsPretransitive (SpecialLinearGroup (Fin 2) F) (V F) ∧
    (∀ x : V F, IsMulCommutative (stabilizer (SpecialLinearGroup (Fin 2) F) x) ∧
      Subgroup.normalClosure (stabilizer (SpecialLinearGroup (Fin 2) F) x :
        Set (SpecialLinearGroup (Fin 2) F)) = ⊤) ∧
    (Subgroup.zpowers (-1 : SpecialLinearGroup (Fin 2) F)).Normal ∧
    Subgroup.zpowers (-1 : SpecialLinearGroup (Fin 2) F) ≠ ⊥ ∧
    ¬ commutator (SpecialLinearGroup (Fin 2) F) ≤
      Subgroup.zpowers (-1 : SpecialLinearGroup (Fin 2) F) := by
  have e10 : (![1, 0] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have e01 : (![0, 1] : Fin 2 → F) ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  set e : V F := ⟨![1, 0], e10⟩ with he
  have faith : FaithfulSMul (SpecialLinearGroup (Fin 2) F) (V F) := by
    rw [faithfulSMul_iff]
    intro g hg
    have a := congrArg Subtype.val (hg e)
    have b := congrArg Subtype.val (hg ⟨![0, 1], e01⟩)
    rw [sl_smul] at a b
    ext i j
    have a0 := congrFun a i
    have b0 := congrFun b i
    simp [mulVec, dotProduct, Fin.sum_univ_two, he] at a0 b0
    fin_cases j
    · simpa [Matrix.one_apply] using a0.trans (by fin_cases i <;> simp)
    · simpa [Matrix.one_apply] using b0.trans (by fin_cases i <;> simp)
  have from_e : ∀ x : V F, ∃ g : SpecialLinearGroup (Fin 2) F, g • e = x := by
    intro x
    have hx : x.1 0 ≠ 0 ∨ x.1 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      apply x.2
      funext i; fin_cases i
      exacts [h.1, h.2]
    have key : ∃ b d : F, x.1 0 * d - b * x.1 1 = 1 := by
      rcases hx with h | h
      · exact ⟨0, (x.1 0)⁻¹, by rw [mul_inv_cancel₀ h]; ring⟩
      · exact ⟨-(x.1 1)⁻¹, 0, by rw [neg_mul, inv_mul_cancel₀ h]; ring⟩
    obtain ⟨b, d, hbd⟩ := key
    refine ⟨sl _ b _ d hbd, Subtype.ext ?_⟩
    rw [sl_smul]
    funext i; fin_cases i <;> simp [sl, he, mulVec, dotProduct, Fin.sum_univ_two]
  have trans : IsPretransitive (SpecialLinearGroup (Fin 2) F) (V F) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, hg⟩ := from_e x
    obtain ⟨h, hh⟩ := from_e y
    exact ⟨h * g⁻¹, by rw [mul_smul, ← hg, inv_smul_smul, hh]⟩
  let U : F → SpecialLinearGroup (Fin 2) F := fun b => sl 1 b 0 1 (by ring)
  let L : F → SpecialLinearGroup (Fin 2) F := fun c => sl 1 0 c 1 (by ring)
  have stabU : ∀ g ∈ stabilizer (SpecialLinearGroup (Fin 2) F) e, ∃ b, g = U b := by
    intro g hg
    have := congrArg Subtype.val (mem_stabilizer_iff.1 hg)
    rw [sl_smul] at this
    have a0 := congrFun this 0
    have a1 := congrFun this 1
    simp [mulVec, dotProduct, Fin.sum_univ_two, he] at a0 a1
    have det := g.2
    rw [det_fin_two, a0, a1, one_mul, mul_zero, sub_zero] at det
    refine ⟨g.1 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, sl, a0, a1, det]
  have Ustab : ∀ b, U b ∈ stabilizer (SpecialLinearGroup (Fin 2) F) e := by
    intro b
    rw [mem_stabilizer_iff]
    apply Subtype.ext
    rw [sl_smul]
    funext i; fin_cases i <;> simp [U, sl, he, mulVec, dotProduct, Fin.sum_univ_two]
  have comm_e : IsMulCommutative (stabilizer (SpecialLinearGroup (Fin 2) F) e) := by
    refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    obtain ⟨s, hs⟩ := stabU _ a.2
    obtain ⟨t, ht⟩ := stabU _ b.2
    change a.1 * b.1 = b.1 * a.1
    rw [hs, ht]
    apply Subtype.ext
    show !![(1 : F), s; 0, 1] * !![1, t; 0, 1] = !![1, t; 0, 1] * !![1, s; 0, 1]
    simp [add_comm]
  have stab : ∀ x : V F, IsMulCommutative (stabilizer (SpecialLinearGroup (Fin 2) F) x) ∧
      Subgroup.normalClosure (stabilizer (SpecialLinearGroup (Fin 2) F) x :
        Set (SpecialLinearGroup (Fin 2) F)) = ⊤ := by
    intro x
    obtain ⟨g, hg⟩ := from_e x
    have hs : stabilizer (SpecialLinearGroup (Fin 2) F) x =
        (stabilizer (SpecialLinearGroup (Fin 2) F) e).map (MulAut.conj g).toMonoidHom := by
      rw [← hg, stabilizer_smul_eq_stabilizer_map_conj]
    constructor
    · rw [hs]; infer_instance
    set K := Subgroup.normalClosure (stabilizer (SpecialLinearGroup (Fin 2) F) x :
      Set (SpecialLinearGroup (Fin 2) F)) with hK
    have nK : K.Normal := Subgroup.normalClosure_normal
    have hU : ∀ b, U b ∈ K := by
      intro b
      have : g * U b * g⁻¹ ∈ K := by
        apply Subgroup.subset_normalClosure
        rw [SetLike.mem_coe, hs]
        exact Subgroup.mem_map.2 ⟨U b, Ustab b, rfl⟩
      have := nK.conj_mem _ this g⁻¹
      simpa [mul_assoc] using this
    let w : SpecialLinearGroup (Fin 2) F := sl 0 (-1) 1 0 (by ring)
    have hL : ∀ c, L c ∈ K := by
      intro c
      have e1 : L c * w = w * U (-c) := by
        apply Subtype.ext
        show !![(1 : F), 0; c, 1] * !![0, -1; 1, 0] = !![0, -1; 1, 0] * !![1, -c; 0, 1]
        simp
      have e2 : L c = w * U (-c) * w⁻¹ := by rw [← e1, mul_inv_cancel_right]
      rw [e2]
      exact nK.conj_mem _ (hU _) w
    have hc : ∀ m : SpecialLinearGroup (Fin 2) F, m.1 1 0 ≠ 0 → m ∈ K := by
      intro m hm
      have det := m.2
      rw [det_fin_two] at det
      have : m = U ((m.1 0 0 - 1) / m.1 1 0) * L (m.1 1 0) * U ((m.1 1 1 - 1) / m.1 1 0) := by
        apply Subtype.ext
        show m.1 = !![(1 : F), (m.1 0 0 - 1) / m.1 1 0; 0, 1] * !![1, 0; m.1 1 0, 1] *
          !![1, (m.1 1 1 - 1) / m.1 1 0; 0, 1]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
        all_goals first | ring1 | linear_combination -det | linear_combination det
      rw [this]
      exact K.mul_mem (K.mul_mem (hU _) (hL _)) (hU _)
    rw [eq_top_iff]
    intro m _
    by_cases hm : m.1 1 0 = 0
    · have det := m.2
      rw [det_fin_two, hm, mul_zero, sub_zero] at det
      have h11 : m.1 1 1 ≠ 0 := fun h => by rw [h, mul_zero] at det; exact zero_ne_one det
      have : (m * L 1).1 1 0 ≠ 0 := by
        change (m.1 * (L 1).1) 1 0 ≠ 0
        simpa [L, sl, Matrix.mul_apply, Fin.sum_univ_two, hm] using h11
      have := K.mul_mem (hc _ this) (K.inv_mem (hL 1))
      rwa [mul_inv_cancel_right] at this
    · exact hc m hm
  have central : ∀ k : SpecialLinearGroup (Fin 2) F, k * -1 = -1 * k := fun k => by simp
  have normal : (Subgroup.zpowers (-1 : SpecialLinearGroup (Fin 2) F)).Normal := by
    refine ⟨fun a ha k => ?_⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    have : Commute k ((-1 : SpecialLinearGroup (Fin 2) F) ^ m) :=
      Commute.zpow_right (central k) m
    rw [this.eq, mul_inv_cancel_right]
    exact zpow_mem (Subgroup.mem_zpowers _) _
  have ne : (-1 : SpecialLinearGroup (Fin 2) F) ≠ 1 := by
    intro h
    have := congrArg (fun m : SpecialLinearGroup (Fin 2) F => m.1 0 0) h
    simp at this
    exact h2 (by linear_combination -this)
  refine ⟨faith, trans, stab, normal, by rwa [ne_eq, Subgroup.zpowers_eq_bot], fun h => ?_⟩
  have hm : ⁅U 1, L 1⁆ ∈ Subgroup.zpowers (-1 : SpecialLinearGroup (Fin 2) F) :=
    h (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have h10 : (⁅U 1, L 1⁆ : SpecialLinearGroup (Fin 2) F).1 1 0 = 1 := by
    show ((!![1, 1; 0, 1] * !![1, 0; 1, 1] * adjugate !![1, 1; 0, 1] *
      adjugate !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F)) 1 0 = 1
    simp [Matrix.adjugate_fin_two_of]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hm
  have : (-1 : SpecialLinearGroup (Fin 2) F) ^ m = 1 ∨
      (-1 : SpecialLinearGroup (Fin 2) F) ^ m = -1 := by
    rcases Int.even_or_odd m with h | h
    · exact Or.inl h.neg_one_zpow
    · right
      obtain ⟨k, rfl⟩ := h
      rw [_root_.zpow_add, zpow_one, (even_two_mul k).neg_one_zpow, one_mul]
  rw [← hm] at h10
  rcases this with h | h <;> rw [h] at h10 <;> simp at h10

/-- x.grp.linear.iwasawa.14.solution (the numbers of vectors) -/
theorem iwasawa14_vectors : Nat.card {v : Fin 2 → ZMod 3 // v ≠ 0} = 8 ∧
    Nat.card {v : Fin 2 → ZMod 5 // v ≠ 0} = 24 := by
  constructor <;> rw [Nat.card_eq_fintype_card] <;> decide

end E14

/-! ## Moving pairs of subsets -/

section Move

variable {n : ℕ}

theorem exists_perm_cells (S T S' T' : Finset (Fin n)) (h1 : S.card = S'.card)
    (h2 : T.card = T'.card) (h3 : (S ∩ T).card = (S' ∩ T').card) :
    ∃ σ : Perm (Fin n), ∀ x, (σ x ∈ S' ↔ x ∈ S) ∧ (σ x ∈ T' ↔ x ∈ T) := by
  let f : Fin n → Bool × Bool := fun x => (decide (x ∈ S), decide (x ∈ T))
  let g : Fin n → Bool × Bool := fun x => (decide (x ∈ S'), decide (x ∈ T'))
  have card : ∀ c, Fintype.card {x // f x = c} = Fintype.card {x // g x = c} := by
    have aux : ∀ (A B : Finset (Fin n)),
        (Finset.univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (true, true)).card
          = (A ∩ B).card ∧
        (Finset.univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (true, false)).card
          = A.card - (A ∩ B).card ∧
        (Finset.univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (false, true)).card
          = B.card - (A ∩ B).card ∧
        (Finset.univ.filter fun x => (decide (x ∈ A), decide (x ∈ B)) = (false, false)).card
          = n - (A.card + B.card - (A ∩ B).card) := by
      intro A B
      refine ⟨?_, ?_, ?_, ?_⟩
      · congr 1; ext x; simp
      · rw [← Finset.card_sdiff_add_card_inter A B, Nat.add_sub_cancel]
        congr 1; ext x; simp
      · rw [Finset.inter_comm, ← Finset.card_sdiff_add_card_inter B A, Nat.add_sub_cancel]
        congr 1; ext x; simp [and_comm]
      · rw [← Finset.card_union_add_card_inter A B, Nat.add_sub_cancel]
        have := Finset.card_compl (A ∪ B)
        rw [Fintype.card_fin] at this
        rw [← this]
        congr 1; ext x; simp
    rintro ⟨a, b⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    obtain ⟨p1, p2, p3, p4⟩ := aux S T
    obtain ⟨q1, q2, q3, q4⟩ := aux S' T'
    cases a <;> cases b
    · rw [p4, q4, h1, h2, h3]
    · rw [p3, q3, h2, h3]
    · rw [p2, q2, h1, h3]
    · rw [p1, q1, h3]
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := g) fun c => Fintype.equivOfCardEq (card c), fun x => ?_⟩
  have := Equiv.ofFiberEquiv_map (fun c => Fintype.equivOfCardEq (card c)) x
  simp only [f, g, Prod.mk.injEq, decide_eq_decide] at this
  exact this

theorem smul_of_mem_iff (σ : Perm (Fin n)) (S S' : Finset (Fin n))
    (h : ∀ x, σ x ∈ S' ↔ x ∈ S) : σ • S = S' := by
  ext y
  rw [← Finset.inv_smul_mem_iff, ← h]
  simp

theorem move (S T S' T' : Finset (Fin n)) (h1 : S.card = S'.card)
    (h2 : T.card = T'.card) (h3 : (S ∩ T).card = (S' ∩ T').card) :
    ∃ σ : Perm (Fin n), σ • S = S' ∧ σ • T = T' := by
  obtain ⟨σ, h⟩ := exists_perm_cells S T S' T' h1 h2 h3
  exact ⟨σ, smul_of_mem_iff _ _ _ fun x => (h x).1, smul_of_mem_iff _ _ _ fun x => (h x).2⟩

theorem move_even (hn : 5 ≤ n) (S T S' T' : Finset (Fin n)) (h1 : S.card = S'.card)
    (h2 : T.card = T'.card) (h3 : (S ∩ T).card = (S' ∩ T').card) :
    ∃ σ : alternatingGroup (Fin n), (σ : Perm (Fin n)) • S = S' ∧ (σ : Perm (Fin n)) • T = T' := by
  obtain ⟨σ, h⟩ := exists_perm_cells S T S' T' h1 h2 h3
  obtain ⟨a, b, hab, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x : Fin n => (decide (x ∈ S), decide (x ∈ T))) (by simpa using (show 4 < n by omega))
  simp only [Prod.mk.injEq, decide_eq_decide] at hf
  have : ∃ τ : Perm (Fin n), sign τ = 1 ∧
      ∀ x, (τ x ∈ S' ↔ x ∈ S) ∧ (τ x ∈ T' ↔ x ∈ T) := by
    rcases Int.units_eq_one_or (sign σ) with hs | hs
    · exact ⟨σ, hs, h⟩
    · refine ⟨σ * swap a b, by rw [Equiv.Perm.sign_mul, sign_swap hab, hs]; rfl, fun x => ?_⟩
      have key : (swap a b x ∈ S ↔ x ∈ S) ∧ (swap a b x ∈ T ↔ x ∈ T) := by
        rcases eq_or_ne x a with rfl | hxa
        · rw [swap_apply_left]; exact ⟨hf.1.symm, hf.2.symm⟩
        rcases eq_or_ne x b with rfl | hxb
        · rw [swap_apply_right]; exact hf
        rw [swap_apply_of_ne_of_ne hxa hxb]; exact ⟨Iff.rfl, Iff.rfl⟩
      rw [Perm.mul_apply]
      exact ⟨(h _).1.trans key.1, (h _).2.trans key.2⟩
  obtain ⟨τ, hs, ht⟩ := this
  exact ⟨⟨τ, mem_alternatingGroup.2 hs⟩, smul_of_mem_iff _ _ _ fun x => (ht x).1,
    smul_of_mem_iff _ _ _ fun x => (ht x).2⟩

/-- For `k`-subsets every intersection size from `k - min k (n - k)` to `k` occurs. -/
theorem exists_inter (T : Finset (Fin n)) (k j : ℕ) (hT : T.card = k) (hj : j ≤ k)
    (hj' : k - j ≤ n - k) : ∃ U : Finset (Fin n), U.card = k ∧ (U ∩ T).card = j := by
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (s := T) (n := j) (by omega)
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (s := Tᶜ) (n := k - j)
    (by rw [Finset.card_compl, Fintype.card_fin, hT]; exact hj')
  have d : Disjoint A B := Finset.disjoint_left.2 fun x hx hxB =>
    Finset.mem_compl.1 (hB hxB) (hA hx)
  refine ⟨A ∪ B, by rw [Finset.card_union_of_disjoint d]; omega, ?_⟩
  have : (A ∪ B) ∩ T = A := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hx⟩
      exacts [h, absurd hx (Finset.mem_compl.1 (hB h))]
    · exact fun h => ⟨Or.inl h, hA h⟩
  rw [this, hAc]

theorem smul_compl' (g : Perm (Fin n)) (s : Finset (Fin n)) : g • sᶜ = (g • s)ᶜ := by
  ext x
  simp [← Finset.inv_smul_mem_iff]

/-- A `k`-subset of `2k` points and its complement form a block, for any group of permutations. -/
theorem compl_block (k : ℕ) (hn : n = 2 * k) (T : Set.powersetCard (Fin n) k)
    (G : Subgroup (Perm (Fin n))) :
    IsBlock G {U : Set.powersetCard (Fin n) k |
      (U : Finset (Fin n)) = T ∨ (U : Finset (Fin n)) = (T : Finset (Fin n))ᶜ} := by
  rw [isBlock_iff_smul_eq_of_nonempty]
  rintro g ⟨U, hU, hU'⟩
  obtain ⟨W, hW, rfl⟩ := mem_smul_set.1 hU
  set B := {U : Set.powersetCard (Fin n) k |
      (U : Finset (Fin n)) = T ∨ (U : Finset (Fin n)) = (T : Finset (Fin n))ᶜ}
  have co : ∀ (g : G) (U : Set.powersetCard (Fin n) k),
      ((g • U : Set.powersetCard (Fin n) k) : Finset (Fin n))
        = (g : Perm (Fin n)) • (U : Finset (Fin n)) := fun g U => rfl
  have gT : (g : Perm (Fin n)) • (T : Finset (Fin n)) = T ∨
      (g : Perm (Fin n)) • (T : Finset (Fin n)) = (T : Finset (Fin n))ᶜ := by
    have hU'' := hU'
    change (_ ∨ _) at hU''
    rw [co] at hU''
    rcases hW with hW | hW <;> rw [hW] at hU''
    · exact hU''
    · rw [smul_compl'] at hU''
      rcases hU'' with h | h
      · exact Or.inr (by simpa using congrArg (fun s => sᶜ) h)
      · left; exact compl_injective h
  have stable : ∀ g : G, ((g : Perm (Fin n)) • (T : Finset (Fin n)) = T ∨
      (g : Perm (Fin n)) • (T : Finset (Fin n)) = (T : Finset (Fin n))ᶜ) → g • B ⊆ B := by
    intro g h x hx
    obtain ⟨y, hy, rfl⟩ := mem_smul_set.1 hx
    change (_ ∨ _)
    rw [co]
    rcases hy with hy | hy <;> rw [hy]
    · exact h
    · rw [smul_compl']
      rcases h with h | h <;> rw [h]
      · exact Or.inr rfl
      · exact Or.inl (compl_compl _)
  have ginv : ((g⁻¹ : G) : Perm (Fin n)) • (T : Finset (Fin n)) = T ∨
      ((g⁻¹ : G) : Perm (Fin n)) • (T : Finset (Fin n)) = (T : Finset (Fin n))ᶜ := by
    rcases gT with h | h
    · left
      have := congrArg (fun s => ((g : Perm (Fin n)))⁻¹ • s) h
      simp only [inv_smul_smul] at this
      exact this.symm
    · right
      have := congrArg (fun s => ((g : Perm (Fin n)))⁻¹ • s) h
      simp only [inv_smul_smul, smul_compl'] at this
      change (g : Perm (Fin n))⁻¹ • (T : Finset (Fin n)) = _
      conv_rhs => rw [this, compl_compl]
  refine subset_antisymm (stable g gT) ?_
  have := smul_set_mono (a := g) (stable g⁻¹ ginv)
  rwa [smul_inv_smul] at this

theorem compl_block_nontrivial (k : ℕ) (hn : n = 2 * k) (hk : 2 ≤ k)
    (T : Set.powersetCard (Fin n) k) :
    ¬ IsTrivialBlock {U : Set.powersetCard (Fin n) k |
      (U : Finset (Fin n)) = T ∨ (U : Finset (Fin n)) = (T : Finset (Fin n))ᶜ} := by
  have hT : (T : Finset (Fin n)).card = k := Set.powersetCard.card_eq T
  have hTc : ((T : Finset (Fin n))ᶜ).card = k := by
    rw [Finset.card_compl, Fintype.card_fin, hT]; omega
  rintro (h | h)
  · have e := h (x := T) (Or.inl rfl) (y := ⟨_, hTc⟩) (Or.inr rfl)
    have e' : (T : Finset (Fin n)) = (T : Finset (Fin n))ᶜ := congrArg Subtype.val e
    have i0 : (T : Finset (Fin n)) ∩ (T : Finset (Fin n))ᶜ = ∅ := Finset.inter_compl _
    rw [← e', Finset.inter_self] at i0
    rw [i0] at hT
    simp at hT; omega
  · obtain ⟨U, hU, hUi⟩ := exists_inter (T : Finset (Fin n)) k (k - 1) hT (by omega) (by omega)
    have : (⟨U, hU⟩ : Set.powersetCard (Fin n) k) ∈ (univ : Set _) := mem_univ _
    rw [← h] at this
    rcases this with h' | h'
    · change U = _ at h'
      rw [h', Finset.inter_self, hT] at hUi; omega
    · change U = _ at h'
      rw [h', Finset.inter_comm, Finset.inter_compl] at hUi
      simp at hUi; omega

end Move

/-! ## Exercise 15 -/

section E15

/-- x.grp.linear.iwasawa.15.solution (a) -/
theorem iwasawa15a {G X : Type*} [Group G] [MulAction G X] (B : Set X) (hB : IsBlock G B)
    (x : X) (hx : x ∈ B) :
    (∀ s ∈ stabilizer G x, s • B = B) ∧ (∀ y ∈ B, ∀ s ∈ stabilizer G x, s • y ∈ B) ∧
      (∀ g : G, g • x ∈ B → g • B = B) := by
  have h : ∀ g : G, g • x ∈ B → g • B = B := fun g hg => hB.smul_eq_of_mem hx hg
  have h' : ∀ s ∈ stabilizer G x, s • B = B := fun s hs =>
    h s (by rw [mem_stabilizer_iff.1 hs]; exact hx)
  refine ⟨h', fun y hy s hs => ?_, h⟩
  rw [← h' s hs]
  exact smul_mem_smul_set hy

/-- x.grp.linear.iwasawa.15.solution (b), (c), (d) -/
theorem iwasawa15 (n : ℕ) (hn : 7 ≤ n) (S : Set.powersetCard (Fin n) 3) :
    (∀ T T' : Set.powersetCard (Fin n) 3,
      (∃ h ∈ stabilizer (alternatingGroup (Fin n)) S, h • T = T') ↔
        ((T : Finset (Fin n)) ∩ S).card = ((T' : Finset (Fin n)) ∩ S).card) ∧
    (∀ j ≤ 3, ∃ T : Set.powersetCard (Fin n) 3, ((T : Finset (Fin n)) ∩ S).card = j) ∧
    IsPreprimitive (alternatingGroup (Fin n)) (Set.powersetCard (Fin n) 3) ∧
    FaithfulSMul (alternatingGroup (Fin n)) (Set.powersetCard (Fin n) 3) ∧
    commutator (alternatingGroup (Fin n)) = ⊤ ∧
    IsSimpleGroup (alternatingGroup (Fin n)) := by
  have hS : (S : Finset (Fin n)).card = 3 := Set.powersetCard.card_eq S
  have simple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  have co : ∀ (g : alternatingGroup (Fin n)) (U : Set.powersetCard (Fin n) 3),
      ((g • U : Set.powersetCard (Fin n) 3) : Finset (Fin n))
        = (g : Perm (Fin n)) • (U : Finset (Fin n)) := fun g U => rfl
  refine ⟨fun T T' => ⟨?_, fun h => ?_⟩, fun j hj => ?_, ?_, ?_, ?_, simple⟩
  · rintro ⟨g, hg, rfl⟩
    have hg' : (g : Perm (Fin n)) • (S : Finset (Fin n)) = S := by
      rw [← co, mem_stabilizer_iff.1 hg]
    rw [co]
    conv_rhs => rw [← hg', ← Finset.smul_finset_inter, Finset.card_smul_finset]
  · obtain ⟨σ, h1, h2⟩ := move_even (by omega) (S : Finset (Fin n)) T S T' rfl
      (by rw [Set.powersetCard.card_eq, Set.powersetCard.card_eq])
      (by rwa [Finset.inter_comm, Finset.inter_comm (S : Finset (Fin n))])
    exact ⟨σ, mem_stabilizer_iff.2 (Subtype.ext h1), Subtype.ext h2⟩
  · obtain ⟨U, hU, h⟩ := exists_inter (S : Finset (Fin n)) 3 j hS hj (by omega)
    exact ⟨⟨U, hU⟩, h⟩
  · exact Set.powersetCard.isPreprimitive_alternatingGroup (by norm_num) (by simp; omega)
      (by simp; omega)
  · exact Set.powersetCard.faithfulSMul (by norm_num) (by simp; omega)
  · have nc : ¬ IsMulCommutative (alternatingGroup (Fin n)) := by
      intro h
      have := alternatingGroup.center_eq_bot (α := Fin n) (by simp; omega)
      have top : Subgroup.center (alternatingGroup (Fin n)) = ⊤ := by
        rw [eq_top_iff]
        intro a _
        exact Subgroup.mem_center_iff.2 fun b => h.is_comm.comm b a
      rw [top] at this
      exact top_ne_bot this
    rcases simple.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin n)))
       with h | h
    · refine absurd ⟨⟨fun a b => ?_⟩⟩ nc
      have : ⁅a, b⁆ ∈ commutator (alternatingGroup (Fin n)) :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    · exact h

/-- x.grp.linear.iwasawa.15.solution (d): the commutator identity -/
theorem iwasawa15_identity {α : Type*} [DecidableEq α] (a b c d e : α)
    (h : [a, b, c, d, e].Nodup) :
    ⁅swap a b * swap b d, swap a c * swap c e⁆ = swap a b * swap b c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := h
  rw [commutatorElement_def]
  have e1 : ∀ p q r : α, (swap p q * swap q r)⁻¹ = swap q r * swap p q := by
    intro p q r; rw [mul_inv_rev, swap_inv, swap_inv]
  rw [e1, e1]
  ext x
  simp only [Perm.mul_apply]
  by_cases xa : x = a
  · subst xa
    simp [swap_apply_of_ne_of_ne, ab, ac, ad, ae, bc, bd, be, cd, ce, de, (Ne.symm ab), (Ne.symm ac),
      (Ne.symm ad), (Ne.symm ae), (Ne.symm bc), (Ne.symm bd), (Ne.symm be), (Ne.symm cd), (Ne.symm ce), (Ne.symm de)]
  by_cases xb : x = b
  · subst xb
    simp [swap_apply_of_ne_of_ne, ab, ac, ad, ae, bc, bd, be, cd, ce, de, (Ne.symm ab), (Ne.symm ac),
      (Ne.symm ad), (Ne.symm ae), (Ne.symm bc), (Ne.symm bd), (Ne.symm be), (Ne.symm cd), (Ne.symm ce), (Ne.symm de)]
  by_cases xc : x = c
  · subst xc
    simp [swap_apply_of_ne_of_ne, ab, ac, ad, ae, bc, bd, be, cd, ce, de, (Ne.symm ab), (Ne.symm ac),
      (Ne.symm ad), (Ne.symm ae), (Ne.symm bc), (Ne.symm bd), (Ne.symm be), (Ne.symm cd), (Ne.symm ce), (Ne.symm de)]
  by_cases xd : x = d
  · subst xd
    simp [swap_apply_of_ne_of_ne, ab, ac, ad, ae, bc, bd, be, cd, ce, de, (Ne.symm ab), (Ne.symm ac),
      (Ne.symm ad), (Ne.symm ae), (Ne.symm bc), (Ne.symm bd), (Ne.symm be), (Ne.symm cd), (Ne.symm ce), (Ne.symm de)]
  by_cases xe : x = e
  · subst xe
    simp [swap_apply_of_ne_of_ne, ab, ac, ad, ae, bc, bd, be, cd, ce, de, (Ne.symm ab), (Ne.symm ac),
      (Ne.symm ad), (Ne.symm ae), (Ne.symm bc), (Ne.symm bd), (Ne.symm be), (Ne.symm cd), (Ne.symm ce), (Ne.symm de)]
  simp [swap_apply_of_ne_of_ne, xa, xb, xc, xd, xe]

/-- x.grp.linear.iwasawa.15.solution (d): the subgroup `A` generated by `(1 2 3)` -/
theorem iwasawa15_A (n : ℕ) (hn : 7 ≤ n) (a b c : Fin n) (h : [a, b, c].Nodup)
    (t : alternatingGroup (Fin n)) (ht : (t : Perm (Fin n)) = swap a b * swap b c) :
    Subgroup.zpowers t ≤ stabilizer (alternatingGroup (Fin n)) ({a, b, c} : Finset (Fin n)) ∧
    IsMulCommutative (Subgroup.zpowers t) ∧
    (∀ g ∈ stabilizer (alternatingGroup (Fin n)) ({a, b, c} : Finset (Fin n)),
      ∀ x ∈ Subgroup.zpowers t, g * x * g⁻¹ ∈ Subgroup.zpowers t) ∧
    Subgroup.normalClosure (Subgroup.zpowers t : Set (alternatingGroup (Fin n))) = ⊤ := by
  have simple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨ab, ac⟩, bc⟩ := h
  have va : (swap a b * swap b c) a = b := by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne ab ac, swap_apply_left]
  have vb : (swap a b * swap b c) b = c := by
    rw [Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm ac) (Ne.symm bc)]
  have vc : (swap a b * swap b c) c = a := by
    rw [Perm.mul_apply, swap_apply_right, swap_apply_right]
  have other : ∀ x, x ≠ a → x ≠ b → x ≠ c → (swap a b * swap b c) x = x := by
    intro x xa xb xc
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne xb xc, swap_apply_of_ne_of_ne xa xb]
  have tS : t ∈ stabilizer (alternatingGroup (Fin n)) ({a, b, c} : Finset (Fin n)) := by
    rw [mem_stabilizer_iff]
    change (t : Perm (Fin n)) • ({a, b, c} : Finset (Fin n)) = _
    rw [ht]
    simp only [Finset.smul_finset_insert, Finset.smul_finset_singleton, Perm.smul_def, va, vb, vc]
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  refine ⟨Subgroup.zpowers_le.2 tS, inferInstance, fun g hg x hx => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← conj_zpow]
    refine zpow_mem ?_ m
    have hg' : (g : Perm (Fin n)) • ({a, b, c} : Finset (Fin n)) = {a, b, c} :=
      mem_stabilizer_iff.1 hg
    have mem : ∀ y ∈ ({a, b, c} : Finset (Fin n)),
        (g : Perm (Fin n)) y = a ∨ (g : Perm (Fin n)) y = b ∨ (g : Perm (Fin n)) y = c := by
      intro y hy
      have : (g : Perm (Fin n)) y ∈ (g : Perm (Fin n)) • ({a, b, c} : Finset (Fin n)) :=
        Finset.smul_mem_smul_finset (a := (g : Perm (Fin n))) hy
      rw [hg'] at this
      simpa using this
    have conj : ((g * t * g⁻¹ : alternatingGroup (Fin n)) : Perm (Fin n))
        = swap ((g : Perm (Fin n)) a) ((g : Perm (Fin n)) b) *
          swap ((g : Perm (Fin n)) b) ((g : Perm (Fin n)) c) := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ht, swap_apply_apply,
        swap_apply_apply]
      group
    have r1 : swap b c * swap c a = swap a b * swap b c := by
      ext x
      congr 1
      by_cases xa : x = a
      · rw [xa, va, Perm.mul_apply, swap_apply_right, swap_apply_right]
      by_cases xb : x = b
      · rw [xb, vb, Perm.mul_apply, swap_apply_of_ne_of_ne bc (Ne.symm ab), swap_apply_left]
      by_cases xc : x = c
      · rw [xc, vc, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne ab ac]
      rw [other x xa xb xc, Perm.mul_apply, swap_apply_of_ne_of_ne xc xa,
        swap_apply_of_ne_of_ne xb xc]
    have r2 : swap c a * swap a b = swap a b * swap b c := by
      ext x
      congr 1
      by_cases xa : x = a
      · rw [xa, va, Perm.mul_apply, swap_apply_left,
          swap_apply_of_ne_of_ne bc (Ne.symm ab)]
      by_cases xb : x = b
      · rw [xb, vb, Perm.mul_apply, swap_apply_right, swap_apply_right]
      by_cases xc : x = c
      · rw [xc, vc, Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm ac) (Ne.symm bc),
          swap_apply_left]
      rw [other x xa xb xc, Perm.mul_apply, swap_apply_of_ne_of_ne xa xb,
        swap_apply_of_ne_of_ne xc xa]
    have inv : ∀ p q s : Fin n, swap s q * swap q p = (swap p q * swap q s)⁻¹ := by
      intro p q s
      rw [mul_inv_rev, swap_inv, swap_inv, swap_comm s q, swap_comm q p]
    have pos : ∀ p q s : Fin n, (p = a ∧ q = b ∧ s = c) ∨ (p = b ∧ q = c ∧ s = a) ∨
        (p = c ∧ q = a ∧ s = b) → swap p q * swap q s = swap a b * swap b c := by
      rintro p q s (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;> rw [h1, h2, h3]
      exacts [r1, r2]
    have gi := (g : Perm (Fin n)).injective
    have d1 : (g : Perm (Fin n)) a ≠ (g : Perm (Fin n)) b := fun e => ab (gi e)
    have d2 : (g : Perm (Fin n)) b ≠ (g : Perm (Fin n)) c := fun e => bc (gi e)
    have d3 : (g : Perm (Fin n)) a ≠ (g : Perm (Fin n)) c := fun e => ac (gi e)
    have cases : ((g : Perm (Fin n)) a = a ∧ (g : Perm (Fin n)) b = b ∧ (g : Perm (Fin n)) c = c) ∨
        ((g : Perm (Fin n)) a = b ∧ (g : Perm (Fin n)) b = c ∧ (g : Perm (Fin n)) c = a) ∨
        ((g : Perm (Fin n)) a = c ∧ (g : Perm (Fin n)) b = a ∧ (g : Perm (Fin n)) c = b) ∨
        ((g : Perm (Fin n)) c = a ∧ (g : Perm (Fin n)) b = b ∧ (g : Perm (Fin n)) a = c) ∨
        ((g : Perm (Fin n)) c = b ∧ (g : Perm (Fin n)) b = c ∧ (g : Perm (Fin n)) a = a) ∨
        ((g : Perm (Fin n)) c = c ∧ (g : Perm (Fin n)) b = a ∧ (g : Perm (Fin n)) a = b) := by
      rcases mem a (by simp) with h1 | h1 | h1 <;> rcases mem b (by simp) with h2 | h2 | h2 <;>
        rcases mem c (by simp) with h3 | h3 | h3
      all_goals first
        | exact absurd (h1.trans h2.symm) d1
        | exact absurd (h2.trans h3.symm) d2
        | exact absurd (h1.trans h3.symm) d3
        | exact Or.inl ⟨h1, h2, h3⟩
        | exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h2, h1⟩))))
    have goal : swap ((g : Perm (Fin n)) a) ((g : Perm (Fin n)) b) *
          swap ((g : Perm (Fin n)) b) ((g : Perm (Fin n)) c) = swap a b * swap b c ∨
        swap ((g : Perm (Fin n)) a) ((g : Perm (Fin n)) b) *
          swap ((g : Perm (Fin n)) b) ((g : Perm (Fin n)) c) = (swap a b * swap b c)⁻¹ := by
      rcases cases with h | h | h | h | h | h
      · exact Or.inl (pos _ _ _ (Or.inl h))
      · exact Or.inl (pos _ _ _ (Or.inr (Or.inl h)))
      · exact Or.inl (pos _ _ _ (Or.inr (Or.inr h)))
      all_goals
        right
        rw [inv, inv_inj]
        first
          | exact pos _ _ _ (Or.inl h)
          | exact pos _ _ _ (Or.inr (Or.inl h))
          | exact pos _ _ _ (Or.inr (Or.inr h))
    rcases goal with e | e
    · have : g * t * g⁻¹ = t := Subtype.ext (by rw [conj, ht, e])
      rw [this]; exact Subgroup.mem_zpowers _
    · have : g * t * g⁻¹ = t⁻¹ := Subtype.ext (by rw [conj, Subgroup.coe_inv, ht, e])
      rw [this]; exact inv_mem (Subgroup.mem_zpowers _)
  · have ne : t ≠ 1 := by
      intro h
      have := congrArg (fun x : alternatingGroup (Fin n) => (x : Perm (Fin n)) a) h
      simp only [ht, va, OneMemClass.coe_one, Perm.one_apply] at this
      exact ab this.symm
    rcases simple.eq_bot_or_eq_top_of_normal
      (Subgroup.normalClosure (Subgroup.zpowers t : Set (alternatingGroup (Fin n)))) with h | h
    · have : t ∈ Subgroup.normalClosure (Subgroup.zpowers t : Set (alternatingGroup (Fin n))) :=
        Subgroup.subset_normalClosure (Subgroup.mem_zpowers t)
      rw [h, Subgroup.mem_bot] at this
      exact absurd this ne
    · exact h

/-- x.grp.linear.iwasawa.15.solution (e) -/
theorem iwasawa15e (S : Set.powersetCard (Fin 6) 3) :
    IsBlock (alternatingGroup (Fin 6)) {U : Set.powersetCard (Fin 6) 3 |
      (U : Finset (Fin 6)) = S ∨ (U : Finset (Fin 6)) = (S : Finset (Fin 6))ᶜ} ∧
    ¬ IsTrivialBlock {U : Set.powersetCard (Fin 6) 3 |
      (U : Finset (Fin 6)) = S ∨ (U : Finset (Fin 6)) = (S : Finset (Fin 6))ᶜ} ∧
    ¬ IsPreprimitive (alternatingGroup (Fin 6)) (Set.powersetCard (Fin 6) 3) ∧
    (∀ T U : Set.powersetCard (Fin 6) 3, Disjoint (T : Finset (Fin 6)) U →
      (U : Finset (Fin 6)) = (T : Finset (Fin 6))ᶜ) := by
  have b := compl_block (n := 6) 3 rfl S (alternatingGroup (Fin 6))
  have nt := compl_block_nontrivial (n := 6) 3 rfl (by norm_num) S
  refine ⟨b, nt, fun h => nt (h.isTrivialBlock_of_isBlock b), fun T U h => ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_compl.2 fun hxT => Finset.disjoint_left.1 h hxT hx
  · rw [Finset.card_compl, Set.powersetCard.card_eq T, Set.powersetCard.card_eq U]; simp

end E15

/-! ## Exercise 16 -/

section E16

/-- x.grp.linear.iwasawa.16.solution (a) -/
theorem iwasawa16a (P : Set.powersetCard (Fin 4) 2) :
    IsBlock (Perm (Fin 4)) {U : Set.powersetCard (Fin 4) 2 |
      (U : Finset (Fin 4)) = P ∨ (U : Finset (Fin 4)) = (P : Finset (Fin 4))ᶜ} ∧
    ¬ IsTrivialBlock {U : Set.powersetCard (Fin 4) 2 |
      (U : Finset (Fin 4)) = P ∨ (U : Finset (Fin 4)) = (P : Finset (Fin 4))ᶜ} := by
  refine ⟨?_, compl_block_nontrivial (n := 4) 2 rfl le_rfl P⟩
  have b := compl_block (n := 4) 2 rfl P ⊤
  rw [isBlock_iff_smul_eq_or_disjoint] at b ⊢
  exact fun g => b ⟨g, Subgroup.mem_top g⟩

/-- x.grp.linear.iwasawa.16.solution (b): the orbits of the stabiliser of a 2-subset, their sizes,
primitivity, and no 2-transitivity -/
theorem iwasawa16b (n : ℕ) (hn : 5 ≤ n) (P : Set.powersetCard (Fin n) 2) :
    (∀ T T' : Set.powersetCard (Fin n) 2,
      (∃ h ∈ stabilizer (Perm (Fin n)) P, h • T = T') ↔
        ((T : Finset (Fin n)) ∩ P).card = ((T' : Finset (Fin n)) ∩ P).card) ∧
    (∀ j ≤ 2, ∃ T : Set.powersetCard (Fin n) 2, ((T : Finset (Fin n)) ∩ P).card = j) ∧
    (Finset.univ.filter fun T : Finset (Fin n) => T.card = 2 ∧ (T ∩ P).card = 1).card
      = 2 * (n - 2) ∧
    (Finset.univ.filter fun T : Finset (Fin n) => T.card = 2 ∧ (T ∩ P).card = 0).card
      = (n - 2).choose 2 ∧
    IsPreprimitive (Perm (Fin n)) (Set.powersetCard (Fin n) 2) := by
  have hP : (P : Finset (Fin n)).card = 2 := Set.powersetCard.card_eq P
  have hPc : ((P : Finset (Fin n))ᶜ).card = n - 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hP]
  have co : ∀ (g : Perm (Fin n)) (U : Set.powersetCard (Fin n) 2),
      ((g • U : Set.powersetCard (Fin n) 2) : Finset (Fin n))
        = g • (U : Finset (Fin n)) := fun g U => rfl
  refine ⟨fun T T' => ⟨?_, fun h => ?_⟩, fun j hj => ?_, ?_, ?_, ?_⟩
  · rintro ⟨g, hg, rfl⟩
    have hg' : g • (P : Finset (Fin n)) = P := by rw [← co, mem_stabilizer_iff.1 hg]
    rw [co]
    conv_rhs => rw [← hg', ← Finset.smul_finset_inter, Finset.card_smul_finset]
  · obtain ⟨σ, h1, h2⟩ := move (P : Finset (Fin n)) T P T' rfl
      (by rw [Set.powersetCard.card_eq, Set.powersetCard.card_eq])
      (by rwa [Finset.inter_comm, Finset.inter_comm (P : Finset (Fin n))])
    exact ⟨σ, mem_stabilizer_iff.2 (Subtype.ext h1), Subtype.ext h2⟩
  · obtain ⟨U, hU, h⟩ := exists_inter (P : Finset (Fin n)) 2 j hP hj (by omega)
    exact ⟨⟨U, hU⟩, h⟩
  · have e : (Finset.univ.filter fun T : Finset (Fin n) => T.card = 2 ∧ (T ∩ P).card = 1)
        = ((P : Finset (Fin n)) ×ˢ (P : Finset (Fin n))ᶜ).image fun p => {p.1, p.2} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_compl, Prod.exists]
      constructor
      · rintro ⟨h2, h1⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h1
        have haT : a ∈ T ∩ (P : Finset (Fin n)) := by rw [ha]; simp
        rw [Finset.mem_inter] at haT
        have : (T.erase a).card = 1 := by rw [Finset.card_erase_of_mem haT.1, h2]
        obtain ⟨b, hb⟩ := Finset.card_eq_one.1 this
        have hbT : b ∈ T.erase a := by rw [hb]; simp
        rw [Finset.mem_erase] at hbT
        refine ⟨a, b, ⟨haT.2, fun hbP => ?_⟩, ?_⟩
        · have : b ∈ T ∩ (P : Finset (Fin n)) := Finset.mem_inter.2 ⟨hbT.2, hbP⟩
          rw [ha, Finset.mem_singleton] at this
          exact hbT.1 this
        · rw [← hb, Finset.insert_erase haT.1]
      · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
        have hab : a ≠ b := fun h => hb (h ▸ ha)
        refine ⟨Finset.card_pair hab, ?_⟩
        have : ({a, b} : Finset (Fin n)) ∩ P = {a} := by
          rw [Finset.insert_inter_of_mem ha, Finset.singleton_inter_of_notMem hb]; rfl
        rw [this, Finset.card_singleton]
    rw [e, Finset.card_image_of_injOn, Finset.card_product, hP, hPc]
    rintro ⟨a, b⟩ h ⟨c, d⟩ h' he
    simp only [Finset.coe_product, mem_prod, SetLike.mem_coe, Finset.mem_compl] at h h'
    dsimp only at he
    have ha : a ∈ ({c, d} : Finset (Fin n)) := by rw [← he]; simp
    have hb : b ∈ ({c, d} : Finset (Fin n)) := by rw [← he]; simp
    rw [Finset.mem_insert, Finset.mem_singleton] at ha hb
    have e1 : a = c := ha.resolve_right fun e => h'.2 (e ▸ h.1)
    have e2 : b = d := hb.resolve_left fun e => h.2 (e ▸ h'.1)
    rw [e1, e2]
  · have e : (Finset.univ.filter fun T : Finset (Fin n) => T.card = 2 ∧ (T ∩ P).card = 0)
        = ((P : Finset (Fin n))ᶜ).powersetCard 2 := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty,
        Finset.subset_compl_iff_disjoint_right]
      exact and_comm
    rw [e, Finset.card_powersetCard, hPc]
  · exact Set.powersetCard.isPreprimitive_perm (by norm_num) (by simp; omega) (by simp; omega)

/-- x.grp.linear.iwasawa.16.solution (c): exactly which actions on `k`-subsets are primitive -/
theorem iwasawa16c (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n - 1) :
    IsPreprimitive (Perm (Fin n)) (Set.powersetCard (Fin n) k) ↔ ¬ (n = 2 * k ∧ 2 ≤ k) := by
  constructor
  · rintro h ⟨hn, hk⟩
    obtain ⟨U, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := k) (by simp; omega)
    have b := compl_block (n := n) k hn ⟨U, hU.2⟩ ⊤
    have b' : IsBlock (Perm (Fin n)) {W : Set.powersetCard (Fin n) k |
        (W : Finset (Fin n)) = U ∨ (W : Finset (Fin n)) = Uᶜ} := by
      rw [isBlock_iff_smul_eq_or_disjoint] at b ⊢
      exact fun g => b ⟨g, Subgroup.mem_top g⟩
    exact compl_block_nontrivial (n := n) k hn hk ⟨U, hU.2⟩ (h.isTrivialBlock_of_isBlock b')
  · intro h
    by_cases hn : n = 2 * k
    · have hk : k = 1 := by
        by_contra hk
        exact h ⟨hn, by omega⟩
      subst hk
      have : IsPretransitive (Perm (Fin n)) (Set.powersetCard (Fin n) 1) :=
        Set.powersetCard.isPretransitive
      apply IsPreprimitive.of_prime_card
      rw [Set.powersetCard.card, Nat.card_fin, hn]
      exact Nat.prime_two
    · exact Set.powersetCard.isPreprimitive_perm (by omega) (by simp; omega) (by simpa using hn)

/-- x.grp.linear.iwasawa.16.solution (end): there are `min k (n-k)` intersection sizes besides
equality, and the action on `k`-subsets is 2-transitive only for `k = 1` and `k = n - 1` -/
theorem iwasawa16_remarks (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n - 1) :
    (∀ T T' U U' : Set.powersetCard (Fin n) k,
      (∃ g : Perm (Fin n), g • T = T' ∧ g • U = U') ↔
        ((T : Finset (Fin n)) ∩ U).card = ((T' : Finset (Fin n)) ∩ U').card) ∧
    (∀ T : Set.powersetCard (Fin n) k,
      {j | ∃ U : Set.powersetCard (Fin n) k, U ≠ T ∧ ((U : Finset (Fin n)) ∩ T).card = j}.ncard
        = min k (n - k)) ∧
    ((∀ a b c d : Set.powersetCard (Fin n) k, a ≠ b → c ≠ d →
      ∃ g : Perm (Fin n), g • a = c ∧ g • b = d) ↔ k = 1 ∨ k = n - 1) := by
  have co : ∀ (g : Perm (Fin n)) (U : Set.powersetCard (Fin n) k),
      ((g • U : Set.powersetCard (Fin n) k) : Finset (Fin n))
        = g • (U : Finset (Fin n)) := fun g U => rfl
  have cd : ∀ U : Set.powersetCard (Fin n) k, (U : Finset (Fin n)).card = k :=
    fun U => Set.powersetCard.card_eq U
  have orb : ∀ T T' U U' : Set.powersetCard (Fin n) k,
      (∃ g : Perm (Fin n), g • T = T' ∧ g • U = U') ↔
        ((T : Finset (Fin n)) ∩ U).card = ((T' : Finset (Fin n)) ∩ U').card := by
    intro T T' U U'
    constructor
    · rintro ⟨g, rfl, rfl⟩
      rw [co, co, ← Finset.smul_finset_inter, Finset.card_smul_finset]
    · intro h
      obtain ⟨g, a, b⟩ := move (T : Finset (Fin n)) U T' U' (by rw [cd, cd]) (by rw [cd, cd]) h
      exact ⟨g, Subtype.ext a, Subtype.ext b⟩
  have lt : ∀ T U : Set.powersetCard (Fin n) k, U ≠ T →
      ((U : Finset (Fin n)) ∩ T).card < k ∧ k - min k (n - k) ≤ ((U : Finset (Fin n)) ∩ T).card := by
    intro T U h
    constructor
    · refine lt_of_le_of_ne ((Finset.card_le_card Finset.inter_subset_left).trans (cd U).le)
        fun e => h (Subtype.ext ?_)
      have a : (U : Finset (Fin n)) ∩ T = U :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [e, cd])
      exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 a) (by rw [cd, cd])
    · have := Finset.card_union_add_card_inter (U : Finset (Fin n)) T
      have le := Finset.card_le_univ ((U : Finset (Fin n)) ∪ T)
      rw [Fintype.card_fin] at le
      rw [cd, cd] at this
      omega
  have ex : ∀ (T : Set.powersetCard (Fin n) k) (j : ℕ), j < k → k - min k (n - k) ≤ j →
      ∃ U : Set.powersetCard (Fin n) k, U ≠ T ∧ ((U : Finset (Fin n)) ∩ T).card = j := by
    intro T j hj hj'
    obtain ⟨U, hU, h⟩ := exists_inter (T : Finset (Fin n)) k j (cd T) hj.le (by omega)
    refine ⟨⟨U, hU⟩, fun e => ?_, h⟩
    have : U = T := congrArg Subtype.val e
    rw [this, Finset.inter_self, cd] at h
    omega
  refine ⟨orb, fun T => ?_, fun h => ?_, fun h a b c d hab hcd => ?_⟩
  · have e : {j | ∃ U : Set.powersetCard (Fin n) k, U ≠ T ∧ ((U : Finset (Fin n)) ∩ T).card = j}
        = (Finset.Ico (k - min k (n - k)) k : Set ℕ) := by
      ext j
      rw [mem_setOf_eq, Finset.coe_Ico, mem_Ico]
      constructor
      · rintro ⟨U, hU, rfl⟩
        exact ⟨(lt T U hU).2, (lt T U hU).1⟩
      · exact fun ⟨a, b⟩ => ex T j b a
    rw [e, ncard_coe_finset, Nat.card_Ico]
    omega
  · by_contra hk
    rw [not_or] at hk
    obtain ⟨U, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := k) (by simp; omega)
    set a : Set.powersetCard (Fin n) k := ⟨U, hU.2⟩
    obtain ⟨b, hb, hbi⟩ := ex a (k - 1) (by omega) (by omega)
    obtain ⟨d, hd, hdi⟩ := ex a (k - 2) (by omega) (by omega)
    obtain ⟨g, g1, g2⟩ := h a b a d hb.symm hd.symm
    have := (orb a a b d).1 ⟨g, g1, g2⟩
    rw [Finset.inter_comm, hbi, Finset.inter_comm, hdi] at this
    omega
  · have i : ∀ a b : Set.powersetCard (Fin n) k, a ≠ b →
        ((a : Finset (Fin n)) ∩ b).card = 0 ∧ k = 1 ∨
        ((a : Finset (Fin n)) ∩ b).card = k - 1 ∧ k = n - 1 := by
      intro a b hab
      have := lt b a hab
      rcases h with h | h
      · left
        refine ⟨?_, h⟩
        omega
      · right
        refine ⟨?_, h⟩
        omega
    refine (orb a c b d).2 ?_
    rcases i a b hab with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases i c d hcd with ⟨y, hy⟩ | ⟨y, hy⟩ <;>
      omega

/-- x.grp.linear.iwasawa.16.solution (d): the criterion applied to `S_n` on 2-subsets -/
theorem iwasawa16d (n : ℕ) (hn : 5 ≤ n) (a b : Fin n) (hab : a ≠ b) :
    IsPreprimitive (Perm (Fin n)) (Set.powersetCard (Fin n) 2) ∧
    FaithfulSMul (Perm (Fin n)) (Set.powersetCard (Fin n) 2) ∧
    Subgroup.zpowers (swap a b) ≤ stabilizer (Perm (Fin n)) ({a, b} : Finset (Fin n)) ∧
    IsMulCommutative (Subgroup.zpowers (swap a b)) ∧
    (∀ g ∈ stabilizer (Perm (Fin n)) ({a, b} : Finset (Fin n)),
      ∀ x ∈ Subgroup.zpowers (swap a b), g * x * g⁻¹ ∈ Subgroup.zpowers (swap a b)) ∧
    Subgroup.normalClosure (Subgroup.zpowers (swap a b) : Set (Perm (Fin n))) = ⊤ ∧
    commutator (Perm (Fin n)) = alternatingGroup (Fin n) ∧
    (∀ N : Subgroup (Perm (Fin n)), N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin n) ∨ N = ⊤) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hcard : 5 ≤ Nat.card (Fin n) := by simpa
  refine ⟨Set.powersetCard.isPreprimitive_perm (by norm_num) (by simp; omega) (by simp; omega),
    Set.powersetCard.faithfulSMul (by norm_num) (by simp; omega), ?_, inferInstance, ?_, ?_,
    alternatingGroup.commutator_perm_eq hcard, fun N => ?_⟩
  · rw [Subgroup.zpowers_le, mem_stabilizer_iff]
    simp only [Finset.smul_finset_insert, Finset.smul_finset_singleton, Perm.smul_def,
      swap_apply_left, swap_apply_right]
    exact Finset.pair_comm _ _
  · intro g hg x hx
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← conj_zpow]
    refine zpow_mem ?_ m
    rw [← swap_apply_apply]
    have hg' := mem_stabilizer_iff.1 hg
    have mem : ∀ y ∈ ({a, b} : Finset (Fin n)), g y = a ∨ g y = b := by
      intro y hy
      have : g y ∈ g • ({a, b} : Finset (Fin n)) := Finset.smul_mem_smul_finset (a := g) hy
      rw [hg'] at this
      simpa using this
    have ne : g a ≠ g b := fun e => hab (g.injective e)
    rcases mem a (by simp) with h1 | h1 <;> rcases mem b (by simp) with h2 | h2
    · exact absurd (h1.trans h2.symm) ne
    · rw [h1, h2]; exact Subgroup.mem_zpowers _
    · rw [h1, h2, swap_comm]; exact Subgroup.mem_zpowers _
    · exact absurd (h1.trans h2.symm) ne
  · rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
    rintro s ⟨c, d, hcd, rfl⟩
    obtain ⟨g, g1, g2⟩ : ∃ g : Perm (Fin n), g a = c ∧ g b = d := by
      have := Perm.isMultiplyPretransitive (Fin n) 2
      exact is_two_pretransitive_iff.1 this hab hcd
    have := (Subgroup.normalClosure_normal
      (s := (Subgroup.zpowers (swap a b) : Set (Perm (Fin n))))).conj_mem (swap a b)
      (Subgroup.subset_normalClosure (Subgroup.mem_zpowers _)) g
    rw [← swap_apply_apply, g1, g2] at this
    exact this
  · constructor
    · intro hN
      have := hN
      have simple : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup hcard
      rcases simple.eq_bot_or_eq_top_of_normal (N.subgroupOf (alternatingGroup (Fin n))) with h | h
      · left
        have inf : N ⊓ alternatingGroup (Fin n) = ⊥ :=
          disjoint_iff.1 (Subgroup.subgroupOf_eq_bot.1 h)
        have com : ⁅N, (⊤ : Subgroup (Perm (Fin n)))⁆ ≤ ⊥ := by
          rw [← inf]
          refine le_inf (Subgroup.commutator_le_left _ _) ?_
          exact (Subgroup.commutator_mono le_top le_rfl).trans
            alternatingGroup.commutator_perm_le
        have cen : Subgroup.center (Perm (Fin n)) = ⊥ := center_perm_bot (by simp; omega)
        rw [eq_bot_iff, ← cen]
        intro x hx
        rw [Subgroup.mem_center_iff]
        intro g
        have := com (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top g))
        rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
        exact this.symm
      · right
        have le : alternatingGroup (Fin n) ≤ N := Subgroup.subgroupOf_eq_top.1 h
        have dvd := Subgroup.index_dvd_of_le le
        rw [alternatingGroup.index_eq_two] at dvd
        rcases (Nat.dvd_prime Nat.prime_two).1 dvd with h1 | h2
        · exact Or.inr (Subgroup.index_eq_one.1 h1)
        · left
          symm
          apply Subgroup.eq_of_le_of_card_ge le
          have e1 := N.card_mul_index
          have e2 := (alternatingGroup (Fin n)).card_mul_index
          rw [h2] at e1
          rw [alternatingGroup.index_eq_two] at e2
          omega
    · rintro (rfl | rfl | rfl) <;> infer_instance

/-- x.grp.linear.iwasawa.16.solution (d): `[(a b), (a c)] = (a b c)` -/
theorem iwasawa16_identity {α : Type*} [DecidableEq α] (a b c : α) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c) : ⁅swap a b, swap a c⁆ = swap a b * swap b c := by
  rw [commutatorElement_def, swap_inv, swap_inv]
  have e : swap a c * swap a b * swap a c = swap b c := by
    have := swap_apply_apply (swap a c) a b
    rw [swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm ab) bc, swap_inv] at this
    rw [← this, swap_comm]
  rw [← e]; group

/-- x.grp.linear.iwasawa.16.solution (d): for `n = 4` the action is not primitive and the
conclusion of the criterion is false -/
theorem iwasawa16d_four :
    ¬ IsPreprimitive (Perm (Fin 4)) (Set.powersetCard (Fin 4) 2) ∧
    ∃ N : Subgroup (Perm (Fin 4)), N.Normal ∧ N ≠ ⊥ ∧ ¬ commutator (Perm (Fin 4)) ≤ N := by
  refine ⟨fun h => ((iwasawa16c 4 2 (by norm_num) (by norm_num)).1 h) ⟨rfl, le_rfl⟩, ?_⟩
  let N : Subgroup (Perm (Fin 4)) :=
    { carrier := {g | g * g = 1 ∧ sign g = 1}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        have : ∀ a b : Perm (Fin 4), a * a = 1 → sign a = 1 → b * b = 1 → sign b = 1 →
            (a * b) * (a * b) = 1 ∧ sign (a * b) = 1 := by decide +kernel
        exact this a b ha.1 ha.2 hb.1 hb.2
      inv_mem' := by
        intro a ha
        refine ⟨?_, by rw [sign_inv]; exact ha.2⟩
        rw [← mul_inv_rev, ha.1, inv_one] }
  have nN : N.Normal := by
    refine ⟨fun a ha g => ⟨?_, ?_⟩⟩
    · have : g * a * g⁻¹ * (g * a * g⁻¹) = g * (a * a) * g⁻¹ := by group
      rw [this, ha.1, mul_one, mul_inv_cancel]
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, sign_inv, mul_comm (sign g), mul_assoc, Int.units_mul_self, mul_one]
      exact ha.2
  refine ⟨N, nN, fun h => ?_, fun h => ?_⟩
  · have : swap (0 : Fin 4) 1 * swap 2 3 ∈ N :=
      ⟨by decide, by decide⟩
    rw [h, Subgroup.mem_bot] at this
    revert this; decide
  · have m : ⁅swap (0 : Fin 4) 1, swap 0 2⁆ ∈ N :=
      h (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    have := m.1
    revert this; decide

/-- x.grp.linear.iwasawa.16.solution (e): `A_n` on 2-subsets -/
theorem iwasawa16e (n : ℕ) (hn : 5 ≤ n) (P : Set.powersetCard (Fin n) 2) :
    IsPreprimitive (alternatingGroup (Fin n)) (Set.powersetCard (Fin n) 2) ∧
    FaithfulSMul (alternatingGroup (Fin n)) (Set.powersetCard (Fin n) 2) ∧
    (∀ T T' : Set.powersetCard (Fin n) 2,
      (∃ h ∈ stabilizer (alternatingGroup (Fin n)) P, h • T = T') ↔
        ((T : Finset (Fin n)) ∩ P).card = ((T' : Finset (Fin n)) ∩ P).card) ∧
    IsSimpleGroup (alternatingGroup (Fin n)) := by
  have co : ∀ (g : alternatingGroup (Fin n)) (U : Set.powersetCard (Fin n) 2),
      ((g • U : Set.powersetCard (Fin n) 2) : Finset (Fin n))
        = (g : Perm (Fin n)) • (U : Finset (Fin n)) := fun g U => rfl
  refine ⟨Set.powersetCard.isPreprimitive_alternatingGroup (by norm_num) (by simp; omega)
      (by simp; omega), Set.powersetCard.faithfulSMul (by norm_num) (by simp; omega),
    fun T T' => ⟨?_, fun h => ?_⟩, alternatingGroup.isSimpleGroup (by simpa)⟩
  · rintro ⟨g, hg, rfl⟩
    have hg' : (g : Perm (Fin n)) • (P : Finset (Fin n)) = P := by
      rw [← co, mem_stabilizer_iff.1 hg]
    rw [co]
    conv_rhs => rw [← hg', ← Finset.smul_finset_inter, Finset.card_smul_finset]
  · obtain ⟨σ, h1, h2⟩ := move_even hn (P : Finset (Fin n)) T P T' rfl
      (by rw [Set.powersetCard.card_eq, Set.powersetCard.card_eq])
      (by rwa [Finset.inter_comm, Finset.inter_comm (P : Finset (Fin n))])
    exact ⟨σ, mem_stabilizer_iff.2 (Subtype.ext h1), Subtype.ext h2⟩

theorem simple_facts (n : ℕ) (hn : 5 ≤ n) :
    commutator (alternatingGroup (Fin n)) = ⊤ ∧
    ∀ A : Subgroup (alternatingGroup (Fin n)), A ≠ ⊥ →
      Subgroup.normalClosure (A : Set (alternatingGroup (Fin n))) = ⊤ := by
  have simple : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa)
  constructor
  · rcases simple.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin n)))
       with h | h
    · have := alternatingGroup.center_eq_bot (α := Fin n) (by simp; omega)
      have top : Subgroup.center (alternatingGroup (Fin n)) = ⊤ := by
        rw [eq_top_iff]
        intro a _
        refine Subgroup.mem_center_iff.2 fun b => ?_
        have : ⁅b, a⁆ ∈ commutator (alternatingGroup (Fin n)) :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
        rwa [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      rw [top] at this
      exact absurd this top_ne_bot
    · exact h
  · intro A hA
    rcases simple.eq_bot_or_eq_top_of_normal (Subgroup.normalClosure (A : Set (alternatingGroup (Fin n)))) with h | h
    · refine absurd ((Subgroup.eq_bot_iff_forall A).2 fun x hx => ?_) hA
      have := Subgroup.subset_normalClosure (s := (A : Set (alternatingGroup (Fin n)))) hx
      rw [h] at this
      simpa using this
    · exact h

/-- x.grp.linear.iwasawa.16.solution (e): `A_5` -/
theorem iwasawa16_A5 (t : alternatingGroup (Fin 5))
    (ht : (t : Perm (Fin 5)) = swap 2 3 * swap 3 4) :
    Nat.card (stabilizer (alternatingGroup (Fin 5)) ({0, 1} : Finset (Fin 5))) = 6 ∧
    Subgroup.zpowers t ≤ stabilizer (alternatingGroup (Fin 5)) ({0, 1} : Finset (Fin 5)) ∧
    IsMulCommutative (Subgroup.zpowers t) ∧
    (∀ g ∈ stabilizer (alternatingGroup (Fin 5)) ({0, 1} : Finset (Fin 5)),
      g * t * g⁻¹ ∈ Subgroup.zpowers t) ∧
    Subgroup.normalClosure (Subgroup.zpowers t : Set (alternatingGroup (Fin 5))) = ⊤ ∧
    commutator (alternatingGroup (Fin 5)) = ⊤ ∧ IsSimpleGroup (alternatingGroup (Fin 5)) := by
  obtain ⟨com, nc⟩ := simple_facts 5 le_rfl
  have mem : ∀ g : alternatingGroup (Fin 5),
      g ∈ stabilizer (alternatingGroup (Fin 5)) ({0, 1} : Finset (Fin 5)) ↔
        (g : Perm (Fin 5)) • ({0, 1} : Finset (Fin 5)) = {0, 1} := fun g => Iff.rfl
  have t1 : t ≠ 1 := by
    intro h
    rw [h, OneMemClass.coe_one] at ht
    revert ht; decide
  refine ⟨?_, ?_, inferInstance, ?_, nc _ (by rwa [ne_eq, Subgroup.zpowers_eq_bot]), com,
    alternatingGroup.isSimpleGroup (by simp)⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Subgroup.zpowers_le, mem, ht]; decide
  · intro g hg
    have key : ∀ g : Perm (Fin 5), sign g = 1 → g • ({0, 1} : Finset (Fin 5)) = {0, 1} →
        g * (swap 2 3 * swap 3 4) * g⁻¹ = swap 2 3 * swap 3 4 ∨
        g * (swap 2 3 * swap 3 4) * g⁻¹ = (swap 2 3 * swap 3 4)⁻¹ := by decide +kernel
    rcases key g (mem_alternatingGroup.1 g.2) ((mem g).1 hg) with h | h
    · have : g * t * g⁻¹ = t := Subtype.ext (by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, ht, h])
      rw [this]; exact Subgroup.mem_zpowers _
    · have : g * t * g⁻¹ = t⁻¹ := Subtype.ext (by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, ht, h])
      rw [this]; exact inv_mem (Subgroup.mem_zpowers _)

/-- The elements of `A_6` of order at most 2 that fix the points 0 and 1. -/
def V6 : Set (Perm (Fin 6)) := {g | g * g = 1 ∧ sign g = 1 ∧ g 0 = 0 ∧ g 1 = 1}

/-- x.grp.linear.iwasawa.16.solution (e): `A_6` -/
theorem iwasawa16_A6 :
    Nat.card (stabilizer (alternatingGroup (Fin 6)) ({0, 1} : Finset (Fin 6))) = 24 ∧
    (∃ W : Subgroup (alternatingGroup (Fin 6)),
      (∀ g, g ∈ W ↔ (g : Perm (Fin 6)) ∈ V6) ∧ Nat.card W = 4 ∧ IsMulCommutative W ∧
      W ≤ stabilizer (alternatingGroup (Fin 6)) ({0, 1} : Finset (Fin 6)) ∧
      (∀ g ∈ stabilizer (alternatingGroup (Fin 6)) ({0, 1} : Finset (Fin 6)),
        ∀ x ∈ W, g * x * g⁻¹ ∈ W) ∧
      (∀ a b c d : Fin 6, [a, b, c, d].Nodup →
        ∃ g x : alternatingGroup (Fin 6), x ∈ W ∧
          ((g * x * g⁻¹ : alternatingGroup (Fin 6)) : Perm (Fin 6)) = swap a b * swap c d) ∧
      Subgroup.normalClosure (W : Set (alternatingGroup (Fin 6))) = ⊤) ∧
    commutator (alternatingGroup (Fin 6)) = ⊤ ∧ IsSimpleGroup (alternatingGroup (Fin 6)) := by
  obtain ⟨com, nc⟩ := simple_facts 6 (by norm_num)
  have mem : ∀ g : alternatingGroup (Fin 6),
      g ∈ stabilizer (alternatingGroup (Fin 6)) ({0, 1} : Finset (Fin 6)) ↔
        (g : Perm (Fin 6)) • ({0, 1} : Finset (Fin 6)) = {0, 1} := fun g => Iff.rfl
  have mulV : ∀ a b : Perm (Fin 6), a ∈ V6 → b ∈ V6 → a * b ∈ V6 ∧ a * b = b * a := by
    have list : ∀ a : Perm (Fin 6), a * a = 1 ∧ sign a = 1 ∧ a 0 = 0 ∧ a 1 = 1 →
        a ∈ ({1, swap 2 3 * swap 4 5, swap 2 4 * swap 3 5, swap 2 5 * swap 3 4} :
          Finset (Perm (Fin 6))) := by decide +kernel
    have tab : ∀ a ∈ ({1, swap 2 3 * swap 4 5, swap 2 4 * swap 3 5, swap 2 5 * swap 3 4} :
        Finset (Perm (Fin 6))),
        ∀ b ∈ ({1, swap 2 3 * swap 4 5, swap 2 4 * swap 3 5, swap 2 5 * swap 3 4} :
          Finset (Perm (Fin 6))),
        ((a * b) * (a * b) = 1 ∧ sign (a * b) = 1 ∧ (a * b) 0 = 0 ∧ (a * b) 1 = 1) ∧
          a * b = b * a := by decide +kernel
    exact fun a b ha hb => tab a (list a ha) b (list b hb)
  let W : Subgroup (alternatingGroup (Fin 6)) :=
    { carrier := {g | (g : Perm (Fin 6)) ∈ V6}
      one_mem' := ⟨by simp, by simp, rfl, rfl⟩
      mul_mem' := fun {a b} ha hb => (mulV _ _ ha hb).1
      inv_mem' := by
        intro a ha
        have e : (a : Perm (Fin 6))⁻¹ = a := inv_eq_of_mul_eq_one_left ha.1
        change (a : Perm (Fin 6))⁻¹ ∈ V6
        rw [e]; exact ha }
  have memW : ∀ g, g ∈ W ↔ (g : Perm (Fin 6)) ∈ V6 := fun _ => Iff.rfl
  have inW : ∀ (a : alternatingGroup (Fin 6)), (a : Perm (Fin 6)) = swap 2 3 * swap 4 5 → a ∈ W := by
    intro a ha
    rw [memW, ha]
    exact ⟨by decide, by decide, by decide, by decide⟩
  have Wne : W ≠ ⊥ := by
    intro h
    have : (⟨swap 2 3 * swap 4 5, mem_alternatingGroup.2 (by decide)⟩ :
        alternatingGroup (Fin 6)) ∈ W := inW _ rfl
    rw [h, Subgroup.mem_bot] at this
    have := congrArg Subtype.val this
    revert this
    change swap (2 : Fin 6) 3 * swap 4 5 = 1 → False
    decide
  refine ⟨?_, ⟨W, memW, ?_, ?_, ?_, ?_, ?_, nc _ Wne⟩, com,
    alternatingGroup.isSimpleGroup (by simp)⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card]
    decide +kernel
  · have e : ∀ g : alternatingGroup (Fin 6), g ∈ W ↔
        ((g : Perm (Fin 6)) * g = 1 ∧ (g : Perm (Fin 6)) 0 = 0 ∧ (g : Perm (Fin 6)) 1 = 1) :=
      fun g => ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩,
        fun h => ⟨h.1, mem_alternatingGroup.1 g.2, h.2.1, h.2.2⟩⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide +kernel
  · refine ⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩⟩
    exact (mulV _ _ a.2 b.2).2
  · intro g hg
    rw [mem]
    have h0 : (g : Perm (Fin 6)) 0 = 0 := hg.2.2.1
    have h1 : (g : Perm (Fin 6)) 1 = 1 := hg.2.2.2
    simp only [Finset.smul_finset_insert, Finset.smul_finset_singleton, Perm.smul_def, h0, h1]
  · intro g hg x hx
    have key : ∀ g x : Perm (Fin 6), g • ({0, 1} : Finset (Fin 6)) = {0, 1} →
        x * x = 1 → x 0 = 0 → x 1 = 1 →
        (g * x * g⁻¹) 0 = 0 ∧ (g * x * g⁻¹) 1 = 1 := by
      intro g x hg _ x0 x1
      have m : ∀ y ∈ ({0, 1} : Finset (Fin 6)), x (g⁻¹ y) = g⁻¹ y := by
        intro y hy
        have : g⁻¹ y ∈ ({0, 1} : Finset (Fin 6)) := by
          rw [← hg] at hy
          exact Finset.inv_smul_mem_iff.2 hy
        rw [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h <;> rw [h]
        exacts [x0, x1]
      constructor
      · rw [Perm.mul_apply, Perm.mul_apply, m 0 (by simp)]; exact g.apply_symm_apply 0
      · rw [Perm.mul_apply, Perm.mul_apply, m 1 (by simp)]; exact g.apply_symm_apply 1
    obtain ⟨k0, k1⟩ := key g x ((mem g).1 hg) hx.1 hx.2.2.1 hx.2.2.2
    refine (memW _).2 ⟨?_, mem_alternatingGroup.1 (g * x * g⁻¹).2, k0, k1⟩
    change (g : Perm (Fin 6)) * x * (g : Perm (Fin 6))⁻¹ * ((g : Perm (Fin 6)) * x *
      (g : Perm (Fin 6))⁻¹) = 1
    have : ∀ a b : Perm (Fin 6), a * b * a⁻¹ * (a * b * a⁻¹) = a * (b * b) * a⁻¹ := by
      intro a b; group
    rw [this, hx.1, mul_one, mul_inv_cancel]
  · intro a b c d h
    have h' := h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at h'
    obtain ⟨⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := h'
    set s : Perm (Fin 6) := swap a b * swap c d with hs
    have ss : s * s = 1 := by
      have dj : Commute (swap a b) (swap c d) := by
        apply Disjoint.commute
        intro x
        by_cases xa : x = a
        · right; rw [xa]; exact swap_apply_of_ne_of_ne ac ad
        by_cases xb : x = b
        · right; rw [xb]; exact swap_apply_of_ne_of_ne bc bd
        left; exact swap_apply_of_ne_of_ne xa xb
      rw [hs, dj.symm.mul_mul_mul_comm, swap_mul_self, swap_mul_self, one_mul]
    have sg : sign s = 1 := by rw [hs, Equiv.Perm.sign_mul, sign_swap ab, sign_swap cd]; rfl
    have four : ({a, b, c, d} : Finset (Fin 6)).card = 4 := by
      have := List.toFinset_card_of_nodup h
      simpa using this
    have two : (({a, b, c, d} : Finset (Fin 6))ᶜ).card = 2 := by
      rw [Finset.card_compl, four]; simp
    obtain ⟨g, g1, -⟩ := move_even (n := 6) (by norm_num) {0, 1} ∅ ({a, b, c, d} : Finset (Fin 6))ᶜ ∅
      (by rw [two]; rfl) rfl (by simp)
    have fix : ∀ y ∈ ({0, 1} : Finset (Fin 6)), s ((g : Perm (Fin 6)) y) = (g : Perm (Fin 6)) y := by
      intro y hy
      have : (g : Perm (Fin 6)) y ∈ ({a, b, c, d} : Finset (Fin 6))ᶜ := by
        rw [← g1]; exact Finset.smul_mem_smul_finset (a := (g : Perm (Fin 6))) hy
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at this
      obtain ⟨na, nb, nc', nd⟩ := this
      rw [hs, Perm.mul_apply, swap_apply_of_ne_of_ne nc' nd, swap_apply_of_ne_of_ne na nb]
    let t : alternatingGroup (Fin 6) := ⟨s, mem_alternatingGroup.2 sg⟩
    refine ⟨g, g⁻¹ * t * g, ?_, ?_⟩
    · rw [memW]
      change (g : Perm (Fin 6))⁻¹ * s * (g : Perm (Fin 6)) ∈ V6
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : ∀ a b : Perm (Fin 6), a⁻¹ * b * a * (a⁻¹ * b * a) = a⁻¹ * (b * b) * a := by
          intro a b; group
        rw [this, ss, mul_one, inv_mul_cancel]
      · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, sg, mul_one, sign_inv, Int.units_mul_self]
      · rw [Perm.mul_apply, Perm.mul_apply, fix 0 (by simp)]
        exact (g : Perm (Fin 6)).symm_apply_apply 0
      · rw [Perm.mul_apply, Perm.mul_apply, fix 1 (by simp)]
        exact (g : Perm (Fin 6)).symm_apply_apply 1
    · have : g * (g⁻¹ * t * g) * g⁻¹ = t := by group
      rw [this]

/-- x.grp.linear.iwasawa.16.solution (e): `(a b)(d e) (b c)(d e) = (a b c)` -/
theorem iwasawa16_identity6 {α : Type*} [DecidableEq α] (a b c d e : α)
    (h : [a, b, c, d, e].Nodup) :
    (swap a b * swap d e) * (swap b c * swap d e) = swap a b * swap b c := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at h
  obtain ⟨⟨ab, ac, ad, ae⟩, ⟨bc, bd, be⟩, ⟨cd, ce⟩, de⟩ := h
  have dj : Commute (swap d e) (swap b c) := by
    apply Disjoint.commute
    intro x
    by_cases xd : x = d
    · right; rw [xd]; exact swap_apply_of_ne_of_ne (Ne.symm bd) (Ne.symm cd)
    by_cases xe : x = e
    · right; rw [xe]; exact swap_apply_of_ne_of_ne (Ne.symm be) (Ne.symm ce)
    left; exact swap_apply_of_ne_of_ne xd xe
  rw [mul_assoc, ← mul_assoc (swap d e), dj.eq, mul_assoc (swap b c), swap_mul_self, mul_one]

/-- x.grp.linear.iwasawa.16.solution (end): on points no suitable `A` exists when `n ≥ 4` -/
theorem iwasawa16_points (n : ℕ) (hn : 4 ≤ n) (x : Fin n) :
    ¬ ∃ A : Subgroup (Perm (Fin n)), A ≤ stabilizer (Perm (Fin n)) x ∧
      (∀ g ∈ stabilizer (Perm (Fin n)) x, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧
      IsMulCommutative A ∧ Subgroup.normalClosure (A : Set (Perm (Fin n))) = ⊤ := by
  rintro ⟨A, hA, hnorm, hcomm, hgen⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  have even : A ≤ alternatingGroup (Fin n) := by
    intro a ha
    have comm : ∀ b ∈ A, ∀ c ∈ A, b * c = c * b := fun b hb c hc =>
      congrArg Subtype.val (hcomm.is_comm.comm (⟨b, hb⟩ : A) ⟨c, hc⟩)
    have ax : a x = x := hA ha
    rw [mem_alternatingGroup]
    rcases Int.units_eq_one_or (sign a) with h | h
    · exact h
    exfalso
    by_cases h5 : n ≤ 5
    · have k4 : ∀ (x : Fin 4) (a : Perm (Fin 4)), a x = x → sign a = -1 →
          ∃ g : Perm (Fin 4), g x = x ∧ a * (g * a * g⁻¹) ≠ (g * a * g⁻¹) * a := by decide +kernel
      have k5 : ∀ (x : Fin 5) (a : Perm (Fin 5)), a x = x → sign a = -1 →
          ∃ g : Perm (Fin 5), g x = x ∧ a * (g * a * g⁻¹) ≠ (g * a * g⁻¹) * a := by decide +kernel
      obtain ⟨g, gx, ne⟩ : ∃ g : Perm (Fin n), g x = x ∧
          a * (g * a * g⁻¹) ≠ (g * a * g⁻¹) * a := by
        obtain rfl | rfl : n = 4 ∨ n = 5 := by omega
        exacts [k4 x a ax h, k5 x a ax h]
      exact ne (comm _ ha _ (hnorm g gx a ha))
    · set p : Fin n → Prop := fun y => y ≠ x
      let f : Perm {y // p y} →* Perm (Fin n) := Perm.ofSubtype
      have m : 5 ≤ Nat.card {y // p y} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_subtype_eq]
        omega
      set B := A.comap f with hB
      have fx : ∀ s : Perm {y // p y}, f s x = x := fun s =>
        Perm.ofSubtype_apply_of_not_mem s (by simp [p])
      have nB : B.Normal := by
        refine ⟨fun b hb g => ?_⟩
        change f (g * b * g⁻¹) ∈ A
        rw [map_mul, map_mul, map_inv]
        exact hnorm _ (fx g) _ hb
      have cB : ∀ b ∈ B, ∀ c ∈ B, b * c = c * b := by
        intro b hb c hc
        apply Perm.ofSubtype_injective
        rw [map_mul, map_mul]
        exact comm _ hb _ hc
      have nsub : Nontrivial {y // p y} := by
        have : Finite {y // p y} := inferInstance
        exact (Finite.one_lt_card_iff_nontrivial).1 (by omega)
      have Bbot : B = ⊥ := by
        have simple : IsSimpleGroup (alternatingGroup {y // p y}) :=
          alternatingGroup.isSimpleGroup m
        have nalt : ¬ alternatingGroup {y // p y} ≤ B := by
          intro le
          have := alternatingGroup.center_eq_bot (α := {y // p y}) (by omega)
          have top : Subgroup.center (alternatingGroup {y // p y}) = ⊤ := by
            rw [eq_top_iff]
            intro c _
            exact Subgroup.mem_center_iff.2 fun d => Subtype.ext (cB _ (le d.2) _ (le c.2))
          rw [top] at this
          exact top_ne_bot this
        rcases simple.eq_bot_or_eq_top_of_normal (B.subgroupOf (alternatingGroup {y // p y})) with h' | h'
        · have inf : B ⊓ alternatingGroup {y // p y} = ⊥ :=
            disjoint_iff.1 (Subgroup.subgroupOf_eq_bot.1 h')
          have com : ⁅B, (⊤ : Subgroup (Perm {y // p y}))⁆ ≤ ⊥ := by
            rw [← inf]
            refine le_inf (Subgroup.commutator_le_left _ _) ?_
            exact (Subgroup.commutator_mono le_top le_rfl).trans
              alternatingGroup.commutator_perm_le
          have cen : Subgroup.center (Perm {y // p y}) = ⊥ := center_perm_bot (by omega)
          rw [eq_bot_iff, ← cen]
          intro y hy
          rw [Subgroup.mem_center_iff]
          intro g
          have := com (Subgroup.commutator_mem_commutator hy (Subgroup.mem_top g))
          rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
          exact this.symm
        · exact absurd (Subgroup.subgroupOf_eq_top.1 h') nalt
      have inv : ∀ y, p (a y) ↔ p y := by
        intro y
        simp only [p, ne_eq]
        constructor
        · exact fun h1 h2 => h1 (h2 ▸ ax)
        · exact fun h1 h2 => h1 (a.injective (h2.trans ax.symm))
      have fa : f (a.subtypePerm inv) = a := by
        refine Perm.ofSubtype_subtypePerm inv fun y hy e => ?_
        exact hy (e ▸ ax)
      have : a.subtypePerm inv ∈ B := by
        change f _ ∈ A
        rw [fa]; exact ha
      rw [Bbot, Subgroup.mem_bot] at this
      rw [this, map_one] at fa
      rw [← fa, map_one] at h
      exact absurd h (by decide)
  have : Subgroup.normalClosure (A : Set (Perm (Fin n))) ≤ alternatingGroup (Fin n) :=
    Subgroup.normalClosure_le_normal even
  rw [hgen, top_le_iff] at this
  have h2 := alternatingGroup.index_eq_two (α := Fin n)
  rw [this, Subgroup.index_top] at h2
  exact absurd h2 (by norm_num)

end E16

/-! ## Exercise 17 -/

section E17

theorem alt5_le (A : Subgroup (Perm (Fin 5))) (nA : A.Normal) (hne : A ≠ ⊥)
    (hle : A ≤ alternatingGroup (Fin 5)) : A = alternatingGroup (Fin 5) := by
  have h := ((iwasawa16d 5 le_rfl 0 1 (by decide)).2.2.2.2.2.2.2 A).1 nA
  rcases h with h | h | h
  · exact absurd h hne
  · exact h
  · rw [h] at hle
    exact h.trans (le_antisymm hle le_top)

/-- x.grp.linear.iwasawa.17.solution -/
theorem iwasawa17 (x : Fin 5) :
    (¬ ∃ A : Subgroup (Perm (Fin 5)), A ≤ stabilizer (Perm (Fin 5)) x ∧
      (∀ g ∈ stabilizer (Perm (Fin 5)) x, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧
      IsMulCommutative A ∧ Subgroup.normalClosure (A : Set (Perm (Fin 5))) = ⊤) ∧
    (∃ W : Subgroup (Perm (Fin 5)),
      (∀ g, g ∈ W ↔ g x = x ∧ g * g = 1 ∧ sign g = 1) ∧ Nat.card W = 4 ∧
      (∀ g ∈ stabilizer (Perm (Fin 5)) x, ∀ a ∈ W, g * a * g⁻¹ ∈ W) ∧ IsMulCommutative W ∧
      Subgroup.normalClosure (W : Set (Perm (Fin 5))) = alternatingGroup (Fin 5) ∧
      ∀ A : Subgroup (Perm (Fin 5)), A ≤ stabilizer (Perm (Fin 5)) x →
        (∀ g ∈ stabilizer (Perm (Fin 5)) x, ∀ a ∈ A, g * a * g⁻¹ ∈ A) →
        IsMulCommutative A → A = ⊥ ∨ A = W) ∧
    (∀ N : Subgroup (Perm (Fin 5)), N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 5) ∨ N = ⊤) ∧
    (∀ N : Subgroup (Perm (Fin 5)), N.Normal → N = ⊥ ∨ commutator (Perm (Fin 5)) ≤ N) ∧
    commutator (Perm (Fin 5)) = alternatingGroup (Fin 5) := by
  have d := iwasawa16d 5 le_rfl 0 1 (by decide)
  have list := d.2.2.2.2.2.2.2
  have com := d.2.2.2.2.2.2.1
  have inS : ∀ (x : Fin 5) (a : Perm (Fin 5)), a x = x ∧ a * a = 1 ∧ sign a = 1 →
      a ∈ Finset.univ.filter fun g : Perm (Fin 5) => g x = x ∧ g * g = 1 ∧ sign g = 1 :=
    fun x a h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
  have tab : ∀ x : Fin 5,
      ∀ a ∈ Finset.univ.filter (fun g : Perm (Fin 5) => g x = x ∧ g * g = 1 ∧ sign g = 1),
      ∀ b ∈ Finset.univ.filter (fun g : Perm (Fin 5) => g x = x ∧ g * g = 1 ∧ sign g = 1),
      (((a * b) x = x ∧ (a * b) * (a * b) = 1 ∧ sign (a * b) = 1) ∧ a * b = b * a) ∧
        (a ≠ 1 → b ≠ 1 → ∃ g : Perm (Fin 5), g x = x ∧ g * a * g⁻¹ = b) := by
    decide +kernel
  have mulW : ∀ (x : Fin 5) (a b : Perm (Fin 5)), a x = x ∧ a * a = 1 ∧ sign a = 1 →
      b x = x ∧ b * b = 1 ∧ sign b = 1 →
      ((a * b) x = x ∧ (a * b) * (a * b) = 1 ∧ sign (a * b) = 1) ∧ a * b = b * a :=
    fun x a b ha hb => (tab x a (inS x a ha) b (inS x b hb)).1
  let W : Subgroup (Perm (Fin 5)) :=
    { carrier := {g | g x = x ∧ g * g = 1 ∧ sign g = 1}
      one_mem' := ⟨rfl, by simp, by simp⟩
      mul_mem' := fun ha hb => (mulW x _ _ ha hb).1
      inv_mem' := by
        intro a ha
        have e : a⁻¹ = a := inv_eq_of_mul_eq_one_left ha.2.1
        rw [e]; exact ha }
  have memW : ∀ g, g ∈ W ↔ g x = x ∧ g * g = 1 ∧ sign g = 1 := fun _ => Iff.rfl
  have nW : ∀ g ∈ stabilizer (Perm (Fin 5)) x, ∀ a ∈ W, g * a * g⁻¹ ∈ W := by
    intro g hg a ha
    have gx : g x = x := hg
    have gi : g⁻¹ x = x := (Perm.inv_eq_iff_eq).2 gx.symm
    refine (memW _).2 ⟨?_, ?_, ?_⟩
    · rw [Perm.mul_apply, Perm.mul_apply, gi, ha.1, gx]
    · have : g * a * g⁻¹ * (g * a * g⁻¹) = g * (a * a) * g⁻¹ := by group
      rw [this, ha.2.1, mul_one, mul_inv_cancel]
    · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, sign_inv, mul_comm (sign g), mul_assoc, Int.units_mul_self, mul_one]
      exact ha.2.2
  have cardW : Nat.card W = 4 := by
    have : ∀ x : Fin 5,
        Fintype.card {g : Perm (Fin 5) // g x = x ∧ g * g = 1 ∧ sign g = 1} = 4 := by
      decide +kernel
    rw [Nat.card_congr (Equiv.subtypeEquivRight memW), Nat.card_eq_fintype_card]
    exact this x
  have Wne : W ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at cardW
    omega
  have Walt : W ≤ alternatingGroup (Fin 5) := fun g hg => mem_alternatingGroup.2 hg.2.2
  have ncW : Subgroup.normalClosure (W : Set (Perm (Fin 5))) = alternatingGroup (Fin 5) := by
    refine alt5_le _ Subgroup.normalClosure_normal (fun h => Wne ?_)
      (Subgroup.normalClosure_le_normal Walt)
    rw [eq_bot_iff, ← h]
    exact Subgroup.le_normalClosure
  have classify : ∀ A : Subgroup (Perm (Fin 5)), A ≤ stabilizer (Perm (Fin 5)) x →
      (∀ g ∈ stabilizer (Perm (Fin 5)) x, ∀ a ∈ A, g * a * g⁻¹ ∈ A) →
      IsMulCommutative A → A = ⊥ ∨ A = W := by
    intro A hA hnorm hcomm
    have key : ∀ (x : Fin 5) (a : Perm (Fin 5)), a x = x → a ≠ 1 →
        (a * a = 1 ∧ sign a = 1) ∨
          ∃ g : Perm (Fin 5), g x = x ∧ a * (g * a * g⁻¹) ≠ (g * a * g⁻¹) * a := by
      decide +kernel
    have sub : A ≤ W := by
      intro a ha
      by_cases h1 : a = 1
      · rw [h1]; exact one_mem _
      have ax : a x = x := hA ha
      rcases key x a ax h1 with h | ⟨g, gx, ne⟩
      · exact ⟨ax, h⟩
      · exact absurd (congrArg Subtype.val
          (hcomm.is_comm.comm (⟨a, ha⟩ : A) ⟨_, hnorm g gx a ha⟩)) ne
    by_cases h : A = ⊥
    · exact Or.inl h
    right
    obtain ⟨a, ha, a1⟩ := A.bot_or_exists_ne_one.resolve_left h
    refine le_antisymm sub fun b hb => ?_
    by_cases b1 : b = 1
    · rw [b1]; exact one_mem _
    have conj : ∀ (x : Fin 5) (a b : Perm (Fin 5)), a x = x ∧ a * a = 1 ∧ sign a = 1 →
        b x = x ∧ b * b = 1 ∧ sign b = 1 → a ≠ 1 → b ≠ 1 →
        ∃ g : Perm (Fin 5), g x = x ∧ g * a * g⁻¹ = b :=
      fun x a b ha hb => (tab x a (inS x a ha) b (inS x b hb)).2
    obtain ⟨g, gx, e⟩ := conj x a b (sub ha) hb a1 b1
    rw [← e]
    exact hnorm g gx a ha
  refine ⟨?_, ⟨W, memW, cardW, nW, ⟨⟨fun a b => Subtype.ext (mulW x _ _ a.2 b.2).2⟩⟩, ncW,
    classify⟩, list, fun N hN => ?_, com⟩
  · rintro ⟨A, hA, hnorm, hcomm, hgen⟩
    have le : Subgroup.normalClosure (A : Set (Perm (Fin 5))) ≤ alternatingGroup (Fin 5) := by
      apply Subgroup.normalClosure_le_normal
      rcases classify A hA hnorm hcomm with h | h <;> rw [h]
      · exact bot_le (a := alternatingGroup (Fin 5))
      · exact Walt
    rw [hgen, top_le_iff] at le
    have h2 := alternatingGroup.index_eq_two (α := Fin 5)
    rw [le, Subgroup.index_top] at h2
    exact absurd h2 (by norm_num)
  · rcases (list N).1 hN with h | h | h
    · exact Or.inl h
    · right; rw [h, com]
    · right; rw [h]; exact le_top

end E17

/-! ## Exercise 18 -/

/-- x.grp.linear.iwasawa.18.solution: the lines (E), (C), (G)+(A), (H), (D) in this order, the
conclusion, and that (F) is false in general. -/
theorem iwasawa18 {G X : Type*} [Group G] [MulAction G X] [IsPreprimitive G X] [Nontrivial X]
    (x : X) (N : Subgroup G) [N.Normal] :
    ∃ H : Subgroup G,
      (H : Set G) = (N : Set G) * (stabilizer G x : Set G) ∧ stabilizer G x ≤ H ∧
      (H = stabilizer G x ∨ H = ⊤) ∧
      (H = stabilizer G x → N ≤ stabilizer G x ∧ (∀ g : G, N ≤ stabilizer G (g • x)) ∧
        ∀ n ∈ N, ∀ y : X, n • y = y) ∧
      (H = ⊤ → orbit N x = univ) ∧
      ((∀ n ∈ N, ∀ y : X, n • y = y) ∨ IsPretransitive N X) := by
  refine ⟨N ⊔ stabilizer G x, Subgroup.normal_mul _ _, le_sup_right, ?_⟩
  have max : IsCoatom (stabilizer G x) := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G x
  have hC : N ⊔ stabilizer G x = stabilizer G x ∨ N ⊔ stabilizer G x = ⊤ := by
    rcases eq_or_lt_of_le (le_sup_right : stabilizer G x ≤ N ⊔ stabilizer G x) with h | h
    · exact Or.inl h.symm
    · exact Or.inr (max.2 _ h)
  have h1 : N ⊔ stabilizer G x = stabilizer G x → N ≤ stabilizer G x ∧
      (∀ g : G, N ≤ stabilizer G (g • x)) ∧ ∀ n ∈ N, ∀ y : X, n • y = y := by
    intro h
    have le : N ≤ stabilizer G x := sup_eq_right.1 h
    have all : ∀ g : G, N ≤ stabilizer G (g • x) := by
      intro g n hn
      rw [stabilizer_smul_eq_stabilizer_map_conj]
      refine Subgroup.mem_map.2 ⟨g⁻¹ * n * g, le ?_, ?_⟩
      · simpa using (inferInstance : N.Normal).conj_mem n hn g⁻¹
      · simp [MulAut.conj_apply, mul_assoc]
    refine ⟨le, all, fun n hn y => ?_⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    exact all g hn
  have h2 : N ⊔ stabilizer G x = ⊤ → orbit N x = univ := by
    intro h
    rw [eq_univ_iff_forall]
    intro y
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    have : g ∈ (N : Set G) * (stabilizer G x : Set G) := by
      rw [← Subgroup.normal_mul, h]; exact Subgroup.mem_top g
    obtain ⟨n, hn, s, hs, rfl⟩ := Set.mem_mul.1 this
    refine ⟨⟨n, hn⟩, ?_⟩
    change n • x = (n * s) • x
    rw [mul_smul, mem_stabilizer_iff.1 hs]
  refine ⟨hC, h1, h2, ?_⟩
  rcases hC with h | h
  · exact Or.inl (h1 h).2.2
  · refine Or.inr ⟨fun a b => ?_⟩
    have ha : a ∈ orbit N x := by rw [h2 h]; trivial
    have hb : b ∈ orbit N x := by rw [h2 h]; trivial
    obtain ⟨m, rfl⟩ := ha
    obtain ⟨n, rfl⟩ := hb
    exact ⟨n * m⁻¹, by rw [mul_smul, inv_smul_smul]⟩

/-- x.grp.linear.iwasawa.18.solution: line (F) is false in general (`A_5` on five points), and a
point stabiliser of a transitive action is normal only when it lies in the kernel. -/
theorem iwasawa18_F :
    (∀ (G X : Type) [Group G] [MulAction G X] [IsPretransitive G X] (x : X),
      (stabilizer G x).Normal → ∀ s ∈ stabilizer G x, ∀ y : X, s • y = y) ∧
    IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) ∧
    ¬ (stabilizer (alternatingGroup (Fin 5)) (0 : Fin 5)).Normal := by
  have gen : ∀ (G X : Type) [Group G] [MulAction G X] [IsPretransitive G X] (x : X),
      (stabilizer G x).Normal → ∀ s ∈ stabilizer G x, ∀ y : X, s • y = y := by
    intro G X _ _ _ x hn s hs y
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    have := hn.conj_mem s hs g⁻¹
    rw [inv_inv, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at this
    exact this
  have prim : IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) := by
    have : IsMultiplyPretransitive (alternatingGroup (Fin 5)) (Fin 5) 2 := by
      have := alternatingGroup.isMultiplyPretransitive (Fin 5)
      exact isMultiplyPretransitive_of_le (n := Nat.card (Fin 5) - 2) (by simp) (by simp)
    exact isPreprimitive_of_is_two_pretransitive this
  refine ⟨gen, prim, fun h => ?_⟩
  have := prim.toIsPretransitive
  have key := gen (alternatingGroup (Fin 5)) (Fin 5) 0 h
    ⟨swap 1 2 * swap 2 3, mem_alternatingGroup.2 (by decide)⟩ (by
      change (swap (1 : Fin 5) 2 * swap 2 3 : Perm (Fin 5)) 0 = 0
      decide) 1
  change (swap (1 : Fin 5) 2 * swap 2 3 : Perm (Fin 5)) 1 = 1 at key
  revert key; decide

/-! ## Exercise 19 -/

theorem simple_of_solvable_stabilizer {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    [IsPreprimitive G X] [Nontrivial X] (hperf : commutator G = ⊤) (x : X)
    [Group.IsSolvable (stabilizer G x)] : IsSimpleGroup G := by
  have nt : Nontrivial G := by
    obtain ⟨y, hy⟩ := exists_ne x
    obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨g, 1, fun h => hy (by rw [← hg, h, one_smul])⟩
  refine ⟨fun N hN => ?_⟩
  by_cases hbot : N = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨H, hH, -, -, -, -, hor⟩ := iwasawa18 (G := G) (X := X) x N
  have trans : IsPretransitive N X := by
    refine hor.resolve_left fun h => hbot ((Subgroup.eq_bot_iff_forall N).2 fun n hn => ?_)
    exact FaithfulSMul.eq_of_smul_eq_smul (α := X) fun y => by rw [h n hn y, one_smul]
  let f : stabilizer G x →* G ⧸ N := (QuotientGroup.mk' N).comp (stabilizer G x).subtype
  have surj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
    obtain ⟨n, hn⟩ := trans.exists_smul_eq x (g • x)
    have hn' : (n : G) • x = g • x := hn
    refine ⟨⟨(n : G)⁻¹ * g, by rw [mem_stabilizer_iff, mul_smul, ← hn', inv_smul_smul]⟩, ?_⟩
    change QuotientGroup.mk' N ((n : G)⁻¹ * g) = QuotientGroup.mk' N g
    have : QuotientGroup.mk' N (n : G) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
    rw [map_mul, map_inv, this, inv_one, one_mul]
  have sol : Group.IsSolvable (G ⧸ N) := Group.isSolvable_of_surjective surj
  have perf : commutator (G ⧸ N) = ⊤ := by
    have := congrArg (Subgroup.map (QuotientGroup.mk' N)) hperf
    rw [commutator_def, Subgroup.map_commutator] at this
    rw [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at this
    exact this
  have : Subsingleton (G ⧸ N) := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    have := Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ N)
    rw [perf] at this
    exact lt_irrefl _ this
  rw [eq_top_iff]
  intro g _
  exact (QuotientGroup.eq_one_iff g).1 (Subsingleton.elim _ _)

/-- x.grp.linear.iwasawa.19.solution (a) -/
theorem iwasawa19a {G X : Type*} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPreprimitive G X] [Nontrivial X] (hperf : commutator G = ⊤) (x : X) (p k : ℕ)
    (hp : p.Prime) (h : Nat.card (stabilizer G x) = p ^ k) : IsSimpleGroup G := by
  have : Fact p.Prime := ⟨hp⟩
  have := (IsPGroup.of_card h).isNilpotent
  exact simple_of_solvable_stabilizer hperf x

/-- x.grp.linear.iwasawa.19.solution (b) -/
theorem iwasawa19b {G X : Type*} [Group G] [Finite G] [MulAction G X] [FaithfulSMul G X]
    [IsPreprimitive G X] [Nontrivial X] (hperf : commutator G = ⊤) (x : X) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (h : Nat.card (stabilizer G x) = p * q) : IsSimpleGroup G := by
  wlog hpq : p ≤ q generalizing p q
  · exact this q p hq hp (by rw [h, mul_comm]) (le_of_not_ge hpq)
  rcases hpq.eq_or_lt with rfl | hlt
  · exact iwasawa19a hperf x p 2 hp (by rw [h, sq])
  have : Fact q.Prime := ⟨hq⟩
  set H := stabilizer G x
  obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) q (n := 1)
    (by rw [pow_one, h]; exact dvd_mul_left q p)
  rw [pow_one] at hQ
  have idx : Q.index = p := by
    have := Q.card_mul_index
    rw [hQ, h, mul_comm p] at this
    exact Nat.eq_of_mul_eq_mul_left hq.pos this
  have mf : (Nat.card H).minFac = p := by
    rw [h]
    have h1 : (p * q).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
    have ne : p * q ≠ 1 := fun e => hp.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right e)
    have pr := Nat.minFac_prime ne
    rcases (Nat.Prime.dvd_mul pr).1 (Nat.minFac_dvd (p * q)) with d | d
    · exact (Nat.prime_dvd_prime_iff_eq pr hp).1 d
    · have := (Nat.prime_dvd_prime_iff_eq pr hq).1 d
      omega
  have nQ : Q.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [idx, mf])
  have : IsCyclic Q := isCyclic_of_prime_card hQ
  have : Fact p.Prime := ⟨hp⟩
  have : IsCyclic (H ⧸ Q) := isCyclic_of_prime_card (p := p) (by rw [← idx]; rfl)
  have sQ : Group.IsSolvable Q := by
    let := IsCyclic.commGroup (α := Q)
    infer_instance
  have sq : Group.IsSolvable (H ⧸ Q) := by
    let := IsCyclic.commGroup (α := H ⧸ Q)
    infer_instance
  have : Group.IsSolvable H := Group.isSolvable_of_ker_le_range Q.subtype (QuotientGroup.mk' Q)
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  exact simple_of_solvable_stabilizer hperf x

/-- x.grp.linear.iwasawa.19.solution (c), and the remark on `A_5` -/
theorem iwasawa19c :
    (FaithfulSMul (Perm (Fin 3)) (Fin 3) ∧ IsPreprimitive (Perm (Fin 3)) (Fin 3) ∧
      (∀ x : Fin 3, Nat.card (stabilizer (Perm (Fin 3)) x) = 2) ∧
      ¬ IsSimpleGroup (Perm (Fin 3)) ∧
      commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      commutator (Perm (Fin 3)) ≠ ⊤) ∧
    (∀ x : Fin 5, Nat.card (stabilizer (alternatingGroup (Fin 5)) x) = 12 ∧
      Group.IsSolvable (stabilizer (alternatingGroup (Fin 5)) x)) ∧
    IsSimpleGroup (alternatingGroup (Fin 5)) := by
  have alt_ne : alternatingGroup (Fin 3) ≠ ⊤ := by
    intro h
    have h2 := alternatingGroup.index_eq_two (α := Fin 3)
    rw [h, Subgroup.index_top] at h2
    exact absurd h2 (by norm_num)
  have prim : IsPreprimitive (Perm (Fin 3)) (Fin 3) := by
    have : IsPretransitive (Perm (Fin 3)) (Fin 3) := inferInstance
    exact IsPreprimitive.of_prime_card (by rw [Nat.card_fin]; exact Nat.prime_three)
  have stab3 : ∀ x : Fin 3, Nat.card (stabilizer (Perm (Fin 3)) x) = 2 := by
    intro x
    have mem : ∀ g : Perm (Fin 3), g ∈ stabilizer (Perm (Fin 3)) x ↔ g x = x := fun g => Iff.rfl
    have : ∀ x : Fin 3, Fintype.card {g : Perm (Fin 3) // g x = x} = 2 := by decide
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card]
    exact this x
  have com : commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) := by
    refine le_antisymm alternatingGroup.commutator_perm_le ?_
    have gen : ∀ g : Perm (Fin 3), sign g = 1 → g = 1 ∨ g = ⁅swap (0 : Fin 3) 1, swap 0 2⁆ ∨
        g = ⁅swap (0 : Fin 3) 2, swap 0 1⁆ := by
      simp only [commutatorElement_def]
      decide
    intro g hg
    have m : ∀ a b : Perm (Fin 3), ⁅a, b⁆ ∈ commutator (Perm (Fin 3)) := fun a b =>
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rcases gen g (mem_alternatingGroup.1 hg) with h | h | h <;> rw [h]
    exacts [one_mem _, m _ _, m _ _]
  have ne : commutator (Perm (Fin 3)) ≠ ⊤ := by rw [com]; exact alt_ne
  refine ⟨⟨inferInstance, prim, stab3, fun h => ?_, com, ne⟩, fun x => ?_,
    alternatingGroup.isSimpleGroup (by simp)⟩
  · rcases h.eq_bot_or_eq_top_of_normal (alternatingGroup (Fin 3)) with e | e
    · have h2 := alternatingGroup.index_eq_two (α := Fin 3)
      rw [e, Subgroup.index_bot, Nat.card_eq_fintype_card, Fintype.card_perm] at h2
      exact absurd h2 (by decide)
    · exact alt_ne e
  have mem : ∀ g : alternatingGroup (Fin 5),
      g ∈ stabilizer (alternatingGroup (Fin 5)) x ↔ (g : Perm (Fin 5)) x = x := fun g => Iff.rfl
  have card : Nat.card (stabilizer (alternatingGroup (Fin 5)) x) = 12 := by
    have : ∀ x : Fin 5,
        Fintype.card {g : alternatingGroup (Fin 5) // (g : Perm (Fin 5)) x = x} = 12 := by
      decide +kernel
    rw [Nat.card_congr (Equiv.subtypeEquivRight mem), Nat.card_eq_fintype_card]
    exact this x
  refine ⟨card, ?_⟩
  -- the stabiliser embeds in the permutations of the four other points
  set p : Fin 5 → Prop := fun y => y ≠ x
  have inv : ∀ g : stabilizer (alternatingGroup (Fin 5)) x, ∀ y,
      p (((g : alternatingGroup (Fin 5)) : Perm (Fin 5)) y) ↔ p y := by
    intro g y
    have gx : ((g : alternatingGroup (Fin 5)) : Perm (Fin 5)) x = x := g.2
    simp only [p, ne_eq]
    constructor
    · exact fun h1 h2 => h1 (h2 ▸ gx)
    · exact fun h1 h2 => h1 (Equiv.injective _ (h2.trans gx.symm))
  let f : stabilizer (alternatingGroup (Fin 5)) x →* Perm {y // p y} :=
    { toFun := fun g => ((g : alternatingGroup (Fin 5)) : Perm (Fin 5)).subtypePerm (inv g)
      map_one' := by ext; rfl
      map_mul' := fun a b => by ext; rfl }
  have finj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    refine Equiv.ext fun y => ?_
    by_cases hy : y = x
    · rw [hy]; exact a.2.trans b.2.symm
    · exact congrArg (fun s : Perm {y // p y} => (s ⟨y, hy⟩ : Fin 5)) h
  have four : Nat.card {y // p y} = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq]
  -- the image lies in the alternating group of those four points, which is solvable
  have sol4 : Group.IsSolvable (alternatingGroup {y // p y}) :=
    alternatingGroup.isSolvable four.le
  have feven : ∀ g, f g ∈ alternatingGroup {y // p y} := by
    intro g
    rw [mem_alternatingGroup]
    have gx : ((g : alternatingGroup (Fin 5)) : Perm (Fin 5)) x = x := g.2
    have e : Perm.ofSubtype (f g) = ((g : alternatingGroup (Fin 5)) : Perm (Fin 5)) :=
      Perm.ofSubtype_subtypePerm (inv g) fun y hy e => hy (e ▸ gx)
    rw [← Perm.sign_ofSubtype (f g), e]
    exact mem_alternatingGroup.1 (g : alternatingGroup (Fin 5)).2
  exact Group.isSolvable_of_isSolvable_injective
    (f := f.codRestrict (alternatingGroup {y // p y}) feven)
    (fun a b h => finj (congrArg Subtype.val h))

/-! ## Order of `GL`, exercise 1 -/

theorem card_sl {F : Type*} [Field F] [Fintype F] (n : ℕ) [NeZero n] :
    Nat.card (Matrix.SpecialLinearGroup (Fin n) F) * (Fintype.card F - 1)
      = Nat.card (GL (Fin n) F) := by
  classical
  have surj : Function.Surjective (Matrix.GeneralLinearGroup.det : GL (Fin n) F →* Fˣ) := by
    intro u
    have d : (Matrix.diagonal (Function.update (fun _ : Fin n => (1 : F)) 0 (u : F))).det = u := by
      rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
      simp
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (by rw [d]; exact u.ne_zero), ?_⟩
    ext
    exact d
  have e : Matrix.SpecialLinearGroup (Fin n) F ≃
      (Matrix.GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker :=
    Equiv.ofBijective
      (fun g => ⟨Matrix.SpecialLinearGroup.toGL g,
        MonoidHom.mem_ker.2 (Units.ext g.2)⟩)
      ⟨fun a b h => Matrix.SpecialLinearGroup.toGL_injective (congrArg Subtype.val h),
        fun ⟨g, hg⟩ => ⟨⟨g.val, congrArg Units.val hg⟩, Subtype.ext (Units.ext rfl)⟩⟩
  have := (Matrix.GeneralLinearGroup.det : GL (Fin n) F →* Fˣ).ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 surj, Subgroup.card_top,
    ← Nat.card_congr e] at this
  rw [← Fintype.card_units, ← Nat.card_eq_fintype_card]
  exact this

/-- x.grp.linear.order-of-gl.01.solution -/
theorem orderOfGL01 :
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 7 →
      Nat.card (GL (Fin 2) F) = 2 ^ 5 * 3 ^ 2 * 7 ∧
      Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = 2 ^ 4 * 3 * 7 ∧
      7 ^ 1 ∣ Nat.card (GL (Fin 2) F) ∧ ¬ 7 ^ 2 ∣ Nat.card (GL (Fin 2) F)) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 4 →
      Nat.card (GL (Fin 3) F) = 2 ^ 6 * 3 ^ 4 * 5 * 7 ∧
      Nat.card (Matrix.SpecialLinearGroup (Fin 3) F) = 2 ^ 6 * 3 ^ 3 * 5 * 7 ∧
      2 ^ 6 ∣ Nat.card (GL (Fin 3) F) ∧ ¬ 2 ^ 7 ∣ Nat.card (GL (Fin 3) F)) ∧
    (∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 3 →
      Nat.card (GL (Fin 4) F) = 2 ^ 9 * 3 ^ 6 * 5 * 13 ∧
      Nat.card (Matrix.SpecialLinearGroup (Fin 4) F) = 2 ^ 8 * 3 ^ 6 * 5 * 13 ∧
      3 ^ 6 ∣ Nat.card (GL (Fin 4) F) ∧ ¬ 3 ^ 7 ∣ Nat.card (GL (Fin 4) F)) := by
  refine ⟨fun F _ _ h => ?_, fun F _ _ h => ?_, fun F _ _ h => ?_⟩
  · have g : Nat.card (GL (Fin 2) F) = 2 ^ 5 * 3 ^ 2 * 7 := by
      rw [Matrix.card_GL_field, h]; simp [Fin.prod_univ_succ]
    have s := card_sl (F := F) 2
    rw [g, h] at s
    exact ⟨g, by omega, by rw [g]; norm_num, by rw [g]; norm_num⟩
  · have g : Nat.card (GL (Fin 3) F) = 2 ^ 6 * 3 ^ 4 * 5 * 7 := by
      rw [Matrix.card_GL_field, h]; simp [Fin.prod_univ_succ]
    have s := card_sl (F := F) 3
    rw [g, h] at s
    exact ⟨g, by omega, by rw [g]; norm_num, by rw [g]; norm_num⟩
  · have g : Nat.card (GL (Fin 4) F) = 2 ^ 9 * 3 ^ 6 * 5 * 13 := by
      rw [Matrix.card_GL_field, h]; simp [Fin.prod_univ_succ]
    have s := card_sl (F := F) 4
    rw [g, h] at s
    exact ⟨g, by omega, by rw [g]; norm_num, by rw [g]; norm_num⟩

/-- `x.grp.linear.iwasawa.14.solution`: all parts together. -/
theorem iwasawa_14_all :
    type_of% @iwasawa14_dihedral ∧
    type_of% @iwasawa14_not_maximal ∧
    type_of% @iwasawa14_sl ∧
    type_of% @iwasawa14_vectors :=
  ⟨@iwasawa14_dihedral, @iwasawa14_not_maximal, @iwasawa14_sl, @iwasawa14_vectors⟩

/-- `x.grp.linear.iwasawa.15.solution`: all parts together. -/
theorem iwasawa_15_all :
    type_of% @iwasawa15a ∧
    type_of% @iwasawa15 ∧
    type_of% @iwasawa15_identity ∧
    type_of% @iwasawa15_A ∧
    type_of% @iwasawa15e :=
  ⟨@iwasawa15a, @iwasawa15, @iwasawa15_identity, @iwasawa15_A, @iwasawa15e⟩

/-- `x.grp.linear.iwasawa.16.solution`: all parts together. -/
theorem iwasawa_16_all :
    type_of% @iwasawa16a ∧
    type_of% @iwasawa16b ∧
    type_of% @iwasawa16c ∧
    type_of% @iwasawa16_remarks ∧
    type_of% @iwasawa16d ∧
    type_of% @iwasawa16_identity ∧
    type_of% @iwasawa16d_four ∧
    type_of% @iwasawa16e ∧
    type_of% @iwasawa16_A5 ∧
    type_of% @iwasawa16_A6 ∧
    type_of% @iwasawa16_identity6 ∧
    type_of% @iwasawa16_points :=
  ⟨@iwasawa16a, @iwasawa16b, @iwasawa16c, @iwasawa16_remarks, @iwasawa16d, @iwasawa16_identity, @iwasawa16d_four, @iwasawa16e, @iwasawa16_A5, @iwasawa16_A6, @iwasawa16_identity6, @iwasawa16_points⟩

/-- `x.grp.linear.iwasawa.18.solution`: all parts together. -/
theorem iwasawa_18_all :
    type_of% @iwasawa18 ∧
    type_of% @iwasawa18_F :=
  ⟨@iwasawa18, @iwasawa18_F⟩

/-- `x.grp.linear.iwasawa.19.solution`: all parts together. -/
theorem iwasawa_19_all :
    type_of% @iwasawa19a ∧
    type_of% @iwasawa19b ∧
    type_of% @iwasawa19c :=
  ⟨@iwasawa19a, @iwasawa19b, @iwasawa19c⟩

end Arche.Lessons.Sol.L4.B26
