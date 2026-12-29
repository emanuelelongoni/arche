import Mathlib
import Arche.Lessons.Nilpotent.DerivedLengthBound
import Arche.Lessons.Nilpotent.LowerSeriesFactors
import Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Delete

/-!
Solutions of the commutator calculus exercises 12 to 18 and of the first exercise on the
characterisations of finite nilpotent groups (lane 6, batch B21).
The commutator of elements is `rcomm x y = x⁻¹ y⁻¹ x y`, as in the atoms. The subgroup `[H, K]`
is Mathlib's `⁅H, K⁆`, and `γ_i` is `lowerCentralSeries (i - 1)`.
-/

namespace Arche.Lessons.Sol.L6.B21

open Subgroup
open Arche.Lessons.Nilpotent.CommutatorSubgroupBasics (rcomm)
open Arche.Lessons.Nilpotent.CommutatorsOfSeriesTerms (gamma)
open scoped commutatorElement

set_option maxRecDepth 8000

/-! ### General facts -/

section General
variable {G : Type*} [Group G]

lemma lcs_succ' (n : ℕ) : (⊤ : Subgroup G).lowerCentralSeries (n + 1) =
    ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ := rfl

lemma lcs_one : (⊤ : Subgroup G).lowerCentralSeries 1 = commutator G := rfl

lemma commute_of_mem_lcs {N : ℕ} {x : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries N)
    (y : G) : Commute (QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (N + 1)) x)
      (QuotientGroup.mk' _ y) := by
  apply commutatorElement_eq_one_iff_commute.1
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).2 (commutator_mem_commutator hx (mem_top y))

lemma comm_pow_left {a b : G} (h : Commute ⁅a, b⁆ a) (n : ℕ) : ⁅a ^ n, b⁆ = ⁅a, b⁆ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : ⁅a ^ (n + 1), b⁆ = a * ⁅a ^ n, b⁆ * a⁻¹ * ⁅a, b⁆ := by
      simp only [commutatorElement_def, pow_succ']; group
    rw [e, ih, pow_succ, ← (h.pow_left n).eq, mul_inv_cancel_right]

/-- If every `g ^ n` lies in `G'`, then `a ^ n ∈ γ_{i+2}` for `a ∈ γ_{i+1}`. -/
lemma pow_mem_next (n : ℕ) (h : ∀ g : G, g ^ n ∈ commutator G) (i : ℕ) :
    ∀ a ∈ (⊤ : Subgroup G).lowerCentralSeries i,
      a ^ n ∈ (⊤ : Subgroup G).lowerCentralSeries (i + 1) := by
  induction i with
  | zero => intro a _; exact h a
  | succ i ih =>
    set f := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries (i + 1 + 1)) with hf
    have ker : ∀ x, f x = 1 ↔ x ∈ (⊤ : Subgroup G).lowerCentralSeries (i + 1 + 1) :=
      fun x => QuotientGroup.eq_one_iff x
    have cen : ∀ x ∈ (⊤ : Subgroup G).lowerCentralSeries (i + 1), ∀ y, Commute (f x) (f y) :=
      fun x hx y => commute_of_mem_lcs hx y
    let K : Subgroup G :=
      { carrier := {a | a ∈ (⊤ : Subgroup G).lowerCentralSeries (i + 1) ∧ f a ^ n = 1}
        one_mem' := ⟨one_mem _, by rw [map_one, one_pow]⟩
        mul_mem' := by
          rintro a b ⟨ha, pa⟩ ⟨hb, pb⟩
          refine ⟨mul_mem ha hb, ?_⟩
          rw [map_mul, (cen a ha b).mul_pow, pa, pb, one_mul]
        inv_mem' := by
          rintro a ⟨ha, pa⟩
          exact ⟨inv_mem ha, by rw [map_inv, inv_pow, pa, inv_one]⟩ }
    have le : (⊤ : Subgroup G).lowerCentralSeries (i + 1) ≤ K := by
      change ⁅(⊤ : Subgroup G).lowerCentralSeries i, (⊤ : Subgroup G)⁆ ≤ K
      rw [commutator_le]
      intro p hp q _
      have m : ⁅p, q⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (i + 1) :=
        commutator_mem_commutator hp (mem_top q)
      refine ⟨m, ?_⟩
      have c : Commute ⁅f p, f q⁆ (f p) := by
        rw [← map_commutatorElement]; exact cen _ m p
      rw [map_commutatorElement, ← comm_pow_left c, ← map_pow, ← map_commutatorElement, ker]
      exact commutator_mem_commutator (ih p hp) (mem_top q)
    intro a ha
    rw [← ker, map_pow]
    exact (le ha).2

end General

/-! ### Exercise 13 -/

section Ex13
variable {G : Type*} [Group G]

lemma cyclic_ab (hc : IsCyclic (Group.Abelianization G)) :
    commutator G = (⊤ : Subgroup G).lowerCentralSeries 2 := by
  apply le_antisymm
  swap
  · exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : 1 ≤ 2)
  set N := (⊤ : Subgroup G).lowerCentralSeries 2 with hN
  set f := QuotientGroup.mk' N with hf
  have surj : Function.Surjective (Group.Abelianization.map f) := by
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact ⟨Group.Abelianization.of x, Group.Abelianization.map_of f x⟩
  have : IsCyclic (Group.Abelianization (G ⧸ N)) := isCyclic_of_surjective _ surj
  have le : (Group.Abelianization.of : G ⧸ N →* _).ker ≤ center (G ⧸ N) := by
    rw [Group.Abelianization.ker_of]
    have m : (commutator G).map f = commutator (G ⧸ N) := by
      rw [_root_.commutator_def, _root_.commutator_def, map_commutator,
        map_top_of_surjective f (QuotientGroup.mk'_surjective N)]
    rw [← m]
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_center_iff]
    intro y
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact (commute_of_mem_lcs (N := 1) hx y).symm.eq
  have ab := Group.Abelianization.of.isMulCommutative_of_isCyclic_of_ker_le_center le
  rw [_root_.commutator_def, commutator_le]
  intro p _ q _
  apply (QuotientGroup.eq_one_iff _).1
  change f ⁅p, q⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact ab.is_comm.comm (f p) (f q)

lemma cyclic_lcs (hc : IsCyclic (Group.Abelianization G)) (i : ℕ) (hi : 1 ≤ i) :
    (⊤ : Subgroup G).lowerCentralSeries i = commutator G := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i _ ih =>
    conv_rhs => rw [cyclic_ab hc]
    rw [lcs_succ', ih, ← lcs_one, ← lcs_succ']

lemma cyclic_of_nilpotent (hc : IsCyclic (Group.Abelianization G)) [Group.IsNilpotent G] :
    IsCyclic G := by
  obtain ⟨c, h⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 (inferInstance : Group.IsNilpotent G)
  have bot : commutator G = ⊥ := by
    rw [← cyclic_lcs hc (c + 1) (by omega), eq_bot_iff, ← h]
    exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : c ≤ c + 1)
  have inj : Function.Injective (Group.Abelianization.of : G →* _) := by
    rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, bot]
  exact isCyclic_of_injective Group.Abelianization.of inj

end Ex13

lemma s3_split : ∀ g : Equiv.Perm (Fin 3), ∃ a b : Equiv.Perm (Fin 3),
    g = ⁅a, b⁆ ∨ g = ⁅a, b⁆ * Equiv.swap 0 1 := by decide

lemma s3_cyclic : IsCyclic (Group.Abelianization (Equiv.Perm (Fin 3))) := by
  refine ⟨⟨Group.Abelianization.of (Equiv.swap 0 1), fun y => ?_⟩⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have c : ∀ a b : Equiv.Perm (Fin 3), Group.Abelianization.of ⁅a, b⁆ = 1 := by
    intro a b
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _
  change Group.Abelianization.of g ∈ zpowers (Group.Abelianization.of (Equiv.swap (0 : Fin 3) 1))
  obtain ⟨a, b, h | h⟩ := s3_split g
  · rw [h, c]; exact one_mem _
  · rw [h, map_mul, c, one_mul]; exact mem_zpowers _

/-- x.grp.nilpotent.commutator-calculus.13.solution -/
theorem exercise13 :
    (∀ (G : Type*) [Group G] (n : ℕ), 1 ≤ n → (∀ g : G, g ^ n ∈ commutator G) →
      ∀ i : ℕ, 1 ≤ i → ∀ a ∈ gamma G i, a ^ n ∈ gamma G (i + 1)) ∧
    (∀ (G : Type*) [Group G], IsCyclic (Group.Abelianization G) →
      commutator G = gamma G 3 ∧ ∀ i : ℕ, 2 ≤ i → gamma G i = commutator G) ∧
    (∀ (G : Type*) [Group G], IsCyclic (Group.Abelianization G) → Group.IsNilpotent G → IsCyclic G) ∧
    (IsCyclic (Group.Abelianization (Equiv.Perm (Fin 3))) ∧
      ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) := by
  refine ⟨?_, ?_, ?_, s3_cyclic, by decide⟩
  · intro G _ n _ h i hi a ha
    have := pow_mem_next n h (i - 1) a ha
    rwa [show i - 1 + 1 = i + 1 - 1 by omega] at this
  · intro G _ hc
    exact ⟨cyclic_ab hc, fun i hi => cyclic_lcs hc (i - 1) (by omega)⟩
  · intro G _ hc _
    exact cyclic_of_nilpotent hc

/-! ### Dihedral groups -/

section Dihedral
open DihedralGroup
variable (n : ℕ)

lemma rr (a b : ZMod n) : ⁅(r a : DihedralGroup n), r b⁆ = 1 := by
  rw [commutatorElement_eq_one_iff_mul_comm]; simp [add_comm]
lemma rs (a b : ZMod n) : ⁅(r a : DihedralGroup n), sr b⁆ = r (a * 2) := by
  simp [commutatorElement_def]; ring_nf
lemma sr' (a b : ZMod n) : ⁅(sr a : DihedralGroup n), r b⁆ = r (-b * 2) := by
  simp [commutatorElement_def]; ring_nf
lemma ss (a b : ZMod n) : ⁅(sr a : DihedralGroup n), sr b⁆ = r ((b - a) * 2) := by
  simp [commutatorElement_def]; ring_nf

lemma mem_zr (x y : ZMod n) : (r y : DihedralGroup n) ∈ zpowers (r x) ↔ ∃ m : ℤ, y = x * m := by
  rw [mem_zpowers_iff]
  constructor
  · rintro ⟨m, hm⟩
    rw [r_zpow] at hm
    exact ⟨m, (r.inj hm).symm⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m, r_zpow _ _⟩

lemma dlcs (k : ℕ) (hk : 1 ≤ k) : (⊤ : Subgroup (DihedralGroup n)).lowerCentralSeries k =
    zpowers (r (2 ^ k : ZMod n)) := by
  have m2 : ∀ x y : ZMod n, ∀ z : ℤ, y = x * z → (r y : DihedralGroup n) ∈ zpowers (r x) :=
    fun x y z h => (mem_zr n x y).2 ⟨z, h⟩
  induction k, hk using Nat.le_induction with
  | base =>
    apply le_antisymm
    · change ⁅(⊤ : Subgroup (DihedralGroup n)), ⊤⁆ ≤ _
      rw [commutator_le]
      rintro (a | a) _ (b | b) _
      · rw [rr]; exact one_mem _
      · rw [rs]
        obtain ⟨z, hz⟩ := ZMod.intCast_surjective a
        exact m2 _ _ z (by rw [hz]; ring)
      · rw [sr']
        obtain ⟨z, hz⟩ := ZMod.intCast_surjective b
        exact m2 _ _ (-z) (by push_cast; rw [hz]; ring)
      · rw [ss]
        obtain ⟨z, hz⟩ := ZMod.intCast_surjective (b - a)
        exact m2 _ _ z (by rw [hz]; ring)
    · rw [zpowers_le]
      have := commutator_mem_commutator (mem_top (r 1 : DihedralGroup n))
        (mem_top (sr 0 : DihedralGroup n))
      rw [rs, one_mul] at this
      rw [pow_one]; exact this
  | succ k _ ih =>
    rw [lcs_succ', ih]
    apply le_antisymm
    · rw [commutator_le]
      intro p hp q _
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hp
      rw [r_zpow]
      rcases q with b | b
      · rw [rr]; exact one_mem _
      · rw [rs]; exact m2 _ _ m (by ring)
    · rw [zpowers_le]
      have := commutator_mem_commutator (mem_zpowers (r (2 ^ k : ZMod n)))
        (mem_top (sr 0 : DihedralGroup n))
      rwa [rs, ← pow_succ] at this

lemma dcard (k i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ k) :
    Nat.card ((⊤ : Subgroup (DihedralGroup (2 ^ k))).lowerCentralSeries i) = 2 ^ (k - i) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  rw [dlcs _ i h1, Nat.card_zpowers]
  have e : (2 ^ i : ZMod (2 ^ k)) = ((2 ^ i : ℕ) : ZMod (2 ^ k)) := by push_cast; rfl
  rw [e, ← r_one_pow, orderOf_pow, orderOf_r_one,
    Nat.gcd_eq_right (pow_dvd_pow 2 h2), Nat.pow_div h2 two_pos]

lemma dbot (k i : ℕ) (h1 : 1 ≤ i) (h2 : k ≤ i) :
    (⊤ : Subgroup (DihedralGroup (2 ^ k))).lowerCentralSeries i = ⊥ := by
  have z : (2 ^ i : ZMod (2 ^ k)) = 0 := by
    have : (((2 ^ i : ℕ)) : ZMod (2 ^ k)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (pow_dvd_pow 2 h2)
    exact_mod_cast this
  rw [dlcs _ i h1, z, r_zero, zpowers_one_eq_bot]

lemma dclass (k : ℕ) (hk : 2 ≤ k) : Group.IsNilpotent (DihedralGroup (2 ^ k)) ∧
    Group.nilpotencyClass (DihedralGroup (2 ^ k)) = k := by
  have b := dbot k k (by omega) le_rfl
  have nil : Group.IsNilpotent (DihedralGroup (2 ^ k)) :=
    Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨k, b⟩
  refine ⟨nil, le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 b) ?_⟩
  by_contra! h
  have e : (⊤ : Subgroup (DihedralGroup (2 ^ k))).lowerCentralSeries (k - 1) = ⊥ :=
    lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega)
  have c := dcard k (k - 1) (by omega) (by omega)
  rw [e, Subgroup.card_bot, show k - (k - 1) = 1 by omega] at c
  norm_num at c

/-- Left-normed commutators of `r` and `s`. -/
lemma words (k : ℕ) (l : List (DihedralGroup (2 ^ k))) (hl : ∀ x ∈ l, x = r 1 ∨ x = sr 0)
    (x y : DihedralGroup (2 ^ k)) (hx : x = r 1 ∨ x = sr 0) (hy : y = r 1 ∨ y = sr 0) :
    l.foldl rcomm (rcomm x y) = 1 ∨
      l.foldl rcomm (rcomm x y) = r (2 ^ (l.length + 1)) ∨
      l.foldl rcomm (rcomm x y) = r (-2 ^ (l.length + 1)) := by
  induction l using List.reverseRecOn with
  | nil =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · left; simp [rcomm, mul_assoc]
    · right; right; simp [rcomm]; norm_num
    · right; left; simp [rcomm]; norm_num
    · left; simp [rcomm, mul_assoc]
  | append_singleton l z ih =>
    have hz := hl z (by simp)
    specialize ih (fun w hw => hl w (by simp [hw]))
    rw [List.foldl_append, List.length_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_singleton]
    rcases ih with h | h | h <;> rw [h] <;> rcases hz with rfl | rfl
    · left; simp [rcomm]
    · left; simp [rcomm]
    · left; simp [rcomm, mul_assoc]
    · right; right; simp [rcomm, pow_succ]; ring
    · left; simp [rcomm, mul_assoc]
    · right; left; simp [rcomm, pow_succ]; ring

lemma sword (k : ℕ) (j : ℕ) :
    (List.replicate j (sr 0 : DihedralGroup (2 ^ k))).foldl rcomm (r 1) = r ((-2) ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    simp [rcomm, pow_succ]; ring

lemma zneg (k j : ℕ) : zpowers (r ((-2) ^ j) : DihedralGroup (2 ^ k)) =
    zpowers (r (2 ^ j)) := by
  rcases neg_one_pow_eq_or (ZMod (2 ^ k)) j with h | h
  · rw [show (-2 : ZMod (2^k)) ^ j = 2 ^ j by rw [neg_pow, h, one_mul]]
  · rw [show (-2 : ZMod (2^k)) ^ j = -2 ^ j by rw [neg_pow, h, neg_one_mul], ← inv_r, zpowers_inv]

/-- One part of the solution of this exercise. -/
theorem exercise12a (k : ℕ) (hk : 2 ≤ k) :
    (gamma (DihedralGroup (2 ^ k)) 2).index = 4 ∧
    (∀ i, 2 ≤ i → i ≤ k →
      (gamma (DihedralGroup (2 ^ k)) (i + 1)).relIndex (gamma (DihedralGroup (2 ^ k)) i) = 2) ∧
    (∀ i, k < i → gamma (DihedralGroup (2 ^ k)) i = ⊥) ∧
    (∀ i, 2 ≤ i → i ≤ k →
      (List.replicate (i - 1) (sr 0 : DihedralGroup (2 ^ k))).foldl rcomm (r 1) =
        r ((-2) ^ (i - 1)) ∧
      zpowers (r ((-2) ^ (i - 1)) : DihedralGroup (2 ^ k)) = gamma (DihedralGroup (2 ^ k)) i) ∧
    (∀ (l : List (DihedralGroup (2 ^ k))) (x y : DihedralGroup (2 ^ k)),
      (∀ z ∈ l, z = r 1 ∨ z = sr 0) → (x = r 1 ∨ x = sr 0) → (y = r 1 ∨ y = sr 0) →
      l.foldl rcomm (rcomm x y) = 1 ∨ l.foldl rcomm (rcomm x y) = r (2 ^ (l.length + 1)) ∨
        l.foldl rcomm (rcomm x y) = r (-2 ^ (l.length + 1))) := by
  have : NeZero (2 ^ k) := ⟨by positivity⟩
  have idx : ∀ (H K : Subgroup (DihedralGroup (2 ^ k))), H ≤ K →
      H.relIndex K * Nat.card H = Nat.card K := by
    intro H K h
    rw [← Nat.card_congr (subgroupOfEquivOfLe h).toEquiv, mul_comm]
    exact (H.subgroupOf K).card_mul_index
  refine ⟨?_, ?_, ?_, ?_, fun l x y hl hx hy => words k l hl x y hx hy⟩
  · have c := dcard k 1 le_rfl (by omega)
    have t := ((⊤ : Subgroup (DihedralGroup (2 ^ k))).lowerCentralSeries 1).card_mul_index
    rw [c, DihedralGroup.nat_card] at t
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ (k - 1) by positivity)
    change 2 ^ (k - 1) * ((⊤ : Subgroup (DihedralGroup (2 ^ k))).lowerCentralSeries 1).index = _
    rw [t]
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [pow_succ]; ring
  · intro i h1 h2
    have le : gamma (DihedralGroup (2 ^ k)) (i + 1) ≤ gamma (DihedralGroup (2 ^ k)) i :=
      (⊤ : Subgroup (DihedralGroup (2 ^ k))).lowerCentralSeries_antitone (by omega : i - 1 ≤ i + 1 - 1)
    have t := idx _ _ le
    have a : Nat.card (gamma (DihedralGroup (2 ^ k)) (i + 1)) = 2 ^ (k - i) :=
      dcard k i (by omega) h2
    have b : Nat.card (gamma (DihedralGroup (2 ^ k)) i) = 2 ^ (k - (i - 1)) :=
      dcard k (i - 1) (by omega) (by omega)
    rw [a, b, show k - (i - 1) = (k - i) + 1 by omega, pow_succ'] at t
    exact Nat.eq_of_mul_eq_mul_right (by positivity) t
  · intro i hi
    exact dbot k (i - 1) (by omega) (by omega)
  · intro i h1 _
    refine ⟨sword k _, ?_⟩
    rw [zneg]
    exact (dlcs _ (i - 1) (by omega)).symm

/-- One part of the solution of this exercise. -/
theorem exercise14b :
    Infinite (DihedralGroup 0) ∧ commutator (DihedralGroup 0) = zpowers (r 2) ∧
    Nat.card (Group.Abelianization (DihedralGroup 0)) = 4 ∧ ¬ Group.IsNilpotent (DihedralGroup 0) := by
  have inf : Infinite (DihedralGroup 0) :=
    Infinite.of_injective (fun a : ℤ => (r a : DihedralGroup 0)) (fun a b h => r.inj h)
  have c : commutator (DihedralGroup 0) = zpowers (r 2) := by
    have := dlcs 0 1 le_rfl
    rwa [pow_one] at this
  let ψ : ZMod 0 →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let φ : DihedralGroup 0 →* Multiplicative (ZMod 2 × ZMod 2) := MonoidHom.mk'
    (fun g => match g with
      | .r a => Multiplicative.ofAdd (ψ a, 0)
      | .sr a => Multiplicative.ofAdd (ψ a, 1)) (by
      have h2 : ∀ x y : ZMod 2, y - x = x + y := by decide
      have h1 : ∀ x y : ZMod 2, x - y = x + y := by decide
      have h0 : (1 : ZMod 2) + 1 = 0 := by decide
      rintro (a | a) (b | b) <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr] <;>
        apply Multiplicative.toAdd.injective <;>
        simp only [toAdd_mul, toAdd_ofAdd, Prod.mk_add_mk, map_add, map_sub] <;>
        ext <;> simp [h1, h2, h0, add_comm])
  have ev : ∀ z : ℤ, ψ (z : ZMod 0) = (z : ZMod 2) := fun z => rfl
  have surj : Function.Surjective φ := by
    intro y
    have key : ∀ p : ZMod 2 × ZMod 2, ∃ g, φ g = Multiplicative.ofAdd p := by
      rintro ⟨a, b⟩
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
      have : b = 0 ∨ b = 1 := by revert b; decide
      rcases this with rfl | rfl
      · exact ⟨r (z : ZMod 0), rfl⟩
      · exact ⟨sr (z : ZMod 0), rfl⟩
    exact key y.toAdd
  have ker : φ.ker = commutator (DihedralGroup 0) := by
    apply le_antisymm
    swap
    · rw [_root_.commutator_def, commutator_le]
      intro x _ y _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _
    intro g hg
    rw [c]
    rcases g with a | a
    · have e : (ψ a, (0 : ZMod 2)) = (0, 0) := congrArg Multiplicative.toAdd hg
      let a' : ℤ := a
      have e1 : (a' : ZMod 2) = 0 := congrArg Prod.fst e
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e1
      exact (mem_zr 0 2 a).2 ⟨m, hm⟩
    · have e : (ψ a, (1 : ZMod 2)) = (0, 0) := congrArg Multiplicative.toAdd hg
      exact absurd (congrArg Prod.snd e) one_ne_zero
  refine ⟨inf, c, ?_, ?_⟩
  · change Nat.card (DihedralGroup 0 ⧸ commutator (DihedralGroup 0)) = 4
    rw [← ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ surj).toEquiv]
    rw [Nat.card_eq_fintype_card]; rfl
  · intro nil
    obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 nil
    have b : (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries (m + 1) = ⊥ := by
      rw [eq_bot_iff, ← hm]
      exact (⊤ : Subgroup (DihedralGroup 0)).lowerCentralSeries_antitone (Nat.le_succ m)
    rw [dlcs 0 _ (by omega), zpowers_eq_bot] at b
    have : ((2 : ℤ) ^ (m + 1)) = 0 := r.inj b
    exact absurd this (by positivity)

end Dihedral

/-! ### Exercise 14 (a) -/

section Ex14
open Arche.Lessons.Nilpotent.LowerSeriesFactors

lemma factors_finite (G : Type*) [Group G] [Finite (Group.Abelianization G)] (i : ℕ) (hi : 1 ≤ i) :
    Finite (Factor G i) := by
  have ab : Finite (G ⧸ commutator G) := inferInstanceAs (Finite (Group.Abelianization G))
  set n := Nat.card (Group.Abelianization G) with hn
  have npos : 0 < n := Nat.card_pos
  have pow : ∀ g : G, g ^ n ∈ commutator G := by
    intro g
    apply (QuotientGroup.eq_one_iff _).1
    change Group.Abelianization.of (g ^ n) = 1
    rw [map_pow, hn, pow_card_eq_one']
  induction i, hi using Nat.le_induction with
  | base =>
    have s : Function.Surjective (fun g : G =>
        (QuotientGroup.mk ⟨g, mem_top g⟩ : Factor G 1)) := by
      intro q
      obtain ⟨⟨g, _⟩, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, rfl⟩
    refine Finite.of_surjective (fun a : G ⧸ commutator G =>
      (QuotientGroup.mk ⟨a.out, mem_top _⟩ : Factor G 1)) (fun q => ?_)
    obtain ⟨g, rfl⟩ := s q
    refine ⟨QuotientGroup.mk g, ?_⟩
    apply QuotientGroup.eq.2
    change (Quotient.out (QuotientGroup.mk g : G ⧸ commutator G))⁻¹ * g ∈ commutator G
    exact QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  | succ i hi ih =>
    obtain ⟨⟨_, comm⟩, ⟨β, _, _, _, gen⟩, _⟩ := bilinear_modulo_the_next_term G i hi
    obtain ⟨⟨_, comm'⟩, _⟩ := bilinear_modulo_the_next_term G (i + 1) (by omega)
    have S : Set.Finite {r | ∃ p q, β p q = r} := by
      refine (Set.finite_range (fun x : Factor G i × (G ⧸ commutator G) => β x.1 x.2)).subset ?_
      rintro _ ⟨p, q, rfl⟩
      exact ⟨(p, q), rfl⟩
    letI : CommGroup (Factor G (i + 1)) := { (inferInstance : Group (Factor G (i + 1))) with
      mul_comm := comm' }
    have tor : IsMulTorsion (Factor G (i + 1)) := by
      intro y
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, npos, ?_⟩
      obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective y
      apply (QuotientGroup.eq_one_iff _).2
      change g ^ n ∈ gamma G (i + 1 + 1)
      have := pow_mem_next n pow (i + 1 - 1) g hg
      rwa [show i + 1 - 1 + 1 = i + 1 + 1 - 1 by omega] at this
    have fg : Group.FG (Factor G (i + 1)) := Group.fg_iff.2 ⟨_, gen, S⟩
    exact CommGroup.finite_of_fg_isMulTorsion _ tor

/-- One part of the solution of this exercise. -/
theorem exercise14a (G : Type*) [Group G] [Group.IsNilpotent G] [Finite (Group.Abelianization G)] :
    Finite G ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ Nat.card (Group.Abelianization G) := by
  obtain ⟨c, hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 (inferInstance : Group.IsNilpotent G)
  have down : ∀ j i, i + j = c → Finite (gamma G (i + 1)) := by
    intro j
    induction j with
    | zero =>
      intro i h
      have : gamma G (i + 1) = ⊥ := by
        change (⊤ : Subgroup G).lowerCentralSeries (i + 1 - 1) = ⊥
        rw [show i + 1 - 1 = c by omega, hc]
      rw [this]; infer_instance
    | succ j ih =>
      intro i h
      have := ih (i + 1) (by omega)
      have q := factors_finite G (i + 1) (by omega)
      have : Finite ((gamma G (i + 1 + 1)).subgroupOf (gamma G (i + 1))) :=
        Finite.of_injective (fun x => (⟨x.1.1, x.2⟩ : gamma G (i + 1 + 1))) (by
          intro a b h
          have e : (a.1 : G) = (b.1 : G) := congrArg (fun z : gamma G (i + 1 + 1) => (z : G)) h
          exact Subtype.ext (Subtype.ext e))
      exact Finite.of_equiv _
        (Subgroup.groupEquivQuotientProdSubgroup (s := (gamma G (i + 1 + 1)).subgroupOf
          (gamma G (i + 1)))).symm
  have top : Finite (⊤ : Subgroup G) := down c 0 (by omega)
  have G_fin : Finite G := Finite.of_equiv _ (Subgroup.topEquiv (G := G)).toEquiv
  refine ⟨G_fin, fun p hp h => ?_⟩
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p h
  set n := Nat.card (Group.Abelianization G) with hn
  have pow : ∀ g : G, g ^ n ∈ commutator G := by
    intro g
    apply (QuotientGroup.eq_one_iff _).1
    change Group.Abelianization.of (g ^ n) = 1
    rw [map_pow, hn, pow_card_eq_one']
  have all : ∀ i, g ^ (n ^ i) ∈ (⊤ : Subgroup G).lowerCentralSeries i := by
    intro i
    induction i with
    | zero => exact mem_top _
    | succ i ih =>
      rw [pow_succ, pow_mul]
      exact pow_mem_next n pow i _ ih
  have e := all c
  rw [hc, mem_bot, ← orderOf_dvd_iff_pow_eq_one, hg] at e
  exact hp.dvd_of_dvd_pow e

end Ex14

/-! ### Exercise 12 (b): the unitriangular group of degree 3 over `ℤ` -/

section Heis
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1
open Matrix

/-- One part of the solution of this exercise. -/
theorem exercise12b :
    ∃ x y : Shared.U ℤ 3,
      x.val.val = 1 + single 0 1 1 ∧ y.val.val = 1 + single 1 2 1 ∧
      (rcomm x y).val.val = 1 + single 0 2 1 ∧
      gamma (Shared.U ℤ 3) 3 = ⊥ ∧
      (∃ e : gamma (Shared.U ℤ 3) 2 ≃* Multiplicative ℤ,
        ∃ h : rcomm x y ∈ gamma (Shared.U ℤ 3) 2, e ⟨_, h⟩ = Multiplicative.ofAdd 1) ∧
      (∃ e : Shared.U ℤ 3 ⧸ gamma (Shared.U ℤ 3) 2 ≃* Multiplicative (ℤ × ℤ),
        e x = Multiplicative.ofAdd (1, 0) ∧ e y = Multiplicative.ofAdd (0, 1)) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  let x : Shared.U ℤ 3 := Shared.X h01 1
  let y : Shared.U ℤ 3 := Shared.X h12 1
  have up : ∀ g : Shared.U ℤ 3, g.val.val 1 0 = 0 ∧ g.val.val 2 0 = 0 ∧ g.val.val 2 1 = 0 ∧
      g.val.val 0 0 = 1 ∧ g.val.val 1 1 = 1 ∧ g.val.val 2 2 = 1 := fun g =>
    ⟨g.2.1 _ _ (by decide), g.2.1 _ _ (by decide), g.2.1 _ _ (by decide), g.2.2 _, g.2.2 _,
      g.2.2 _⟩
  have mulv : ∀ (g k : Shared.U ℤ 3) (i j : Fin 3), (g * k).val.val i j =
      g.val.val i 0 * k.val.val 0 j + g.val.val i 1 * k.val.val 1 j +
        g.val.val i 2 * k.val.val 2 j := by
    intro g k i j
    change (g.val.val * k.val.val) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
  let φ : Shared.U ℤ 3 →* Multiplicative (ℤ × ℤ) := MonoidHom.mk'
    (fun g => Multiplicative.ofAdd (g.val.val 0 1, g.val.val 1 2)) (by
      intro g k
      apply Multiplicative.toAdd.injective
      simp only [toAdd_mul, toAdd_ofAdd, Prod.mk_add_mk, mulv]
      simp [up g, up k, add_comm])
  have xc : rcomm x y = Shared.X h02 1 := by
    have := Shared.Xcomm h01 h12 (1 : ℤ) 1
    rw [commutatorElement_def, inv_inv, inv_inv, mul_one] at this
    exact this
  have L1 : gamma (Shared.U ℤ 3) 2 = commutator (Shared.U ℤ 3) := rfl
  have Xm : ∀ n : ℤ, Shared.X h02 n ∈ commutator (Shared.U ℤ 3) := fun n =>
    Shared.Xmem h02 n 1 (by decide)
  have corner : ∀ g : Shared.U ℤ 3, g.val.val 0 1 = 0 → g.val.val 1 2 = 0 →
      g = Shared.X h02 (g.val.val 0 2) := by
    intro g a b
    apply Subtype.ext; apply Units.ext
    change g.val.val = 1 + single (0 : Fin 3) 2 (g.val.val 0 2)
    ext i j
    have := up g
    fin_cases i <;> fin_cases j <;> simp [this, a, b, single, Matrix.one_apply]
  have ker : φ.ker = commutator (Shared.U ℤ 3) := by
    apply le_antisymm
    · intro g hg
      have e : (g.val.val 0 1, g.val.val 1 2) = (0, 0) := congrArg Multiplicative.toAdd hg
      rw [corner g (congrArg Prod.fst e) (congrArg Prod.snd e)]
      exact Xm _
    · rw [_root_.commutator_def, commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact Commute.all _ _
  have xv : ∀ (n : ℤ), (Shared.X h02 n).val.val 0 2 = n := by
    intro n; simp [Shared.Xval, single]
  have zero : ∀ g ∈ commutator (Shared.U ℤ 3), g.val.val 0 1 = 0 ∧ g.val.val 1 2 = 0 := by
    intro g hg
    rw [← ker] at hg
    have e : (g.val.val 0 1, g.val.val 1 2) = (0, 0) := congrArg Multiplicative.toAdd hg
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  let ψ : commutator (Shared.U ℤ 3) →* Multiplicative ℤ := MonoidHom.mk'
    (fun g => Multiplicative.ofAdd (g.1.val.val 0 2)) (by
      intro g k
      apply Multiplicative.toAdd.injective
      have a := zero _ g.2
      have b := zero _ k.2
      simp only [toAdd_mul, toAdd_ofAdd]
      change (g.1 * k.1).val.val 0 2 = _
      rw [mulv]
      simp [up g.1, up k.1, a, b, add_comm])
  have bij : Function.Bijective ψ := by
    constructor
    · intro g k h
      have h' : g.1.val.val 0 2 = k.1.val.val 0 2 := congrArg Multiplicative.toAdd h
      apply Subtype.ext
      rw [corner g.1 (zero _ g.2).1 (zero _ g.2).2, corner k.1 (zero _ k.2).1 (zero _ k.2).2, h']
    · intro n
      exact ⟨⟨_, Xm n.toAdd⟩, congrArg Multiplicative.ofAdd (xv _)⟩
  have surj : Function.Surjective φ := by
    intro p
    refine ⟨x ^ p.toAdd.1 * y ^ p.toAdd.2, ?_⟩
    have a : φ x = Multiplicative.ofAdd (1, 0) := by
      apply Multiplicative.toAdd.injective
      change (x.val.val 0 1, x.val.val 1 2) = (1, 0)
      simp [x, Shared.Xval, single, Matrix.one_apply]
    have b : φ y = Multiplicative.ofAdd (0, 1) := by
      apply Multiplicative.toAdd.injective
      change (y.val.val 0 1, y.val.val 1 2) = (0, 1)
      simp [y, Shared.Xval, single, Matrix.one_apply]
    rw [map_mul, map_zpow, map_zpow, a, b]
    apply Multiplicative.toAdd.injective
    simp
  refine ⟨x, y, rfl, rfl, by rw [xc]; rfl, Delete.upper ℤ 3, ?_, ?_⟩
  · refine ⟨MulEquiv.ofBijective ψ bij, by rw [xc]; exact Xm 1, ?_⟩
    change Multiplicative.ofAdd ((rcomm x y).val.val 0 2) = _
    rw [xc, xv]
  · let E := QuotientGroup.quotientKerEquivOfSurjective φ surj
    let F := QuotientGroup.quotientMulEquivOfEq (L1.trans ker.symm)
    refine ⟨F.trans E, ?_, ?_⟩
    · change φ x = _
      apply Multiplicative.toAdd.injective
      change (x.val.val 0 1, x.val.val 1 2) = (1, 0)
      simp [x, Shared.Xval, single, Matrix.one_apply]
    · change φ y = _
      apply Multiplicative.toAdd.injective
      change (y.val.val 0 1, y.val.val 1 2) = (0, 1)
      simp [y, Shared.Xval, single, Matrix.one_apply]

end Heis

/-! ### Exercise 15 -/

section Ex15
variable {G : Type*} [Group G]

lemma formulas (h : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥) (x y : G) (n : ℕ) :
    rcomm (x ^ n) y = rcomm x y ^ n * rcomm (rcomm x y) x ^ (∑ i ∈ Finset.range n, i) ∧
    rcomm x (y ^ n) = rcomm x y ^ n * rcomm (rcomm x y) y ^ (∑ i ∈ Finset.range n, i) := by
  set c := rcomm x y with hc
  have mem : ∀ a b : G, rcomm a b ∈ (⊤ : Subgroup G).lowerCentralSeries 1 := by
    intro a b
    have := commutator_mem_commutator (inv_mem (mem_top a)) (inv_mem (mem_top b))
      (H₁ := (⊤ : Subgroup G)) (H₂ := ⊤)
    rw [commutatorElement_def, inv_inv, inv_inv] at this
    exact this
  have central : ∀ z : G, ∀ g : G, Commute (rcomm c z) g := by
    intro z g
    have m : rcomm c z ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
      have := commutator_mem_commutator (inv_mem (mem x y)) (inv_mem (mem_top z))
        (H₂ := (⊤ : Subgroup G))
      rw [commutatorElement_def, inv_inv, inv_inv] at this
      exact this
    have k := commutator_mem_commutator m (mem_top g)
    rw [← lcs_succ', h, mem_bot, commutatorElement_eq_one_iff_commute] at k
    exact k
  have conj : ∀ z : G, z⁻¹ * c * z = c * rcomm c z := by
    intro z; simp only [rcomm]; group
  have key : ∀ (z : G) (m f : ℕ), z⁻¹ * (c ^ m * rcomm c z ^ f) * z =
      c ^ m * rcomm c z ^ (m + f) := by
    intro z m f
    have d := central z
    have a : z⁻¹ * c ^ m * z = (c * rcomm c z) ^ m := by
      rw [← conj z]
      have := conj_pow (i := m) (a := z⁻¹) (b := c)
      rw [inv_inv] at this
      exact this.symm
    have b : z⁻¹ * rcomm c z ^ f * z = rcomm c z ^ f := by
      rw [mul_assoc, ((d z).pow_left f).eq, inv_mul_cancel_left]
    calc z⁻¹ * (c ^ m * rcomm c z ^ f) * z
        = (z⁻¹ * c ^ m * z) * (z⁻¹ * rcomm c z ^ f * z) := by group
      _ = c ^ m * rcomm c z ^ (m + f) := by
        rw [a, b, ((d c).symm).mul_pow, pow_add, mul_assoc]
  constructor
  · induction n with
    | zero => simp [rcomm]
    | succ n ih =>
      have e : rcomm (x ^ (n + 1)) y = (x⁻¹ * rcomm (x ^ n) y * x) * c := by
        simp only [hc, rcomm, pow_succ]; group
      rw [e, ih, key, Finset.sum_range_succ, add_comm n, mul_assoc,
        ((central x c).pow_left _).eq, ← mul_assoc, ← pow_succ, add_comm]
  · induction n with
    | zero => simp [rcomm]
    | succ n ih =>
      have e : rcomm x (y ^ (n + 1)) = c * (y⁻¹ * rcomm x (y ^ n) * y) := by
        simp only [hc, rcomm, pow_succ]; group
      rw [e, ih, key, Finset.sum_range_succ, add_comm n, ← mul_assoc, ← pow_succ']

end Ex15

section Ex15b
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1 Matrix DihedralGroup

/-- x.grp.nilpotent.commutator-calculus.15.solution -/
theorem exercise15 :
    (∀ (G : Type*) [Group G], gamma G 3 = ⊥ → ∀ (x y : G) (n : ℕ), 1 ≤ n →
      rcomm (x ^ n) y = rcomm x y ^ n) ∧
    (gamma (DihedralGroup 8) 4 = ⊥ ∧
      rcomm ((sr 0 : DihedralGroup 8) ^ 2) (r 1) ≠ rcomm (sr 0) (r 1) ^ 2) ∧
    (∀ (G : Type*) [Group G], gamma G 4 = ⊥ → ∀ (x y : G) (n : ℕ), 1 ≤ n →
      rcomm (x ^ n) y = rcomm x y ^ n * rcomm (rcomm x y) x ^ (n * (n - 1) / 2) ∧
      rcomm x (y ^ n) = rcomm x y ^ n * rcomm (rcomm x y) y ^ (n * (n - 1) / 2) ∧
      Commute (rcomm x y ^ n) (rcomm (rcomm x y) y ^ (n * (n - 1) / 2))) ∧
    (∀ f : ℕ → ℤ, (∀ (G : Type) [Group G], gamma G 4 = ⊥ → ∀ (x y : G) (n : ℕ), 1 ≤ n →
      rcomm (x ^ n) y = rcomm x y ^ n * rcomm (rcomm x y) x ^ f n) →
      ∀ n : ℕ, 1 ≤ n → f n = (n * (n - 1) / 2 : ℕ)) := by
  refine ⟨?_, ⟨?_, by decide⟩, ?_, ?_⟩
  · intro G _ h x y n _
    change (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ at h
    have h3 : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := by
      rw [eq_bot_iff, ← h]
      exact (⊤ : Subgroup G).lowerCentralSeries_antitone (by omega : 2 ≤ 3)
    have d : rcomm (rcomm x y) x = 1 := by
      have m : rcomm (rcomm x y) x ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
        have a := commutator_mem_commutator (inv_mem (mem_top x)) (inv_mem (mem_top y))
          (H₁ := (⊤ : Subgroup G)) (H₂ := ⊤)
        have b := commutator_mem_commutator (inv_mem a) (inv_mem (mem_top x))
          (H₂ := (⊤ : Subgroup G))
        rw [commutatorElement_def, commutatorElement_def] at b
        simp only [inv_inv] at b
        have e : rcomm (rcomm x y) x = (x⁻¹ * y⁻¹ * x * y)⁻¹ * x⁻¹ * (x⁻¹ * y⁻¹ * x * y) * x := rfl
        rw [e]
        exact b
      rwa [h, mem_bot] at m
    rw [(formulas h3 x y n).1, d, one_pow, mul_one]
  · have := dbot 3 3 (by omega) le_rfl
    exact this
  · intro G _ h x y n _
    have h3 : (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ := h
    rw [← Finset.sum_range_id]
    refine ⟨(formulas h3 x y n).1, (formulas h3 x y n).2, ?_⟩
    have m : rcomm (rcomm x y) y ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
      have a := commutator_mem_commutator (inv_mem (mem_top x)) (inv_mem (mem_top y))
        (H₁ := (⊤ : Subgroup G)) (H₂ := ⊤)
      have b := commutator_mem_commutator (inv_mem a) (inv_mem (mem_top y))
        (H₂ := (⊤ : Subgroup G))
      rw [commutatorElement_def, commutatorElement_def] at b
      simp only [inv_inv] at b
      have e : rcomm (rcomm x y) y = (x⁻¹ * y⁻¹ * x * y)⁻¹ * y⁻¹ * (x⁻¹ * y⁻¹ * x * y) * y := rfl
      rw [e]
      exact b
    have k := commutator_mem_commutator m (mem_top (rcomm x y))
    rw [← lcs_succ', h3, mem_bot, commutatorElement_eq_one_iff_commute] at k
    exact (k.symm.pow_left _).pow_right _
  · intro f hf n hn
    have h01 : (0 : Fin 4) < 1 := by decide
    have h12 : (1 : Fin 4) < 2 := by decide
    have h23 : (2 : Fin 4) < 3 := by decide
    have h03 : (0 : Fin 4) < 3 := by decide
    have g4 : gamma (Shared.U ℤ 4) 4 = ⊥ := Delete.upper ℤ 4
    set x : Shared.U ℤ 4 := Shared.X h01 1 * Shared.X h23 1 with hx
    set y : Shared.U ℤ 4 := Shared.X h12 1 with hy
    have inv : ∀ (a b : Fin 4) (h : a < b) (t : ℤ), (Shared.X h t)⁻¹ = Shared.X h (-t) :=
      fun a b h t => Subtype.ext (Units.ext rfl)
    have d : (rcomm (rcomm x y) x).val.val = 1 + single 0 3 2 := by
      simp only [rcomm, hx, hy, _root_.mul_inv_rev, inv_inv, inv, Subgroup.coe_mul, Units.val_mul,
        Shared.Xval]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, single, Matrix.one_apply]
    set D := rcomm (rcomm x y) x with hD
    have pw : ∀ m : ℕ, (D ^ m).val.val = 1 + single 0 3 (2 * (m : ℤ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Subgroup.coe_mul, Units.val_mul, ih, d, add_mul, mul_add, mul_add,
          one_mul, one_mul, mul_one, single_mul_single_of_ne _ _ _ _ (by decide : (3 : Fin 4) ≠ 0),
          add_zero, add_assoc, ← single_add]
        push_cast; ring_nf
    have order : ∀ k : ℤ, D ^ k = 1 → k = 0 := by
      intro k hk
      have hn : D ^ k.natAbs = 1 := by
        rcases Int.natAbs_eq k with e | e
        · rw [← zpow_natCast, ← e, hk]
        · rw [← zpow_natCast, show (k.natAbs : ℤ) = -k by omega, _root_.zpow_neg, hk, inv_one]
      have := congrArg (fun g : Shared.U ℤ 4 => g.val.val 0 3) hn
      simp only [pw] at this
      simpa [single] using this
    have a := hf (Shared.U ℤ 4) g4 x y n hn
    have b := (formulas g4 x y n).1
    rw [Finset.sum_range_id] at b
    rw [b, ← hD, ← zpow_natCast D] at a
    have c := mul_left_cancel a
    have e : D ^ (f n - (n * (n - 1) / 2 : ℕ)) = 1 := by
      rw [_root_.zpow_sub, ← c, mul_inv_cancel]
    have := order _ e
    omega

end Ex15b

/-! ### Subgroups given by finite sets -/

section Sub
variable {G : Type*} [Group G] [DecidableEq G]

def IsSub (s : Finset G) : Prop := 1 ∈ s ∧ (∀ a ∈ s, ∀ b ∈ s, a * b ∈ s) ∧ ∀ a ∈ s, a⁻¹ ∈ s

instance (s : Finset G) : Decidable (IsSub s) := by unfold IsSub; infer_instance

def sub (s : Finset G) (h : IsSub s) : Subgroup G where
  carrier := s
  one_mem' := h.1
  mul_mem' ha hb := h.2.1 _ ha _ hb
  inv_mem' ha := h.2.2 _ ha

lemma mem_sub {s : Finset G} {h : IsSub s} {x : G} : x ∈ sub s h ↔ x ∈ s := Iff.rfl

/-- `[A, B] = C` when all commutators lie in `C` and `C` consists of products of two of them. -/
lemma comm_sub {A B C : Finset G} (hA : IsSub A) (hB : IsSub B) (hC : IsSub C)
    (h1 : ∀ a ∈ A, ∀ b ∈ B, ⁅a, b⁆ ∈ C)
    (h2 : ∀ c ∈ C, ∃ a ∈ A, ∃ b ∈ B, ∃ a' ∈ A, ∃ b' ∈ B, c = ⁅a, b⁆ * ⁅a', b'⁆) :
    ⁅sub A hA, sub B hB⁆ = sub C hC := by
  apply le_antisymm
  · rw [commutator_le]
    exact fun a ha b hb => h1 a ha b hb
  · intro c hc
    obtain ⟨a, ha, b, hb, a', ha', b', hb', rfl⟩ := h2 c hc
    exact mul_mem (commutator_mem_commutator (mem_sub.2 ha) (mem_sub.2 hb))
      (commutator_mem_commutator (mem_sub.2 ha') (mem_sub.2 hb'))

end Sub

/-! ### Exercise 16 -/

section Ex16
open Equiv

abbrev S3 := Perm (Fin 3)

def L3 : Fin 6 → Finset S3 :=
  ![{1}, {1, swap 0 1}, {1, swap 0 2}, {1, swap 1 2},
    {1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1}, Finset.univ]

lemma L3sub : ∀ i, IsSub (L3 i) := by decide

def T (i : Fin 6) : Subgroup S3 := sub (L3 i) (L3sub i)

lemma classify3 : ∀ s ∈ (Finset.univ : Finset S3).powerset, IsSub s → ∃ i, s = L3 i := by
  decide +kernel

lemma T_inj : Function.Injective T := by
  intro i j h
  have : L3 i = L3 j := by
    ext x
    exact (SetLike.ext_iff.1 h x)
  revert this
  clear h
  revert i j
  decide

lemma T_surj : Function.Surjective T := by
  intro H
  classical
  set s := Finset.univ.filter (· ∈ H) with hs
  have h : IsSub s := by
    refine ⟨?_, ?_, ?_⟩
    · simp [hs, one_mem]
    · intro a ha b hb
      simp [hs] at ha hb ⊢; exact mul_mem ha hb
    · intro a ha
      simpa [hs] using ha
  obtain ⟨i, hi⟩ := classify3 s (Finset.mem_powerset.2 (Finset.subset_univ _)) h
  refine ⟨i, ?_⟩
  ext x
  change x ∈ L3 i ↔ x ∈ H
  rw [← hi]; simp [hs]

noncomputable def e3 : Fin 6 ≃ Subgroup S3 := Equiv.ofBijective T ⟨T_inj, T_surj⟩

def c3 (i j : Fin 6) : Fin 6 := if i = 0 ∨ j = 0 ∨ (i = j ∧ i ≠ 5) then 0 else 4

lemma table3 (i j : Fin 6) : ⁅T i, T j⁆ = T (c3 i j) := by
  refine comm_sub (L3sub i) (L3sub j) (L3sub (c3 i j)) ?_ ?_
  · revert i j; decide +kernel
  · revert i j; decide +kernel

lemma T0 : T 0 = ⊥ := by
  ext x
  change x ∈ ({1} : Finset S3) ↔ _
  simp

lemma T5 : T 5 = ⊤ := by
  ext x
  change x ∈ (Finset.univ : Finset S3) ↔ _
  simp

lemma T4 : T 4 = alternatingGroup (Fin 3) := by
  ext x
  change x ∈ L3 4 ↔ _
  rw [Perm.mem_alternatingGroup]
  revert x; decide

lemma Tswap (i : Fin 6) (g : S3) (h : L3 i = {1, g}) (hg : g * g = 1) : T i = zpowers g := by
  apply le_antisymm
  · intro x hx
    change x ∈ L3 i at hx
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact one_mem _
    · exact mem_zpowers _
  · rw [zpowers_le]
    change g ∈ L3 i
    rw [h]; simp

/-- Parts (a) and (b) of x.grp.nilpotent.commutator-calculus.16.solution. -/
theorem exercise16ab :
    (∀ H : Subgroup S3, H = ⊥ ∨ H = zpowers (swap 0 1) ∨ H = zpowers (swap 0 2) ∨
      H = zpowers (swap 1 2) ∨ H = alternatingGroup (Fin 3) ∨ H = ⊤) ∧
    Nat.card (Subgroup S3) = 6 ∧
    (∀ H K : Subgroup S3,
      (⁅H, K⁆ = ⊥ ↔ H = ⊥ ∨ K = ⊥ ∨ (H = K ∧ H ≠ ⊤)) ∧
      (¬(H = ⊥ ∨ K = ⊥ ∨ (H = K ∧ H ≠ ⊤)) → ⁅H, K⁆ = alternatingGroup (Fin 3))) ∧
    Nat.card {p : Subgroup S3 × Subgroup S3 // ⁅p.1, p.2⁆ = ⊥} = 15 ∧
    Nat.card {p : Subgroup S3 × Subgroup S3 // ⁅p.1, p.2⁆ = alternatingGroup (Fin 3)} = 21 ∧
    Nat.card {t : Subgroup S3 × Subgroup S3 × Subgroup S3 //
      ⁅⁅t.1, t.2.1⁆, t.2.2⁆ ≠ ⁅t.1, ⁅t.2.1, t.2.2⁆⁆} = 50 ∧
    ((⊤ : Subgroup S3).Normal ∧ (alternatingGroup (Fin 3)).Normal ∧
      ⁅⁅(⊤ : Subgroup S3), (⊤ : Subgroup S3)⁆, alternatingGroup (Fin 3)⁆ = ⊥ ∧
      ⁅(⊤ : Subgroup S3), ⁅(⊤ : Subgroup S3), alternatingGroup (Fin 3)⁆⁆ =
        alternatingGroup (Fin 3)) := by
  have z0 : ∀ i, T i = ⊥ ↔ i = 0 := fun i => by rw [← T0]; exact T_inj.eq_iff
  have z4 : ∀ i, T i = alternatingGroup (Fin 3) ↔ i = 4 := fun i => by
    rw [← T4]; exact T_inj.eq_iff
  have z5 : ∀ i, T i = ⊤ ↔ i = 5 := fun i => by rw [← T5]; exact T_inj.eq_iff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, inferInstance, inferInstance, ?_⟩
  · intro H
    obtain ⟨i, rfl⟩ := T_surj H
    fin_cases i
    · exact Or.inl T0
    · exact Or.inr (Or.inl (Tswap 1 _ rfl (by decide)))
    · exact Or.inr (Or.inr (Or.inl (Tswap 2 _ rfl (by decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Tswap 3 _ rfl (by decide)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl T4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr T5))))
  · rw [← Nat.card_congr e3, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro H K
    obtain ⟨i, rfl⟩ := T_surj H
    obtain ⟨j, rfl⟩ := T_surj K
    rw [table3, z0, z0, z0, z4, T_inj.eq_iff, Ne, z5]
    unfold c3
    constructor
    · split_ifs with h
      · simp [h]
      · simp [h, show (4 : Fin 6) ≠ 0 by decide]
    · intro h
      rw [ite_eq_right h]
  · have e : {p : Fin 6 × Fin 6 // c3 p.1 p.2 = 0} ≃
        {p : Subgroup S3 × Subgroup S3 // ⁅p.1, p.2⁆ = ⊥} :=
      (e3.prodCongr e3).subtypeEquiv (fun p => by
        change _ ↔ ⁅T p.1, T p.2⁆ = ⊥
        rw [table3, z0])
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  · have e : {p : Fin 6 × Fin 6 // c3 p.1 p.2 = 4} ≃
        {p : Subgroup S3 × Subgroup S3 // ⁅p.1, p.2⁆ = alternatingGroup (Fin 3)} :=
      (e3.prodCongr e3).subtypeEquiv (fun p => by
        change _ ↔ ⁅T p.1, T p.2⁆ = _
        rw [table3, z4])
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  · have e : {t : Fin 6 × Fin 6 × Fin 6 // c3 (c3 t.1 t.2.1) t.2.2 ≠ c3 t.1 (c3 t.2.1 t.2.2)} ≃
        {t : Subgroup S3 × Subgroup S3 × Subgroup S3 //
          ⁅⁅t.1, t.2.1⁆, t.2.2⁆ ≠ ⁅t.1, ⁅t.2.1, t.2.2⁆⁆} :=
      (e3.prodCongr (e3.prodCongr e3)).subtypeEquiv (fun p => by
        change _ ↔ ⁅⁅T p.1, T p.2.1⁆, T p.2.2⁆ ≠ ⁅T p.1, ⁅T p.2.1, T p.2.2⁆⁆
        rw [table3, table3, table3, table3, Ne, Ne, T_inj.eq_iff])
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card]; decide +kernel
  · rw [← T5, ← T4, table3, table3, table3, table3, ← T0, T_inj.eq_iff, T_inj.eq_iff]
    decide

/-- Part (c): the inclusion for normal subgroups. -/
theorem three_normal (G : Type*) [Group G] (H K L : Subgroup G) [H.Normal] [K.Normal]
    [L.Normal] : ⁅⁅H, K⁆, L⁆ ≤ ⁅⁅K, L⁆, H⁆ ⊔ ⁅⁅L, H⁆, K⁆ := by
  set N := ⁅⁅K, L⁆, H⁆ ⊔ ⁅⁅L, H⁆, K⁆ with hN
  have hn : N.Normal := by rw [hN]; infer_instance
  set f := QuotientGroup.mk' N with hf
  have bot : ∀ X : Subgroup G, X ≤ N → X.map f = ⊥ := by
    intro X hX
    rw [Subgroup.map_eq_bot_iff, hf, QuotientGroup.ker_mk']
    exact hX
  have h1 : ⁅⁅K.map f, L.map f⁆, H.map f⁆ = ⊥ := by
    rw [← map_commutator, ← map_commutator]; exact bot _ le_sup_left
  have h2 : ⁅⁅L.map f, H.map f⁆, K.map f⁆ = ⊥ := by
    rw [← map_commutator, ← map_commutator]; exact bot _ le_sup_right
  have h3 := commutator_commutator_eq_bot_of_rotate h1 h2
  rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, hf,
    QuotientGroup.ker_mk'] at h3
  exact h3

abbrev S4 := Perm (Fin 4)

def E4 : Finset S4 := {1}
def V4 : Finset S4 := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}
def A4f : Finset S4 := Finset.univ.filter (fun g => Perm.sign g = 1)
def U4 : Finset S4 := Finset.univ

lemma E4s : IsSub E4 := by decide
lemma V4s : IsSub V4 := by decide +kernel
lemma A4s : IsSub A4f := by decide +kernel
lemma U4s : IsSub U4 := ⟨Finset.mem_univ _, fun _ _ _ _ => Finset.mem_univ _,
  fun _ _ => Finset.mem_univ _⟩

def c12 : Finset S4 := Finset.univ.filter (fun g => ∃ h : S4, g = h * swap 0 1 * h⁻¹)
def c22 : Finset S4 := Finset.univ.filter (fun g => ∃ h : S4, g = h * (swap 0 1 * swap 2 3) * h⁻¹)
def c3' : Finset S4 := Finset.univ.filter (fun g => ∃ h : S4, g = h * (swap 0 1 * swap 1 2) * h⁻¹)
def c4 : Finset S4 :=
  Finset.univ.filter (fun g => ∃ h : S4, g = h * (swap 0 1 * swap 1 2 * swap 2 3) * h⁻¹)

lemma gen12 : ∀ g : S4, ∃ a ∈ insert 1 c12, ∃ b ∈ insert 1 c12, ∃ c ∈ insert 1 c12,
    g = a * b * c := by decide +kernel
lemma gen4 : ∀ g : S4, ∃ a ∈ insert 1 c4, ∃ b ∈ insert 1 c4, ∃ c ∈ insert 1 c4,
    g = a * b * c := by decide +kernel
lemma gen3 : ∀ g ∈ A4f, ∃ a ∈ insert 1 c3', ∃ b ∈ insert 1 c3', g = a * b := by decide +kernel
lemma gen22 : ∀ g ∈ V4, g ∈ insert 1 c22 := by decide +kernel
lemma split4 : ∀ g : S4, g = 1 ∨ g ∈ c12 ∨ g ∈ c22 ∨ g ∈ c3' ∨ g ∈ c4 := by decide +kernel
lemma even22 : ∀ g ∈ c22, g ∈ V4 ∧ g ∈ A4f := by decide +kernel
lemma even3 : ∀ g ∈ c3', g ∈ A4f := by decide +kernel
lemma odd12 : ∀ g ∈ c12, g ∉ A4f := by decide +kernel
lemma odd4 : ∀ g ∈ c4, g ∉ A4f := by decide +kernel

lemma normal_S4 (N : Subgroup S4) [hN : N.Normal] :
    N = ⊥ ∨ N = sub V4 V4s ∨ N = sub A4f A4s ∨ N = ⊤ := by
  have all : ∀ r : S4, r ∈ N → ∀ g ∈ insert 1 (Finset.univ.filter
      (fun g => ∃ h : S4, g = h * r * h⁻¹)), g ∈ N := by
    intro r hr g hg
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact one_mem _
    · obtain ⟨_, h, rfl⟩ := Finset.mem_filter.1 hg
      exact hN.conj_mem r hr h
  have rep : ∀ r g : S4, g ∈ Finset.univ.filter (fun g => ∃ h : S4, g = h * r * h⁻¹) →
      g ∈ N → r ∈ N := by
    intro r g hg hN'
    obtain ⟨_, h, rfl⟩ := Finset.mem_filter.1 hg
    have := hN.conj_mem _ hN' h⁻¹
    simpa [mul_assoc] using this
  by_cases h12 : swap 0 1 ∈ N
  · right; right; right
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := gen12 g
    exact mul_mem (mul_mem (all _ h12 a ha) (all _ h12 b hb)) (all _ h12 c hc)
  by_cases h4 : swap 0 1 * swap 1 2 * swap 2 3 ∈ N
  · right; right; right
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := gen4 g
    exact mul_mem (mul_mem (all _ h4 a ha) (all _ h4 b hb)) (all _ h4 c hc)
  have no12 : ∀ g ∈ N, g ∉ c12 := fun g hg h => h12 (rep _ g h hg)
  have no4 : ∀ g ∈ N, g ∉ c4 := fun g hg h => h4 (rep _ g h hg)
  by_cases h3 : swap 0 1 * swap 1 2 ∈ N
  · right; right; left
    apply le_antisymm
    · intro g hg
      change g ∈ A4f
      rcases split4 g with rfl | h | h | h | h
      · exact A4s.1
      · exact absurd h (no12 g hg)
      · exact (even22 g h).2
      · exact even3 g h
      · exact absurd h (no4 g hg)
    · intro g hg
      obtain ⟨a, ha, b, hb, rfl⟩ := gen3 g hg
      exact mul_mem (all _ h3 a ha) (all _ h3 b hb)
  have no3 : ∀ g ∈ N, g ∉ c3' := fun g hg h => h3 (rep _ g h hg)
  by_cases h22 : swap 0 1 * swap 2 3 ∈ N
  · right; left
    apply le_antisymm
    · intro g hg
      change g ∈ V4
      rcases split4 g with rfl | h | h | h | h
      · exact V4s.1
      · exact absurd h (no12 g hg)
      · exact (even22 g h).1
      · exact absurd h (no3 g hg)
      · exact absurd h (no4 g hg)
    · intro g hg
      exact all _ h22 g (gen22 g hg)
  · left
    rw [eq_bot_iff]
    intro g hg
    rcases split4 g with rfl | h | h | h | h
    · exact one_mem _
    · exact absurd h (no12 g hg)
    · exact absurd (rep _ g h hg) h22
    · exact absurd h (no3 g hg)
    · exact absurd h (no4 g hg)

abbrev V := sub V4 V4s
abbrev A := sub A4f A4s

/-- x.grp.nilpotent.commutator-calculus.16.solution, part (c) on `S₄`. -/
theorem exercise16c :
    (∀ N : Subgroup S4, N.Normal → N = ⊥ ∨ N = V ∨ N = A ∨ N = ⊤) ∧
    A = alternatingGroup (Fin 4) ∧
    ⁅(⊤ : Subgroup S4), (⊤ : Subgroup S4)⁆ = A ∧ ⁅(⊤ : Subgroup S4), A⁆ = A ∧ ⁅(⊤ : Subgroup S4), V⁆ = V ∧
    ⁅A, A⁆ = V ∧ ⁅A, V⁆ = V ∧ ⁅V, V⁆ = ⊥ ∧
    ⁅⁅(⊤ : Subgroup S4), (⊤ : Subgroup S4)⁆, A⁆ = V ∧ ⁅⁅(⊤ : Subgroup S4), A⁆, (⊤ : Subgroup S4)⁆ = A ∧
    ⁅⁅A, (⊤ : Subgroup S4)⁆, (⊤ : Subgroup S4)⁆ = A ∧ V < A ∧ ⁅(⊤ : Subgroup S4), ⁅(⊤ : Subgroup S4), A⁆⁆ = A := by
  have top : (⊤ : Subgroup S4) = sub U4 U4s := by
    ext x
    exact ⟨fun _ => Finset.mem_univ x, fun _ => mem_top x⟩
  have bot : (⊥ : Subgroup S4) = sub E4 E4s := by
    ext x
    change _ ↔ x ∈ ({1} : Finset S4)
    simp
  have SS : ⁅(⊤ : Subgroup S4), (⊤ : Subgroup S4)⁆ = A := by
    rw [top]; exact comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have SA : ⁅(⊤ : Subgroup S4), A⁆ = A := by
    rw [top]; exact comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have SV : ⁅(⊤ : Subgroup S4), V⁆ = V := by
    rw [top]; exact comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have AA : ⁅A, A⁆ = V := comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have AV : ⁅A, V⁆ = V := comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have VV : ⁅V, V⁆ = ⊥ := by
    rw [bot]; exact comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have AS : ⁅A, (⊤ : Subgroup S4)⁆ = A := by rw [commutator_comm, SA]
  refine ⟨fun N _ => normal_S4 N, ?_, SS, SA, SV, AA, AV, VV, by rw [SS, AA],
    by rw [SA, AS], by rw [AS, AS], ?_, by rw [SA, SA]⟩
  · ext x
    rw [Perm.mem_alternatingGroup]
    exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  · have incl : ∀ g ∈ V4, g ∈ A4f := by decide +kernel
    have strict : ∃ g ∈ A4f, g ∉ V4 := by decide +kernel
    obtain ⟨g, hg, hn⟩ := strict
    exact lt_of_le_of_ne (fun x hx => incl x hx) (fun e => hn (e.symm ▸ (hg : g ∈ A) : g ∈ V))

def Hd : Finset S4 := {1, swap 1 2}
def Kd : Finset S4 := {1, swap 0 1}
def Ld : Finset S4 := {1, swap 0 3 * swap 1 2}
def Md : Finset S4 := {1, swap 0 1 * swap 2 3}
def Cd : Finset S4 := {1, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1}

lemma Hds : IsSub Hd := by decide +kernel
lemma Kds : IsSub Kd := by decide +kernel
lemma Lds : IsSub Ld := by decide +kernel
lemma Mds : IsSub Md := by decide +kernel
lemma Cds : IsSub Cd := by decide +kernel

/-- x.grp.nilpotent.commutator-calculus.16.solution, part (d). -/
theorem exercise16d : ∃ H K L : Subgroup S4,
    H = sub Hd Hds ∧ K = sub Kd Kds ∧ L = sub Ld Lds ∧
    ⁅⁅H, K⁆, L⁆ = V ∧ ⁅⁅K, L⁆, H⁆ = L ∧ ⁅⁅L, H⁆, K⁆ = ⊥ ∧
    Nat.card (⁅⁅K, L⁆, H⁆ ⊔ ⁅⁅L, H⁆, K⁆ : Subgroup S4) = 2 ∧
    ¬ ⁅⁅H, K⁆, L⁆ ≤ ⁅⁅K, L⁆, H⁆ ⊔ ⁅⁅L, H⁆, K⁆ := by
  have bot : (⊥ : Subgroup S4) = sub E4 E4s := by
    ext x
    change _ ↔ x ∈ ({1} : Finset S4)
    simp
  have HK : ⁅sub Hd Hds, sub Kd Kds⁆ = sub Cd Cds :=
    comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have CL : ⁅sub Cd Cds, sub Ld Lds⁆ = V :=
    comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have KL : ⁅sub Kd Kds, sub Ld Lds⁆ = sub Md Mds :=
    comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have MH : ⁅sub Md Mds, sub Hd Hds⁆ = sub Ld Lds :=
    comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have LH : ⁅sub Ld Lds, sub Hd Hds⁆ = ⊥ := by
    rw [bot]; exact comm_sub _ _ _ (by decide +kernel) (by decide +kernel)
  have card : Nat.card (sub Ld Lds) = 2 := by
    change Nat.card {x // x ∈ Ld} = 2
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; decide +kernel
  have nle : ¬ V ≤ sub Ld Lds := by
    intro h
    have w : ∃ g ∈ V4, g ∉ Ld := by decide +kernel
    obtain ⟨g, hg, hn⟩ := w
    exact hn (h (hg : g ∈ V))
  refine ⟨_, _, _, rfl, rfl, rfl, by rw [HK, CL], by rw [KL, MH],
    by rw [LH, commutator_bot_left], ?_, ?_⟩
  · rw [KL, MH, LH, commutator_bot_left, sup_bot_eq, card]
  · rw [KL, MH, LH, commutator_bot_left, sup_bot_eq, HK, CL]
    exact nle

end Ex16

/-! ### Exercise 17 -/

section Ex17
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1 Matrix

lemma X_derived (R : Type*) [CommRing R] (n k : ℕ) : ∀ (a b : Fin n) (h : a < b),
    b.val = a.val + 2 ^ k → Shared.X h (1 : R) ∈ Subgroup.derivedSeries (Shared.U R n) k := by
  induction k with
  | zero => intro a b h _; exact mem_top _
  | succ k ih =>
    intro a b h e
    have p : 0 < 2 ^ k := by positivity
    have e2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    let c : Fin n := ⟨a.val + 2 ^ k, by omega⟩
    have l : a < c := by change a.val < a.val + 2 ^ k; omega
    have r : c < b := by change a.val + 2 ^ k < b.val; omega
    have x := ih a c l rfl
    have y := ih c b r (by change b.val = a.val + 2 ^ k + 2 ^ k; omega)
    have f := commutator_mem_commutator ((Subgroup.derivedSeries _ k).inv_mem x)
      ((Subgroup.derivedSeries _ k).inv_mem y)
    rw [Shared.Xcomm, mul_one] at f
    rw [Subgroup.derivedSeries_succ]
    exact f

lemma U_exact (R : Type*) [CommRing R] [Nontrivial R] (c : ℕ) (hc : 1 ≤ c) :
    Group.IsNilpotent (Shared.U R (c + 1)) ∧ Group.nilpotencyClass (Shared.U R (c + 1)) = c ∧
    Subgroup.derivedSeries (Shared.U R (c + 1)) (Nat.log 2 c + 1) = ⊥ ∧
    Subgroup.derivedSeries (Shared.U R (c + 1)) (Nat.log 2 c) ≠ ⊥ := by
  obtain ⟨nil, cl⟩ := Delete.byDeletion R (c + 1) (by omega)
  have cl' : Group.nilpotencyClass (Shared.U R (c + 1)) = c := by omega
  refine ⟨nil, cl', ?_, ?_⟩
  · exact Arche.Lessons.Nilpotent.DerivedLengthBound.derivedSeries_eq_bot cl'.le
      (Nat.lt_pow_succ_log_self one_lt_two c)
  · intro e
    have le : 2 ^ Nat.log 2 c ≤ c := Nat.pow_log_le_self 2 (by omega)
    have p : 0 < 2 ^ Nat.log 2 c := by positivity
    let a : Fin (c + 1) := ⟨0, by omega⟩
    let b : Fin (c + 1) := ⟨2 ^ Nat.log 2 c, by omega⟩
    have h : a < b := by change 0 < 2 ^ Nat.log 2 c; omega
    have m := X_derived R (c + 1) (Nat.log 2 c) a b h (by change _ = 0 + _; rw [zero_add])
    rw [e, mem_bot] at m
    have f := congrArg (fun z : Shared.U R (c + 1) => z.val.val a b) m
    change (1 + single a b (1 : R) : Matrix (Fin (c+1)) (Fin (c+1)) R) a b =
      (1 : Matrix (Fin (c+1)) (Fin (c+1)) R) a b at f
    simp at f

noncomputable def U_equiv (R : Type*) [CommRing R] (n : ℕ) :
    Shared.U R n ≃ ({p : Fin n × Fin n // p.1 < p.2} → R) := by
  let M : ({p : Fin n × Fin n // p.1 < p.2} → R) → Matrix (Fin n) (Fin n) R := fun f i j =>
    if h : i < j then f ⟨(i, j), h⟩ else if i = j then 1 else 0
  have low : ∀ f, ∀ i j : Fin n, j < i → M f i j = 0 := by
    intro f i j h
    simp only [M, dite_eq_right (asymm h), ite_eq_right h.ne']
  have diag : ∀ f, ∀ i, M f i i = 1 := by
    intro f i
    simp [M]
  have det : ∀ f, IsUnit (M f).det := by
    intro f
    rw [det_of_isUpperTriangular (fun i j h => low f i j h)]
    simp [diag]
  refine
    { toFun := fun g p => g.val.val p.1.1 p.1.2
      invFun := fun f => ⟨nonsingInvUnit (M f) (det f), low f, diag f⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro g
    apply Subtype.ext
    apply Units.ext
    ext i j
    change M (fun p => g.val.val p.1.1 p.1.2) i j = g.val.val i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [M, h]
    · exact (diag (fun p => g.val.val p.1.1 p.1.2) i).trans (g.2.2 i).symm
    · exact (low (fun p => g.val.val p.1.1 p.1.2) i j h).trans (g.2.1 i j h).symm
  · intro f
    funext p
    change M f p.1.1 p.1.2 = f p
    simp [M, p.2]

/-- x.grp.nilpotent.commutator-calculus.17.solution -/
theorem exercise17 :
    (∀ (R : Type*) [CommRing R] [Finite R] [Nontrivial R] (c : ℕ), 1 ≤ c →
      Finite (Shared.U R (c + 1)) ∧ Group.IsNilpotent (Shared.U R (c + 1)) ∧
      Group.nilpotencyClass (Shared.U R (c + 1)) = c ∧
      Subgroup.derivedSeries (Shared.U R (c + 1)) (Nat.log 2 c + 1) = ⊥ ∧
      Subgroup.derivedSeries (Shared.U R (c + 1)) (Nat.log 2 c) ≠ ⊥) ∧
    (∀ c : ℕ, 2 ≤ c → Finite (DihedralGroup (2 ^ c)) ∧
      Group.IsNilpotent (DihedralGroup (2 ^ c)) ∧
      Group.nilpotencyClass (DihedralGroup (2 ^ c)) = c ∧
      Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 2 = ⊥ ∧
      Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1 ≠ ⊥) ∧
    Nat.card (Shared.U (ZMod 2) 5) = 2 ^ 10 ∧ Nat.card (DihedralGroup 16) = 32 := by
  refine ⟨?_, ?_, ?_, DihedralGroup.nat_card⟩
  · intro R _ _ _ c hc
    exact ⟨inferInstance, U_exact R c hc⟩
  · intro c hc
    have : NeZero (2 ^ c) := ⟨by positivity⟩
    obtain ⟨nil, cl⟩ := dclass c hc
    have d1 : Subgroup.derivedSeries (DihedralGroup (2 ^ c)) 1 =
        zpowers (DihedralGroup.r 2) := by
      rw [Subgroup.derivedSeries_one]
      have := dlcs (2 ^ c) 1 le_rfl
      rwa [pow_one] at this
    refine ⟨inferInstance, nil, cl, ?_, ?_⟩
    · rw [Subgroup.derivedSeries_succ, d1, eq_bot_iff, commutator_le]
      intro a ha b hb
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 ha
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hb
      rw [mem_bot, commutatorElement_eq_one_iff_commute]
      exact Commute.zpow_zpow_self _ _ _
    · rw [Subgroup.derivedSeries_one]
      intro e
      have k := dcard c 1 le_rfl (by omega)
      change Nat.card (commutator (DihedralGroup (2 ^ c))) = _ at k
      rw [e, Subgroup.card_bot] at k
      have : 2 ^ 1 ≤ 2 ^ (c - 1) := Nat.pow_le_pow_right two_pos (by omega)
      omega
  · rw [Nat.card_congr (U_equiv (ZMod 2) 5), Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card]
    rfl

end Ex17

/-! ### Exercise 18 -/

/-- x.grp.nilpotent.commutator-calculus.18.solution -/
theorem exercise18 (G : Type*) [Group G] (n : ℕ) (hn : 1 ≤ n) (C : ℕ → Subgroup G)
    (h0 : C 0 = ⊤) (hbot : C n = ⊥) (anti : ∀ i < n, C (i + 1) ≤ C i)
    (nor : ∀ i ≤ n, (C i).Normal) (A : Subgroup (MulAut G))
    (stab : ∀ α ∈ A, ∀ i < n, ∀ g ∈ C i, g⁻¹ * α g ∈ C (i + 1)) :
    Group.IsNilpotent A ∧ Group.nilpotencyClass A ≤ n - 1 := by
  let H : ℕ → Subgroup G := fun i => if i ≤ n then C i else ⊥
  have Hn : ∀ i, (H i).Normal := by
    intro i
    by_cases h : i ≤ n
    · simp only [H, ite_eq_left h]; exact nor i h
    · simp only [H, ite_eq_right h]; infer_instance
  have stabH : ∀ α ∈ A, ∀ i, ∀ g ∈ H i, g⁻¹ * α g ∈ H (i + 1) := by
    intro α hα i g hg
    by_cases h : i < n
    · simp only [H, ite_eq_left (show i ≤ n by omega)] at hg
      simp only [H, ite_eq_left (show i + 1 ≤ n by omega)]
      exact stab α hα i h g hg
    · have g1 : g = 1 := by
        by_cases h' : i ≤ n
        · have : i = n := by omega
          simp only [H, ite_eq_left h'] at hg
          rw [this, hbot, mem_bot] at hg; exact hg
        · simpa only [H, ite_eq_right h', mem_bot] using hg
      subst g1; simp
  have Hanti : ∀ i, H (i + 1) ≤ H i := by
    intro i g hg
    by_cases h : i < n
    · simp only [H, ite_eq_left (show i + 1 ≤ n by omega)] at hg
      simp only [H, ite_eq_left (show i ≤ n by omega)]
      exact anti i h hg
    · simp only [H, ite_eq_right (show ¬ i + 1 ≤ n by omega), mem_bot] at hg
      rw [hg]; exact one_mem _
  have inv_ : ∀ α ∈ A, ∀ i, ∀ g ∈ H i, α g ∈ H i := by
    intro α hα i g hg
    have := mul_mem hg (Hanti i (stabH α hα i g hg))
    rwa [mul_inv_cancel_left] at this
  let φ : A →* MulAut G := A.subtype
  let K : ℕ → Subgroup (G ⋊[φ] A) := fun i => (H i).map SemidirectProduct.inl
  have Kn : ∀ i, (K i).Normal := by
    intro i
    constructor
    rintro _ ⟨g, hg, rfl⟩ γ
    rw [← SemidirectProduct.inl_left_mul_inr_right γ]
    have c : SemidirectProduct.inr γ.right * SemidirectProduct.inl g *
        (SemidirectProduct.inr γ.right : G ⋊[φ] A)⁻¹ = SemidirectProduct.inl (φ γ.right g) := by
      rw [SemidirectProduct.inl_aut, map_inv]
    refine ⟨γ.left * φ γ.right g * γ.left⁻¹, (Hn i).conj_mem _ (inv_ _ γ.right.2 i g hg) _, ?_⟩
    rw [map_mul, map_mul, map_inv, ← c]
    group
  let B : ℕ → Subgroup (G ⋊[φ] A) :=
    fun m => ((⊤ : Subgroup A).lowerCentralSeries m).map SemidirectProduct.inr
  have base : ∀ i, ⁅K i, B 0⁆ ≤ K (i + 1) := by
    intro i
    rw [commutator_le]
    rintro _ ⟨g, hg, rfl⟩ _ ⟨α, _, rfl⟩
    refine ⟨g * (φ α) g⁻¹, ?_, ?_⟩
    · have := stabH α.1 α.2 i g⁻¹ (inv_mem hg)
      rwa [inv_inv] at this
    · rw [commutatorElement_def, map_mul, SemidirectProduct.inl_aut]
      simp only [map_inv]
      group
  have claim : ∀ m i, ⁅K i, B m⁆ ≤ K (i + m + 1) := by
    intro m
    induction m with
    | zero => exact base
    | succ m ih =>
      intro i
      have := Kn (i + m + 1 + 1)
      have eB : B (m + 1) = ⁅B m, B 0⁆ := by
        simp only [B, lcs_succ', map_commutator, Subgroup.lowerCentralSeries_zero]
      set N := K (i + m + 1 + 1) with hN
      set f := QuotientGroup.mk' N with hf
      have bot : ∀ X : Subgroup (G ⋊[φ] A), X ≤ N → X.map f = ⊥ := by
        intro X hX
        rw [Subgroup.map_eq_bot_iff, hf, QuotientGroup.ker_mk']
        exact hX
      have h1 : ⁅⁅(B 0).map f, (K i).map f⁆, (B m).map f⁆ = ⊥ := by
        rw [← map_commutator, ← map_commutator]
        apply bot
        have a : ⁅B 0, K i⁆ ≤ K (i + 1) := by rw [commutator_comm]; exact base i
        have b := ih (i + 1)
        rw [show i + 1 + m + 1 = i + m + 1 + 1 by omega] at b
        exact (commutator_mono a le_rfl).trans b
      have h2 : ⁅⁅(K i).map f, (B m).map f⁆, (B 0).map f⁆ = ⊥ := by
        rw [← map_commutator, ← map_commutator]
        apply bot
        exact (commutator_mono (ih i) le_rfl).trans (base (i + m + 1))
      have h3 := commutator_commutator_eq_bot_of_rotate h1 h2
      rw [← map_commutator, ← map_commutator, Subgroup.map_eq_bot_iff, hf,
        QuotientGroup.ker_mk', ← eB, commutator_comm] at h3
      exact h3
  have fin : (⊤ : Subgroup A).lowerCentralSeries (n - 1) = ⊥ := by
    rw [eq_bot_iff]
    intro α hα
    rw [mem_bot]
    apply Subtype.ext
    apply MulEquiv.ext
    intro g
    have c := claim (n - 1) 0
    have z : K (0 + (n - 1) + 1) = ⊥ := by
      simp only [K, H, show 0 + (n - 1) + 1 = n by omega, ite_eq_left le_rfl, hbot, Subgroup.map_bot]
    rw [z] at c
    have m := c (commutator_mem_commutator
      (show SemidirectProduct.inl g ∈ K 0 from
        ⟨g, by simp [H, h0], rfl⟩)
      (show SemidirectProduct.inr α ∈ B (n - 1) from ⟨α, hα, rfl⟩))
    rw [mem_bot, commutatorElement_eq_one_iff_commute] at m
    have k : SemidirectProduct.inl (φ α g) = (SemidirectProduct.inl g : G ⋊[φ] A) := by
      rw [SemidirectProduct.inl_aut, map_inv, ← m.eq, mul_inv_cancel_right]
    exact SemidirectProduct.inl_injective k
  have nil : Group.IsNilpotent A := Subgroup.nilpotent_iff_lowerCentralSeries.2 ⟨_, fin⟩
  exact ⟨nil, lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.1 fin⟩

/-! ### Finite characterisation, exercise 1 -/

section FC
open Equiv DihedralGroup

lemma not_nil {G : Type*} [Group G] (S : Set G) (ne : S.Nonempty) (h1 : (1 : G) ∉ S)
    (h : ∀ a ∈ S, ∃ b ∈ S, ∃ g : G, ⁅b, g⁆ = a) : ¬ Group.IsNilpotent G := by
  intro nil
  obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 nil
  have all : ∀ k, ∀ a ∈ S, a ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
    intro k
    induction k with
    | zero => intro a _; exact mem_top _
    | succ k ih =>
      intro a ha
      obtain ⟨b, hb, g, rfl⟩ := h a ha
      exact commutator_mem_commutator (ih b hb) (mem_top g)
  obtain ⟨a, ha⟩ := ne
  have := all m a ha
  rw [hm, mem_bot] at this
  exact h1 (this ▸ ha)

lemma not_nil' {G : Type*} [Group G] [DecidableEq G] (S : Finset G) (ne : S.Nonempty)
    (h1 : (1 : G) ∉ S) (h : ∀ a ∈ S, ∃ b ∈ S, ∃ g : G, ⁅b, g⁆ = a) : ¬ Group.IsNilpotent G :=
  not_nil (S : Set G) ne h1 h

/-- The group of maps `x ↦ αx + β` of `ℤ/5` with `α ≠ 0`. -/
def F20 : Subgroup (Perm (ZMod 5)) where
  carrier := {f | ∃ a b : ZMod 5, a ≠ 0 ∧ ∀ x, f x = a * x + b}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact ⟨a * c, a * d + b, mul_ne_zero ha hc, fun x => by
      rw [Perm.mul_apply, hf, hg]; ring⟩
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, fun x => ?_⟩
    apply f.injective
    change f (f.symm x) = f _
    rw [f.apply_symm_apply, hf, mul_add, mul_neg, mul_inv_cancel_left₀ ha,
      mul_inv_cancel_left₀ ha, neg_add_cancel_right]

lemma F20_card : Nat.card F20 = 20 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let f : (ZMod 5)ˣ × ZMod 5 → F20 := fun p =>
    ⟨(Units.mulLeft p.1).trans (Equiv.addRight p.2), p.1, p.2, p.1.ne_zero, fun x => rfl⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      have e : ∀ x : ZMod 5, (a : ZMod 5) * x + b = c * x + d := fun x =>
        congrArg (fun z : F20 => (z : Perm (ZMod 5)) x) h
      have hb : b = d := by simpa using e 0
      have ha : (a : ZMod 5) = c := by
        have := e 1
        rw [hb] at this
        simpa using this
      rw [Units.ext ha, hb]
    · rintro ⟨g, a, b, ha, hg⟩
      refine ⟨(Units.mk0 a ha, b), Subtype.ext (Equiv.ext fun x => ?_)⟩
      exact (hg x).symm
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod, Nat.card_eq_fintype_card,
    ZMod.card_units, Nat.card_zmod]

lemma F20_not : ¬ Group.IsNilpotent F20 := by
  have two : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let t : ZMod 5 → F20 := fun b => ⟨Equiv.addRight b, 1, b, one_ne_zero, fun x => by simp⟩
  let m : F20 := ⟨Units.mulLeft (Units.mk0 (2 : ZMod 5) two), 2, 0, two,
    fun x => by simp⟩
  have key : ∀ b : ZMod 5, ⁅t (-b), m⁆ = t b := by
    intro b
    have h : t (-b) * m = t b * (m * t (-b)) := by
      apply Subtype.ext
      apply Equiv.ext
      intro x
      change 2 * x + -b = (2 * (x + -b)) + b
      ring
    rw [commutatorElement_def, h]
    group
  apply not_nil (S := {g | ∃ b : ZMod 5, b ≠ 0 ∧ g = t b})
  · exact ⟨t 1, 1, one_ne_zero, rfl⟩
  · rintro ⟨b, hb, e⟩
    have := congrArg (fun z : F20 => (z : Perm (ZMod 5)) 0) e
    exact hb (by simpa [t] using this.symm)
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨t (-b), ⟨-b, neg_ne_zero.2 hb, rfl⟩, m, key b⟩

lemma D_not (n : ℕ) [NeZero n] (S : Finset (ZMod n)) (ne : S.Nonempty) (h0 : (0 : ZMod n) ∉ S)
    (h : ∀ a ∈ S, ∃ b ∈ S, b * 2 = a) : ¬ Group.IsNilpotent (DihedralGroup n) := by
  apply not_nil (S := (fun a => (r a : DihedralGroup n)) '' (S : Set (ZMod n)))
  · exact Set.Nonempty.image _ ne
  · rintro ⟨a, ha, e⟩
    rw [DihedralGroup.one_def] at e
    exact h0 (r.inj e ▸ ha)
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, e⟩ := h a ha
    exact ⟨r b, ⟨b, hb, rfl⟩, sr 0, by rw [rs, e]⟩

lemma Q_not (n : ℕ) [NeZero n] (S : Finset (ZMod (2 * n))) (ne : S.Nonempty)
    (h0 : (0 : ZMod (2 * n)) ∉ S) (h : ∀ a ∈ S, ∃ b ∈ S, b * 2 = a) :
    ¬ Group.IsNilpotent (QuaternionGroup n) := by
  apply not_nil (S := (fun a => (QuaternionGroup.a a : QuaternionGroup n)) ''
    (S : Set (ZMod (2 * n))))
  · exact Set.Nonempty.image _ ne
  · rintro ⟨a, ha, e⟩
    rw [QuaternionGroup.one_def] at e
    exact h0 (QuaternionGroup.a.inj e ▸ ha)
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, e⟩ := h a ha
    refine ⟨QuaternionGroup.a b, ⟨b, hb, rfl⟩, QuaternionGroup.xa 0, ?_⟩
    have k : QuaternionGroup.a b * QuaternionGroup.xa (n := n) 0 =
        QuaternionGroup.a a * (QuaternionGroup.xa 0 * QuaternionGroup.a b) := by
      simp only [QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a,
        ← e]
      congr 1; ring
    rw [commutatorElement_def, k]
    group

lemma A4_not : ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) := by
  apply not_nil' (S := (Finset.univ : Finset (alternatingGroup (Fin 4))).filter
    (fun g => g ≠ 1 ∧ g * g = 1))
  · decide +kernel
  · simp
  · decide +kernel

/-- Generators of `Dic_n` with the relations of the presentation. -/
lemma dic (n : ℕ) [NeZero n] (a0 : ZMod (2 * n)) :
    let a : QuaternionGroup n := QuaternionGroup.a a0
    let b : QuaternionGroup n := QuaternionGroup.xa 0
    b * a * b⁻¹ = a⁻¹ := by
  intro a b
  rw [mul_inv_eq_iff_eq_mul]
  have : a⁻¹ = QuaternionGroup.a (-a0) := rfl
  rw [this]
  simp only [a, b, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a]
  congr 1; ring

lemma gen_dic3 : ∀ h : QuaternionGroup 3, ∃ m < 2 * 3, ∃ j < 4,
    h = QuaternionGroup.a 2 ^ m * QuaternionGroup.xa 0 ^ j := by decide +kernel

lemma gen_dic5 : ∀ h : QuaternionGroup 5, ∃ m < 2 * 5, ∃ j < 4,
    h = QuaternionGroup.a 2 ^ m * QuaternionGroup.xa 0 ^ j := by decide +kernel

/-- x.grp.nilpotent.finite-characterisation.01.solution -/
theorem finite_characterisation_01 :
    -- order 12
    (Group.IsNilpotent (Multiplicative (ZMod 12)) ∧
      Nonempty (Multiplicative (ZMod 12) ≃*
        Multiplicative (ZMod 4) × Multiplicative (ZMod 3))) ∧
    (Group.IsNilpotent (Multiplicative (ZMod 2) × Multiplicative (ZMod 6)) ∧
      Nonempty (Multiplicative (ZMod 2) × Multiplicative (ZMod 6) ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3))) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      ¬ Group.IsNilpotent (alternatingGroup (Fin 4))) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧ ¬ Group.IsNilpotent (DihedralGroup 6)) ∧
    ((∃ a b : QuaternionGroup 3, orderOf a = 3 ∧ orderOf b = 4 ∧ b * a * b⁻¹ = a⁻¹ ∧
        closure {a, b} = ⊤) ∧
      Nat.card (QuaternionGroup 3) = 12 ∧ ¬ Group.IsNilpotent (QuaternionGroup 3)) ∧
    -- order 20
    (Group.IsNilpotent (Multiplicative (ZMod 20)) ∧
      Nonempty (Multiplicative (ZMod 20) ≃*
        Multiplicative (ZMod 4) × Multiplicative (ZMod 5))) ∧
    (Group.IsNilpotent (Multiplicative (ZMod 2) × Multiplicative (ZMod 10)) ∧
      Nonempty (Multiplicative (ZMod 2) × Multiplicative (ZMod 10) ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 5))) ∧
    (Nat.card (DihedralGroup 10) = 20 ∧ ¬ Group.IsNilpotent (DihedralGroup 10)) ∧
    ((∃ a b : QuaternionGroup 5, orderOf a = 5 ∧ orderOf b = 4 ∧ b * a * b⁻¹ = a⁻¹ ∧
        closure {a, b} = ⊤) ∧
      Nat.card (QuaternionGroup 5) = 20 ∧ ¬ Group.IsNilpotent (QuaternionGroup 5)) ∧
    (Nat.card F20 = 20 ∧ ¬ Group.IsNilpotent F20) := by
  have prod : ∀ m n : ℕ, Nat.Coprime m n → Nonempty (Multiplicative (ZMod (m * n)) ≃*
      Multiplicative (ZMod m) × Multiplicative (ZMod n)) := fun m n h =>
    ⟨((ZMod.chineseRemainder h).toAddEquiv.toMultiplicative).trans (MulEquiv.prodMultiplicative _ _)⟩
  have two : ∀ m : ℕ, Nat.Coprime 2 m → Nonempty
      (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * m)) ≃*
        (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod m)) := by
    intro m h
    obtain ⟨e⟩ := prod 2 m h
    exact ⟨((MulEquiv.refl _).prodCongr e).trans MulEquiv.prodAssoc.symm⟩
  have q : ∀ k : ℕ, k = 3 ∨ k = 5 → ∀ [NeZero k], ∃ a b : QuaternionGroup k,
      orderOf a = k ∧ orderOf b = 4 ∧ b * a * b⁻¹ = a⁻¹ ∧ closure {a, b} = ⊤ := by
    intro k hk _
    refine ⟨QuaternionGroup.a 2, QuaternionGroup.xa 0, ?_, QuaternionGroup.orderOf_xa 0,
      dic k 2, ?_⟩
    · rcases hk with rfl | rfl
      · exact orderOf_eq_prime (by decide) (by decide)
      · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
        exact orderOf_eq_prime (by decide) (by decide)
    · rw [eq_top_iff]
      intro g _
      set C := closure ({QuaternionGroup.a 2, QuaternionGroup.xa 0} :
        Set (QuaternionGroup k)) with hC
      have ha : QuaternionGroup.a 2 ∈ C := subset_closure (Or.inl rfl)
      have hb : QuaternionGroup.xa 0 ∈ C := subset_closure (Or.inr rfl)
      have gen : ∀ h : QuaternionGroup k, ∃ m < 2 * k, ∃ j < 4,
          h = QuaternionGroup.a 2 ^ m * QuaternionGroup.xa 0 ^ j := by
        rcases hk with rfl | rfl
        · exact gen_dic3
        · exact gen_dic5
      obtain ⟨m, _, j, _, h⟩ := gen g
      rw [h]; exact mul_mem (pow_mem ha _) (pow_mem hb _)
  have qc : ∀ k : ℕ, ∀ [NeZero k], Nat.card (QuaternionGroup k) = 4 * k := fun k _ => by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨⟨inferInstance, prod 4 3 (by decide)⟩, ⟨inferInstance, two 3 (by decide)⟩,
    ⟨?_, A4_not⟩, ⟨DihedralGroup.nat_card, ?_⟩, ⟨q 3 (Or.inl rfl), qc 3, ?_⟩,
    ⟨inferInstance, prod 4 5 (by decide)⟩, ⟨inferInstance, two 5 (by decide)⟩,
    ⟨DihedralGroup.nat_card, ?_⟩, ⟨q 5 (Or.inr rfl), qc 5, ?_⟩, F20_card, F20_not⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · exact D_not 6 {2, 4} (by decide) (by decide) (by decide)
  · exact Q_not 3 {2, 4} (by decide) (by decide) (by decide)
  · exact D_not 10 {2, 4, 6, 8} (by decide) (by decide) (by decide)
  · exact Q_not 5 {2, 4, 6, 8} (by decide) (by decide) (by decide)

end FC

/-! ### One statement for each exercise with several parts -/

section All
open Arche.Lessons.Astra.NilpotentPGroupsNilpotent1 Matrix Equiv DihedralGroup

/-- x.grp.nilpotent.commutator-calculus.12.solution -/
theorem ex12 :
    (∀ (k : ℕ) (hk : 2 ≤ k),
    (gamma (DihedralGroup (2 ^ k)) 2).index = 4 ∧
    (∀ i, 2 ≤ i → i ≤ k →
      (gamma (DihedralGroup (2 ^ k)) (i + 1)).relIndex (gamma (DihedralGroup (2 ^ k)) i) = 2) ∧
    (∀ i, k < i → gamma (DihedralGroup (2 ^ k)) i = ⊥) ∧
    (∀ i, 2 ≤ i → i ≤ k →
      (List.replicate (i - 1) (sr 0 : DihedralGroup (2 ^ k))).foldl rcomm (r 1) =
        r ((-2) ^ (i - 1)) ∧
      zpowers (r ((-2) ^ (i - 1)) : DihedralGroup (2 ^ k)) = gamma (DihedralGroup (2 ^ k)) i) ∧
    (∀ (l : List (DihedralGroup (2 ^ k))) (x y : DihedralGroup (2 ^ k)),
      (∀ z ∈ l, z = r 1 ∨ z = sr 0) → (x = r 1 ∨ x = sr 0) → (y = r 1 ∨ y = sr 0) →
      l.foldl rcomm (rcomm x y) = 1 ∨ l.foldl rcomm (rcomm x y) = r (2 ^ (l.length + 1)) ∨
        l.foldl rcomm (rcomm x y) = r (-2 ^ (l.length + 1)))) ∧
    (∃ x y : Shared.U ℤ 3,
      x.val.val = 1 + single 0 1 1 ∧ y.val.val = 1 + single 1 2 1 ∧
      (rcomm x y).val.val = 1 + single 0 2 1 ∧
      gamma (Shared.U ℤ 3) 3 = ⊥ ∧
      (∃ e : gamma (Shared.U ℤ 3) 2 ≃* Multiplicative ℤ,
        ∃ h : rcomm x y ∈ gamma (Shared.U ℤ 3) 2, e ⟨_, h⟩ = Multiplicative.ofAdd 1) ∧
      (∃ e : Shared.U ℤ 3 ⧸ gamma (Shared.U ℤ 3) 2 ≃* Multiplicative (ℤ × ℤ),
        e x = Multiplicative.ofAdd (1, 0) ∧ e y = Multiplicative.ofAdd (0, 1))) :=
  ⟨exercise12a, exercise12b⟩

/-- x.grp.nilpotent.commutator-calculus.14.solution -/
theorem ex14 :
    (∀ (G : Type*) [Group G] [Group.IsNilpotent G] [Finite (Group.Abelianization G)],
    Finite G ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∣ Nat.card (Group.Abelianization G)) ∧
    (Infinite (DihedralGroup 0) ∧ commutator (DihedralGroup 0) = zpowers (r 2) ∧
    Nat.card (Group.Abelianization (DihedralGroup 0)) = 4 ∧ ¬ Group.IsNilpotent (DihedralGroup 0)) :=
  ⟨exercise14a, exercise14b⟩

/-- x.grp.nilpotent.commutator-calculus.16.solution -/
theorem ex16 :
    ((∀ H : Subgroup S3, H = ⊥ ∨ H = zpowers (swap 0 1) ∨ H = zpowers (swap 0 2) ∨
      H = zpowers (swap 1 2) ∨ H = alternatingGroup (Fin 3) ∨ H = ⊤) ∧
    Nat.card (Subgroup S3) = 6 ∧
    (∀ H K : Subgroup S3,
      (⁅H, K⁆ = ⊥ ↔ H = ⊥ ∨ K = ⊥ ∨ (H = K ∧ H ≠ ⊤)) ∧
      (¬(H = ⊥ ∨ K = ⊥ ∨ (H = K ∧ H ≠ ⊤)) → ⁅H, K⁆ = alternatingGroup (Fin 3))) ∧
    Nat.card {p : Subgroup S3 × Subgroup S3 // ⁅p.1, p.2⁆ = ⊥} = 15 ∧
    Nat.card {p : Subgroup S3 × Subgroup S3 // ⁅p.1, p.2⁆ = alternatingGroup (Fin 3)} = 21 ∧
    Nat.card {t : Subgroup S3 × Subgroup S3 × Subgroup S3 //
      ⁅⁅t.1, t.2.1⁆, t.2.2⁆ ≠ ⁅t.1, ⁅t.2.1, t.2.2⁆⁆} = 50 ∧
    ((⊤ : Subgroup S3).Normal ∧ (alternatingGroup (Fin 3)).Normal ∧
      ⁅⁅(⊤ : Subgroup S3), (⊤ : Subgroup S3)⁆, alternatingGroup (Fin 3)⁆ = ⊥ ∧
      ⁅(⊤ : Subgroup S3), ⁅(⊤ : Subgroup S3), alternatingGroup (Fin 3)⁆⁆ =
        alternatingGroup (Fin 3))) ∧
    (∀ (G : Type*) [Group G] (H K L : Subgroup G) [H.Normal] [K.Normal]
    [L.Normal],
 ⁅⁅H, K⁆, L⁆ ≤ ⁅⁅K, L⁆, H⁆ ⊔ ⁅⁅L, H⁆, K⁆) ∧
    ((∀ N : Subgroup S4, N.Normal → N = ⊥ ∨ N = V ∨ N = A ∨ N = ⊤) ∧
    A = alternatingGroup (Fin 4) ∧
    ⁅(⊤ : Subgroup S4), (⊤ : Subgroup S4)⁆ = A ∧ ⁅(⊤ : Subgroup S4), A⁆ = A ∧ ⁅(⊤ : Subgroup S4), V⁆ = V ∧
    ⁅A, A⁆ = V ∧ ⁅A, V⁆ = V ∧ ⁅V, V⁆ = ⊥ ∧
    ⁅⁅(⊤ : Subgroup S4), (⊤ : Subgroup S4)⁆, A⁆ = V ∧ ⁅⁅(⊤ : Subgroup S4), A⁆, (⊤ : Subgroup S4)⁆ = A ∧
    ⁅⁅A, (⊤ : Subgroup S4)⁆, (⊤ : Subgroup S4)⁆ = A ∧ V < A ∧ ⁅(⊤ : Subgroup S4), ⁅(⊤ : Subgroup S4), A⁆⁆ = A) ∧
    (∃ H K L : Subgroup S4,
    H = sub Hd Hds ∧ K = sub Kd Kds ∧ L = sub Ld Lds ∧
    ⁅⁅H, K⁆, L⁆ = V ∧ ⁅⁅K, L⁆, H⁆ = L ∧ ⁅⁅L, H⁆, K⁆ = ⊥ ∧
    Nat.card (⁅⁅K, L⁆, H⁆ ⊔ ⁅⁅L, H⁆, K⁆ : Subgroup S4) = 2 ∧
    ¬ ⁅⁅H, K⁆, L⁆ ≤ ⁅⁅K, L⁆, H⁆ ⊔ ⁅⁅L, H⁆, K⁆) :=
  ⟨exercise16ab, three_normal, exercise16c, exercise16d⟩

end All

end Arche.Lessons.Sol.L6.B21
