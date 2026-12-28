import Mathlib
import Arche.Lessons.Next.N2Obey.NoOrderGiven
import Arche.Lessons.Sol.L5.B26

/-!
Witnesses of false claims about Sylow subgroups (second set).
-/

namespace Arche.Lessons.Sol.L5.B29

open Subgroup
open scoped Nat

/-! ### Helpers -/

section
variable {G : Type*} [Group G] [DecidableEq G]

/-- A finite set closed under the operations, as a subgroup. -/
def fsub (S : Finset G) (h : (1 : G) ∈ S ∧ (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) ∧ ∀ a ∈ S, a⁻¹ ∈ S) :
    Subgroup G where
  carrier := S
  one_mem' := h.1
  mul_mem' ha hb := h.2.1 _ ha _ hb
  inv_mem' ha := h.2.2 _ ha

lemma mem_fsub {S : Finset G} {h} {x : G} : x ∈ fsub S h ↔ x ∈ S := Iff.rfl

lemma card_fsub (S : Finset G) (h) : Nat.card (fsub S h) = S.card :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)).trans (Nat.card_eq_finsetCard S)

lemma mem_norm (S : Finset G) (h) (g : G) :
    g ∈ normalizer (fsub S h : Set G) ↔ ∀ x ∈ S, g * x * g⁻¹ ∈ S := by
  constructor
  · intro hg x hx
    exact (mem_normalizer_iff.1 hg x).1 hx
  · intro hg
    have inj : Function.Injective (fun x : G => g * x * g⁻¹) := fun a b e => by simpa using e
    have e : S.image (fun x => g * x * g⁻¹) = S := by
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) (by rw [Finset.card_image_of_injective _ inj])
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hg x hx
    rw [mem_normalizer_iff]
    intro x
    refine ⟨hg x, fun hx => ?_⟩
    change g * x * g⁻¹ ∈ S at hx
    rw [← e] at hx
    obtain ⟨y, hy, ey⟩ := Finset.mem_image.1 hx
    exact inj ey ▸ hy

lemma map_conj_fsub (S : Finset G) (h) (g : G) (x : G) :
    x ∈ (fsub S h).map (MulAut.conj g).toMonoidHom ↔ x ∈ S.image (fun y => g * y * g⁻¹) := by
  simp [mem_map, mem_fsub]
end

lemma map_conj_of_normal {G : Type*} [Group G] (H : Subgroup G) [hn : H.Normal] (g : G) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hn.conj_mem y hy g
  · intro hx
    exact ⟨g⁻¹ * x * g, hn.conj_mem' x hx g, by simp [mul_assoc]⟩

/-- Every Sylow subgroup is a conjugate of a given one. -/
lemma sylow_conj {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P Q : Sylow p G) :
    ∃ g : G, (Q : Subgroup G) = (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  exact ⟨g, rfl⟩

lemma exists_sylow_of_card {G : Type*} [Group G] [Finite G] {p k : ℕ} [Fact p.Prime]
    (H : Subgroup G) (hH : Nat.card H = p ^ k) (hi : ¬ p ∣ H.index) :
    ∃ P : Sylow p G, (P : Subgroup G) = H :=
  ⟨(IsPGroup.of_card hH).toSylow hi, rfl⟩

lemma index_of_card {G : Type*} [Group G] [Finite G] (H : Subgroup G) {a b n : ℕ}
    (hG : Nat.card G = n) (hH : Nat.card H = a) (e : a * b = n) (ha : 0 < a) : H.index = b := by
  have := H.card_mul_index
  rw [hH, hG, ← e] at this
  exact Nat.eq_of_mul_eq_mul_left ha this

/-! ### Prime power in place of the prime -/

section D4
open DihedralGroup
def SA : Finset (DihedralGroup 4) := {r 0, r 1, r 2, r 3}
def SB : Finset (DihedralGroup 4) := {r 0, r 2, sr 0, sr 2}
def SC : Finset (DihedralGroup 4) := {r 0, r 2, sr 1, sr 3}
def HA : Subgroup (DihedralGroup 4) := fsub SA (by unfold SA; decide)
def HB : Subgroup (DihedralGroup 4) := fsub SB (by unfold SB; decide)
def HC : Subgroup (DihedralGroup 4) := fsub SC (by unfold SC; decide)

lemma d4list : ∀ S ∈ (Finset.univ : Finset (DihedralGroup 4)).powersetCard 4,
    ((∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → S = SA ∨ S = SB ∨ S = SC) := by
  unfold SA SB SC; decide +kernel
end D4

lemma cardA {H : Subgroup (DihedralGroup 4)} (h : Nat.card H = 4) : H = HA ∨ H = HB ∨ H = HC := by
  classical
  let S : Finset (DihedralGroup 4) := Finset.univ.filter (· ∈ H)
  have mem : ∀ x, x ∈ S ↔ x ∈ H := fun x => by simp [S]
  have hS : S.card = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    convert h
  have := d4list S (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hS⟩)
    (fun a ha b hb => (mem _).2 (H.mul_mem ((mem _).1 ha) ((mem _).1 hb)))
  have conv : ∀ (T : Finset (DihedralGroup 4)) (ht), S = T → H = fsub T ht := by
    intro T ht e
    ext x
    rw [mem_fsub, ← e, mem]
  rcases this with e | e | e
  · exact Or.inl (conv _ _ e)
  · exact Or.inr (Or.inl (conv _ _ e))
  · exact Or.inr (Or.inr (conv _ _ e))

/-- `grp.sylow.false-prime-power-in-place-of-prime.witness` -/
theorem primePowerWitness :
    (Nat.card (DihedralGroup 4) = 8 ∧
      (∃ A B C : Subgroup (DihedralGroup 4), A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
        (∀ H : Subgroup (DihedralGroup 4), Nat.card H = 4 ↔ H = A ∨ H = B ∨ H = C) ∧
        IsCyclic A ∧ (¬ IsCyclic B ∧ IsKleinFour B) ∧ (¬ IsCyclic C ∧ IsKleinFour C) ∧
        A.Normal ∧ B.Normal ∧ C.Normal ∧
        (∀ H K : Subgroup (DihedralGroup 4), Nat.card H = 4 → Nat.card K = 4 → H ≠ K →
          ∀ g, H.map (MulAut.conj g).toMonoidHom ≠ K)) ∧
      Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 4} = 3 ∧ ¬ 3 ≡ 1 [MOD 4]) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧ 6 ∣ 12 ∧ ¬ 36 ∣ 12 ∧
      ∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ n, 4 ^ n ∣ Nat.card G →
      ¬ 4 ^ (n + 1) ∣ Nat.card G → ∃! H : Subgroup G, Nat.card H = 4 ^ n) := by
  have d8 : Nat.card (DihedralGroup 4) = 8 := DihedralGroup.nat_card
  have cA : Nat.card HA = 4 := by rw [HA, card_fsub]; rfl
  have cB : Nat.card HB = 4 := by rw [HB, card_fsub]; rfl
  have cC : Nat.card HC = 4 := by rw [HC, card_fsub]; rfl
  have AB : HA ≠ HB := fun e => by
    have : DihedralGroup.r 1 ∈ HB := e ▸ (show DihedralGroup.r 1 ∈ SA by decide)
    exact absurd (show DihedralGroup.r 1 ∈ SB from this) (by decide)
  have AC : HA ≠ HC := fun e => by
    have : DihedralGroup.r 1 ∈ HC := e ▸ (show DihedralGroup.r 1 ∈ SA by decide)
    exact absurd (show DihedralGroup.r 1 ∈ SC from this) (by decide)
  have BC : HB ≠ HC := fun e => by
    have : DihedralGroup.sr 0 ∈ HC := e ▸ (show DihedralGroup.sr 0 ∈ SB by decide)
    exact absurd (show DihedralGroup.sr 0 ∈ SC from this) (by decide)
  have iff : ∀ H : Subgroup (DihedralGroup 4), Nat.card H = 4 ↔ H = HA ∨ H = HB ∨ H = HC :=
    fun H => ⟨cardA, by rintro (rfl | rfl | rfl) <;> assumption⟩
  have normal : ∀ H : Subgroup (DihedralGroup 4), Nat.card H = 4 → H.Normal := fun H h =>
    normal_of_index_eq_two (index_of_card H d8 h (by norm_num) (by norm_num))
  have cycA : IsCyclic HA := by
    refine isCyclic_of_orderOf_eq_card (⟨DihedralGroup.r 1, show _ ∈ SA by decide⟩ : HA) ?_
    rw [cA, ← orderOf_coe]
    exact DihedralGroup.orderOf_r_one
  have klein : ∀ H : Subgroup (DihedralGroup 4), Nat.card H = 4 → (∀ x : H, x ^ 2 = 1) →
      ¬ IsCyclic H ∧ IsKleinFour H := by
    intro H h sq
    have nc : ¬ IsCyclic H := by
      intro hc
      obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
      have := orderOf_dvd_of_pow_eq_one (sq g)
      rw [hg, h] at this
      omega
    refine ⟨nc, ⟨h, ?_⟩⟩
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have d : Monoid.exponent H ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
    rcases (Nat.dvd_prime Nat.prime_two).1 d with e | e
    · rw [Monoid.exp_eq_one_iff] at e
      exact absurd e (not_subsingleton H)
    · exact e
  have sqB : ∀ x : HB, x ^ 2 = 1 := by
    rintro ⟨x, hx⟩
    have : ∀ y ∈ SB, y ^ 2 = 1 := by decide
    exact Subtype.ext (this x hx)
  have sqC : ∀ x : HC, x ^ 2 = 1 := by
    rintro ⟨x, hx⟩
    have : ∀ y ∈ SC, y ^ 2 = 1 := by decide
    exact Subtype.ext (this x hx)
  refine ⟨⟨d8, ⟨HA, HB, HC, AB, AC, BC, iff, cycA, klein _ cB sqB, klein _ cC sqC,
    normal _ cA, normal _ cB, normal _ cC, ?_⟩, ?_, by decide⟩, ?_, ?_⟩
  · intro H K hH _ ne g e
    have := normal H hH
    apply ne
    rw [← e, map_conj_of_normal]
  · have e : {H : Subgroup (DihedralGroup 4) | Nat.card H = 4} = {HA, HB, HC} := by
      ext H
      exact iff H
    have : Nat.card {H : Subgroup (DihedralGroup 4) // Nat.card H = 4}
        = ({HA, HB, HC} : Set (Subgroup (DihedralGroup 4))).ncard := by
      rw [← e]; rfl
    rw [this, Set.ncard_insert_of_notMem (by simp [AB, AC]), Set.ncard_pair BC]
  · have c12 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [Nat.card_eq_fintype_card]; rfl
    refine ⟨c12, by norm_num, by norm_num, fun H h => ?_⟩
    classical
    have i2 : H.index = 2 := index_of_card H c12 h (by norm_num) (by norm_num)
    have sub : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1) ⊆
        Finset.univ.filter (· ∈ H) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have e : (x ^ 2) ^ 2 = x := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, hx, one_mul]
      exact e ▸ sq_mem_of_index_two i2 (x ^ 2)
    have c9 : (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1).card = 9 := by
      decide +kernel
    have := Finset.card_le_card sub
    rw [c9, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card] at this
    omega
  · intro G _ _ hG n hn hn1
    have pos : 0 < Nat.card G := Nat.card_pos
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · refine ⟨⊥, by simp, fun K hK => ?_⟩
      exact eq_bot_of_card_eq K (by simpa using hK)
    have h4 : 4 ^ n = Nat.card G := by
      have le := Nat.le_of_dvd pos hn
      have n1 : n = 1 := by
        by_contra c
        have : 4 ^ 2 ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      subst n1
      rw [pow_one] at hn le ⊢
      obtain ⟨c, hc⟩ := hn
      have : c = 1 := by
        have : c < 2 := by omega
        have : c ≠ 0 := by rintro rfl; omega
        omega
      omega
    refine ⟨⊤, by simp [h4], fun K hK => ?_⟩
    exact eq_top_of_card_eq K (hK.trans h4)

/-! ### The presented groups -/

section Pres
open Arche.Lessons.Next.N2Obey.NoOrderGiven

/-- The product `a ^ i b ^ j`. -/
def nf (m n t i j : ℕ) : GM m n (t : ℤ) := aM m n t ^ i * bM m n t ^ j

lemma conj_nat (m n t : ℕ) : bM m n t * aM m n t * (bM m n t)⁻¹ = aM m n t ^ t := by
  rw [conjM, zpow_natCast]

lemma comm_pow (m n t j k : ℕ) :
    bM m n t ^ j * aM m n t ^ k = aM m n t ^ (t ^ j * k) * bM m n t ^ j := by
  have h := conj_iterate (conjM m n t) j
  rw [← Nat.cast_pow, zpow_natCast] at h
  have h' : (bM m n t ^ j * aM m n t * (bM m n t ^ j)⁻¹) ^ k
      = bM m n t ^ j * aM m n t ^ k * (bM m n t ^ j)⁻¹ := conj_pow
  rw [h, ← pow_mul] at h'
  rw [h', inv_mul_cancel_right]

lemma nf_mul (m n t i j k l : ℕ) :
    nf m n t i j * nf m n t k l = nf m n t (i + t ^ j * k) (j + l) := by
  unfold nf
  rw [pow_add, pow_add, mul_assoc, ← mul_assoc (bM m n t ^ j), comm_pow]
  group

variable {m n t : ℕ}

lemma card_GM (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Int.gcd m ((t : ℤ) ^ n - 1) = m) :
    Nat.card (GM m n t) = n * m ∧ orderOf (aM m n t) = m := by
  have := metacyclic hm hn (t : ℤ)
  rwa [h] at this

lemma nf_surj (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Int.gcd m ((t : ℤ) ^ n - 1) = m) :
    Function.Surjective (fun v : Fin m × Fin n => nf m n t v.1 v.2) := by
  have : Finite (GM m n t) := Nat.finite_of_card_ne_zero (by
    rw [(card_GM hm hn h).1]; exact Nat.mul_ne_zero (by omega) (by omega))
  let T : Subgroup (GM m n t) :=
    { carrier := {x | ∃ i j, x = nf m n t i j}
      one_mem' := ⟨0, 0, by simp [nf]⟩
      mul_mem' := by
        rintro _ _ ⟨i, j, rfl⟩ ⟨k, l, rfl⟩
        exact ⟨_, _, nf_mul ..⟩
      inv_mem' := by
        intro x hx
        have pw : ∀ k, x ^ k ∈ {x | ∃ i j, x = nf m n t i j} := by
          intro k
          induction k with
          | zero => exact ⟨0, 0, by simp [nf]⟩
          | succ k ih =>
            obtain ⟨i, j, e⟩ := ih
            obtain ⟨c, d, e'⟩ := hx
            exact ⟨_, _, by rw [pow_succ, e, e', nf_mul]⟩
        have e : x⁻¹ = x ^ (orderOf x - 1) := by
          refine inv_eq_of_mul_eq_one_right ?_
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
        rw [e]; exact pw _ }
  have top : closure (Set.range (PresentedGroup.of (rels := relsM m n t))) ≤ T := by
    rw [closure_le]
    rintro _ ⟨i, rfl⟩
    revert i
    exact Fin.forall_fin_two.2 ⟨⟨1, 0, by simp [nf, aM]⟩, ⟨0, 1, by simp [nf, bM]⟩⟩
  intro x
  obtain ⟨i, j, e⟩ := top (PresentedGroup.closure_range_of (relsM m n t) ▸ mem_top x)
  refine ⟨(⟨i % m, Nat.mod_lt _ (by omega)⟩, ⟨j % n, Nat.mod_lt _ (by omega)⟩), ?_⟩
  show nf m n t (i % m) (j % n) = x
  have am : aM m n t ^ m = 1 := aM_pow ..
  rw [e]; unfold nf
  rw [← pow_eq_pow_mod i am, ← pow_eq_pow_mod j (bM_pow m n t)]

lemma nf_bij (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Int.gcd m ((t : ℤ) ^ n - 1) = m) :
    Function.Bijective (fun v : Fin m × Fin n => nf m n t v.1 v.2) :=
  (Nat.bijective_iff_surjective_and_card _).2
    ⟨nf_surj hm hn h, by rw [(card_GM hm hn h).1]; simp [mul_comm]⟩

lemma nf_eq (hm : 1 ≤ m) (hn : 1 ≤ n) (h : Int.gcd m ((t : ℤ) ^ n - 1) = m) (i j k l : ℕ) :
    nf m n t i j = nf m n t k l ↔ i % m = k % m ∧ j % n = l % n := by
  have red : ∀ i j, nf m n t i j = nf m n t (i % m) (j % n) := by
    intro i j
    unfold nf
    rw [← pow_eq_pow_mod i (show aM m n t ^ m = 1 from aM_pow ..),
      ← pow_eq_pow_mod j (bM_pow m n t)]
  constructor
  · intro e
    rw [red i j, red k l] at e
    have := (nf_bij hm hn h).1 (a₁ := (⟨i % m, Nat.mod_lt _ (by omega)⟩, ⟨j % n, Nat.mod_lt _ (by omega)⟩))
      (a₂ := (⟨k % m, Nat.mod_lt _ (by omega)⟩, ⟨l % n, Nat.mod_lt _ (by omega)⟩)) e
    simpa [Prod.ext_iff] using this
  · rintro ⟨a, b⟩
    rw [red i j, red k l, a, b]

lemma central_of {x : GM m n t} (ha : aM m n t * x = x * aM m n t)
    (hb : bM m n t * x = x * bM m n t) : x ∈ center (GM m n t) := by
  rw [mem_center_iff]
  intro g
  have top : closure (Set.range (PresentedGroup.of (rels := relsM m n t))) ≤ centralizer {x} := by
    rw [closure_le]
    rintro _ ⟨i, rfl⟩
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact mem_centralizer_singleton_iff.2 ha
    · exact mem_centralizer_singleton_iff.2 hb
  exact mem_centralizer_singleton_iff.1
    (top (PresentedGroup.closure_range_of (relsM m n t) ▸ mem_top g))

/-! #### Composite exponent -/

lemma iso_of_order {q n : ℕ} [Fact q.Prime] (hn : 1 ≤ n) (s t : ZMod q) (hs : orderOf s = n)
    (ht : orderOf t = n) : Nonempty (GM q n s.val ≃* GM q n t.val) := by
  have : NeZero n := ⟨by omega⟩
  have ps : IsPrimitiveRoot s n := hs ▸ IsPrimitiveRoot.orderOf s
  have pt : IsPrimitiveRoot t n := ht ▸ IsPrimitiveRoot.orderOf t
  obtain ⟨k, -, hk⟩ := ps.eq_pow_of_pow_eq_one pt.pow_eq_one
  obtain ⟨l, -, hl⟩ := pt.eq_pow_of_pow_eq_one ps.pow_eq_one
  have kl : k * l ≡ 1 [MOD n] := by
    have : s ^ (k * l) = s ^ 1 := by rw [pow_mul, hk, hl, pow_one]
    rw [(isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ps.pow_eq_one⟩).pow_eq_pow_iff_modEq, hs] at this
    exact this
  have apow : ∀ u : ℕ, ∀ c d : ℕ, ((c : ZMod q) = d) → aM q n u ^ c = aM q n u ^ d := by
    intro u c d e
    have am : aM q n u ^ q = 1 := aM_pow ..
    rw [pow_eq_pow_mod c am, pow_eq_pow_mod d am]
    exact congrArg _ ((ZMod.natCast_eq_natCast_iff' c d q).1 e)
  have bpow : ∀ u c : ℕ, c ≡ 1 [MOD n] → bM q n u ^ c = bM q n u := by
    intro u c e
    rw [pow_eq_pow_mod c (bM_pow q n u), e, ← pow_eq_pow_mod 1 (bM_pow q n u), pow_one]
  have rel : ∀ (u v : ZMod q) (e : ℕ), v ^ e = u →
      bM q n v.val ^ e * aM q n v.val * (bM q n v.val ^ e)⁻¹ = aM q n v.val ^ (u.val : ℤ) := by
    intro u v e h
    rw [conj_iterate (conjM q n v.val) e, ← Nat.cast_pow, zpow_natCast, zpow_natCast]
    apply apow
    simp [h]
  have bn : ∀ (u e : ℕ), (bM q n u ^ e) ^ n = 1 := by
    intro u e
    rw [← pow_mul, mul_comm, pow_mul, bM_pow, one_pow]
  let f : GM q n s.val →* GM q n t.val :=
    homM (aM q n t.val) (bM q n t.val ^ l) (aM_pow ..) (bn _ _) (rel s t l hl)
  let g : GM q n t.val →* GM q n s.val :=
    homM (aM q n s.val) (bM q n s.val ^ k) (aM_pow ..) (bn _ _) (rel t s k hk)
  have fa : f (aM q n s.val) = aM q n t.val := PresentedGroup.toGroup.of _
  have fb : f (bM q n s.val) = bM q n t.val ^ l := PresentedGroup.toGroup.of _
  have ga : g (aM q n t.val) = aM q n s.val := PresentedGroup.toGroup.of _
  have gb : g (bM q n t.val) = bM q n s.val ^ k := PresentedGroup.toGroup.of _
  have gf : g.comp f = MonoidHom.id _ := by
    refine PresentedGroup.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · change g (f (aM q n s.val)) = aM q n s.val
      rw [fa, ga]
    · change g (f (bM q n s.val)) = bM q n s.val
      rw [fb, map_pow, gb, ← pow_mul]
      exact bpow _ _ kl
  have fg : f.comp g = MonoidHom.id _ := by
    refine PresentedGroup.ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · change f (g (aM q n t.val)) = aM q n t.val
      rw [ga, fa]
    · change f (g (bM q n t.val)) = bM q n t.val
      rw [gb, map_pow, fb, ← pow_mul, mul_comm]
      exact bpow _ _ kl
  exact ⟨MonoidHom.toMulEquiv f g gf fg⟩

lemma ord4 (x : ZMod 5) (h2 : x ^ 2 ≠ 1) (h4 : x ^ 4 = 1) : orderOf x = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h4

/-- `grp.sylow.false-same-group-for-composite-exponent.witness` -/
theorem compositeExponentWitness :
    (∀ t ∈ ({1, 2, 3, 4} : Finset ℕ), (t : ZMod 5) ^ 4 = 1 ∧ Nat.card (GM 5 4 t) = 20 ∧
      Function.Bijective (fun v : Fin 5 × Fin 4 => aM 5 4 t ^ v.1.val * bM 5 4 t ^ v.2.val)) ∧
    (bM 5 4 (4 : ℕ) ^ 2 ∈ center (GM 5 4 (4 : ℕ)) ∧ bM 5 4 (4 : ℕ) ^ 2 ≠ 1) ∧
    center (GM 5 4 (2 : ℕ)) = ⊥ ∧
    IsEmpty (GM 5 4 (4 : ℕ) ≃* GM 5 4 (2 : ℕ)) ∧
    (∀ q n : ℕ, q.Prime → ¬ n.Prime → 2 ≤ n → q * n < 20 → ∀ s t : ZMod q, s ^ n = 1 → s ≠ 1 →
      t ^ n = 1 → t ≠ 1 → s = t) ∧
    (orderOf (4 : ZMod 5) = 2 ∧ orderOf (2 : ZMod 5) = 4 ∧ orderOf (3 : ZMod 5) = 4 ∧
      (4 : ZMod 5) = 2 ^ 2 ∧ ¬ Nat.Coprime 2 4 ∧ (3 : ZMod 5) = 2 ^ 3 ∧
      Nonempty (GM 5 4 (3 : ℕ) ≃* GM 5 4 (2 : ℕ))) ∧
    (∀ (q n : ℕ) [Fact q.Prime], 1 ≤ n → ∀ s t : ZMod q, orderOf s = n → orderOf t = n →
      Nonempty (GM q n s.val ≃* GM q n t.val)) := by
  have g1 : Int.gcd (5 : ℕ) (((1 : ℕ) : ℤ) ^ 4 - 1) = 5 := by decide
  have g2 : Int.gcd (5 : ℕ) (((2 : ℕ) : ℤ) ^ 4 - 1) = 5 := by decide
  have g3 : Int.gcd (5 : ℕ) (((3 : ℕ) : ℤ) ^ 4 - 1) = 5 := by decide
  have g4 : Int.gcd (5 : ℕ) (((4 : ℕ) : ℤ) ^ 4 - 1) = 5 := by decide
  have one : (1:ℕ) ≤ 5 := by norm_num
  have one' : (1:ℕ) ≤ 4 := by norm_num
  have all : ∀ t ∈ ({1, 2, 3, 4} : Finset ℕ), (t : ZMod 5) ^ 4 = 1 ∧ Nat.card (GM 5 4 t) = 20 ∧
      Function.Bijective (fun v : Fin 5 × Fin 4 => aM 5 4 t ^ v.1.val * bM 5 4 t ^ v.2.val) := by
    intro t ht
    have g : Int.gcd (5 : ℕ) ((t : ℤ) ^ 4 - 1) = 5 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    refine ⟨?_, (card_GM one one' g).1, nf_bij one one' g⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> decide
  have z4 : bM 5 4 (4 : ℕ) ^ 2 ∈ center (GM 5 4 (4 : ℕ)) := by
    refine central_of ?_ ?_
    · have := comm_pow 5 4 4 2 1
      rw [pow_one] at this
      rw [this]
      congr 1
      have h : aM 5 4 (4:ℕ) ^ (4 ^ 2 * 1) = aM 5 4 (4:ℕ) ^ ((4 ^ 2 * 1) % 5) := pow_eq_pow_mod _ (aM_pow ..)
      rw [h]
      norm_num
    · exact (Commute.self_pow _ _).eq
  have z4' : bM 5 4 (4 : ℕ) ^ 2 ≠ 1 := by
    intro e
    have : nf 5 4 4 0 2 = nf 5 4 4 0 0 := by simpa [nf] using e
    rw [nf_eq one one' g4] at this
    exact absurd this.2 (by decide)
  have z2 : center (GM 5 4 (2 : ℕ)) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨⟨i, j⟩, rfl⟩ := nf_surj one one' g2 x
    rw [mem_center_iff] at hx
    have a1 : nf 5 4 2 1 0 = aM 5 4 (2:ℕ) := by simp [nf]
    have b1 : nf 5 4 2 0 1 = bM 5 4 (2:ℕ) := by simp [nf]
    have ha := hx (aM 5 4 (2:ℕ))
    have hb := hx (bM 5 4 (2:ℕ))
    dsimp only at ha hb ⊢
    rw [← a1, nf_mul, nf_mul, nf_eq one one' g2] at ha
    rw [← b1, nf_mul, nf_mul, nf_eq one one' g2] at hb
    have key : ∀ i : Fin 5, ∀ j : Fin 4,
        (1 + 2 ^ 0 * i.val) % 5 = (i.val + 2 ^ j.val * 1) % 5 →
        (0 + 2 ^ 1 * i.val) % 5 = (i.val + 2 ^ j.val * 0) % 5 → i = 0 ∧ j = 0 := by decide
    obtain ⟨rfl, rfl⟩ := key i j ha.1 hb.1
    simp [nf]
  refine ⟨all, ⟨z4, z4'⟩, z2, ⟨fun e => ?_⟩, ?_, ⟨?_, ?_, ?_, by decide, by decide, by decide, ?_⟩,
    fun q n _ hn s t hs ht => iso_of_order hn s t hs ht⟩
  · have h : e (bM 5 4 (4 : ℕ) ^ 2) ∈ center (GM 5 4 (2 : ℕ)) := by
      rw [mem_center_iff]
      intro g
      obtain ⟨y, rfl⟩ := e.surjective g
      rw [← map_mul, ← map_mul, mem_center_iff.1 z4 y]
    rw [z2, mem_bot] at h
    exact z4' (e.injective (h.trans (map_one e).symm))
  · intro q n hq hn h2 hlt s t hs s1 ht t1
    have n4 : 4 ≤ n := by
      by_contra c
      have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl
      · exact hn Nat.prime_two
      · exact hn Nat.prime_three
    have q4 : q < 5 := by
      by_contra c
      have := Nat.mul_le_mul (show 5 ≤ q by omega) n4
      omega
    have := hq.two_le
    interval_cases q
    · have : n < 10 := by omega
      interval_cases n <;> revert s t <;> decide
    · have : n < 7 := by omega
      interval_cases n <;> revert s t <;> decide
    · exact absurd hq (by decide)
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  · exact ord4 2 (by decide) (by decide)
  · exact ord4 3 (by decide) (by decide)
  · have o3 : orderOf (3 : ZMod 5) = 4 := ord4 3 (by decide) (by decide)
    have o2 : orderOf (2 : ZMod 5) = 4 := ord4 2 (by decide) (by decide)
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact iso_of_order (q := 5) (n := 4) one' 3 2 o3 o2

/-! #### Composite modulus -/

/-- `grp.sylow.false-same-group-for-composite-modulus.witness` -/
theorem compositeModulusWitness :
    (∀ t ∈ ({3, 5, 7} : Finset ℕ), (t : ZMod 8) ^ 2 = 1 ∧ (t : ZMod 8) ≠ 1 ∧
      Nat.card (GM 8 2 t) = 16 ∧
      Function.Bijective (fun v : Fin 8 × Fin 2 => aM 8 2 t ^ v.1.val * bM 8 2 t ^ v.2.val)) ∧
    (Nat.card {x : GM 8 2 (7 : ℕ) // orderOf x = 2} = 9 ∧
      Nat.card {x : GM 8 2 (3 : ℕ) // orderOf x = 2} = 5 ∧
      Nat.card {x : GM 8 2 (5 : ℕ) // orderOf x = 2} = 3) ∧
    (IsEmpty (GM 8 2 (3 : ℕ) ≃* GM 8 2 (5 : ℕ)) ∧ IsEmpty (GM 8 2 (3 : ℕ) ≃* GM 8 2 (7 : ℕ)) ∧
      IsEmpty (GM 8 2 (5 : ℕ) ≃* GM 8 2 (7 : ℕ))) ∧
    (∀ m : ℕ, 2 ≤ m → m < 8 → ∀ s t : ZMod m, s ^ 2 = 1 → s ≠ 1 → t ^ 2 = 1 → t ≠ 1 → s = t) ∧
    ((∀ x : ZMod 8, x ^ 2 = 1 ↔ x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 7) ∧
      (∀ k : ℕ, (5 : ZMod 8) ^ k ≠ 3 ∧ (7 : ZMod 8) ^ k ≠ 3) ∧ ¬ IsCyclic (ZMod 8)ˣ) := by
  have one : (1:ℕ) ≤ 8 := by norm_num
  have two : (1:ℕ) ≤ 2 := by norm_num
  have g3 : Int.gcd (8 : ℕ) (((3 : ℕ) : ℤ) ^ 2 - 1) = 8 := by decide
  have g5 : Int.gcd (8 : ℕ) (((5 : ℕ) : ℤ) ^ 2 - 1) = 8 := by decide
  have g7 : Int.gcd (8 : ℕ) (((7 : ℕ) : ℤ) ^ 2 - 1) = 8 := by decide
  have count : ∀ t : ℕ, Int.gcd (8 : ℕ) ((t : ℤ) ^ 2 - 1) = 8 →
      Nat.card {x : GM 8 2 t // orderOf x = 2} = (Finset.univ.filter fun v : Fin 8 × Fin 2 =>
        ((v.1.val + t ^ v.2.val * v.1.val) % 8 = 0 ∧ (v.2.val + v.2.val) % 2 = 0) ∧
          ¬ (v.1.val = 0 ∧ v.2.val = 0)).card := by
    intro t g
    let e := Equiv.ofBijective _ (nf_bij one two g)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have z : nf 8 2 t 0 0 = 1 := by simp [nf]
    have h : ∀ v : Fin 8 × Fin 2, orderOf (e v) = 2 ↔
        ((v.1.val + t ^ v.2.val * v.1.val) % 8 = 0 ∧ (v.2.val + v.2.val) % 2 = 0) ∧
          ¬ (v.1.val = 0 ∧ v.2.val = 0) := by
      intro v
      rw [orderOf_eq_prime_iff]
      change (nf 8 2 t v.1 v.2) ^ 2 = 1 ∧ nf 8 2 t v.1 v.2 ≠ 1 ↔ _
      rw [pow_two, nf_mul, ← z, nf_eq one two g, Ne, nf_eq one two g,
        Nat.mod_eq_of_lt v.1.2, Nat.mod_eq_of_lt v.2.2]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (Nat.card_congr (e.subtypeEquiv (p := fun v : Fin 8 × Fin 2 =>
        ((v.1.val + t ^ v.2.val * v.1.val) % 8 = 0 ∧ (v.2.val + v.2.val) % 2 = 0) ∧
          ¬ (v.1.val = 0 ∧ v.2.val = 0)) (q := fun x => orderOf x = 2) (fun v => (h v).symm))).symm
  have c7 : Nat.card {x : GM 8 2 (7 : ℕ) // orderOf x = 2} = 9 := by rw [count 7 g7]; decide
  have c3 : Nat.card {x : GM 8 2 (3 : ℕ) // orderOf x = 2} = 5 := by rw [count 3 g3]; decide
  have c5 : Nat.card {x : GM 8 2 (5 : ℕ) // orderOf x = 2} = 3 := by rw [count 5 g5]; decide
  have inv : ∀ (G H : Type) [Group G] [Group H] (e : G ≃* H),
      Nat.card {x : G // orderOf x = 2} = Nat.card {x : H // orderOf x = 2} := by
    intro G H _ _ e
    exact Nat.card_congr (e.toEquiv.subtypeEquiv fun x => by
      change _ ↔ orderOf (e x) = 2
      rw [e.orderOf_eq])
  refine ⟨?_, ⟨c7, c3, c5⟩, ⟨⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ⟨fun e => ?_⟩⟩, ?_,
    by decide, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by decide, by decide, (card_GM one two g3).1, nf_bij one two g3⟩
    · exact ⟨by decide, by decide, (card_GM one two g5).1, nf_bij one two g5⟩
    · exact ⟨by decide, by decide, (card_GM one two g7).1, nf_bij one two g7⟩
  · have := inv _ _ e; omega
  · have := inv _ _ e; omega
  · have := inv _ _ e; omega
  · intro m h2 h8
    interval_cases m <;> decide
  · intro k
    have p5 : (5 : ZMod 8) ^ 2 = 1 := by decide
    have p7 : (7 : ZMod 8) ^ 2 = 1 := by decide
    rw [pow_eq_pow_mod k p5, pow_eq_pow_mod k p7]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> decide
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod 8)ˣ)
    have sq : ∀ u : (ZMod 8)ˣ, u ^ 2 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (sq g)
    rw [hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at this
    exact absurd this (by decide)
end Pres

/-! ### Same order, not conjugate -/

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
open Equiv
abbrev P4 := Perm (Fin 4)

def Vs : Finset P4 := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}
def W1 : Finset P4 := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}
def W2 : Finset P4 := {1, swap 0 2, swap 1 3, swap 0 2 * swap 1 3}
def W3 : Finset P4 := {1, swap 0 3, swap 1 2, swap 0 3 * swap 1 2}
def VS : Subgroup P4 := fsub Vs (by unfold Vs; decide)
def WS : Subgroup P4 := fsub W1 (by unfold W1; decide)

lemma sqV4 : ∀ x : V4, x ^ 2 = 1 := by decide

/-- `grp.sylow.false-same-order-means-conjugate.witness` -/
theorem sameOrderWitness :
    (∃ A B C : Subgroup V4, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Nat.card V4 = 4 ∧
      (Nat.card A = 2 ∧ Nat.card B = 2 ∧ Nat.card C = 2) ∧
      (A.Normal ∧ B.Normal ∧ C.Normal) ∧
      ∀ g : V4, A.map (MulAut.conj g).toMonoidHom ≠ B ∧ A.map (MulAut.conj g).toMonoidHom ≠ C ∧
        B.map (MulAut.conj g).toMonoidHom ≠ C) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 4 → ∀ H K : Subgroup G,
      Nat.card H = Nat.card K → H = K) ∧
    (∃ V W : Subgroup P4, Nat.card V = 4 ∧ Nat.card W = 4 ∧ IsKleinFour V ∧ IsKleinFour W ∧
      (∀ x : P4, x ∈ V ↔ x ∈ Vs) ∧ (∀ x : P4, x ∈ W ↔ x ∈ W1) ∧ V.Normal ∧
      (∀ g : P4, V.map (MulAut.conj g).toMonoidHom = V) ∧
      (Set.range fun g : P4 => W.map (MulAut.conj g).toMonoidHom).ncard = 3 ∧
      (∀ g : P4, W.map (MulAut.conj g).toMonoidHom ≠ V)) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → ∀ P Q : Subgroup G,
      IsPGroup p P → IsPGroup p Q → Nat.card P = Nat.card Q →
      ∃ g : G, P.map (MulAut.conj g).toMonoidHom = Q) := by
  have hv4 : Nat.card V4 = 4 := by simp
  have key : ∃ A B C : Subgroup V4, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Nat.card V4 = 4 ∧
      (Nat.card A = 2 ∧ Nat.card B = 2 ∧ Nat.card C = 2) ∧
      (A.Normal ∧ B.Normal ∧ C.Normal) ∧
      ∀ g : V4, A.map (MulAut.conj g).toMonoidHom ≠ B ∧ A.map (MulAut.conj g).toMonoidHom ≠ C ∧
        B.map (MulAut.conj g).toMonoidHom ≠ C := by
    have c2 : ∀ x : V4, x ≠ 1 → Nat.card (zpowers x) = 2 := by
      intro x hx
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (sqV4 x) hx
    have ne : ∀ x y : V4, y ≠ 1 → y ≠ x → zpowers x ≠ zpowers y := by
      intro x y h1 h2 e
      have : y ∈ zpowers x := e ▸ mem_zpowers y
      have sq : x ^ (2 : ℤ) = 1 := by
        exact_mod_cast sqV4 x
      obtain ⟨k, hk⟩ := this
      have hk' : x ^ (k % 2) = y := by
        have h : x ^ k = x ^ (k % 2) := by
          conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
          rw [zpow_add, zpow_mul, sq, one_zpow, mul_one]
        exact h.symm.trans hk
      rcases Int.emod_two_eq_zero_or_one k with h | h <;> rw [h] at hk'
      · exact h1 (by simpa using hk'.symm)
      · exact h2 (by simpa using hk'.symm)
    let a : V4 := Multiplicative.ofAdd (1, 0)
    let b : V4 := Multiplicative.ofAdd (0, 1)
    let c : V4 := Multiplicative.ofAdd (1, 1)
    have ab := ne a b (by decide) (by decide)
    have ac := ne a c (by decide) (by decide)
    have bc := ne b c (by decide) (by decide)
    refine ⟨zpowers a, zpowers b, zpowers c, ab, ac, bc, hv4,
      ⟨c2 a (by decide), c2 b (by decide), c2 c (by decide)⟩,
      ⟨inferInstance, inferInstance, inferInstance⟩, fun g => ?_⟩
    rw [map_conj_of_normal, map_conj_of_normal]
    exact ⟨ab, ac, bc⟩
  have cV : Nat.card VS = 4 := by rw [VS, card_fsub]; decide
  have cW : Nat.card WS = 4 := by rw [WS, card_fsub]; decide
  have klein : ∀ H : Subgroup P4, Nat.card H = 4 → (∀ x : H, x ^ 2 = 1) → IsKleinFour H := by
    intro H h sq
    have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have d : Monoid.exponent H ∣ 2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
    refine ⟨h, ?_⟩
    rcases (Nat.dvd_prime Nat.prime_two).1 d with e | e
    · rw [Monoid.exp_eq_one_iff] at e
      exact absurd e (not_subsingleton H)
    · exact e
  have kV : IsKleinFour VS := klein _ cV (by
    rintro ⟨x, hx⟩
    have : ∀ y ∈ Vs, y ^ 2 = 1 := by decide
    exact Subtype.ext (this x hx))
  have kW : IsKleinFour WS := klein _ cW (by
    rintro ⟨x, hx⟩
    have : ∀ y ∈ W1, y ^ 2 = 1 := by decide
    exact Subtype.ext (this x hx))
  have nV : VS.Normal := ⟨fun x hx g => by
    have : ∀ x ∈ Vs, ∀ g : P4, g * x * g⁻¹ ∈ Vs := by decide
    exact this x hx g⟩
  have conjW : ∀ (g : P4) (T : Finset P4) (hT), W1.image (fun y => g * y * g⁻¹) = T →
      WS.map (MulAut.conj g).toMonoidHom = fsub T hT := by
    intro g T hT e
    ext x
    rw [WS, map_conj_fsub, e, mem_fsub]
  have h2 : W2.card = 4 := by decide
  let X2 : Subgroup P4 := fsub W2 (by unfold W2; decide)
  let X3 : Subgroup P4 := fsub W3 (by unfold W3; decide)
  have img : ∀ g : P4, W1.image (fun y => g * y * g⁻¹) = W1 ∨
      W1.image (fun y => g * y * g⁻¹) = W2 ∨ W1.image (fun y => g * y * g⁻¹) = W3 := by decide
  have range : (Set.range fun g : P4 => WS.map (MulAut.conj g).toMonoidHom) = {WS, X2, X3} := by
    apply Set.Subset.antisymm
    · rintro _ ⟨g, rfl⟩
      rcases img g with e | e | e
      · exact Or.inl (conjW g W1 _ e)
      · exact Or.inr (Or.inl (conjW g W2 _ e))
      · exact Or.inr (Or.inr (conjW g W3 _ e))
    · rintro H (rfl | rfl | rfl)
      · exact ⟨1, conjW 1 W1 _ (by decide)⟩
      · exact ⟨swap 1 2, conjW _ W2 _ (by decide)⟩
      · exact ⟨swap 1 3, conjW _ W3 _ (by decide)⟩
  have d12 : WS ≠ X2 := fun e => by
    have : swap (0 : Fin 4) 1 ∈ X2 := e ▸ (show swap (0 : Fin 4) 1 ∈ W1 by decide)
    exact absurd (show swap (0 : Fin 4) 1 ∈ W2 from this) (by decide)
  have d13 : WS ≠ X3 := fun e => by
    have : swap (0 : Fin 4) 1 ∈ X3 := e ▸ (show swap (0 : Fin 4) 1 ∈ W1 by decide)
    exact absurd (show swap (0 : Fin 4) 1 ∈ W3 from this) (by decide)
  have d23 : X2 ≠ X3 := fun e => by
    have : swap (0 : Fin 4) 2 ∈ X3 := e ▸ (show swap (0 : Fin 4) 2 ∈ W2 by decide)
    exact absurd (show swap (0 : Fin 4) 2 ∈ W3 from this) (by decide)
  have notV : ∀ g : P4, WS.map (MulAut.conj g).toMonoidHom ≠ VS := by
    intro g e
    have : WS = VS := by
      have h := congrArg (fun H : Subgroup P4 => H.map (MulAut.conj g⁻¹).toMonoidHom) e
      simp only [map_map] at h
      have one : (MulAut.conj g⁻¹).toMonoidHom.comp (MulAut.conj g).toMonoidHom
          = MonoidHom.id P4 := by
        ext x : 1
        simp [mul_assoc]
      have := nV
      rw [one, map_id, map_conj_of_normal] at h
      exact h
    have m : swap (0 : Fin 4) 1 ∈ VS := this ▸ (show swap (0 : Fin 4) 1 ∈ W1 by decide)
    exact absurd (show swap (0 : Fin 4) 1 ∈ Vs from m) (by decide)
  refine ⟨key, ?_, ⟨VS, WS, cV, cW, kV, kW, fun _ => Iff.rfl, fun _ => Iff.rfl, nV,
    fun g => ?_, ?_, notV⟩, ?_⟩
  · intro G _ _ hG H K e
    have pos : 0 < Nat.card G := Nat.card_pos
    have dich : ∀ L : Subgroup G, Nat.card L = 1 ∨ Nat.card L = Nat.card G := by
      intro L
      have d := L.card_subgroup_dvd_card
      have h : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 := by omega
      rcases h with h | h | h <;> rw [h] at d ⊢
      · exact Or.inl (Nat.dvd_one.1 d)
      · exact (Nat.dvd_prime Nat.prime_two).1 d
      · exact (Nat.dvd_prime Nat.prime_three).1 d
    rcases dich H with h | h
    · rw [eq_bot_of_card_eq H h, eq_bot_of_card_eq K (e ▸ h)]
    · rw [eq_top_of_card_eq H h, eq_top_of_card_eq K (e ▸ h)]
  · have := nV
    exact map_conj_of_normal _ _
  · rw [range, Set.ncard_insert_of_notMem (by simp [d12, d13]), Set.ncard_pair d23]
  · intro h
    obtain ⟨A, B, C, ab, -, -, -, ⟨ca, cb, -⟩, -, nc⟩ := key
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := h V4 2 Nat.prime_two A B (IsPGroup.of_card (n := 1) (by rw [ca, pow_one]))
      (IsPGroup.of_card (n := 1) (by rw [cb, pow_one])) (ca.trans cb.symm)
    exact (nc g).1 hg

/-! ### Order 55 -/

abbrev Z11 := ZMod 11

/-- The maps `x ↦ a x + b` of `ℤ/11` with `a ^ 5 = 1`. -/
def G55 : Subgroup (Perm Z11) where
  carrier := {σ | ∃ a b : Z11, a ^ 5 = 1 ∧ ∀ x, σ x = a * x + b}
  one_mem' := ⟨1, 0, one_pow _, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨a, b, ha, hf⟩ ⟨c, d, hc, hg⟩
    refine ⟨a * c, a * d + b, by rw [mul_pow, ha, hc, one_mul], fun x => ?_⟩
    rw [Perm.mul_apply, hg, hf]; ring
  inv_mem' := by
    rintro f ⟨a, b, ha, hf⟩
    refine ⟨a ^ 4, -(a ^ 4 * b), by rw [← pow_mul, mul_comm, pow_mul, ha, one_pow], fun x => ?_⟩
    rw [Perm.inv_eq_iff_eq, hf]
    have e : a * a ^ 4 = 1 := by rw [← pow_succ', ha]
    linear_combination (-(x - b)) * e

abbrev Sq := {a : Z11 // a ^ 5 = 1}

def aff (v : Sq × Z11) : G55 :=
  ⟨{ toFun := fun x => v.1.1 * x + v.2
     invFun := fun x => v.1.1 ^ 4 * (x - v.2)
     left_inv := fun x => by
       have e : v.1.1 ^ 4 * v.1.1 = 1 := by rw [← pow_succ, v.1.2]
       linear_combination x * e
     right_inv := fun x => by
       have e : v.1.1 * v.1.1 ^ 4 = 1 := by rw [← pow_succ', v.1.2]
       linear_combination (x - v.2) * e },
    v.1.1, v.2, v.1.2, fun _ => rfl⟩

@[simp] lemma aff_apply (v : Sq × Z11) (x : Z11) : (aff v).1 x = v.1.1 * x + v.2 := rfl

lemma aff_bij : Function.Bijective aff := by
  constructor
  · rintro ⟨⟨a, ha⟩, b⟩ ⟨⟨c, hc⟩, d⟩ e
    have h0 := congrArg (fun f : G55 => f.1 0) e
    have h1 := congrArg (fun f : G55 => f.1 1) e
    simp only [aff_apply, mul_zero, zero_add, mul_one] at h0 h1
    subst h0
    have : a = c := add_right_cancel h1
    subst this; rfl
  · rintro ⟨σ, a, b, ha, h⟩
    exact ⟨(⟨a, ha⟩, b), Subtype.ext (Equiv.ext fun x => (h x).symm)⟩

noncomputable def e55 : Sq × Z11 ≃ G55 := Equiv.ofBijective aff aff_bij

instance : Fact (Nat.Prime 11) := ⟨by norm_num⟩

lemma card55 : Nat.card G55 = 55 := by
  rw [← Nat.card_congr e55, Nat.card_eq_fintype_card]; decide

lemma fix_unique (f : G55) (a b : Z11) (h : ∀ x, f.1 x = a * x + b) (ha : a ≠ 1) :
    ∃! x, f.1 x = x := by
  have h1 : (1 : Z11) - a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
  refine ⟨b * (1 - a)⁻¹, ?_, fun y hy => ?_⟩
  · change f.1 _ = _
    have e := inv_mul_cancel₀ h1
    rw [h]
    linear_combination (-b) * e
  · change f.1 y = y at hy
    rw [h] at hy
    rw [eq_mul_inv_iff_mul_eq₀ h1]
    linear_combination (-1 : Z11) * hy

lemma pow5 (f : G55) : f ^ 5 = 1 ↔ (∃ v : Sq × Z11, f = aff v ∧ (v.1.1 ≠ 1 ∨ v.2 = 0)) := by
  obtain ⟨⟨⟨a, ha⟩, b⟩, rfl⟩ := aff_bij.2 f
  have it : ∀ x : Z11, ((aff (⟨a, ha⟩, b)) ^ 5).1 x
      = a ^ 5 * x + b * (a ^ 4 + a ^ 3 + a ^ 2 + a + 1) := by
    intro x
    have : ((aff (⟨a, ha⟩, b)) ^ 5).1 x
        = a * (a * (a * (a * (a * x + b) + b) + b) + b) + b := rfl
    rw [this]; ring
  have key : (aff (⟨a, ha⟩, b)) ^ 5 = 1 ↔ b * (a ^ 4 + a ^ 3 + a ^ 2 + a + 1) = 0 := by
    constructor
    · intro h
      have := congrArg (fun f : G55 => f.1 0) h
      simp only [it, mul_zero, zero_add] at this
      exact this
    · intro h
      refine Subtype.ext (Equiv.ext fun x => ?_)
      rw [it, h, ha, one_mul, add_zero]; rfl
  have dec : ∀ a b : Z11, a ^ 5 = 1 → (b * (a ^ 4 + a ^ 3 + a ^ 2 + a + 1) = 0 ↔ (a ≠ 1 ∨ b = 0)) := by
    decide
  rw [key, dec a b ha]
  constructor
  · intro h; exact ⟨_, rfl, h⟩
  · rintro ⟨v, e, h⟩
    rw [← aff_bij.1 e] at h; exact h

lemma order5 (v : Sq × Z11) : orderOf (aff v) = 5 ↔ v.1.1 ≠ 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [orderOf_eq_prime_iff, pow5]
  have one : aff v = 1 ↔ v.1.1 = 1 ∧ v.2 = 0 := by
    have : aff (⟨1, one_pow _⟩, 0) = 1 :=
      Subtype.ext (Equiv.ext fun x => by simp)
    rw [← this, aff_bij.1.eq_iff]
    simp [Prod.ext_iff, Subtype.ext_iff]
  constructor
  · rintro ⟨⟨w, e, h⟩, h1⟩ c
    rw [← aff_bij.1 e] at h
    exact h1 (one.2 ⟨c, h.resolve_left (not_not.2 c)⟩)
  · intro h
    exact ⟨⟨v, rfl, Or.inl h⟩, fun c => h (one.1 c).1⟩

lemma sylow5_55 (P : Sylow 5 G55) : Nat.card (P : Subgroup G55) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact Arche.Lessons.Sol.L5.B26.sylow_card_prime (m := 11) card55 (by decide) P

lemma n5_55 : Nat.card (Sylow 5 G55) = 11 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h := Arche.Lessons.Sol.L5.B26.card_order_eq (G := G55) (p := 5) sylow5_55
  have c : Nat.card {f : G55 // orderOf f = 5} = 44 := by
    have e := Nat.card_congr (e55.subtypeEquiv (p := fun v : Sq × Z11 => v.1.1 ≠ 1)
      (q := fun f => orderOf f = 5) (fun v => (order5 v).symm))
    rw [← e, Nat.card_eq_fintype_card]; decide
  omega

/-- The translations. -/
def T55 : Subgroup G55 where
  carrier := {f | ∃ b : Z11, ∀ x, f.1 x = x + b}
  one_mem' := ⟨0, fun x => by simp⟩
  mul_mem' := by
    rintro f g ⟨b, hf⟩ ⟨d, hg⟩
    refine ⟨d + b, fun x => ?_⟩
    change f.1 (g.1 x) = _
    rw [hg, hf, add_assoc]
  inv_mem' := by
    rintro f ⟨b, hf⟩
    refine ⟨-b, fun x => ?_⟩
    change (f.1)⁻¹ x = _
    rw [Perm.inv_eq_iff_eq, hf, neg_add_cancel_right]

lemma T55_normal : T55.Normal := by
  refine ⟨fun f ⟨b, hf⟩ g => ?_⟩
  obtain ⟨σ, a, c, _, hg⟩ := g
  refine ⟨a * b, fun x => ?_⟩
  change σ (f.1 (σ⁻¹ x)) = x + a * b
  have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
  rw [hf, hg, mul_add, add_right_comm, ← hg, e]

lemma T55_card : Nat.card T55 = 11 := by
  have : Function.Bijective (fun b : Z11 => (⟨aff (⟨1, one_pow _⟩, b),
      b, fun x => by simp⟩ : T55)) := by
    constructor
    · intro b d e
      have := congrArg (fun f : T55 => f.1.1 0) e
      simpa using this
    · rintro ⟨f, b, h⟩
      refine ⟨b, Subtype.ext (Subtype.ext (Equiv.ext fun x => ?_))⟩
      simp [h]
  rw [← Nat.card_eq_of_bijective _ this]; simp

lemma sylow5_lt55 (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 55) :
    Nat.card (Sylow 5 G) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
  have hm := P.not_dvd_index
  have mul := (P : Subgroup G).card_mul_index
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 P.isPGroup'
  rcases Nat.eq_zero_or_pos a with rfl | apos
  · have : (P : Subgroup G) = ⊥ := eq_bot_of_card_eq _ (by simpa using ha)
    have : (P : Subgroup G).Normal := this ▸ inferInstance
    have := Sylow.unique_of_normal P this
    exact Nat.card_unique
  have five : 5 ≤ Nat.card (P : Subgroup G) := by
    rw [ha]; exact Nat.le_self_pow (by omega) 5
  have m11 : (P : Subgroup G).index < 11 := by
    by_contra c
    have := Nat.mul_le_mul five (show 11 ≤ (P : Subgroup G).index by omega)
    omega
  have d := P.card_dvd_index
  have mod := card_sylow_modEq_one 5 G
  have m0 : (P : Subgroup G).index ≠ 0 := index_ne_zero_of_finite
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero m0) d
  unfold Nat.ModEq at mod
  have : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by omega
  rcases this with h | h
  · exact h
  rw [h] at d le
  have i6 : (P : Subgroup G).index = 6 := by omega
  rw [i6] at mul
  have a1 : a = 1 := by
    by_contra c
    have : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [ha, a1] at mul
  exact (Arche.Lessons.Sol.L5.B26.order30 G (by omega)).2

/-- `grp.sylow.false-several-sylow-5-means-simple.witness` -/
theorem severalSylow5Witness :
    (Nat.card G55 = 55 ∧
      (∀ a : Z11, a ^ 5 = 1 ↔ a = 1 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 9) ∧
      (∀ f : G55, ∀ a b : Z11, (∀ x, f.1 x = a * x + b) → a ≠ 1 →
        (∃! x, f.1 x = x) ∧ orderOf f = 5) ∧
      (∀ H : Subgroup G55, Nat.card H = 5 ↔ ∃ x : Z11, H = MulAction.stabilizer G55 x) ∧
      Function.Injective (fun x : Z11 => MulAction.stabilizer G55 x) ∧
      Nat.card (Sylow 5 G55) = 11 ∧
      (∃ N : Subgroup G55, N.Normal ∧ Nat.card N = 11 ∧
        (∀ f : G55, f ∈ N ↔ ∃ b, ∀ x, f.1 x = x + b)) ∧
      ¬ IsSimpleGroup G55) ∧
    (Nat.card (Sylow 5 (Perm (Fin 5))) = 6 ∧ (alternatingGroup (Fin 5)).Normal ∧
      alternatingGroup (Fin 5) ≠ ⊥ ∧ alternatingGroup (Fin 5) ≠ ⊤ ∧
      ¬ IsSimpleGroup (Perm (Fin 5))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 55 → Nat.card (Sylow 5 G) = 1) := by
  have five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ord : ∀ f : G55, ∀ a b : Z11, (∀ x, f.1 x = a * x + b) → a ≠ 1 → orderOf f = 5 := by
    intro f a b h ha
    obtain ⟨⟨⟨c, hc⟩, d⟩, rfl⟩ := aff_bij.2 f
    rw [order5]
    have h0 := h 0
    have h1 := h 1
    simp only [aff_apply, mul_zero, zero_add, mul_one] at h0 h1
    subst h0
    have : c = a := add_right_cancel h1
    exact this ▸ ha
  have memS : ∀ (f : G55) (x : Z11), f ∈ MulAction.stabilizer G55 x ↔ f.1 x = x :=
    fun f x => Iff.rfl
  have cS : ∀ x : Z11, Nat.card (MulAction.stabilizer G55 x) = 5 := by
    intro x
    have h : ∀ v : Sq × Z11, v.2 = x - v.1.1 * x ↔ e55 v ∈ MulAction.stabilizer G55 x := by
      intro v
      rw [memS]
      change _ ↔ v.1.1 * x + v.2 = x
      constructor
      · intro h; rw [h]; ring
      · intro h; linear_combination h
    have e : Sq ≃ {v : Sq × Z11 // v.2 = x - v.1.1 * x} :=
      { toFun := fun a => ⟨(a, x - a.1 * x), rfl⟩
        invFun := fun v => v.1.1
        left_inv := fun _ => rfl
        right_inv := fun v => Subtype.ext (Prod.ext rfl v.2.symm) }
    rw [← Nat.card_congr (e.trans (e55.subtypeEquiv h)), Nat.card_eq_fintype_card]; decide
  have inj : Function.Injective (fun x : Z11 => MulAction.stabilizer G55 x) := by
    intro x y e
    let a : Sq := ⟨3, by decide⟩
    let f := aff (a, x - 3 * x)
    have fx : f.1 x = x := by change 3 * x + (x - 3 * x) = x; ring
    have fy : f.1 y = y := by
      have : f ∈ MulAction.stabilizer G55 x := fx
      change MulAction.stabilizer G55 x = MulAction.stabilizer G55 y at e
      rw [e] at this
      exact this
    have u := fix_unique f 3 (x - 3 * x) (fun _ => rfl) (by decide)
    exact u.unique fx fy
  have syl : ∀ H : Subgroup G55, Nat.card H = 5 ↔ ∃ x : Z11, H = MulAction.stabilizer G55 x := by
    intro H
    constructor
    · intro hH
      have mk : ∀ K : Subgroup G55, Nat.card K = 5 → ∃ P : Sylow 5 G55, (P : Subgroup G55) = K := by
        intro K hK
        refine exists_sylow_of_card (k := 1) K (by rw [hK, pow_one]) ?_
        rw [index_of_card K card55 hK (show 5 * 11 = 55 by norm_num) (by norm_num)]
        decide
      have S : ∀ x : Z11, ∃ P : Sylow 5 G55, (P : Subgroup G55) = MulAction.stabilizer G55 x :=
        fun x => mk _ (cS x)
      choose σ hσ using S
      have σi : Function.Injective σ := fun x y e => inj (by
        simp only [← hσ, e])
      have : Finite (Sylow 5 G55) := inferInstance
      have bij := (Nat.bijective_iff_injective_and_card σ).2 ⟨σi, by rw [n5_55]; simp⟩
      obtain ⟨P, hP⟩ := mk H hH
      obtain ⟨x, hx⟩ := bij.2 P
      exact ⟨x, by rw [← hP, ← hx, hσ]⟩
    · rintro ⟨x, rfl⟩; exact cS x
  have nsimple : ¬ IsSimpleGroup G55 := by
    intro h
    rcases T55_normal.eq_bot_or_eq_top with e | e
    · have := T55_card
      rw [e, card_bot] at this
      omega
    · have := T55_card
      rw [e, card_top, card55] at this
      omega
  have a5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have s5 : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have nb : alternatingGroup (Fin 5) ≠ ⊥ := fun e => by rw [e, card_bot] at a5; omega
  have nt : alternatingGroup (Fin 5) ≠ ⊤ := fun e => by rw [e, card_top, s5] at a5; omega
  refine ⟨⟨card55, by decide, fun f a b h ha => ⟨fix_unique f a b h ha, ord f a b h ha⟩,
    syl, inj, n5_55, ⟨T55, T55_normal, T55_card, fun _ => Iff.rfl⟩, nsimple⟩,
    ⟨?_, inferInstance, nb, nt, fun h => ?_⟩, fun G _ _ h => sylow5_lt55 G h⟩
  · exact Arche.Lessons.Sol.L5.B26.card_sylow_of_count (G := Perm (Fin 5)) (p := 5) (m := 24)
      (c := 6) s5 (by decide) (by decide +kernel)
  · rcases (inferInstance : (alternatingGroup (Fin 5)).Normal).eq_bot_or_eq_top with e | e
    · exact nb e
    · exact nt e

/-! ### Sylow `2`-subgroups of symmetric groups -/

lemma sylow_equiv_of_injective {G H : Type*} [Group G] [Finite G] [Group H] {p k m : ℕ}
    [Fact p.Prime] (f : H →* G) (hf : Function.Injective f) (hH : Nat.card H = p ^ k)
    (hG : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) (P : Sylow p G) : Nonempty (P ≃* H) := by
  have c : Nat.card f.range = p ^ k := by
    rw [← hH]; exact (Nat.card_congr (MonoidHom.ofInjective hf).toEquiv).symm
  have i : f.range.index = m := index_of_card _ hG c rfl (pow_pos (Nat.Prime.pos Fact.out) _)
  obtain ⟨Q, hQ⟩ := exists_sylow_of_card (k := k) f.range c (i ▸ hm)
  exact ⟨(P.equiv Q).trans ((MulEquiv.subgroupCongr hQ).trans (MonoidHom.ofInjective hf).symm)⟩

section
variable {n : ℕ} (ρ σ : Perm (Fin n))
def dfun : DihedralGroup 4 → Perm (Fin n)
  | .r i => ρ ^ i.val
  | .sr i => σ * ρ ^ i.val
end

def rot4 : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
def rot5 : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3
def rot6 : Perm (Fin 6) := swap 0 1 * swap 1 2 * swap 2 3

def d4in4 : DihedralGroup 4 →* Perm (Fin 4) :=
  MonoidHom.mk' (dfun rot4 (swap 0 2)) (by unfold rot4; decide +kernel)
def d4in5 : DihedralGroup 4 →* Perm (Fin 5) :=
  MonoidHom.mk' (dfun rot5 (swap 0 2)) (by unfold rot5; decide +kernel)

abbrev C2 := Multiplicative (ZMod 2)
def d4in6 : DihedralGroup 4 × C2 →* Perm (Fin 6) :=
  MonoidHom.mk' (fun x => dfun rot6 (swap 0 2) x.1 * swap 4 5 ^ (Multiplicative.toAdd x.2).val)
    (by unfold rot6; decide +kernel)

lemma two_pow_le {n k : ℕ} (σ : Perm (Fin n)) (h : orderOf σ = 2 ^ (k + 1)) : 2 ^ (k + 1) ≤ n := by
  have l : σ.cycleType.lcm = 2 ^ (k + 1) := by rw [Perm.lcm_cycleType, h]
  have mem : 2 ^ (k + 1) ∈ σ.cycleType := by
    by_contra c
    have : σ.cycleType.lcm ∣ 2 ^ k := by
      rw [Multiset.lcm_dvd]
      intro b hb
      have d : b ∣ 2 ^ (k + 1) := l ▸ Multiset.dvd_lcm hb
      obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 d
      refine Nat.pow_dvd_pow 2 ?_
      have : j ≠ k + 1 := fun e => c (e ▸ hb)
      omega
    rw [l, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at this
    omega
  have := Multiset.le_sum_of_mem mem
  rw [Perm.sum_cycleType] at this
  exact this.trans ((Finset.card_le_univ _).trans (by simp))

lemma two_pow_dvd (r : ℕ) : 2 ^ (2 ^ r - 1) ∣ (2 ^ r)! := by
  induction r with
  | zero => simp
  | succ r ih =>
    have pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 ^ r ≤ 2 * 2 ^ r by omega)
    rw [show 2 * 2 ^ r - 2 ^ r = 2 ^ r by omega] at h
    have c : 2 ∣ (2 * 2 ^ r).choose (2 ^ r) := by
      have := Nat.two_dvd_centralBinom_of_one_le pos
      rwa [Nat.centralBinom_eq_two_mul_choose] at this
    rw [pow_succ', ← h, show 2 * 2 ^ r - 1 = 1 + (2 ^ r - 1) + (2 ^ r - 1) by omega, pow_add, pow_add,
      pow_one]
    exact mul_dvd_mul (mul_dvd_mul c ih) ih

lemma not_dihedral (n : ℕ) (hn : 6 ≤ n) (P : Sylow 2 (Perm (Fin n))) (k : ℕ) :
    ¬ Nonempty (P ≃* DihedralGroup k) := by
  rintro ⟨e⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have s : Nat.card (Perm (Fin n)) = n ! := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  set a := (Nat.card (Perm (Fin n))).factorization 2 with ha
  have cP : Nat.card P = 2 ^ a := P.card_eq_multiplicity
  have low : ∀ b, 2 ^ b ∣ n ! → b ≤ a := fun b h => by
    rw [ha, s]
    exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.factorial_ne_zero n)).1 h
  have big : 4 ≤ a ∧ n < 2 ^ (a - 1) := by
    set r := Nat.log 2 n with hr
    have lo : 2 ^ r ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hi : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have r2 : 2 ≤ r := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have bnd : 2 ^ r - 1 ≤ a := by
      exact low _ (dvd_trans (two_pow_dvd r) (Nat.factorial_dvd_factorial lo))
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · have r' : r = 2 := by omega
      rw [r'] at hi
      have a4 : 4 ≤ a := by
        apply low
        exact dvd_trans (by decide : 2 ^ 4 ∣ 6 !) (Nat.factorial_dvd_factorial hn)
      have : 2 ^ 3 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have g : ∀ m, 3 ≤ m → m + 3 ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m _ ih => rw [pow_succ]; omega
      have := g r h3
      have : 2 ^ (r + 1) ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨by omega, by omega⟩
  have cD : Nat.card (DihedralGroup k) = 2 ^ a := by rw [← cP]; exact (Nat.card_congr e.toEquiv).symm
  rw [DihedralGroup.nat_card] at cD
  have kk : k = 2 ^ (a - 1) := by
    have : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have o : orderOf ((e.symm (DihedralGroup.r 1) : P) : Perm (Fin n)) = 2 ^ (a - 2 + 1) := by
    rw [orderOf_coe, e.symm.orderOf_eq, DihedralGroup.orderOf_r_one, kk]
    congr 1; omega
  have := two_pow_le _ o
  rw [show a - 2 + 1 = a - 1 by omega] at this
  omega

lemma lcm2 : ∀ a b : Fin 9, a.val + b.val ≤ 8 → Nat.lcm a.val b.val ≤ 15 := by decide +kernel
lemma lcm3 : ∀ a b c : Fin 9, a.val + b.val + c.val ≤ 8 → 2 ≤ a.val → 2 ≤ b.val → 2 ≤ c.val →
    Nat.lcm a.val (Nat.lcm b.val c.val) ≤ 15 := by decide +kernel
lemma lcm4 : ∀ a b c d : Fin 9, a.val + b.val + c.val + d.val ≤ 8 → 2 ≤ a.val → 2 ≤ b.val →
    2 ≤ c.val → 2 ≤ d.val →
    Nat.lcm a.val (Nat.lcm b.val (Nat.lcm c.val d.val)) ≤ 15 := by decide +kernel

lemma order_le_15 (σ : Perm (Fin 8)) : orderOf σ ≤ 15 := by
  have sum : σ.cycleType.sum ≤ 8 := by
    rw [Perm.sum_cycleType]; exact (Finset.card_le_univ _).trans (by simp)
  have two : ∀ b ∈ σ.cycleType, 2 ≤ b := fun b hb => Perm.two_le_of_mem_cycleType hb
  have key : ∀ l : List ℕ, l.sum ≤ 8 → (∀ b ∈ l, 2 ≤ b) → (l : Multiset ℕ).lcm ≤ 15 := by
    intro l hs h2
    have len : ∀ l : List ℕ, (∀ b ∈ l, 2 ≤ b) → 2 * l.length ≤ l.sum := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        intro h
        have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
        have := h x List.mem_cons_self
        simp only [List.length_cons, List.sum_cons]; omega
    have := len l h2
    match l, hs, h2, this with
    | [], _, _, _ => simp
    | [a], hs, _, _ =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hs
      change Multiset.lcm (a ::ₘ 0) ≤ 15
      simp only [Multiset.lcm_cons, Multiset.lcm_zero, lcm_one_right, normalize_eq]
      omega
    | [a, b], hs, _, _ =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hs
      change Multiset.lcm (a ::ₘ b ::ₘ 0) ≤ 15
      simp only [Multiset.lcm_cons, Multiset.lcm_zero, lcm_one_right, normalize_eq]
      exact lcm2 ⟨a, by omega⟩ ⟨b, by omega⟩ hs
    | [a, b, c], hs, h2, _ =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hs
      have ha := h2 a (by simp)
      have hb := h2 b (by simp)
      have hc := h2 c (by simp)
      change Multiset.lcm (a ::ₘ b ::ₘ c ::ₘ 0) ≤ 15
      simp only [Multiset.lcm_cons, Multiset.lcm_zero, lcm_one_right, normalize_eq]
      exact lcm3 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ (by simp only; omega) ha hb hc
    | [a, b, c, d], hs, h2, _ =>
      simp only [List.sum_cons, List.sum_nil, add_zero] at hs
      have ha := h2 a (by simp)
      have hb := h2 b (by simp)
      have hc := h2 c (by simp)
      have hd := h2 d (by simp)
      change Multiset.lcm (a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0) ≤ 15
      simp only [Multiset.lcm_cons, Multiset.lcm_zero, lcm_one_right, normalize_eq]
      exact lcm4 ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ ⟨d, by omega⟩ (by simp only; omega)
        ha hb hc hd
    | _ :: _ :: _ :: _ :: _ :: _, hs, _, h =>
      simp only [List.length_cons] at h
      omega
  have := key σ.cycleType.toList (by rwa [Multiset.sum_toList])
    (fun b hb => two b (Multiset.mem_toList.1 hb))
  rwa [Multiset.coe_toList, Perm.lcm_cycleType] at this

lemma centre16 : Nat.card (center (DihedralGroup 4 × C2)) = 4 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma centreD8 : Nat.card (center (DihedralGroup 8)) = 2 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- `grp.sylow.false-sylow-2-of-sn-is-dihedral.witness` -/
theorem dihedralWitness :
    (∀ P : Sylow 2 (Perm (Fin 6)), Nat.card P = 16 ∧
      Nonempty (P ≃* DihedralGroup 4 × C2) ∧ Nat.card (center P) = 4 ∧
      ¬ Nonempty (P ≃* DihedralGroup 8)) ∧
    Nat.card (center (DihedralGroup 8)) = 2 ∧
    (∀ x : Perm (Fin 6), orderOf x ≠ 8) ∧
    (∀ P : Sylow 2 (Perm (Fin 4)), Nonempty (P ≃* DihedralGroup 4)) ∧
    (∀ P : Sylow 2 (Perm (Fin 5)), Nonempty (P ≃* DihedralGroup 4)) ∧
    (∀ n, 6 ≤ n → ∀ P : Sylow 2 (Perm (Fin n)), ∀ k, ¬ Nonempty (P ≃* DihedralGroup k)) ∧
    ((∀ P : Sylow 2 (Perm (Fin 8)), Nat.card P = 128) ∧ ∀ x : Perm (Fin 8), orderOf x ≤ 15) ∧
    ¬ (∀ n, 4 ≤ n → ∀ P : Sylow 2 (Perm (Fin n)), ∃ k, Nonempty (P ≃* DihedralGroup k)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have s : ∀ n, Nat.card (Perm (Fin n)) = n ! := fun n => by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have c16 : Nat.card (DihedralGroup 4 × C2) = 2 ^ 4 := by
    rw [Nat.card_prod, DihedralGroup.nat_card]; simp
  have c8 : Nat.card (DihedralGroup 4) = 2 ^ 3 := by rw [DihedralGroup.nat_card]; rfl
  have i4 : Function.Injective d4in4 := by unfold d4in4 rot4; decide +kernel
  have i5 : Function.Injective d4in5 := by unfold d4in5 rot5; decide +kernel
  have i6 : Function.Injective d4in6 := by unfold d4in6 rot6; decide +kernel
  have six : ∀ P : Sylow 2 (Perm (Fin 6)), Nat.card P = 16 ∧
      Nonempty (P ≃* DihedralGroup 4 × C2) ∧ Nat.card (center P) = 4 ∧
      ¬ Nonempty (P ≃* DihedralGroup 8) := by
    intro P
    obtain ⟨e⟩ := sylow_equiv_of_injective (m := 45) d4in6 i6 c16
      (by rw [s]; decide) (by decide) P
    refine ⟨(Nat.card_congr e.toEquiv).trans c16, ⟨e⟩, ?_, not_dihedral 6 le_rfl P 8⟩
    exact (Nat.card_congr (Subgroup.centerCongr e).toEquiv).trans centre16
  refine ⟨six, centreD8, ?_,
    fun P => sylow_equiv_of_injective (m := 3) d4in4 i4 c8 (by rw [s]; decide) (by decide) P,
    fun P => sylow_equiv_of_injective (m := 15) d4in5 i5 c8 (by rw [s]; decide) (by decide) P,
    not_dihedral, ⟨fun P => ?_, order_le_15⟩, fun h => ?_⟩
  · intro x h
    have := two_pow_le (k := 2) x h
    omega
  · have m : (Nat.card (Perm (Fin 8))).factorization 2 = 7 := by
      rw [s]
      have a : 2 ^ 7 ∣ 8 ! := by decide
      have b : ¬ 2 ^ 8 ∣ 8 ! := by decide
      rw [Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (Nat.factorial_ne_zero 8)] at a b
      omega
    rw [P.card_eq_multiplicity, m]; rfl
  · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := Perm (Fin 6))
    obtain ⟨k, hk⟩ := h 6 (by norm_num) P
    exact not_dihedral 6 le_rfl P k hk

/-! ### The count of Sylow subgroups of a subgroup -/

abbrev A5 := alternatingGroup (Fin 5)

def H12 : Subgroup A5 where
  carrier := {g | g.1 4 = 4}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    change a.1 (b.1 4) = 4
    rw [show b.1 4 = 4 from hb]; exact ha
  inv_mem' := by
    intro a ha
    change (a.1)⁻¹ 4 = 4
    rw [Perm.inv_eq_iff_eq]; exact (show a.1 4 = 4 from ha).symm

instance : DecidablePred (· ∈ H12) := fun g => inferInstanceAs (Decidable (g.1 4 = 4))

def a3 : A5 := ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩
def b2 : A5 := ⟨swap 0 1 * swap 3 4, Perm.mem_alternatingGroup.2 (by decide)⟩
def S6set : Finset A5 := {1, a3, a3 * a3, b2, a3 * b2, a3 * a3 * b2}
lemma S6ok : (1 : A5) ∈ S6set ∧ (∀ a ∈ S6set, ∀ b ∈ S6set, a * b ∈ S6set) ∧ ∀ a ∈ S6set, a⁻¹ ∈ S6set := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
def H6 : Subgroup A5 := fsub S6set S6ok
instance : DecidablePred (· ∈ H6) := fun g => inferInstanceAs (Decidable (g ∈ S6set))

def V5set : Finset A5 := {1, ⟨swap 0 1 * swap 2 3, Perm.mem_alternatingGroup.2 (by decide)⟩, ⟨swap 0 2 * swap 1 3, Perm.mem_alternatingGroup.2 (by decide)⟩,
  ⟨swap 0 3 * swap 1 2, Perm.mem_alternatingGroup.2 (by decide)⟩}
lemma V5ok : (1 : A5) ∈ V5set ∧ (∀ a ∈ V5set, ∀ b ∈ V5set, a * b ∈ V5set) ∧ ∀ a ∈ V5set, a⁻¹ ∈ V5set := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
def V5 : Subgroup A5 := fsub V5set V5ok

/-- `grp.sylow.false-sylow-count-divides.witness` -/
theorem countDividesWitness :
    (Nat.card H12 = 12 ∧ (∀ g : A5, g ∈ H12 ↔ g.1 4 = 4) ∧
      Nat.card (Sylow 3 H12) = 4 ∧ Nat.card (Sylow 3 A5) = 10 ∧ ¬ 4 ∣ 10) ∧
    (H6 = closure {a3, b2} ∧ Nat.card H6 = 6 ∧ Nat.card (Sylow 2 H6) = 3 ∧
      Nat.card (Sylow 2 A5) = 5 ∧ ¬ 3 ∣ 5) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (p : ℕ), p.Prime →
      Nat.card (Sylow p H) ∣ Nat.card (Sylow p G)) := by
  have t : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have t2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have a5 : Nat.card A5 = 60 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
  have h12 : Nat.card H12 = 12 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  have h6 : Nat.card H6 = 6 := by rw [H6, card_fsub]; unfold S6set a3 b2; decide +kernel
  have n3H : Nat.card (Sylow 3 H12) = 4 :=
    Arche.Lessons.Sol.L5.B26.card_sylow_of_count (p := 3) (m := 4) (c := 4) h12 (by decide)
      (by decide +kernel)
  have n3 : Nat.card (Sylow 3 A5) = 10 :=
    Arche.Lessons.Sol.L5.B26.card_sylow_of_count (p := 3) (m := 20) (c := 10) a5 (by decide)
      (by decide +kernel)
  have n2H : Nat.card (Sylow 2 H6) = 3 :=
    Arche.Lessons.Sol.L5.B26.card_sylow_of_count (p := 2) (m := 3) (c := 3) h6 (by decide)
      (by unfold H6 S6set a3 b2; decide +kernel)
  have n2 : Nat.card (Sylow 2 A5) = 5 := by
    have v : Nat.card V5 = 4 := by rw [V5, card_fsub]; unfold V5set; decide +kernel
    have i : V5.index = 15 := index_of_card _ a5 v (by norm_num) (by norm_num)
    obtain ⟨P, hP⟩ := exists_sylow_of_card (p := 2) (k := 2) V5 v (by rw [i]; decide)
    have key : ∀ g : A5, (∀ x ∈ V5set, g * x * g⁻¹ ∈ V5set) ↔ g.1 4 = 4 := by
      unfold V5set; decide +kernel
    have nz : normalizer ((P : Subgroup A5) : Set A5) = H12 := by
      rw [hP]
      ext g
      rw [V5, mem_norm]
      exact key g
    exact P.card_eq_index_normalizer.trans
      ((congrArg Subgroup.index nz).trans (index_of_card _ a5 h12 (by norm_num) (by norm_num)))
  have cl : H6 = closure {a3, b2} := by
    apply le_antisymm
    · intro x hx
      have ha : a3 ∈ closure {a3, b2} := subset_closure (Set.mem_insert _ _)
      have hb : b2 ∈ closure {a3, b2} := subset_closure (Set.mem_insert_of_mem _ rfl)
      change x ∈ S6set at hx
      simp only [S6set, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact one_mem _
      · exact ha
      · exact mul_mem ha ha
      · exact hb
      · exact mul_mem ha hb
      · exact mul_mem (mul_mem ha ha) hb
    · rw [closure_le]
      rintro x (rfl | rfl)
      · change a3 ∈ S6set
        unfold S6set; simp
      · change b2 ∈ S6set
        unfold S6set; simp
  refine ⟨⟨h12, fun _ => Iff.rfl, n3H, n3, by decide⟩, ⟨cl, h6, n2H, n2, by decide⟩, fun h => ?_⟩
  have := h A5 H12 3 Nat.prime_three
  rw [n3H, n3] at this
  exact absurd this (by decide)

/-! ### A Sylow intersection of index `p` which is not normal -/

def Da : Finset (Perm (Fin 5)) := Finset.univ.image d4in5
def Db : Finset (Perm (Fin 5)) := Da.image fun x => swap 2 3 * x * (swap 2 3)⁻¹
def V' : Finset (Perm (Fin 5)) := {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

/-- `grp.sylow.false-sylow-intersection-is-normal.witness` -/
theorem intersectionWitness :
    ∃ P Q : Sylow 2 (Perm (Fin 5)),
      (∀ x, x ∈ (P : Subgroup (Perm (Fin 5))) ↔ x ∈ Da) ∧
      (∀ x, x ∈ (Q : Subgroup (Perm (Fin 5))) ↔ x ∈ Db) ∧
      (∀ x ∈ Da, x 4 = 4) ∧ (∀ x ∈ Db, x 4 = 4) ∧
      Nat.card P = 8 ∧ Nat.card Q = 8 ∧ Nat.card (Sylow 2 (Perm (Fin 5))) = 15 ∧
      (let V := (P : Subgroup (Perm (Fin 5))) ⊓ (Q : Subgroup (Perm (Fin 5)));
        (∀ x, x ∈ V ↔ x ∈ V') ∧ V.relIndex P = 2 ∧ V.relIndex Q = 2 ∧ ¬ V.Normal ∧
        (∀ g, g ∈ normalizer (V : Set (Perm (Fin 5))) ↔ g 4 = 4) ∧
        Nat.card (normalizer (V : Set (Perm (Fin 5)))) = 24 ∧
        (normalizer (V : Set (Perm (Fin 5)))).index = 5) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have s5 : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have hDa : (1 : Perm (Fin 5)) ∈ Da ∧ (∀ a ∈ Da, ∀ b ∈ Da, a * b ∈ Da) ∧ ∀ a ∈ Da, a⁻¹ ∈ Da := by
    unfold Da d4in5 rot5; decide +kernel
  have hDb : (1 : Perm (Fin 5)) ∈ Db ∧ (∀ a ∈ Db, ∀ b ∈ Db, a * b ∈ Db) ∧ ∀ a ∈ Db, a⁻¹ ∈ Db := by
    unfold Db Da d4in5 rot5; decide +kernel
  have hV : (1 : Perm (Fin 5)) ∈ V' ∧ (∀ a ∈ V', ∀ b ∈ V', a * b ∈ V') ∧ ∀ a ∈ V', a⁻¹ ∈ V' := by
    unfold V'; decide +kernel
  have ca : Nat.card (fsub Da hDa) = 8 := by
    rw [card_fsub]; unfold Da d4in5 rot5; decide +kernel
  have cb : Nat.card (fsub Db hDb) = 8 := by
    rw [card_fsub]; unfold Db Da d4in5 rot5; decide +kernel
  have cv : Nat.card (fsub V' hV) = 4 := by rw [card_fsub]; unfold V'; decide +kernel
  have ia : (fsub Da hDa).index = 15 := index_of_card _ s5 ca (by norm_num) (by norm_num)
  have ib : (fsub Db hDb).index = 15 := index_of_card _ s5 cb (by norm_num) (by norm_num)
  obtain ⟨P, hP⟩ := exists_sylow_of_card (p := 2) (k := 3) _ ca (by rw [ia]; decide)
  obtain ⟨Q, hQ⟩ := exists_sylow_of_card (p := 2) (k := 3) _ cb (by rw [ib]; decide)
  have self : ∀ g : Perm (Fin 5), (∀ x ∈ Da, g * x * g⁻¹ ∈ Da) → g ∈ Da := by
    unfold Da d4in5 rot5; decide +kernel
  have n15 : Nat.card (Sylow 2 (Perm (Fin 5))) = 15 := by
    have nz : normalizer ((P : Subgroup (Perm (Fin 5))) : Set (Perm (Fin 5))) = fsub Da hDa := by
      rw [hP]
      refine le_antisymm (fun g hg => ?_) le_normalizer
      exact self g ((mem_norm _ _ _).1 hg)
    exact P.card_eq_index_normalizer.trans ((congrArg Subgroup.index nz).trans ia)
  have inter : fsub Da hDa ⊓ fsub Db hDb = fsub V' hV := by
    have : Da ∩ Db = V' := by unfold Db Da V' d4in5 rot5; decide +kernel
    ext x
    rw [mem_inf, mem_fsub, mem_fsub, mem_fsub, ← this, Finset.mem_inter]
  have fa : ∀ x ∈ Da, x 4 = 4 := by unfold Da d4in5 rot5; decide +kernel
  have fb : ∀ x ∈ Db, x 4 = 4 := by unfold Db Da d4in5 rot5; decide +kernel
  have rel : ∀ K : Subgroup (Perm (Fin 5)), fsub V' hV ≤ K → Nat.card K = 8 →
      (fsub V' hV).relIndex K = 2 := by
    intro K le cK
    have c : Nat.card ((fsub V' hV).subgroupOf K) = 4 := by
      rw [Nat.card_congr (subgroupOfEquivOfLe le).toEquiv, cv]
    exact index_of_card _ cK c (by norm_num) (by norm_num)
  have key : ∀ g : Perm (Fin 5), (∀ x ∈ V', g * x * g⁻¹ ∈ V') ↔ g 4 = 4 := by
    unfold V'; decide +kernel
  have nz : ∀ g, g ∈ normalizer (fsub V' hV : Set (Perm (Fin 5))) ↔ g 4 = 4 := fun g =>
    (mem_norm _ _ _).trans (key g)
  have cn : Nat.card (normalizer (fsub V' hV : Set (Perm (Fin 5)))) = 24 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight nz), Nat.card_eq_fintype_card]
    decide +kernel
  refine ⟨P, Q, fun x => by rw [hP, mem_fsub], fun x => by rw [hQ, mem_fsub], fa, fb,
    by rw [show Nat.card P = Nat.card (fsub Da hDa) by rw [← hP]]; exact ca,
    by rw [show Nat.card Q = Nat.card (fsub Db hDb) by rw [← hQ]]; exact cb, n15, ?_⟩
  simp only [hP, hQ, inter]
  refine ⟨fun x => Iff.rfl, rel _ (inter ▸ inf_le_left) ca, rel _ (inter ▸ inf_le_right) cb,
    fun h => ?_, nz, cn, index_of_card _ s5 cn (by norm_num) (by norm_num)⟩
  have : (swap 3 4 : Perm (Fin 5)) ∈ normalizer (fsub V' hV : Set (Perm (Fin 5))) := by
    rw [normalizer_eq_top]; exact mem_top _
  exact absurd ((nz _).1 this) (by decide)

/-! ### Sylow subgroups need not meet trivially -/

section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Three conjugates of a self-normalising subgroup of index `3`. -/
lemma three_sylows {p k : ℕ} [Fact p.Prime] (S T U Z : Finset G) (hS) (c : (fsub S hS).index = 3)
    (cS : Nat.card (fsub S hS) = p ^ k) (hp : ¬ p ∣ 3)
    (self : ∀ g : G, (∀ x ∈ S, g * x * g⁻¹ ∈ S) → g ∈ S)
    (img : ∀ g : G, S.image (fun x => g * x * g⁻¹) = S ∨ S.image (fun x => g * x * g⁻¹) = T ∨
      S.image (fun x => g * x * g⁻¹) = U)
    (i1 : S ∩ T = Z) (i2 : S ∩ U = Z) (i3 : T ∩ U = Z) :
    Nat.card (Sylow p G) = 3 ∧ (∀ P : Sylow p G, Nat.card P = p ^ k) ∧
      ∀ P Q : Sylow p G, P ≠ Q → ∀ x : G,
        x ∈ (P : Subgroup G) ⊓ (Q : Subgroup G) ↔ x ∈ Z := by
  obtain ⟨R, hR⟩ := exists_sylow_of_card (p := p) (k := k) _ cS (c ▸ hp)
  have conj : ∀ P : Sylow p G, ∃ W : Finset G, (W = S ∨ W = T ∨ W = U) ∧
      (∀ x, x ∈ (P : Subgroup G) ↔ x ∈ W) := by
    intro P
    obtain ⟨g, hg⟩ := sylow_conj R P
    refine ⟨_, img g, fun x => ?_⟩
    rw [hg, hR, map_conj_fsub]
  refine ⟨?_, fun P => ?_, fun P Q ne x => ?_⟩
  · have nz : normalizer ((R : Subgroup G) : Set G) = fsub S hS := by
      rw [hR]
      exact le_antisymm (fun g hg => self g ((mem_norm _ _ _).1 hg)) le_normalizer
    exact R.card_eq_index_normalizer.trans ((congrArg Subgroup.index nz).trans c)
  · rw [← cS, ← hR]; exact Nat.card_congr (P.equiv R).toEquiv
  · obtain ⟨W, hW, mW⟩ := conj P
    obtain ⟨X, hX, mX⟩ := conj Q
    have ne' : W ≠ X := fun e => ne (Sylow.ext (by ext y; rw [mW, mX, e]))
    have : W ∩ X = Z := by
      rcases hW with rfl | rfl | rfl <;> rcases hX with rfl | rfl | rfl <;>
        first
        | exact absurd rfl ne'
        | assumption
        | (rw [Finset.inter_comm]; assumption)
    rw [mem_inf, mW, mX, ← this, Finset.mem_inter]
end

lemma order_pow_iff {G : Type*} [Group G] [Finite G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) (x : G) :
    (∃ k, orderOf x = p ^ k) ↔ x ^ (p ^ a) = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have d : p ^ k ∣ p ^ a * m := hk ▸ hG ▸ orderOf_dvd_natCard x
    have co : Nat.Coprime (p ^ k) m := Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
    exact orderOf_dvd_iff_pow_eq_one.1 (hk ▸ co.dvd_of_dvd_mul_right d)
  · intro h
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one h)
    exact ⟨k, hk⟩

lemma count_pel {G : Type*} [Group G] [Fintype G] [DecidableEq G] {p a m : ℕ} (hp : p.Prime)
    (hG : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card {x : G // x ≠ 1 ∧ ∃ k, orderOf x = p ^ k} =
      (Finset.univ.filter fun x : G => x ≠ 1 ∧ x ^ (p ^ a) = 1).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [order_pow_iff hp hG hm])

/-- The count `n_p (p ^ a - 1)` is right in every group of order below `12`. -/
lemma small_count (G : Type*) [Group G] [Finite G] (hG : Nat.card G < 12) (p a m : ℕ)
    (hp : p.Prime) (e : Nat.card G = p ^ a * m) (hm : ¬ p ∣ m) :
    Nat.card {x : G // x ≠ 1 ∧ ∃ k, orderOf x = p ^ k} = Nat.card (Sylow p G) * (p ^ a - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have := Fintype.ofFinite G
  have m0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have cS : ∀ P : Sylow p G, Nat.card P = p ^ a := by
    intro P
    rw [P.card_eq_multiplicity, e, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) m0,
      add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have inP : ∀ x : G, (∃ k, orderOf x = p ^ k) → ∃ Q : Sylow p G, x ∈ (Q : Subgroup G) := by
    rintro x ⟨k, hk⟩
    have : IsPGroup p (zpowers x) := IsPGroup.of_card (n := k) (by rw [Nat.card_zpowers, hk])
    obtain ⟨Q, hQ⟩ := this.exists_le_sylow
    exact ⟨Q, hQ (mem_zpowers x)⟩
  have ofP : ∀ Q : Sylow p G, ∀ x : G, x ∈ (Q : Subgroup G) → ∃ k, orderOf x = p ^ k := by
    intro Q x hx
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 Q.isPGroup' ⟨x, hx⟩
    exact ⟨k, by rwa [orderOf_mk] at hk⟩
  by_cases one : Nat.card (Sylow p G) = 1
  · have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 one).1
    rw [one, one_mul]
    have s : Nat.card {x : G // x ≠ 1 ∧ ∃ k, orderOf x = p ^ k}
        = (((P : Subgroup G) : Set G) \ {1}).ncard := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
      simp only [Set.mem_diff, SetLike.mem_coe, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h⟩
        obtain ⟨Q, hQ⟩ := inP x h
        exact ⟨Subsingleton.elim Q P ▸ hQ, h1⟩
      · rintro ⟨h, h1⟩
        exact ⟨h1, ofP P x h⟩
    rw [s, Set.ncard_sdiff_singleton_of_mem (one_mem _), ← Nat.card_coe_set_eq]
    exact congrArg (· - 1) (cS P)
  have mod := card_sylow_modEq_one p G
  have pos : 0 < Nat.card (Sylow p G) := Nat.card_pos
  have np : p + 1 ≤ Nat.card (Sylow p G) := by
    have d : p ∣ Nat.card (Sylow p G) - 1 := (Nat.modEq_iff_dvd' pos).1 mod.symm
    have := Nat.le_of_dvd (by omega) d
    omega
  have a1 : a ≤ 1 := by
    by_contra c
    have big : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos (by omega)
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite) P.card_dvd_index
    have mul := (P : Subgroup G).card_mul_index
    rw [show Nat.card (P : Subgroup G) = p ^ a from cS P] at mul
    have h1 := Nat.mul_le_mul big (np.trans le)
    have h2 : 4 * 3 ≤ p ^ 2 * (p + 1) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hp.two_le 2) (by have := hp.two_le; omega)
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 a1 with rfl | rfl
  · have : (P : Subgroup G) = ⊥ := eq_bot_of_card_eq _ (by simpa using cS P)
    have : (P : Subgroup G).Normal := this ▸ inferInstance
    have := Sylow.unique_of_normal P this
    exact absurd Nat.card_unique one
  have cS' : ∀ Q : Sylow p G, Nat.card (Q : Subgroup G) = p := fun Q => (cS Q).trans (pow_one p)
  rw [pow_one, ← Arche.Lessons.Sol.L5.B26.card_order_eq (G := G) (p := p) cS']
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  constructor
  · rintro ⟨h1, h⟩
    obtain ⟨Q, hQ⟩ := inP x h
    have d := (Q : Subgroup G).orderOf_dvd_natCard hQ
    rw [cS'] at d
    exact ((Nat.dvd_prime hp).1 d).resolve_left (fun c => h1 (orderOf_eq_one_iff.1 c))
  · intro h
    refine ⟨fun c => ?_, 1, by rw [h, pow_one]⟩
    rw [c, orderOf_one] at h
    exact hp.one_lt.ne h

def Ea : Finset P4 := Finset.univ.image d4in4
def Eb : Finset P4 := Ea.image fun x => swap 1 2 * x * (swap 1 2)⁻¹
def Ec : Finset P4 := Ea.image fun x => swap 0 1 * x * (swap 0 1)⁻¹

open DihedralGroup in
def Ma : Finset (DihedralGroup 6) := {r 0, r 3, sr 0, sr 3}
open DihedralGroup in
def Mb : Finset (DihedralGroup 6) := {r 0, r 3, sr 1, sr 4}
open DihedralGroup in
def Mc : Finset (DihedralGroup 6) := {r 0, r 3, sr 2, sr 5}
open QuaternionGroup in
def Na : Finset (QuaternionGroup 3) := {a 0, a 3, xa 0, xa 3}
open QuaternionGroup in
def Nb : Finset (QuaternionGroup 3) := {a 0, a 3, xa 1, xa 4}
open QuaternionGroup in
def Nc : Finset (QuaternionGroup 3) := {a 0, a 3, xa 2, xa 5}

/-- `grp.sylow.false-sylow-subgroups-meet-trivially.witness` -/
theorem meetTriviallyWitness :
    (Nat.card (Sylow 2 P4) = 3 ∧ (∀ P : Sylow 2 P4, Nat.card P = 8) ∧ 3 * (8 - 1) = 21 ∧
      Nat.card {x : P4 // x ≠ 1 ∧ ∃ k, orderOf x = 2 ^ k} = 15 ∧
      Nat.card {x : P4 // orderOf x = 2} = 9 ∧ Nat.card {x : P4 // orderOf x = 4} = 6 ∧
      (∀ P Q : Sylow 2 P4, P ≠ Q → ∀ x,
        x ∈ (P : Subgroup P4) ⊓ (Q : Subgroup P4) ↔ x ∈ Vs) ∧ Vs.card = 4) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧ Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧
      (∀ P : Sylow 2 (DihedralGroup 6), Nat.card P = 4) ∧
      Nat.card {x : DihedralGroup 6 // x ≠ 1 ∧ ∃ k, orderOf x = 2 ^ k} = 7 ∧
      ∃ Z : Finset (DihedralGroup 6), Z.card = 2 ∧ ∀ P Q : Sylow 2 (DihedralGroup 6), P ≠ Q → ∀ x,
        x ∈ (P : Subgroup (DihedralGroup 6)) ⊓ (Q : Subgroup (DihedralGroup 6)) ↔ x ∈ Z) ∧
    (Nat.card (QuaternionGroup 3) = 12 ∧ Nat.card (Sylow 2 (QuaternionGroup 3)) = 3 ∧
      (∀ P : Sylow 2 (QuaternionGroup 3), Nat.card P = 4) ∧
      Nat.card {x : QuaternionGroup 3 // x ≠ 1 ∧ ∃ k, orderOf x = 2 ^ k} = 7 ∧
      ∃ Z : Finset (QuaternionGroup 3), Z.card = 2 ∧ ∀ P Q : Sylow 2 (QuaternionGroup 3), P ≠ Q →
        ∀ x, x ∈ (P : Subgroup (QuaternionGroup 3)) ⊓ (Q : Subgroup (QuaternionGroup 3)) ↔ x ∈ Z) ∧
    3 * (4 - 1) = 9 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 → ∀ p a m : ℕ, p.Prime →
      Nat.card G = p ^ a * m → ¬ p ∣ m →
      Nat.card {x : G // x ≠ 1 ∧ ∃ k, orderOf x = p ^ k} = Nat.card (Sylow p G) * (p ^ a - 1)) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p a m : ℕ), p.Prime →
      Nat.card G = p ^ a * m → ¬ p ∣ m →
      Nat.card {x : G // x ≠ 1 ∧ ∃ k, orderOf x = p ^ k} = Nat.card (Sylow p G) * (p ^ a - 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have s4 : Nat.card P4 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have hE : (1 : P4) ∈ Ea ∧ (∀ a ∈ Ea, ∀ b ∈ Ea, a * b ∈ Ea) ∧ ∀ a ∈ Ea, a⁻¹ ∈ Ea := by
    unfold Ea d4in4 rot4; decide +kernel
  have cE : Nat.card (fsub Ea hE) = 2 ^ 3 := by
    rw [card_fsub]; unfold Ea d4in4 rot4; decide +kernel
  have S4 := three_sylows (p := 2) (k := 3) Ea Eb Ec Vs hE
    (index_of_card _ s4 cE (by norm_num) (by norm_num)) cE (by decide)
    (by unfold Ea d4in4 rot4; decide +kernel) (by unfold Eb Ec Ea d4in4 rot4; decide +kernel)
    (by unfold Eb Ea Vs d4in4 rot4; decide +kernel) (by unfold Ec Ea Vs d4in4 rot4; decide +kernel)
    (by unfold Eb Ec Ea Vs d4in4 rot4; decide +kernel)
  have d12 : Nat.card (DihedralGroup 6) = 12 := DihedralGroup.nat_card
  have hM : (1 : DihedralGroup 6) ∈ Ma ∧ (∀ a ∈ Ma, ∀ b ∈ Ma, a * b ∈ Ma) ∧ ∀ a ∈ Ma, a⁻¹ ∈ Ma := by
    unfold Ma; decide +kernel
  have cM : Nat.card (fsub Ma hM) = 2 ^ 2 := by rw [card_fsub]; unfold Ma; decide +kernel
  have D6 := three_sylows (p := 2) (k := 2) Ma Mb Mc {DihedralGroup.r 0, DihedralGroup.r 3} hM
    (index_of_card _ d12 cM (by norm_num) (by norm_num)) cM (by decide)
    (by unfold Ma; decide +kernel) (by unfold Ma Mb Mc; decide +kernel)
    (by unfold Ma Mb; decide +kernel) (by unfold Ma Mc; decide +kernel)
    (by unfold Mb Mc; decide +kernel)
  have q12 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hN : (1 : QuaternionGroup 3) ∈ Na ∧ (∀ a ∈ Na, ∀ b ∈ Na, a * b ∈ Na) ∧
      ∀ a ∈ Na, a⁻¹ ∈ Na := by
    unfold Na; decide +kernel
  have cN : Nat.card (fsub Na hN) = 2 ^ 2 := by rw [card_fsub]; unfold Na; decide +kernel
  have Q3 := three_sylows (p := 2) (k := 2) Na Nb Nc {QuaternionGroup.a 0, QuaternionGroup.a 3} hN
    (index_of_card _ q12 cN (by norm_num) (by norm_num)) cN (by decide)
    (by unfold Na; decide +kernel) (by unfold Na Nb Nc; decide +kernel)
    (by unfold Na Nb; decide +kernel) (by unfold Na Nc; decide +kernel)
    (by unfold Nb Nc; decide +kernel)
  have p15 : Nat.card {x : P4 // x ≠ 1 ∧ ∃ k, orderOf x = 2 ^ k} = 15 := by
    rw [count_pel (a := 3) (m := 3) Nat.prime_two s4 (by decide)]; decide +kernel
  have o : ∀ k, 0 < k → ∀ c, (Finset.univ.filter fun x : P4 => x ^ k = 1 ∧
      ∀ i < k, 0 < i → x ^ i ≠ 1).card = c → Nat.card {x : P4 // orderOf x = k} = c :=
    fun k hk c h => (Arche.Lessons.Sol.L5.B26.card_orderOf k hk).trans h
  refine ⟨⟨S4.1, S4.2.1, by norm_num, p15, o 2 (by norm_num) 9 (by decide +kernel),
      o 4 (by norm_num) 6 (by decide +kernel), S4.2.2, by decide⟩,
    ⟨d12, D6.1, D6.2.1, ?_, _, by decide, D6.2.2⟩, ⟨q12, Q3.1, Q3.2.1, ?_, _, by decide, Q3.2.2⟩,
    by norm_num, fun G _ _ h p a m hp e hm => small_count G h p a m hp e hm, fun h => ?_⟩
  · rw [count_pel (a := 2) (m := 3) Nat.prime_two d12 (by decide)]; decide +kernel
  · rw [count_pel (a := 2) (m := 3) Nat.prime_two q12 (by decide)]; decide +kernel
  · have := h P4 2 3 3 Nat.prime_two s4 (by decide)
    rw [p15, S4.1] at this
    exact absurd this (by decide)

/-! ### Not forced, yet always normal -/

/-- `grp.sylow.false-unforced-means-not-normal.witness` -/
theorem unforcedWitness :
    ((Nat.divisors 6).filter (· % 5 = 1) = {1, 6} ∧
      (Nat.divisors 10).filter (· % 3 = 1) = {1, 10} ∧
      (Nat.divisors 15).filter (· % 2 = 1) = {1, 3, 5, 15}) ∧
    (∀ (G : Type) [Group G], Nat.card G = 30 →
      Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1 ∧
      (∀ P : Sylow 3 G, (P : Subgroup G).Normal) ∧ (∀ P : Sylow 5 G, (P : Subgroup G).Normal)) ∧
    (Arche.Lessons.Sol.L5.B26.counts (Multiplicative (ZMod 30)) = (1, 1, 1) ∧
      Arche.Lessons.Sol.L5.B26.counts (DihedralGroup 15) = (15, 1, 1) ∧
      Arche.Lessons.Sol.L5.B26.counts (Equiv.Perm (Fin 3) × Multiplicative (ZMod 5)) = (3, 1, 1) ∧
      Arche.Lessons.Sol.L5.B26.counts (DihedralGroup 5 × Multiplicative (ZMod 3)) = (5, 1, 1)) ∧
    ¬ (∀ n p : ℕ, p.Prime → p ∣ n → (∃ d, d ∣ n ∧ ¬ p ∣ d ∧ d % p = 1 ∧ d ≠ 1) →
      ∃ (G : Type) (_ : Group G), Nat.card G = n ∧
        ∃ P : Sylow p G, ¬ (P : Subgroup G).Normal) := by
  have all : ∀ (G : Type) [Group G], Nat.card G = 30 →
      Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1 ∧
      (∀ P : Sylow 3 G, (P : Subgroup G).Normal) ∧ (∀ P : Sylow 5 G, (P : Subgroup G).Normal) := by
    intro G _ hG
    have h := Arche.Lessons.Sol.L5.B26.order30 G hG
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have t : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have f : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have s3 : Subsingleton (Sylow 3 G) := (Nat.card_eq_one_iff_unique.1 h.1).1
    have s5 : Subsingleton (Sylow 5 G) := (Nat.card_eq_one_iff_unique.1 h.2).1
    exact ⟨h.1, h.2, fun P => P.normal_of_subsingleton, fun P => P.normal_of_subsingleton⟩
  have c := Arche.Lessons.Sol.L5.B26.every_allowed_count_occurs_false.2.2.2.2
  refine ⟨by decide, all, ⟨c.1, c.2.2.2, c.2.1, c.2.2.1⟩, fun h => ?_⟩
  obtain ⟨G, _, hG, P, hP⟩ := h 30 5 (by norm_num) (by norm_num)
    ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
  exact hP ((all G hG).2.2.2 P)

end Arche.Lessons.Sol.L5.B29
