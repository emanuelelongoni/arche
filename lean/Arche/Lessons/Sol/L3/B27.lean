import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index

/-!
# Exercises 7 to 14 of the lesson on the simplicity of `A₅`

The points `1, …, 5` of the text are `0, …, 4 : Fin 5`. Permutations compose right to left.
-/

namespace Arche.Lessons.Sol.L3.B27

open Equiv Equiv.Perm Subgroup

abbrev A5 := alternatingGroup (Fin 5)

theorem simpleA5 : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)

theorem card_A5 : Nat.card A5 = 60 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem normal_A5 (K : Subgroup A5) (hK : K.Normal) : K = ⊥ ∨ K = ⊤ := by
  have := simpleA5
  exact hK.eq_bot_or_eq_top

theorem no_thirty (K : Subgroup A5) : Nat.card K ≠ 30 := by
  intro h
  have hi : K.index = 2 := by
    have := K.card_mul_index
    rw [h, card_A5] at this; omega
  rcases normal_A5 K (normal_of_index_eq_two hi) with rfl | rfl
  · simp at h
  · rw [card_top, card_A5] at h; omega

/-- `x.grp.permutations.a5-simple.07.solution` -/
theorem sol07 :
    (∀ K : Subgroup A5, Nat.card K ≠ 30) ∧
    (∀ (H : Type*) [Group H] [Finite H], Nat.card H < 60 → ∀ f : A5 →* H, ∀ a, f a = 1) := by
  refine ⟨no_thirty, fun H _ _ hH f a => ?_⟩
  rcases normal_A5 f.ker inferInstance with h | h
  · rw [MonoidHom.ker_eq_bot_iff] at h
    have := Nat.card_le_card_of_injective f h
    rw [card_A5] at this; omega
  · have : a ∈ f.ker := h ▸ mem_top a
    exact this

/-- `x.grp.permutations.a5-simple.08.solution` -/
theorem sol08 (G : Type*) [Group G] [IsSimpleGroup G] (z : G) (hz : z ≠ 1)
    (hc : ∀ g : G, g * z = z * g) : Finite G ∧ (Nat.card G).Prime := by
  have htop : center G = ⊤ := by
    rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with h | h
    · have : z ∈ center G := mem_center_iff.2 hc
      rw [h, mem_bot] at this
      exact absurd this hz
    · exact h
  let _ : CommGroup G :=
    { (inferInstance : Group G) with
      mul_comm := fun a b => by
        have : b ∈ center G := htop ▸ mem_top b
        exact mem_center_iff.1 this a }
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  exact ⟨Nat.finite_of_card_ne_zero hp.ne_zero, hp⟩

theorem closure_conj_closed (S : Set A5) (h1 : ∃ s ∈ S, s ≠ 1)
    (hS : ∀ g : A5, ∀ s ∈ S, g * s * g⁻¹ ∈ S) : closure S = ⊤ := by
  have hn : (closure S).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have : closure S ≤ (closure S).comap (MulAut.conj g).toMonoidHom := by
      rw [closure_le]
      intro s hs
      exact subset_closure (hS g s hs)
    exact this hn
  rcases normal_A5 _ hn with h | h
  · obtain ⟨s, hs, hne⟩ := h1
    have : s ∈ closure S := subset_closure hs
    rw [h, mem_bot] at this
    exact absurd this hne
  · exact h

theorem closure_order (k : ℕ) (hk : ∃ s : A5, orderOf s = k) (h1 : k ≠ 1) :
    closure {s : A5 | orderOf s = k} = ⊤ := by
  refine closure_conj_closed _ ?_ ?_
  · obtain ⟨s, hs⟩ := hk
    refine ⟨s, hs, ?_⟩
    rintro rfl
    exact h1 (by rw [← hs, orderOf_one])
  · intro g s hs
    have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective s
    exact this.trans hs

theorem ord2 (s : A5) : orderOf s = 2 ↔ s ^ 2 = 1 ∧ s ≠ 1 := orderOf_eq_prime_iff

theorem ord3 (s : A5) : orderOf s = 3 ↔ s ^ 3 = 1 ∧ s ≠ 1 := orderOf_eq_prime_iff

theorem ord5 (s : A5) : orderOf s = 5 ↔ s ^ 5 = 1 ∧ s ≠ 1 :=
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  orderOf_eq_prime_iff

theorem card_ord (k : ℕ) (P : A5 → Prop) [DecidablePred P] (h : ∀ s, orderOf s = k ↔ P s) :
    {s : A5 | orderOf s = k}.ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext s
  simp [h]

def x123 : A5 := ⟨c[0, 1, 2], mem_alternatingGroup.2 (by decide)⟩
def x345 : A5 := ⟨c[2, 3, 4], mem_alternatingGroup.2 (by decide)⟩

/-- `x.grp.permutations.a5-simple.09.solution` -/
theorem sol09 :
    (∀ S : Set A5, (∃ s ∈ S, s ≠ 1) → (∀ g : A5, ∀ s ∈ S, g * s * g⁻¹ ∈ S) → closure S = ⊤) ∧
    ({s : A5 | orderOf s = 2}.ncard = 15 ∧ closure {s : A5 | orderOf s = 2} = ⊤) ∧
    ({s : A5 | orderOf s = 5}.ncard = 24 ∧ closure {s : A5 | orderOf s = 5} = ⊤) ∧
    closure {c : A5 | ∃ a b : A5, c = a * b * a⁻¹ * b⁻¹} = ⊤ ∧
    (∀ x : A5, x ≠ 1 → ∀ N : Subgroup A5, N.Normal → x ∈ N → N = ⊤) ∧
    center A5 = ⊥ ∧
    (c[0, 1, 2] * c[2, 3, 4] : Perm (Fin 5)) = c[0, 1, 2, 3, 4] ∧
    (c[2, 3, 4] * c[0, 1, 2] : Perm (Fin 5)) = c[0, 1, 3, 4, 2] := by
  have hnc : x123 * x345 ≠ x345 * x123 := by decide
  refine ⟨closure_conj_closed, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, by decide, by decide⟩
  · rw [card_ord 2 _ ord2]; decide
  · exact closure_order 2 ⟨⟨c[0,1] * c[2,3], mem_alternatingGroup.2 (by decide)⟩,
      (ord2 _).2 (by decide)⟩ (by decide)
  · rw [card_ord 5 _ ord5]; decide +kernel
  · exact closure_order 5 ⟨⟨c[0,1,2,3,4], mem_alternatingGroup.2 (by decide)⟩,
      (ord5 _).2 (by decide)⟩ (by decide)
  · refine closure_conj_closed _ ⟨_, ⟨x123, x345, rfl⟩, ?_⟩ ?_
    · intro h
      apply hnc
      have := congrArg (· * (x345 * x123)) h
      simpa [mul_assoc] using this
    · rintro g _ ⟨a, b, rfl⟩
      exact ⟨g * a * g⁻¹, g * b * g⁻¹, by group⟩
  · intro x hx N hN hxN
    rcases normal_A5 N hN with rfl | h
    · exact absurd (mem_bot.1 hxN) hx
    · exact h
  · rcases normal_A5 (center A5) inferInstance with h | h
    · exact h
    · have : x345 ∈ center A5 := h ▸ mem_top _
      exact absurd (mem_center_iff.1 this x123) hnc

def p3 : Perm (Fin 5) := c[0, 1, 2]
def q3 : Perm (Fin 5) := c[2, 3, 4]

theorem closure_pq : closure ({p3, q3} : Set (Perm (Fin 5))) = alternatingGroup (Fin 5) := by
  have hp : p3 ∈ alternatingGroup (Fin 5) := mem_alternatingGroup.2 (by decide)
  have hq : q3 ∈ alternatingGroup (Fin 5) := mem_alternatingGroup.2 (by decide)
  apply le_antisymm
  · rw [closure_le]
    rintro x (rfl | rfl)
    exacts [hp, hq]
  · set K := closure ({p3, q3} : Set (Perm (Fin 5))) with hK
    have mp : p3 ∈ K := subset_closure (Set.mem_insert _ _)
    have mq : q3 ∈ K := subset_closure (Set.mem_insert_of_mem _ rfl)
    have m4 : (c[0,1,3] : Perm (Fin 5)) ∈ K := by
      have : (c[0,1,3] : Perm (Fin 5)) = q3 * p3 * q3⁻¹ := by decide
      rw [this]; exact mul_mem (mul_mem mq mp) (inv_mem mq)
    have m5 : (c[0,1,4] : Perm (Fin 5)) ∈ K := by
      have : (c[0,1,4] : Perm (Fin 5)) = q3⁻¹ * p3 * q3 := by decide
      rw [this]; exact mul_mem (mul_mem (inv_mem mq) mp) mq
    have hle : K ≤ alternatingGroup (Fin 5) := by
      rw [hK, closure_le]
      rintro x (rfl | rfl)
      exacts [hp, hq]
    -- the order of `K` is divisible by 3 and 5, and `K` is normalised by enough elements
    have m12345 : p3 * q3 ∈ K := mul_mem mp mq
    let H : Subgroup A5 := K.subgroupOf (alternatingGroup (Fin 5))
    have hH : H = ⊤ := by
      have dvd : ∀ (y : A5) (k : ℕ), y.1 ∈ K → orderOf y = k → k ∣ Nat.card H := by
        intro y k hy hk
        exact hk ▸ H.orderOf_dvd_natCard (show y ∈ H from hy)
      have h3 : 3 ∣ Nat.card H := dvd ⟨p3, hp⟩ 3 mp ((ord3 _).2 ⟨Subtype.ext (show (p3 : Perm (Fin 5)) ^ 3 = 1 by decide),
          fun e => absurd (show (p3 : Perm (Fin 5)) = 1 from congrArg Subtype.val e) (by decide)⟩)
      have h5 : 5 ∣ Nat.card H :=
        dvd ⟨p3 * q3, mul_mem hp hq⟩ 5 m12345 ((ord5 _).2 ⟨Subtype.ext (show (p3 * q3 : Perm (Fin 5)) ^ 5 = 1 by decide),
          fun e => absurd (show (p3 * q3 : Perm (Fin 5)) = 1 from congrArg Subtype.val e) (by decide)⟩)
      have h2 : 2 ∣ Nat.card H :=
        dvd ⟨p3 * c[0,1,3], mul_mem hp (mem_alternatingGroup.2 (by decide))⟩ 2 (mul_mem mp m4)
          ((ord2 _).2 ⟨Subtype.ext (show (p3 * c[0,1,3] : Perm (Fin 5)) ^ 2 = 1 by decide),
          fun e => absurd (show (p3 * c[0,1,3] : Perm (Fin 5)) = 1 from congrArg Subtype.val e) (by decide)⟩)
      have h30 : 30 ∣ Nat.card H := by omega
      have h60 : Nat.card H ∣ 60 := card_A5 ▸ H.card_subgroup_dvd_card
      have hpos : 0 < Nat.card H := Nat.card_pos
      have hle60 := Nat.le_of_dvd (by norm_num) h60
      have hne : Nat.card H ≠ 30 := no_thirty H
      have : Nat.card H = 60 := by omega
      exact card_eq_iff_eq_top H |>.1 (this.trans card_A5.symm)
    intro x hx
    have : (⟨x, hx⟩ : A5) ∈ H := hH ▸ mem_top _
    exact this

/-- `x.grp.permutations.a5-simple.10.solution` -/
theorem sol10 :
    closure ({p3, q3} : Set (Perm (Fin 5))) = alternatingGroup (Fin 5) ∧
    Nat.card (closure ({p3, q3} : Set (Perm (Fin 5)))) = 60 ∧
    q3 * p3 * q3⁻¹ = c[0, 1, 3] ∧ q3⁻¹ * p3 * q3 = c[0, 1, 4] ∧
    p3 * q3 = c[0, 1, 2, 3, 4] ∧ orderOf p3 = 3 ∧ orderOf (p3 * q3) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  refine ⟨closure_pq, ?_, by decide, by decide, by decide,
    orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide)⟩
  rw [closure_pq]; exact card_A5

theorem gen235 (a b : A5) (ha : orderOf a = 2) (hb : orderOf b = 3) (hab : orderOf (a * b) = 5) :
    closure ({a, b} : Set A5) = ⊤ := by
  set K := closure ({a, b} : Set A5) with hK
  have ma : a ∈ K := subset_closure (Set.mem_insert _ _)
  have mb : b ∈ K := subset_closure (Set.mem_insert_of_mem _ rfl)
  have h2 : 2 ∣ Nat.card K := by
    have := K.orderOf_dvd_natCard ma
    rwa [ha] at this
  have h3 : 3 ∣ Nat.card K := by
    have := K.orderOf_dvd_natCard mb
    rwa [hb] at this
  have h5 : 5 ∣ Nat.card K := by
    have := K.orderOf_dvd_natCard (mul_mem ma mb)
    rwa [hab] at this
  have h30 : 30 ∣ Nat.card K := by omega
  have h60 : Nat.card K ∣ 60 := card_A5 ▸ K.card_subgroup_dvd_card
  have hpos : 0 < Nat.card K := Nat.card_pos
  have hle := Nat.le_of_dvd (by norm_num) h60
  have hne := no_thirty K
  have : Nat.card K = 60 := by omega
  exact card_eq_iff_eq_top K |>.1 (this.trans card_A5.symm)

def a2 : Perm (Fin 5) := c[0, 1] * c[2, 3]
def b3 : Perm (Fin 5) := c[0, 2, 4]

/-- `x.grp.permutations.a5-simple.11.solution` -/
theorem sol11 :
    (∃ a b : A5, a.1 = c[0, 1] * c[2, 3] ∧ b.1 = c[0, 2, 4] ∧ (a * b).1 = c[0, 3, 2, 4, 1] ∧
      orderOf a = 2 ∧ orderOf b = 3 ∧ orderOf (a * b) = 5) ∧
    (∀ a b : A5, orderOf a = 2 → orderOf b = 3 → orderOf (a * b) = 5 →
      closure ({a, b} : Set A5) = ⊤) ∧
    (orderOf a2 = 2 ∧ orderOf p3 = 3 ∧ a2 * p3 = c[1, 3, 2] ∧ orderOf (a2 * p3) = 3 ∧
      (∀ g, g ∈ closure ({a2, p3} : Set (Perm (Fin 5))) ↔ sign g = 1 ∧ g 4 = 4) ∧
      Nat.card (closure ({a2, p3} : Set (Perm (Fin 5)))) = 12) := by
  refine ⟨⟨⟨a2, mem_alternatingGroup.2 (by decide)⟩, ⟨b3, mem_alternatingGroup.2 (by decide)⟩,
    rfl, rfl, by decide, (ord2 _).2 (by decide), (ord3 _).2 (by decide),
    (ord5 _).2 (by decide)⟩, gen235, orderOf_eq_prime (by decide) (by decide),
    orderOf_eq_prime (by decide) (by decide), by decide,
    orderOf_eq_prime (by decide) (by decide), ?_⟩
  have key : ∀ g, g ∈ closure ({a2, p3} : Set (Perm (Fin 5))) ↔ sign g = 1 ∧ g 4 = 4 := by
    intro g
    constructor
    · intro hg
      induction hg using closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl <;> decide
      | one => simp
      | mul x y _ _ hx hy =>
        refine ⟨by rw [map_mul, hx.1, hy.1, one_mul], ?_⟩
        rw [mul_apply, hy.2, hx.2]
      | inv x _ hx =>
        refine ⟨by rw [map_inv, hx.1, inv_one], ?_⟩
        rw [inv_eq_iff_eq, hx.2]
    · intro hg
      have ma : a2 ∈ closure ({a2, p3} : Set (Perm (Fin 5))) := subset_closure (Set.mem_insert _ _)
      have mp : p3 ∈ closure ({a2, p3} : Set (Perm (Fin 5))) :=
        subset_closure (Set.mem_insert_of_mem _ rfl)
      have words : ∀ g : Perm (Fin 5), sign g = 1 → g 4 = 4 →
          ∃ i ∈ Finset.range 3, ∃ j ∈ Finset.range 2, ∃ k ∈ Finset.range 3,
            ∃ l ∈ Finset.range 2, g = p3 ^ i * a2 ^ j * p3 ^ k * a2 ^ l := by
        decide +kernel
      obtain ⟨i, -, j, -, k, -, l, -, rfl⟩ := words g hg.1 hg.2
      exact mul_mem (mul_mem (mul_mem (pow_mem mp _) (pow_mem ma _)) (pow_mem mp _)) (pow_mem ma _)
  refine ⟨key, ?_⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card]
  decide

/-! ### Normalisers -/

theorem mem_normalizer_zpowers {G : Type*} [Group G] [Finite G] (x g : G) :
    g ∈ normalizer (zpowers x : Set G) ↔ ∃ k ∈ Finset.range (orderOf x), x ^ k = g * x * g⁻¹ := by
  classical
  have mem : ∀ y, y ∈ zpowers x ↔ ∃ k ∈ Finset.range (orderOf x), x ^ k = y := by
    intro y
    rw [← (isOfFinOrder_of_finite x).mem_powers_iff_mem_zpowers,
      (isOfFinOrder_of_finite x).mem_powers_iff_mem_range_orderOf, Finset.mem_image]
  rw [← mem]
  constructor
  · intro h
    exact (mem_normalizer_iff.1 h x).1 (mem_zpowers x)
  · intro h
    have hle : (zpowers x).map (MulAut.conj g).toMonoidHom ≤ zpowers x := by
      rw [MonoidHom.map_zpowers, zpowers_le]
      exact h
    have heq : (zpowers x).map (MulAut.conj g).toMonoidHom = zpowers x :=
      eq_of_le_of_card_ge hle
        (card_map_of_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective).ge
    rw [mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      exact hle (mem_map_of_mem (MulAut.conj g).toMonoidHom hy)
    · intro hy
      rw [← heq] at hy
      obtain ⟨z, hz, e⟩ := hy
      have : z = y := (MulAut.conj g).injective e
      exact this ▸ hz

def x5 : A5 := ⟨c[0, 1, 2, 3, 4], mem_alternatingGroup.2 (by decide)⟩
def t5 : A5 := ⟨c[1, 4] * c[2, 3], mem_alternatingGroup.2 (by decide)⟩
def mk (g : Perm (Fin 5)) (h : sign g = 1 := by decide) : A5 := ⟨g, mem_alternatingGroup.2 h⟩

theorem ox123 : orderOf x123 = 3 := (ord3 _).2 (by decide)
theorem ox5 : orderOf x5 = 5 := (ord5 _).2 (by decide)

def N3 : Finset A5 :=
  {1, mk c[0,1,2], mk c[0,2,1], mk (c[0,1] * c[3,4]), mk (c[0,2] * c[3,4]),
    mk (c[1,2] * c[3,4])}

theorem normA (g : A5) : g ∈ normalizer (zpowers x123 : Set A5) ↔ g ∈ N3 := by
  rw [mem_normalizer_zpowers, ox123]
  revert g
  decide +kernel

def V5 : Set (Perm (Fin 5)) := {1, c[0,1] * c[2,3], c[0,2] * c[1,3], c[0,3] * c[1,2]}
def VF : Finset A5 := {1, mk (c[0,1] * c[2,3]), mk (c[0,2] * c[1,3]), mk (c[0,3] * c[1,2])}

theorem normB (g : A5) : g ∈ normalizer (VF : Set A5) ↔ g.1 4 = 4 := by
  rw [mem_set_normalizer_iff]
  have h1 : ∀ g : A5, g.1 4 = 4 → ∀ n ∈ VF, g * n * g⁻¹ ∈ VF := by decide +kernel
  have h2 : ∀ g : A5, (∀ n ∈ VF, g * n * g⁻¹ ∈ VF) → g.1 4 = 4 := by decide +kernel
  constructor
  · intro h
    exact h2 g fun n hn => (h n).1 hn
  · intro h n
    refine ⟨fun hn => h1 g h n hn, fun hn => ?_⟩
    have hinv : g⁻¹.1 4 = 4 := by
      change g.1⁻¹ 4 = 4
      rw [inv_eq_iff_eq, h]
    have := h1 g⁻¹ hinv _ hn
    simpa [mul_assoc] using this

theorem normC (g : A5) : g ∈ normalizer (zpowers x5 : Set A5) ↔
    ∃ j ∈ Finset.range 5, g = x5 ^ j ∨ g = t5 * x5 ^ j := by
  rw [mem_normalizer_zpowers, ox5]
  revert g
  decide +kernel

/-- the normaliser of `⟨x⟩` as a finset, `x` of prime order `p` -/
def F (p : ℕ) (x : A5) : Finset A5 :=
  Finset.univ.filter fun g => ∃ k ∈ Finset.range p, x ^ k = g * x * g⁻¹

theorem coe_F (p : ℕ) (x : A5) (hx : orderOf x = p) :
    (normalizer (zpowers x : Set A5) : Set A5) = F p x := by
  ext g
  rw [SetLike.mem_coe, mem_normalizer_zpowers, hx]
  simp [F]

theorem count (p : ℕ) [hp : Fact p.Prime] (E : Finset A5) (hE : ∀ x, x ∈ E ↔ orderOf x = p)
    (hF : ∀ x ∈ E, (F p x).card = 2 * p) :
    {K : Subgroup A5 | Nat.card K = 2 * p}.ncard = (E.image (F p)).card := by
  classical
  have card_norm : ∀ x ∈ E, Nat.card (normalizer (zpowers x : Set A5)) = 2 * p := by
    intro x hx
    rw [← SetLike.coe_sort_coe, coe_F p x ((hE x).1 hx), Nat.card_coe_set_eq,
      Set.ncard_coe_finset]
    exact hF x hx
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun K _ => (K : Set A5).toFinset) ?_ ?_ ?_
  · intro K hK
    change Nat.card K = 2 * p at hK
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := K) p (hK ▸ dvd_mul_left p 2)
    have hy' : orderOf (y : A5) = p := by rwa [orderOf_submonoid]
    have hyE : (y : A5) ∈ E := (hE _).2 hy'
    have hle : zpowers (y : A5) ≤ K := zpowers_le.2 y.2
    have hrel : ((zpowers (y : A5)).subgroupOf K).index = 2 := by
      have h1 := ((zpowers (y : A5)).subgroupOf K).card_mul_index
      rw [Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv, Nat.card_zpowers, hy', hK,
        mul_comm 2 p] at h1
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos h1
    have := normal_of_index_eq_two hrel
    have hKn : K ≤ normalizer (zpowers (y : A5) : Set A5) :=
      (normal_subgroupOf_iff_le_normalizer hle).1 this
    have : K = normalizer (zpowers (y : A5) : Set A5) :=
      eq_of_le_of_card_ge hKn (by rw [card_norm _ hyE, hK])
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, hyE, ?_⟩)
    apply Finset.coe_injective
    rw [Set.coe_toFinset]
    conv_rhs => rw [this]
    exact (coe_F p _ hy').symm
  · intro K L _ _ h
    exact SetLike.coe_injective (Set.toFinset_inj.1 h)
  · intro S hS
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hS)
    refine ⟨normalizer (zpowers x : Set A5), card_norm x hx, ?_⟩
    apply Finset.coe_injective
    rw [Set.coe_toFinset]
    exact coe_F p x ((hE x).1 hx)

theorem six : {K : Subgroup A5 | Nat.card K = 6}.ncard = 10 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := count 3 (Finset.univ.filter fun x : A5 => x ^ 3 = 1 ∧ x ≠ 1)
    (fun x => by rw [ord3]; simp) (by decide +kernel)
  rw [show 2 * 3 = 6 from rfl] at h
  rw [h]; decide +kernel

theorem ten : {K : Subgroup A5 | Nat.card K = 10}.ncard = 6 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h := count 5 (Finset.univ.filter fun x : A5 => x ^ 5 = 1 ∧ x ≠ 1)
    (fun x => by rw [ord5]; simp) (by decide +kernel)
  rw [show 2 * 5 = 10 from rfl] at h
  rw [h]; decide +kernel

def x0 : Perm (Fin 5) := c[0, 1, 2, 3, 4]

/-- the conjugators `g₁, …, g₄` of the table -/
def gk : Fin 4 → Perm (Fin 5) := ![1, c[1, 2, 4, 3], c[1, 3, 4, 2], c[1, 4] * c[2, 3]]

theorem table :
    (x0 ^ 2 = c[0, 2, 4, 1, 3] ∧ x0 ^ 3 = c[0, 3, 1, 4, 2] ∧ x0 ^ 4 = c[0, 4, 3, 2, 1]) ∧
    (sign (gk 0) = 1 ∧ sign (gk 1) = -1 ∧ sign (gk 2) = -1 ∧ sign (gk 3) = 1) ∧
    (∀ (k : Fin 4) (g : Perm (Fin 5)), g * x0 * g⁻¹ = x0 ^ (k.1 + 1) ↔
      ∃ j ∈ Finset.range 5, g = gk k * x0 ^ j) ∧
    (∀ g : A5, g * x5 * g⁻¹ ≠ x5 ^ 2 ∧ g * x5 * g⁻¹ ≠ x5 ^ 3) ∧
    (∃ g : A5, g * x5 * g⁻¹ = x5 ^ 4) := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, t5, by decide⟩

/-- `x.grp.permutations.a5-simple.12.solution` -/
theorem sol12 :
    (∀ g, g ∈ normalizer (zpowers x123 : Set A5) ↔ g ∈ N3) ∧ N3.card = 6 ∧
    (∀ g : A5, g ∈ normalizer (VF : Set A5) ↔ g.1 4 = 4) ∧
    Nat.card (normalizer (VF : Set A5)) = 12 ∧
    (∃ φ : alternatingGroup (Fin 4) →* A5, Function.Injective φ ∧
      φ.range = normalizer (VF : Set A5)) ∧
    Nat.card (normalizer (zpowers x5 : Set A5)) = 10 ∧
    (∀ g, (g ∈ normalizer (zpowers x5 : Set A5) ∧ orderOf g = 2) ↔
      g ∈ ({mk (c[1,4] * c[2,3]), mk (c[0,2] * c[3,4]), mk (c[0,4] * c[1,3]),
        mk (c[0,1] * c[2,4]), mk (c[0,3] * c[1,2])} : Finset A5)) ∧
    {K : Subgroup A5 | Nat.card K = 6}.ncard = 10 ∧
    {K : Subgroup A5 | Nat.card K = 10}.ncard = 6 ∧
    (∀ g : A5, orderOf g ≠ 6 ∧ orderOf g ≠ 10) ∧
    (∀ i : Fin 5, ∀ j : Fin 5, (![c[1,4] * c[2,3], c[0,2] * c[3,4], c[0,4] * c[1,3],
      c[0,1] * c[2,4], c[0,3] * c[1,2]] : Fin 5 → Perm (Fin 5)) i j = j ↔ j = i) ∧
    type_of% table := by
  have no6 : ∀ g : A5, orderOf g ≠ 6 ∧ orderOf g ≠ 10 := by
    have h6 : ∀ g : A5, g ^ 6 = 1 → g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide +kernel
    have h10 : ∀ g : A5, g ^ 10 = 1 → g ^ 2 = 1 ∨ g ^ 5 = 1 := by decide +kernel
    intro g
    constructor
    · intro hg
      rcases h6 g (hg ▸ pow_orderOf_eq_one g) with h | h <;>
      · have := orderOf_dvd_of_pow_eq_one h
        rw [hg] at this; omega
    · intro hg
      have e : g ^ 10 = 1 := by
        have := pow_orderOf_eq_one g
        rwa [hg] at this
      rcases h10 g e with h | h <;>
      · have := orderOf_dvd_of_pow_eq_one h
        rw [hg] at this; omega
  have hB : Nat.card (normalizer (VF : Set A5)) = 12 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight normB), Nat.card_eq_fintype_card]
    decide +kernel
  refine ⟨normA, by decide +kernel, normB, hB, ?_, ?_, ?_, six, ten, no6, by decide, table⟩
  · let f : Fin 4 ↪ Fin 5 := Fin.castSuccEmb
    have hs : ∀ σ : alternatingGroup (Fin 4), sign (σ.1.viaFintypeEmbedding f) = 1 := by
      intro σ
      rw [viaFintypeEmbedding_sign]
      exact mem_alternatingGroup.1 σ.2
    let φ : alternatingGroup (Fin 4) →* A5 :=
      MonoidHom.mk' (fun σ => ⟨σ.1.viaFintypeEmbedding f, mem_alternatingGroup.2 (hs σ)⟩)
        (by
          have : ∀ a b : alternatingGroup (Fin 4),
              (a * b).1.viaFintypeEmbedding f =
                a.1.viaFintypeEmbedding f * b.1.viaFintypeEmbedding f := by decide +kernel
          exact fun a b => Subtype.ext (this a b))
    have inj : Function.Injective φ := by
      have : ∀ a b : alternatingGroup (Fin 4),
          a.1.viaFintypeEmbedding f = b.1.viaFintypeEmbedding f → a = b := by decide +kernel
      exact fun a b h => this a b (congrArg Subtype.val h)
    refine ⟨φ, inj, ?_⟩
    have hr : ∀ g : A5, g.1 4 = 4 ↔ ∃ σ : alternatingGroup (Fin 4),
        σ.1.viaFintypeEmbedding f = g.1 := by decide +kernel
    ext g
    rw [normB, hr, MonoidHom.mem_range]
    exact exists_congr fun σ => ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · have : ∀ g : A5, (∃ j ∈ Finset.range 5, g = x5 ^ j ∨ g = t5 * x5 ^ j) ↔
        g ∈ Finset.univ.filter (fun g : A5 => ∃ j ∈ Finset.range 5, g = x5 ^ j ∨ g = t5 * x5 ^ j) :=
      fun g => by simp
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g => (normC g).trans (this g)),
      Nat.card_eq_fintype_card, Fintype.card_coe]
    decide +kernel
  · intro g
    rw [normC, ord2]
    revert g
    decide +kernel

/-! ### Orders of normal subgroups of `S₄` and `A₄` -/

theorem mem_of_coprime_index {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (g : G)
    (h : N.index.Coprime (orderOf g)) : g ∈ N := by
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime h
  rw [← hm]
  exact pow_mem (N.pow_index_mem g) m

theorem bound {G : Type*} [Group G] [Fintype G] [DecidableEq G] (N : Subgroup G) [N.Normal]
    (p q k l : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (Finset.univ.filter fun g : G => g = 1 ∨ (¬ p ∣ N.index ∧ g ^ (p ^ k) = 1) ∨
      (¬ q ∣ N.index ∧ g ^ (q ^ l) = 1)).card ≤ Nat.card N := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply Finset.card_le_card
  intro g hg
  have key : ∀ r n : ℕ, r.Prime → ¬ r ∣ N.index → g ^ (r ^ n) = 1 → g ∈ N := by
    intro r n hr hnd hg1
    apply mem_of_coprime_index
    exact Nat.Coprime.of_dvd_right (orderOf_dvd_of_pow_eq_one hg1)
      (Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hr).2 hnd).symm)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rcases hg with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact one_mem N
  · exact key p k hp h1 h2
  · exact key q l hq h1 h2

abbrev S4 := Perm (Fin 4)
abbrev A4 := alternatingGroup (Fin 4)

/-- the number of elements which a normal subgroup of index `d` must contain -/
def least (G : Type*) [Group G] [Fintype G] [DecidableEq G] (d : ℕ) : ℕ :=
  (Finset.univ.filter fun g : G => g = 1 ∨ (¬ 3 ∣ d ∧ g ^ (3 ^ 1) = 1) ∨
      (¬ 2 ∣ d ∧ g ^ (2 ^ 2) = 1)).card

theorem least_le {G : Type*} [Group G] [Fintype G] [DecidableEq G] (N : Subgroup G) [N.Normal] :
    least G N.index ≤ Nat.card N :=
  bound N 3 2 1 2 Nat.prime_three Nat.prime_two

theorem card_S4 : Nat.card S4 = 24 := by
  rw [Nat.card_eq_fintype_card]; decide
theorem card_A4 : Nat.card A4 = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

theorem test_S4 (N : Subgroup S4) [N.Normal] :
    Nat.card N ∈ ({1, 2, 4, 12, 24} : Finset ℕ) := by
  have hd : Nat.card N ∣ 24 := card_S4 ▸ N.card_subgroup_dvd_card
  have hi : N.index = 24 / Nat.card N := by
    have := N.card_mul_index
    rw [card_S4] at this
    have hpos : 0 < Nat.card N := Nat.card_pos
    exact (Nat.div_eq_of_eq_mul_right hpos this.symm).symm
  have hl := least_le N
  rw [hi] at hl
  have : ∀ m ∈ Nat.divisors 24, least S4 (24 / m) ≤ m → m ∈ ({1, 2, 4, 12, 24} : Finset ℕ) := by
    decide +kernel
  exact this _ (Nat.mem_divisors.2 ⟨hd, by norm_num⟩) hl

theorem test_A4 (N : Subgroup A4) [N.Normal] :
    Nat.card N ∈ ({1, 2, 4, 12} : Finset ℕ) := by
  have hd : Nat.card N ∣ 12 := card_A4 ▸ N.card_subgroup_dvd_card
  have hi : N.index = 12 / Nat.card N := by
    have := N.card_mul_index
    rw [card_A4] at this
    have hpos : 0 < Nat.card N := Nat.card_pos
    exact (Nat.div_eq_of_eq_mul_right hpos this.symm).symm
  have hl := least_le N
  rw [hi] at hl
  have : ∀ m ∈ Nat.divisors 12, least A4 (12 / m) ≤ m → m ∈ ({1, 2, 4, 12} : Finset ℕ) := by
    decide +kernel
  exact this _ (Nat.mem_divisors.2 ⟨hd, by norm_num⟩) hl

def V4 : Subgroup A4 where
  carrier := {g | g ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' {a b} ha hb := by
    have : ∀ a b : A4, a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 := by decide +kernel
    exact this a b ha hb
  inv_mem' {a} ha := by
    change a⁻¹ ^ 2 = 1
    rw [inv_pow, show a ^ 2 = 1 from ha, inv_one]

instance : V4.Normal :=
  ⟨fun n hn g => by
    change (g * n * g⁻¹) ^ 2 = 1
    rw [conj_pow, show n ^ 2 = 1 from hn, mul_one, mul_inv_cancel]⟩

theorem card_V4 : Nat.card V4 = 4 := by
  have e : V4 ≃ {g : A4 // g ^ 2 = 1} := Equiv.subtypeEquivRight fun _ => Iff.rfl
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

def V : Subgroup S4 := V4.map (alternatingGroup (Fin 4)).subtype

theorem card_V : Nat.card V = 4 :=
  (card_map_of_injective (alternatingGroup (Fin 4)).subtype_injective).trans card_V4

theorem V_normal : V.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨a, ha, rfl⟩ := hn
  have : ∀ g : S4, ∀ a : A4, a ^ 2 = 1 → ∃ b : A4, b ^ 2 = 1 ∧ b.1 = g * a.1 * g⁻¹ := by
    decide +kernel
  obtain ⟨b, hb, e⟩ := this g a ha
  exact ⟨b, hb, e⟩

theorem center_A4 : center A4 = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have : ∀ z : A4, (∀ g : A4, g * z = z * g) → z = 1 := by decide +kernel
  exact mem_bot.2 (this z (mem_center_iff.1 hz))

theorem no_two {G : Type*} [Group G] [Finite G] (hc : center G = ⊥) (N : Subgroup G) [N.Normal] :
    Nat.card N ≠ 2 := by
  intro h
  obtain ⟨z, hz, huniq⟩ : ∃ z : N, z ≠ 1 ∧ ∀ y : N, y ≠ 1 → y = z := by
    obtain ⟨x, y, hxy, hu⟩ := Nat.card_eq_two_iff.1 h
    have h1 : (1 : N) = x ∨ (1 : N) = y := by
      have : (1 : N) ∈ ({x, y} : Set N) := hu ▸ Set.mem_univ _
      exact this
    have mem : ∀ w : N, w = x ∨ w = y := fun w => by
      have : w ∈ ({x, y} : Set N) := hu ▸ Set.mem_univ _
      exact this
    rcases h1 with h1 | h1
    · refine ⟨y, fun e => hxy (h1 ▸ e.symm), fun w hw => ?_⟩
      exact (mem w).resolve_left (h1 ▸ hw)
    · refine ⟨x, fun e => hxy (e.trans h1), fun w hw => ?_⟩
      exact (mem w).resolve_right (h1 ▸ hw)
  have : (z : G) ∈ center G := by
    rw [mem_center_iff]
    intro g
    have hm : g * z * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem _ z.2 g
    have hne : (⟨_, hm⟩ : N) ≠ 1 := by
      intro e
      have e' : g * z * g⁻¹ = 1 := congrArg Subtype.val e
      exact hz (Subtype.ext (conj_eq_one_iff.1 e'))
    have e' : g * z * g⁻¹ = z := congrArg Subtype.val (huniq _ hne)
    exact mul_inv_eq_iff_eq_mul.1 e'
  rw [hc, mem_bot] at this
  exact hz (Subtype.ext this)

theorem normal_A4 (N : Subgroup A4) [hN : N.Normal] : N = ⊥ ∨ N = V4 ∨ N = ⊤ := by
  have h := test_A4 N
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · exact Or.inl (card_eq_one.1 h)
  · exact absurd h (no_two center_A4 N)
  · refine Or.inr (Or.inl (eq_of_le_of_card_ge (fun g hg => ?_) (by rw [card_V4, h])))
    have h4 : (⟨g, hg⟩ : N) ^ 4 = 1 := by
      have := pow_card_eq_one' (x := (⟨g, hg⟩ : N))
      rwa [h] at this
    have h4' : g ^ 4 = 1 := congrArg Subtype.val h4
    have : ∀ g : A4, g ^ 4 = 1 → g ^ 2 = 1 := by decide +kernel
    exact this g h4'
  · exact Or.inr (Or.inr (card_eq_iff_eq_top N |>.1 (h.trans card_A4.symm)))

/-- `x.grp.permutations.a5-simple.13.solution` -/
theorem sol13 :
    (∀ (N : Subgroup S4) [N.Normal] (g : S4), N.index.Coprime (orderOf g) → g ∈ N) ∧
    (Nat.divisors 24).filter (fun m => least S4 (24 / m) ≤ m) = {1, 2, 4, 12, 24} ∧
    (∀ m, (∃ N : Subgroup S4, N.Normal ∧ Nat.card N = m) ↔ m ∈ ({1, 4, 12, 24} : Finset ℕ)) ∧
    center S4 = ⊥ ∧ (∀ g : S4, orderOf g ≠ 6) ∧
    (Nat.divisors 12).filter (fun m => least A4 (12 / m) ≤ m) = {1, 2, 4, 12} ∧
    (∀ m, (∃ N : Subgroup A4, N.Normal ∧ Nat.card N = m) ↔ m ∈ ({1, 4, 12} : Finset ℕ)) ∧
    (∀ N : Subgroup A4, N.Normal → N = ⊥ ∨ N = V4 ∨ N = ⊤) ∧
    (∀ H : Subgroup A4, Nat.card H ≠ 6) ∧
    ([1, 2, 3, 4, 6, 8, 12, 24].map (fun m => least S4 (24 / m)) = [1, 1, 9, 1, 9, 16, 9, 24]) ∧
    ([1, 2, 3, 4, 6, 12].map (fun m => least A4 (12 / m)) = [1, 1, 9, 4, 9, 12]) := by
  have hc : center S4 = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have : ∀ z : S4, (∀ g : S4, g * z = z * g) → z = 1 := by decide +kernel
    exact mem_bot.2 (this z (mem_center_iff.1 hz))
  refine ⟨fun N _ g h => mem_of_coprime_index N g h, by decide +kernel, ?_, hc, ?_,
    by decide +kernel, ?_, fun N _ => normal_A4 N, ?_, by decide +kernel, by decide +kernel⟩
  · intro m
    constructor
    · rintro ⟨N, hN, rfl⟩
      have h := test_S4 N
      have h2 := no_two hc N
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    · intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨⊥, inferInstance, card_bot⟩
      · exact ⟨V, V_normal, card_V⟩
      · exact ⟨alternatingGroup (Fin 4), inferInstance, card_A4⟩
      · exact ⟨⊤, inferInstance, card_top.trans card_S4⟩
  · intro g hg
    have h6 : g ^ 6 = 1 := hg ▸ pow_orderOf_eq_one g
    have : ∀ g : S4, g ^ 6 = 1 → g ^ 2 = 1 ∨ g ^ 3 = 1 := by decide +kernel
    rcases this g h6 with h | h
    · have := orderOf_dvd_of_pow_eq_one h
      rw [hg] at this; omega
    · have := orderOf_dvd_of_pow_eq_one h
      rw [hg] at this; omega
  · intro m
    constructor
    · rintro ⟨N, hN, rfl⟩
      have h := test_A4 N
      have h2 := no_two center_A4 N
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      omega
    · intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact ⟨⊥, inferInstance, card_bot⟩
      · exact ⟨V4, inferInstance, card_V4⟩
      · exact ⟨⊤, inferInstance, card_top.trans card_A4⟩
  · intro H h
    have hi : H.index = 2 := by
      have := H.card_mul_index
      rw [h, card_A4] at this; omega
    have := normal_of_index_eq_two hi
    have := test_A4 H
    rw [h] at this
    exact absurd this (by decide)

theorem coprime_le {G : Type*} [Group G] (N H : Subgroup G) [N.Normal]
    (h : (Nat.card H).Coprime N.index) : H ≤ N := by
  intro g hg
  apply mem_of_coprime_index
  exact (Nat.Coprime.of_dvd_left (H.orderOf_dvd_natCard hg) h).symm

/-- `x.grp.permutations.a5-simple.14.solution` -/
theorem sol14 :
    (∀ (G : Type*) [Group G] [Finite G] (N H : Subgroup G) [N.Normal],
      (Nat.card H).Coprime N.index → H ≤ N) ∧
    (∀ (n : ℕ) (H : Subgroup (Perm (Fin n))), Odd (Nat.card H) → H ≤ alternatingGroup (Fin n)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      (Nat.card N).Coprime N.index → ∀ K : Subgroup G, Nat.card K = Nat.card N → K = N) := by
  refine ⟨fun G _ _ N H _ h => coprime_le N H h, fun n H hodd g hg => ?_,
    fun G _ _ N _ h K hK => ?_⟩
  · have ho : Odd (orderOf g) := hodd.of_dvd_nat (H.orderOf_dvd_natCard hg)
    obtain ⟨k, hk⟩ := ho
    rw [mem_alternatingGroup]
    have h1 : sign g ^ orderOf g = 1 := by
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    rw [hk, pow_succ, pow_mul, Int.units_sq, one_pow, one_mul] at h1
    exact h1
  · exact eq_of_le_of_card_ge (coprime_le N K (hK ▸ h)) hK.ge

end Arche.Lessons.Sol.L3.B27
