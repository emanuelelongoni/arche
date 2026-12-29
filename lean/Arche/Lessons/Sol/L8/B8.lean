import Mathlib

/-!
Certificates for worked solutions of the exercises on `A₅` and `S₅`.

The points `1, …, 5` of the exercises are `0, …, 4 : Fin 5`. Products of permutations are composed
rightmost first. `[a, b, c].formPerm` is the cycle `(a b c)`.
-/

namespace Arche.Lessons.Sol.L8.B8

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

abbrev S := Perm (Fin 5)
abbrev A := alternatingGroup (Fin 5)

/-- A cycle on the five points. -/
abbrev cyc (l : List (Fin 5)) : S := l.formPerm

/-! ### x.grp.zoo.a5-and-s5.02.solution -/

lemma count_pow (k n : ℕ) (h : (Finset.univ.filter fun σ : S => σ ^ k = 1).card = n) :
    Nat.card {σ : S // σ ^ k = 1} = n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact h

lemma count_order (n m : ℕ) (hn : 0 < n)
    (h : (Finset.univ.filter fun σ : S =>
      σ ^ n = 1 ∧ ∀ k : Fin n, 0 < k.val → σ ^ k.val ≠ 1).card = m) :
    Nat.card {σ : S // orderOf σ = n} = m := by
  have e : ∀ σ : S, orderOf σ = n ↔ σ ^ n = 1 ∧ ∀ k : Fin n, 0 < k.val → σ ^ k.val ≠ 1 := by
    intro σ
    rw [orderOf_eq_iff hn]
    exact and_congr_right fun _ =>
      ⟨fun H k hk => H k.val k.isLt hk, fun H k hk hk0 => H ⟨k, hk⟩ hk0⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact h

/-- x.grp.zoo.a5-and-s5.02.solution -/
theorem solutions_of_power :
    (∀ (σ : S) (k : ℕ), σ ^ k = 1 ↔ orderOf σ ∣ k) ∧
    (Nat.card {σ : S // orderOf σ = 1} = 1 ∧ Nat.card {σ : S // orderOf σ = 2} = 25 ∧
      Nat.card {σ : S // orderOf σ = 3} = 20 ∧ Nat.card {σ : S // orderOf σ = 4} = 30 ∧
      Nat.card {σ : S // orderOf σ = 5} = 24 ∧ Nat.card {σ : S // orderOf σ = 6} = 20) ∧
    Nat.card {σ : S // σ ^ 2 = 1} = 26 ∧ Nat.card {σ : S // σ ^ 3 = 1} = 21 ∧
    Nat.card {σ : S // σ ^ 4 = 1} = 56 ∧ Nat.card {σ : S // σ ^ 6 = 1} = 66 :=
  ⟨fun _ _ => orderOf_dvd_iff_pow_eq_one.symm,
    ⟨count_order 1 1 (by decide) (by decide +kernel), count_order 2 25 (by decide) (by decide +kernel),
      count_order 3 20 (by decide) (by decide +kernel), count_order 4 30 (by decide) (by decide +kernel),
      count_order 5 24 (by decide) (by decide +kernel), count_order 6 20 (by decide) (by decide +kernel)⟩,
    count_pow 2 26 (by decide +kernel), count_pow 3 21 (by decide +kernel),
    count_pow 4 56 (by decide +kernel), count_pow 6 66 (by decide +kernel)⟩

/-! ### x.grp.zoo.a5-and-s5.04.solution -/

abbrev x : S := cyc [0, 1, 2, 3, 4]

lemma x_mem : x ∈ A := by rw [mem_alternatingGroup]; decide

lemma centraliser_even : ∀ g : S, g * x * g⁻¹ = x → sign g = 1 := by decide +kernel

lemma criterion (y σ : S) (h : σ * x * σ⁻¹ = y) (hy : y ∈ A) :
    IsConj (⟨x, x_mem⟩ : A) ⟨y, hy⟩ ↔ sign σ = 1 := by
  rw [isConj_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, e⟩
    have e' : g * x * g⁻¹ = y := congrArg Subtype.val e
    have c : (σ⁻¹ * g) * x * (σ⁻¹ * g)⁻¹ = x := by
      calc (σ⁻¹ * g) * x * (σ⁻¹ * g)⁻¹ = σ⁻¹ * (g * x * g⁻¹) * σ := by group
        _ = x := by rw [e', ← h]; group
    have := centraliser_even _ c
    rw [map_mul, map_inv, mem_alternatingGroup.mp hg, mul_one, inv_eq_one] at this
    exact this
  · intro hs
    exact ⟨⟨σ, mem_alternatingGroup.mpr hs⟩, Subtype.ext h⟩

/-- x.grp.zoo.a5-and-s5.04.solution -/
theorem five_cycle_conjugates :
    (∀ σ : S, σ * x * σ⁻¹ = cyc [σ 0, σ 1, σ 2, σ 3, σ 4]) ∧
    (∀ g : S, g * x * g⁻¹ = x → g ∈ zpowers x) ∧ (∀ g ∈ zpowers x, sign g = 1) ∧
    (∀ (y σ : S), σ * x * σ⁻¹ = y → ∀ hy : y ∈ A,
      (IsConj (⟨x, x_mem⟩ : A) ⟨y, hy⟩ ↔ sign σ = 1)) ∧
    (∃ h : cyc [0, 2, 1, 4, 3] ∈ A, IsConj (⟨x, x_mem⟩ : A) ⟨_, h⟩) ∧
    (∃ h : cyc [0, 1, 2, 4, 3] ∈ A, ¬ IsConj (⟨x, x_mem⟩ : A) ⟨_, h⟩) ∧
    (∃ h : cyc [1, 3, 0, 4, 2] ∈ A, IsConj (⟨x, x_mem⟩ : A) ⟨_, h⟩) ∧
    (∃ h : cyc [0, 1, 3, 2, 4] ∈ A, ¬ IsConj (⟨x, x_mem⟩ : A) ⟨_, h⟩) := by
  have mem : ∀ l : List (Fin 5), sign (cyc l) = 1 → cyc l ∈ A := fun l h =>
    mem_alternatingGroup.mpr h
  refine ⟨by decide +kernel, ?_, ?_, fun y σ h hy => criterion y σ h hy, ?_, ?_, ?_, ?_⟩
  · have key : ∀ g : S, g * x * g⁻¹ = x → ∃ k : Fin 5, x ^ k.val = g := by decide +kernel
    intro g hg
    obtain ⟨k, hk⟩ := key g hg
    exact hk ▸ pow_mem (mem_zpowers x) _
  · intro g hg
    have : zpowers x ≤ A := zpowers_le.mpr x_mem
    exact mem_alternatingGroup.mp (this hg)
  · refine ⟨mem _ (by decide), (criterion _ (swap 1 2 * swap 3 4) (by decide) _).mpr (by decide)⟩
  · refine ⟨mem _ (by decide), fun h => ?_⟩
    exact absurd ((criterion _ (swap 3 4) (by decide) _).mp h) (by decide)
  · refine ⟨mem _ (by decide), (criterion _ (cyc [0, 1, 3, 4, 2]) (by decide) _).mpr (by decide)⟩
  · refine ⟨mem _ (by decide), fun h => ?_⟩
    exact absurd ((criterion _ (swap 2 3) (by decide) _).mp h) (by decide)

/-! ### x.grp.zoo.a5-and-s5.05.solution -/

lemma odd_square {G : Type*} [Group G] (g : G) (h : Odd (orderOf g)) :
    (g ^ ((orderOf g + 1) / 2)) ^ 2 = g := by
  rw [← pow_mul]
  have : (orderOf g + 1) / 2 * 2 = orderOf g + 1 := by
    obtain ⟨k, hk⟩ := h; omega
  rw [this, pow_succ, pow_orderOf_eq_one, one_mul]

abbrev d : S := swap 0 1 * swap 2 3

lemma d_not_square : ¬ ∃ y ∈ A, y ^ 2 = d := by
  have key : ∀ y : S, y ^ 2 = d → sign y ≠ 1 := by decide +kernel
  rintro ⟨y, hy, e⟩
  exact key y e (mem_alternatingGroup.mp hy)

/-- x.grp.zoo.a5-and-s5.05.solution -/
theorem squares :
    (∀ (G : Type) [Group G] (g : G), Odd (orderOf g) → (g ^ ((orderOf g + 1) / 2)) ^ 2 = g) ∧
    (∀ g ∈ A, g ^ 4 = 1 → g ^ 2 = 1) ∧
    d ∈ A ∧ (¬ ∃ y ∈ A, y ^ 2 = d) ∧ ¬ (∀ g ∈ A, ∃ y ∈ A, y ^ 2 = g) ∧
    (cyc [0, 2, 1, 3]) ^ 2 = d ∧
    (∀ a b c e : Fin 5, [a, b, c, e].Nodup → (cyc [a, b, c, e]) ^ 2 = swap a c * swap b e) ∧
    (∀ g ∈ A, ∃ y : S, y ^ 2 = g) := by
  have hd : d ∈ A := by rw [mem_alternatingGroup]; decide
  refine ⟨fun G _ g h => odd_square g h, ?_, hd, d_not_square,
    fun h => d_not_square (h d hd), by decide, by decide +kernel, ?_⟩
  · have key : ∀ g : S, sign g = 1 → g ^ 4 = 1 → g ^ 2 = 1 := by decide +kernel
    exact fun g hg => key g (mem_alternatingGroup.mp hg)
  · have key : ∀ g : S, sign g = 1 → ∃ y : S, y ^ 2 = g := by decide +kernel
    exact fun g hg => key g (mem_alternatingGroup.mp hg)

/-! ### x.grp.zoo.a5-and-s5.06.solution -/

abbrev c : S := cyc [0, 1, 2]
abbrev t : S := swap 0 1 * swap 3 4

def six : Finset S :=
  {1, c, c⁻¹, t, swap 0 2 * swap 3 4, swap 1 2 * swap 3 4}

def H6 : Subgroup S where
  carrier := {g | g ∈ six}
  one_mem' := by decide
  mul_mem' := by
    have key : ∀ a ∈ six, ∀ b ∈ six, a * b ∈ six := by decide +kernel
    exact fun {a b} ha hb => key a ha b hb
  inv_mem' := by
    have key : ∀ a ∈ six, a⁻¹ ∈ six := by decide +kernel
    exact fun {a} ha => key a ha

lemma H6_eq : closure ({c, t} : Set S) = H6 := by
  apply le_antisymm
  · rw [closure_le]
    rintro g (rfl | hg)
    · show c ∈ six; decide
    · obtain rfl : g = t := hg
      show t ∈ six; decide
  · intro g hg
    have hc : c ∈ closure ({c, t} : Set S) := subset_closure (by simp)
    have ht : t ∈ closure ({c, t} : Set S) := subset_closure (by simp)
    have key : ∀ g ∈ six, g = 1 ∨ g = c ∨ g = c * c ∨ g = t ∨ g = c * t ∨ g = c * c * t := by
      decide +kernel
    rcases key g hg with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact hc
    · exact mul_mem hc hc
    · exact ht
    · exact mul_mem hc ht
    · exact mul_mem (mul_mem hc hc) ht

/-- The permutations of the first three points, fixing the other two. -/
def K : Subgroup S := MulAction.stabilizer S (3 : Fin 5) ⊓ MulAction.stabilizer S (4 : Fin 5)

lemma mem_K (g : S) : g ∈ K ↔ g 3 = 3 ∧ g 4 = 4 := by
  simp [K, Subgroup.mem_inf, MulAction.mem_stabilizer_iff]

def emb : Perm (Fin 3) →* S where
  toFun σ := Equiv.permCongr finSumFinEquiv
    (Equiv.sumCongr σ (if sign σ = 1 then (1 : Perm (Fin 2)) else swap 0 1))
  map_one' := by decide
  map_mul' := by decide +kernel

/-- x.grp.zoo.a5-and-s5.06.solution -/
theorem twisted_three :
    closure ({c, t} : Set S) = H6 ∧ (∀ g : S, g ∈ H6 ↔ g ∈ six) ∧ six.card = 6 ∧
    t * c * t⁻¹ = c⁻¹ ∧
    Nonempty (Perm (Fin 3) ≃* H6) ∧
    (∀ p : Fin 5, ∃ h ∈ H6, h p ≠ p) ∧
    (∀ g : S, g ∈ K ↔ g 3 = 3 ∧ g 4 = 4) ∧
    (swap 0 1 ∈ K ∧ swap 0 2 ∈ K ∧ swap 1 2 ∈ K) ∧
    (∀ a b : Fin 5, a ≠ b → swap a b ∉ H6) ∧
    ¬ ∃ g : S, K.map (MulAut.conj g).toMonoidHom = H6 := by
  have noswap : ∀ a b : Fin 5, a ≠ b → swap a b ∉ six := by decide +kernel
  refine ⟨H6_eq, fun _ => Iff.rfl, by decide, by decide, ?_, ?_, mem_K,
    ⟨(mem_K _).mpr (by decide), (mem_K _).mpr (by decide), (mem_K _).mpr (by decide)⟩, noswap, ?_⟩
  · have inj : Function.Injective emb := by
      have : ∀ a b, emb a = emb b → a = b := by decide +kernel
      exact this
    have r : emb.range = H6 := by
      have h1 : ∀ σ, emb σ ∈ six := by decide +kernel
      have h2 : ∀ g ∈ six, ∃ σ, emb σ = g := by decide +kernel
      ext g
      constructor
      · rintro ⟨σ, rfl⟩; exact h1 σ
      · exact fun hg => h2 g hg
    exact ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr r)⟩
  · have key : ∀ p : Fin 5, ∃ h ∈ six, h p ≠ p := by decide +kernel
    exact key
  · rintro ⟨g, hg⟩
    have key : ∀ g : S, g * swap 0 1 * g⁻¹ ∉ six := by decide +kernel
    refine key g ?_
    have : g * swap 0 1 * g⁻¹ ∈ H6 := by
      rw [← hg]
      exact ⟨swap 0 1, (mem_K _).mpr (by decide), rfl⟩
    exact this

/-! ### x.grp.zoo.a5-and-s5.07.solution -/

lemma size : Nat.card S = 120 := by rw [Nat.card_perm, Nat.card_fin]; decide
lemma alt : Nat.card A = 60 := by rw [nat_card_alternatingGroup, Nat.card_fin]; decide

lemma normal_iff (H : Subgroup S) : H.Normal ↔ H = ⊥ ∨ H = A ∨ H = ⊤ := by
  constructor
  · intro h
    have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (H.subgroupOf A) with e | e
    · have dis := subgroupOf_eq_bot.mp e
      let f := sign.comp H.subtype
      have inj : Function.Injective f := by
        apply (injective_iff_map_eq_one f).mpr
        intro z hz
        exact Subtype.ext (Subgroup.disjoint_def.mp dis z.property (mem_alternatingGroup.mpr hz))
      left
      apply eq_bot_iff.mpr
      intro z hz
      have central : z ∈ center S := by
        apply mem_center_iff.mpr
        intro g
        apply mul_inv_eq_iff_eq_mul.mp
        have ee : f ⟨g * z * g⁻¹, h.conj_mem z hz g⟩ = f ⟨z, hz⟩ := by
          change sign (g * z * g⁻¹) = sign z
          rw [map_mul, map_mul, map_inv, mul_comm (sign g), mul_inv_cancel_right]
        exact congrArg Subtype.val (inj ee)
      have cb : ∀ z : S, (∀ g : S, g * z = z * g) → z = 1 := by decide +kernel
      exact mem_bot.mpr (cb z (mem_center_iff.mp central))
    · have le := subgroupOf_eq_top.mp e
      have d := card_dvd_of_le le
      have b := H.card_le_card_group
      rw [size] at b
      rw [alt] at d
      obtain ⟨k, hk⟩ := d
      have hp : 0 < Nat.card H := Nat.card_pos
      right
      by_cases hc : Nat.card H = 60
      · exact .inl (eq_of_le_of_card_ge le (by rw [alt, hc])).symm
      · exact .inr (H.eq_top_of_card_eq (by
          rw [size, hk]
          rw [hk] at b hp hc
          omega))
  · rintro (rfl | rfl | rfl) <;> infer_instance

lemma no_forty (H : Subgroup S) : Nat.card H ≠ 40 := by
  intro h
  have e := H.index_mul_card
  rw [h, size] at e
  have c := H.index_normalCore_le_factorial_index
  rw [show H.index = 3 by omega, show (3 : ℕ).factorial = 6 by decide] at c
  have le := Nat.le_of_dvd (show 0 < Nat.card H from Nat.card_pos)
    (card_dvd_of_le H.normalCore_le)
  rw [h] at le
  rcases (normal_iff H.normalCore).mp inferInstance with z | z | z
  · rw [z, index_bot, size] at c; omega
  · rw [z, alt] at le; omega
  · rw [z, card_top, size] at le; omega

/-- The identity, the double transpositions and the elements of order five. -/
def N40 : Finset S :=
  Finset.univ.filter fun g => (g ^ 2 = 1 ∧ sign g = 1) ∨ g ^ 5 = 1

/-- Step 2: the sizes of the conjugacy classes. -/
lemma class_sizes :
    let cl : S → Finset S := fun a => Finset.univ.image fun g : S => g * a * g⁻¹
    let reps : List S := [1, swap 0 1, swap 0 1 * swap 2 3, cyc [0, 1, 2],
      cyc [0, 1, 2] * swap 3 4, cyc [0, 1, 2, 3], cyc [0, 1, 2, 3, 4]]
    reps.map (fun a => (cl a).card) = [1, 10, 15, 20, 20, 30, 24] ∧
    (∀ g : S, ∃ a ∈ reps, g ∈ cl a) ∧ reps.Pairwise (fun a b => Disjoint (cl a) (cl b)) := by
  decide +kernel

/-- x.grp.zoo.a5-and-s5.07.solution -/
theorem step_four_fails :
    (∀ H : Subgroup S, H.Normal → (1 : S) ∈ H ∧ (∀ h ∈ H, ∀ g : S, IsConj h g → g ∈ H) ∧
      Nat.card H ∣ 120) ∧
    (Finset.univ.filter fun g : S => g ^ 2 = 1 ∧ g ≠ 1 ∧ sign g = 1).card = 15 ∧
    (Finset.univ.filter fun g : S => g ^ 5 = 1 ∧ g ≠ 1).card = 24 ∧
    N40.card = 40 ∧ (1 + 15 + 24 = (40 : ℕ)) ∧ 40 ∣ 120 ∧
    swap 0 1 * swap 2 3 ∈ N40 ∧ swap 0 1 * swap 2 4 ∈ N40 ∧
    (swap 0 1 * swap 2 3 : S) * (swap 0 1 * swap 2 4) = cyc [2, 4, 3] ∧
    cyc [2, 4, 3] ∉ N40 ∧
    (¬ ∃ H : Subgroup S, (H : Set S) = (N40 : Set S)) ∧
    (∀ H : Subgroup S, H.Normal ↔ H = ⊥ ∨ H = A ∨ H = ⊤) ∧
    (∀ H : Subgroup S, Nat.card H ≠ 40) ∧
    (let cl : S → Finset S := fun a => Finset.univ.image fun g : S => g * a * g⁻¹
     let reps : List S := [1, swap 0 1, swap 0 1 * swap 2 3, cyc [0, 1, 2],
       cyc [0, 1, 2] * swap 3 4, cyc [0, 1, 2, 3], cyc [0, 1, 2, 3, 4]]
     reps.map (fun a => (cl a).card) = [1, 10, 15, 20, 20, 30, 24] ∧
     (∀ g : S, ∃ a ∈ reps, g ∈ cl a) ∧ reps.Pairwise (fun a b => Disjoint (cl a) (cl b))) := by
  have m1 : swap 0 1 * swap 2 3 ∈ N40 := by decide +kernel
  have m2 : swap 0 1 * swap 2 4 ∈ N40 := by decide +kernel
  have e : (swap 0 1 * swap 2 3 : S) * (swap 0 1 * swap 2 4) = cyc [2, 4, 3] := by decide
  have m3 : cyc [2, 4, 3] ∉ N40 := by decide +kernel
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide,
    m1, m2, e, m3, ?_, normal_iff, no_forty, class_sizes⟩
  · intro H hH
    refine ⟨one_mem H, fun h hh g hc => ?_, ?_⟩
    · obtain ⟨k, hk⟩ := isConj_iff.mp hc
      exact hk ▸ hH.conj_mem h hh k
    · have := H.card_subgroup_dvd_card
      rwa [size] at this
  · rintro ⟨H, hH⟩
    have mem : ∀ g, g ∈ H ↔ g ∈ N40 := fun g => by
      rw [← SetLike.mem_coe, hH, Finset.mem_coe]
    exact m3 (e ▸ (mem _).mp (mul_mem ((mem _).mpr m1) ((mem _).mpr m2)))

/-! ### x.grp.zoo.a5-and-s5.08.solution -/

/-- x.grp.zoo.a5-and-s5.08.solution -/
theorem derived_a5 :
    -- A
    (cyc [0, 1, 2] * cyc [2, 3, 4] = cyc [0, 1, 2, 3, 4] ∧
      cyc [2, 3, 4] * cyc [0, 1, 2] = cyc [0, 1, 3, 4, 2] ∧
      cyc [0, 1, 2, 3, 4] ≠ cyc [0, 1, 3, 4, 2] ∧ cyc [0, 1, 2] ∈ A ∧ cyc [2, 3, 4] ∈ A) ∧
    -- D
    ((∃ g h : A, ⁅g, h⁆ ≠ 1) ∧ commutator A ≠ ⊥) ∧
    -- B
    ((∀ k g h : A, k * ⁅g, h⁆ * k⁻¹ = ⁅k * g * k⁻¹, k * h * k⁻¹⁆) ∧ (commutator A).Normal) ∧
    -- C
    ((∀ M : Subgroup A, M.Normal → M ≠ ⊥ → M = ⊤) ∧ commutator A = ⊤) ∧
    -- E is false
    (Nat.card (Group.Abelianization A) = 1) ∧
    -- F
    (¬ (∀ g ∈ A, ∃ y ∈ A, y ^ 2 = g)) ∧
    (¬ ∀ (G : Type) [Group G], (∀ a : G, ∃ y : G, y ^ 2 = a) →
      ∀ a : G, ∃ g h : G, ⁅g, h⁆ = a) := by
  have simple : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have C : ∀ M : Subgroup A, M.Normal → M ≠ ⊥ → M = ⊤ := fun M hM h =>
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal M).resolve_left h
  have hc : cyc [0, 1, 2] ∈ A := by rw [mem_alternatingGroup]; decide
  have hc' : cyc [2, 3, 4] ∈ A := by rw [mem_alternatingGroup]; decide
  have D : ∃ g h : A, ⁅g, h⁆ ≠ 1 := by
    refine ⟨⟨_, hc⟩, ⟨_, hc'⟩, fun e => ?_⟩
    have := commutatorElement_eq_one_iff_mul_comm.mp e
    exact absurd (congrArg Subtype.val this)
      (by decide : cyc [0, 1, 2] * cyc [2, 3, 4] ≠ cyc [2, 3, 4] * cyc [0, 1, 2])
  have D' : commutator A ≠ ⊥ := by
    intro h
    obtain ⟨g, k, hgk⟩ := D
    have : ⁅g, k⁆ ∈ commutator A := by
      rw [commutator_eq_closure]; exact subset_closure ⟨g, k, rfl⟩
    rw [h, mem_bot] at this
    exact hgk this
  have top : commutator A = ⊤ := C _ inferInstance D'
  refine ⟨⟨by decide, by decide, by decide, hc, hc'⟩, ⟨D, D'⟩,
    ⟨fun k g h => by simp only [commutatorElement_def]; group, inferInstance⟩, ⟨C, top⟩, ?_, ?_, ?_⟩
  · have : (commutator A).index = 1 := by rw [top, index_top]
    exact this
  · have hd : d ∈ A := by rw [mem_alternatingGroup]; decide
    exact fun h => d_not_square (h d hd)
  · intro h
    have sq : ∀ a : Multiplicative (ZMod 3), ∃ y, y ^ 2 = a := by decide
    obtain ⟨g, k, e⟩ := h (Multiplicative (ZMod 3)) sq (Multiplicative.ofAdd 1)
    rw [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm g k)] at e
    exact absurd e (by decide)

/-! ### x.grp.zoo.a5-and-s5.09.solution -/

/-- x.grp.zoo.a5-and-s5.09.solution -/
theorem missing_step :
    (∀ a b p q r : Fin 5, [a, b, p, q, r].Nodup →
      let T := Finset.univ.filter fun σ : S =>
        ({a, b} : Finset (Fin 5)).image σ = {a, b} ∧
        ({p, q, r} : Finset (Fin 5)).image σ = {p, q, r}
      T.card = 12 ∧ (T.filter fun σ => sign σ = 1).card = 6 ∧
        (T.filter fun σ => sign σ = 1).image (fun σ => swap a b * σ) =
          T.filter fun σ => sign σ = -1) ∧
    (∀ a b p q r : Fin 5, [a, b, p, q, r].Nodup → ∀ H : Subgroup S, H ≤ A →
      (∀ h ∈ H, ({a, b} : Finset (Fin 5)).image h = {a, b}) →
      (∀ h ∈ H, ({p, q, r} : Finset (Fin 5)).image h = {p, q, r}) → Nat.card H ≤ 6) := by
  have count : ∀ a b p q r : Fin 5, [a, b, p, q, r].Nodup →
      let T := Finset.univ.filter fun σ : S =>
        ({a, b} : Finset (Fin 5)).image σ = {a, b} ∧
        ({p, q, r} : Finset (Fin 5)).image σ = {p, q, r}
      T.card = 12 ∧ (T.filter fun σ => sign σ = 1).card = 6 ∧
        (T.filter fun σ => sign σ = 1).image (fun σ => swap a b * σ) =
          T.filter fun σ => sign σ = -1 := by
    decide +kernel
  refine ⟨count, fun a b p q r hn H hA h1 h2 => ?_⟩
  classical
  refine le_of_le_of_eq ?_ (count a b p q r hn).2.1
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun h hh => ?_) (Finset.finite_toSet _)
  simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  exact ⟨⟨h1 h hh, h2 h hh⟩, mem_alternatingGroup.mp (hA hh)⟩

/-! ### x.grp.zoo.a5-and-s5.10.solution -/

def doubles : Set S := {g | ∃ a b c e : Fin 5, [a, b, c, e].Nodup ∧ g = swap a b * swap c e}

/-- x.grp.zoo.a5-and-s5.10.solution -/
theorem doubles_generate :
    doubles.ncard = 15 ∧ closure doubles ≤ A ∧
    (∀ a b c e f : Fin 5, [a, b, c, e, f].Nodup →
      (swap a b * swap c e) * (swap a b * swap c f) = cyc [c, f, e]) ∧
    (∀ g : S, g.IsThreeCycle → g ∈ closure doubles) ∧
    closure doubles = A := by
  have card : doubles.ncard = 15 := by
    have e : doubles = ((Finset.univ.filter fun g : S =>
        ∃ a b c e : Fin 5, [a, b, c, e].Nodup ∧ g = swap a b * swap c e) : Set S) := by
      ext g; simp [doubles]
    rw [e, Set.ncard_coe_finset]
    decide +kernel
  have le : closure doubles ≤ A := by
    rw [closure_le]
    rintro g ⟨a, b, c, e, hn, rfl⟩
    have key : ∀ a b c e : Fin 5, [a, b, c, e].Nodup → sign (swap a b * swap c e : S) = 1 := by
      decide +kernel
    exact mem_alternatingGroup.mpr (key a b c e hn)
  have prod : ∀ a b c e f : Fin 5, [a, b, c, e, f].Nodup →
      (swap a b * swap c e) * (swap a b * swap c f) = cyc [c, f, e] := by decide +kernel
  have three : ∀ g : S, g.IsThreeCycle → g ∈ closure doubles := by
    have key : ∀ g : S, g ^ 3 = 1 → g ≠ 1 → ∃ a b c e f : Fin 5,
        [a, b, c, e].Nodup ∧ [a, b, c, f].Nodup ∧
        g = (swap a b * swap c e) * (swap a b * swap c f) := by decide +kernel
    intro g hg
    have o := hg.orderOf
    obtain ⟨a, b, c, e, f, h1, h2, rfl⟩ := key g (o ▸ pow_orderOf_eq_one g)
      (fun h => by rw [h, orderOf_one] at o; omega)
    exact mul_mem (subset_closure ⟨a, b, c, e, h1, rfl⟩) (subset_closure ⟨a, b, c, f, h2, rfl⟩)
  refine ⟨card, le, prod, three, le_antisymm le ?_⟩
  have h3 : A = closure {g : S | g.IsThreeCycle} := closure_three_cycles_eq_alternating.symm
  rw [h3, closure_le]
  exact fun g hg => three g hg

end Arche.Lessons.Sol.L8.B8
