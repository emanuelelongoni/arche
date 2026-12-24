import Arche.Lessons.Amenable.FalseGrowth
import Arche.Lessons.Amenable.Kesten

namespace Arche.Lessons.Amenable.FalseGrowthTrue

open Geometric.FreeNotAmenable (Amen loss)
open FalseGrowth
open scoped Classical

noncomputable section

variable {G : Type*} [Group G]

/-! Growth and amenability. -/

/-- A finite generating set as a family of generators. -/
def family (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) : Group.Generators G S where
  val := Subtype.val
  closure_eq_top := by simpa using hS

lemma ball_eq (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤) (n : ℕ) :
    (Geometric.Amenable.ball (family S hS) n : Set G) = words S n := by
  ext g
  rw [Finset.mem_coe, Geometric.Amenable.inside, Group.Generators.wordLength_le_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.map fun p => cond p.2 (p.1 : G) (p.1 : G)⁻¹, by simpa, ?_, ?_⟩
    · intro x hx
      obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.mp hx
      cases b <;> simp
    · clear hw
      induction w with
      | nil => simp
      | cons p w ih =>
        obtain ⟨a, b⟩ := p
        rw [List.map_cons, List.prod_cons, ih, Group.Generators.wordProd_cons]
        rfl
  · rintro ⟨w, hw, h, rfl⟩
    have : ∃ v : List (S × Bool), v.length = w.length ∧ (family S hS).wordProd v = w.prod := by
      clear hw
      induction w with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons x w ih =>
        obtain ⟨v, hv, e⟩ := ih fun y hy => h y (by simp [hy])
        rcases h x (by simp) with hx | hx
        · exact ⟨(⟨x, hx⟩, true) :: v, by simp [hv], by
            rw [Group.Generators.wordProd_cons, e, List.prod_cons]; rfl⟩
        · exact ⟨(⟨x⁻¹, hx⟩, false) :: v, by simp [hv], by
            rw [Group.Generators.wordProd_cons, e, List.prod_cons]
            simp [family]⟩
    obtain ⟨v, hv, e⟩ := this
    exact ⟨v, hv ▸ hw, e⟩

/-- If the growth is not exponential, the group is amenable. -/
lemma not_exponential (S : Finset G) (hS : Subgroup.closure (S : Set G) = ⊤)
    (h : ¬ ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n → c ^ n ≤ (growth S n : ℝ)) : Amen G := by
  apply Geometric.Amenable.slowAmen (family S hS)
  intro δ hδ
  by_contra! hf
  have card (n) : (Geometric.Amenable.ball (family S hS) n).card = growth S n := by
    unfold growth; rw [← ball_eq S hS, Set.ncard_coe_finset]
  simp only [card] at hf
  refine h ⟨1 + δ, by linarith, fun n _ => ?_⟩
  clear * - card hf hδ
  induction n with
  | zero =>
    rw [pow_zero, ← card]
    exact_mod_cast Finset.card_pos.mpr ⟨1, (Geometric.Amenable.inside _ _ _).mpr (by simp)⟩
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hf n).le

/-- If the growth is exponential, then for some error the balls are not good for each radius. -/
lemma exponential (S : Finset G) (h : ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n → c ^ n ≤ (growth S n : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ¬ ∀ n : ℕ, ∀ u ∈ S ∪ S.image (·⁻¹),
      (loss (words_finite S n).toFinset u : ℝ) ≤ ε * (words_finite S n).toFinset.card := by
  obtain ⟨c, hc, h⟩ := h
  let T := S ∪ S.image (·⁻¹)
  refine ⟨(c - 1) / (2 * (T.card + 1)), by have := sub_pos.mpr hc; positivity, fun good => ?_⟩
  let B := fun n => (words_finite S n).toFinset
  have size (n) : (B n).card = growth S n := (Set.ncard_eq_toFinset_card _ _).symm
  have step (n : ℕ) : (growth S (n+1) : ℝ) ≤ (1 + c) / 2 * growth S n := by
    have sub : B (n+1) ⊆ B n ∪ T.biUnion fun u =>
        ((B n).filter fun x => u * x ∉ B n).image (u * ·) := by
      intro g hg
      obtain ⟨w, hw, hx, rfl⟩ := (Set.Finite.mem_toFinset _).mp hg
      by_cases hB : w.prod ∈ B n
      · exact Finset.mem_union_left _ hB
      cases w with
      | nil =>
        have : ([] : List G).prod ∈ words S n := ⟨[], by simp, by simp, rfl⟩
        exact absurd ((Set.Finite.mem_toFinset _).mpr this) hB
      | cons u w =>
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩)
        · refine Finset.mem_union.mpr ((hx u (by simp)).imp id fun h => ?_)
          exact Finset.mem_image.mpr ⟨_, h, inv_inv u⟩
        · rw [List.prod_cons] at hB ⊢
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr ⟨w, by simpa using hw,
              fun x h => hx x (by simp [h]), rfl⟩, hB⟩)
    have le : (B (n+1)).card ≤ (B n).card + ∑ u ∈ T, loss (B n) u :=
      (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => Finset.card_image_le)) _))
    have le' : ((B (n+1)).card : ℝ) ≤ (B n).card + ∑ u ∈ T, (loss (B n) u : ℝ) := by
      exact_mod_cast le
    have bound := Finset.sum_le_sum fun u hu => good n u hu
    rw [Finset.sum_const, nsmul_eq_mul] at bound
    have frac : (T.card : ℝ) * ((c - 1) / (2 * (T.card + 1))) ≤ (c - 1) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have := mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg (α := ℝ) (B n).card)
    rw [← size, ← size]
    have b' : ∑ u ∈ T, (loss (B n) u : ℝ) ≤
      T.card * ((c - 1) / (2 * (T.card + 1)) * (B n).card) := bound
    linarith
  have upper (n : ℕ) : (growth S n : ℝ) ≤ ((1 + c) / 2) ^ n := by
    induction n with
    | zero =>
      have : growth S 0 = 1 := by
        unfold growth
        have : words S 0 = {1} := by
          ext g
          constructor
          · rintro ⟨w, hw, -, rfl⟩
            simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]
          · rintro rfl; exact ⟨[], by simp, by simp, rfl⟩
        rw [this, Set.ncard_singleton]
      simp [this]
    | succ n ih =>
      rw [pow_succ']
      exact (step n).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  have := (h 1 le_rfl).trans (upper 1)
  simp at this
  linarith

/-! The sets of the last sentence. -/

/-- The pairs `(f, k)` with `0 ≤ k < n` and `f = 0` outside of `{0, …, n-1}`. -/
def box (n : ℕ) : Finset Lamp :=
  ((Finset.range n).powerset ×ˢ Finset.range n).image fun p =>
    ⟨p.1.sum fun i : ℕ => Finsupp.single (i : ℤ) 1, p.2⟩

lemma mem_box (n : ℕ) (p : Lamp) : p ∈ box n ↔
    (0 ≤ p.k ∧ p.k < n) ∧ ∀ i, (i < 0 ∨ (n : ℤ) ≤ i) → p.f i = 0 := by
  constructor
  · intro h
    obtain ⟨⟨A, k⟩, h', rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hA, hk⟩ := Finset.mem_product.mp h'
    have hk := Finset.mem_range.mp hk
    refine ⟨by simp at hk ⊢; exact hk, fun i hi => ?_⟩
    simp only [sum_apply]
    refine Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne ?_
    have := Finset.mem_range.mp (Finset.mem_powerset.mp hA hj)
    omega
  · rintro ⟨⟨h0, h1⟩, hf⟩
    refine Finset.mem_image.mpr ⟨((Finset.range n).filter fun i => p.f i = 1, p.k.toNat),
      Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
    ext i
    · simp only [sum_apply]
      by_cases hi : i < 0 ∨ (n : ℤ) ≤ i
      · rw [hf i hi]
        refine Finset.sum_eq_zero fun j hj => Finsupp.single_eq_of_ne ?_
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        omega
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i by omega)
        rw [Finset.sum_filter]
        simp only [Finsupp.single_apply, Nat.cast_inj]
        have hm : m ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        have two : ∀ a : ZMod 2, (if a = 1 then 1 else 0) = a := by decide
        rw [Finset.sum_eq_single m]
        · simpa using two (p.f m)
        · intro j _ hj; simp [Ne.symm hj]
        · exact fun h => absurd hm h
    · simp [h0]

/-- The step `t` moves at least half of the box out of the box. -/
lemma box_bad (n : ℕ) (hn : 1 ≤ n) : (box n).card ≤ 2 * loss (box n) t := by
  obtain ⟨last, hlast⟩ : ∃ l : ℤ, l = n - 1 := ⟨_, rfl⟩
  let A := (box n).filter fun p => p.f last = 1
  have flip : ((box n).filter fun p => ¬ p.f last = 1).card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun p => (⟨Finsupp.single last 1, 0⟩ : Lamp) * p) ?_
      fun _ _ _ _ h => mul_left_cancel h
    intro p hp
    obtain ⟨hp, h1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hk, hf⟩ := (mem_box n p).mp hp
    refine Finset.mem_filter.mpr ⟨(mem_box n _).mpr ⟨by simpa using hk, fun i hi => ?_⟩, ?_⟩
    · have : last ≠ i := by omega
      simp [this, hf i hi]
    · have two : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
      simp [two _ h1]
  have out : A.card ≤ loss (box n) t := by
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hp, h1⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hp, fun h => ?_⟩
    have := ((mem_box n _).mp h).2 n (.inr le_rfl)
    rw [show (t * p).f n = p.f last by simp [t, hlast], h1] at this
    exact one_ne_zero this
  have := Finset.card_filter_add_card_filter_not (s := box n) (fun p => p.f last = 1)
  change A.card + _ = _ at this
  omega

/-- The set of the inverses of the elements of the box. -/
def inverses (n : ℕ) : Finset Lamp := (box n).image (·⁻¹)

lemma inverses_card (n : ℕ) : (inverses n).card = (box n).card :=
  Finset.card_image_of_injective _ inv_injective

lemma inverses_loss (n : ℕ) (u : Lamp) :
    loss (inverses n) u ≤ ((box n).filter fun p => p * u⁻¹ ∉ box n).card := by
  refine Finset.card_le_card_of_injOn (·⁻¹) (fun x hx => ?_) inv_injective.injOn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
  refine Finset.mem_filter.mpr ⟨by simpa using hp, fun h => h2 ?_⟩
  exact Finset.mem_image.mpr ⟨_, h, by simp⟩

/-- The elements of the box with a given position are one of `n` equal parts. -/
lemma slice (n : ℕ) (k : ℤ) : n * ((box n).filter fun p => p.k = k).card ≤ (box n).card := by
  rw [← Finset.card_range n, ← Finset.card_product, Finset.card_range]
  refine Finset.card_le_card_of_injOn (fun q => ⟨q.2.f, q.1⟩) ?_ ?_
  · rintro ⟨j, p⟩ h
    obtain ⟨hj, hp⟩ := Finset.mem_product.mp h
    have hj := Finset.mem_range.mp hj
    obtain ⟨-, hf⟩ := (mem_box n p).mp (Finset.mem_filter.mp hp).1
    exact (mem_box n _).mpr ⟨by simp at hj ⊢; exact hj, hf⟩
  · rintro ⟨j, p⟩ h ⟨j', p'⟩ h' e
    have hk := (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
    have hk' := (Finset.mem_filter.mp (Finset.mem_product.mp h').2).2
    have e1 := congrArg Lamp.f e
    have e2 := congrArg Lamp.k e
    simp only [Nat.cast_inj] at e1 e2 hk hk'
    exact Prod.ext e2 (Lamp.ext e1 (hk.trans hk'.symm))

/-- The inverses of the elements of the box form a good set, if `n` is large. -/
lemma inverses_good (K : Finset Lamp) (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ n, N ≤ n →
    (inverses n).Nonempty ∧ ∀ u ∈ K, (loss (inverses n) u : ℝ) ≤ ε * (inverses n).card := by
  let S : Finset Lamp := {s, t, t⁻¹}
  have one (n : ℕ) (hn : 1 ≤ n) : ∀ u ∈ S, (loss (inverses n) u : ℝ) ≤
      1 / n * (inverses n).card := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have fin (u : Lamp) (k : ℤ) (h : ∀ p ∈ box n, p * u⁻¹ ∉ box n → p.k = k) :
        (loss (inverses n) u : ℝ) ≤ 1 / n * (inverses n).card := by
      have h1 : loss (inverses n) u ≤ ((box n).filter fun p => p.k = k).card :=
        (inverses_loss n u).trans (Finset.card_le_card fun p hp => by
          obtain ⟨a, b⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨a, h p a b⟩)
      have h2 := (Nat.mul_le_mul_left n h1).trans (slice n k)
      rw [inverses_card, one_div_mul_eq_div, le_div_iff₀ hn', mul_comm]
      exact_mod_cast h2
    intro u hu
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · refine fin s 0 fun p hp h => (h ?_).elim
      obtain ⟨hk, hf⟩ := (mem_box n p).mp hp
      refine (mem_box n _).mpr ⟨by simpa [s] using hk, fun i hi => ?_⟩
      have : 0 ≠ i - p.k := by omega
      simp [s, hf i hi, this]
    · refine fin t 0 fun p hp h => ?_
      obtain ⟨hk, hf⟩ := (mem_box n p).mp hp
      by_contra h0
      exact h ((mem_box n _).mpr ⟨by simp [t]; omega, fun i hi => by simp [t, hf i hi]⟩)
    · refine fin t⁻¹ (n - 1) fun p hp h => ?_
      obtain ⟨hk, hf⟩ := (mem_box n p).mp hp
      by_contra h0
      exact h ((mem_box n _).mpr ⟨by simp [t]; omega, fun i hi => by simp [t, hf i hi]⟩)
  have word (u : Lamp) : ∃ w : List Lamp, (∀ x ∈ w, x ∈ S) ∧ w.prod = u := by
    have hu : u ∈ Subgroup.closure {s, t} := generated ▸ Subgroup.mem_top u
    have hs : s⁻¹ = s := by ext i <;> simp [s]
    induction hu using Subgroup.closure_induction'' with
    | mem x hx =>
      refine ⟨[x], fun y hy => ?_, by simp⟩
      rw [List.mem_singleton.mp hy]
      rcases hx with rfl | rfl <;> simp [S]
    | inv_mem x hx =>
      refine ⟨[x⁻¹], fun y hy => ?_, by simp⟩
      rw [List.mem_singleton.mp hy]
      rcases hx with rfl | rfl <;> simp [S, hs]
    | one => exact ⟨[], by simp, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨v ++ w, fun x hx => (List.mem_append.mp hx).elim (hv x) (hw x), by simp⟩
  choose w hw e using word
  let m := K.sup fun u => (w u).length
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / ε)
  refine ⟨N + 1, fun n hn => ⟨?_, fun u hu => ?_⟩⟩
  · exact Finset.Nonempty.image ⟨1, (mem_box n 1).mpr ⟨by simp; omega, by simp⟩⟩ _
  · have h := Kesten.products (inverses n) (one n (by omega)) (w u) (hw u)
    rw [e] at h
    refine h.trans ?_
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have len : ((w u).length : ℝ) ≤ m := by
      exact_mod_cast Finset.le_sup (f := fun u => (w u).length) hu
    have big : (m : ℝ) / n ≤ ε := by
      rw [div_lt_iff₀ hε] at hN
      rw [div_le_iff₀ hn']
      have : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
      nlinarith
    calc _ ≤ (m : ℝ) * (1 / n * (inverses n).card) := by gcongr
      _ = m / n * (inverses n).card := by ring
      _ ≤ _ := by gcongr

/-- The part "What is true" of grp.amenable.false-growth.witness, the first two
sentences and the Følner sets `F_n`, which are the sets of the inverses. The elements themselves, the
box, are not good for the products `kF` from the left: `t` moves half of the box out of it. -/
theorem what_is_true :
    (∀ (G : Type*) [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
      (¬ ∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n → c ^ n ≤ (growth S n : ℝ)) → Amen G) ∧
    (∀ (G : Type*) [Group G] (S : Finset G),
      (∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n → c ^ n ≤ (growth S n : ℝ)) →
      ∃ ε : ℝ, 0 < ε ∧ ¬ ∀ n : ℕ, ∀ u ∈ S ∪ S.image (·⁻¹),
        (loss (words_finite S n).toFinset u : ℝ) ≤ ε * (words_finite S n).toFinset.card) ∧
    (∀ n, 1 ≤ n → (box n).card ≤ 2 * loss (box n) t) ∧
    (∀ (K : Finset Lamp) (ε : ℝ), 0 < ε → ∃ N, ∀ n, N ≤ n → (inverses n).Nonempty ∧
      ∀ u ∈ K, (loss (inverses n) u : ℝ) ≤ ε * (inverses n).card) :=
  ⟨fun _ _ => not_exponential, fun _ _ => exponential, box_bad, inverses_good⟩

end

end Arche.Lessons.Amenable.FalseGrowthTrue
