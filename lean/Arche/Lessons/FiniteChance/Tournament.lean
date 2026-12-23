import Mathlib
import Arche.Lessons.FiniteChance.Birthday

noncomputable section
namespace Arche.Lessons.FiniteChance.Tournament
open Finset Arche.Lessons.FiniteChance.Space

open Arche.Lessons.FiniteChance.Birthday
open scoped Classical
open Filter Topology

-- Joint success on every subfamily gives the product for simultaneous failure.
lemma avoid {V Ω : Type} [Fintype Ω] (p : Law Ω) (T : V → Ω → Prop)
    (q : ℝ) (s : Finset V)
    (joint : ∀ u ⊆ s, P p (fun w => ∀ x ∈ u, T x w) = q ^ u.card) :
    P p (fun w => ∀ x ∈ s, ¬ T x w) = (1-q)^s.card := by
  have aux (r : Finset V) : ∀ u : Finset V, r ∪ u ⊆ s → Disjoint r u →
      P p (fun w => (∀ x ∈ r, ¬ T x w) ∧ (∀ x ∈ u, T x w)) =
        (1-q)^r.card * q^u.card := by
    induction r using Finset.induction_on with
    | empty =>
      intro u h _
      simpa using joint u (by simpa using h)
    | @insert x r hx ih =>
      intro u h d
      have nd := disjoint_insert_left.mp d
      have a := ih u (by grind) nd.2
      have b := ih (insert x u) (by grind) (disjoint_insert_right.mpr ⟨hx,nd.2⟩)
      rw [card_insert_of_notMem nd.1] at b
      rw [card_insert_of_notMem hx,pow_succ]
      have splitEq :
          P p (fun w => (∀ y ∈ insert x r, ¬ T y w) ∧ (∀ y ∈ u, T y w)) =
          P p (fun w => (∀ y ∈ r, ¬ T y w) ∧ (∀ y ∈ u, T y w)) -
          P p (fun w => (∀ y ∈ r, ¬ T y w) ∧ (∀ y ∈ insert x u, T y w)) := by
        unfold P E
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro w _
        by_cases e : T x w <;> simp [e]
      rw [splitEq,a,b,pow_succ]
      ring
  simpa using aux s ∅ (by simp) (by simp)

variable {n : ℕ}
abbrev Games (n : ℕ) := Fin n × Fin n → Bool
def key (z : Fin n × Fin n) := if z.1 < z.2 then z else z.swap
def beats (w : Games n) (x y : Fin n) : Prop :=
  w (key (x,y)) = decide (x < y)
def sweep (K : Finset (Fin n)) (x : Fin n) (w : Games n) :=
  ∀ y ∈ K, beats w x y

lemma tournament (w : Games n) (x y : Fin n) (h : x ≠ y) :
    beats w x y ↔ ¬ beats w y x := by
  rcases lt_or_gt_of_ne h with a|a
  · simp [beats,key,a,not_lt.mpr a.le]
  · simp [beats,key,a,not_lt.mpr a.le]

lemma independent (K S : Finset (Fin n)) (h : S ⊆ Kᶜ) :
    P (uniform (Games n)) (fun w => ∀ x ∈ S, sweep K x w) =
      ((1/2:ℝ)^K.card)^S.card := by
  let R := S ×ˢ K
  let b := fun z : Fin n × Fin n => decide (z.2 ∈ K)
  have out (x) (hx : x ∈ S) : x ∉ K := mem_compl.mp (h hx)
  have inj : Set.InjOn key (R : Set (Fin n × Fin n)) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv eq
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have := out x hx
    have := out u hu
    simp [key] at eq
    split_ifs at eq <;> simp_all
  have eq : (fun w => ∀ x ∈ S, sweep K x w) =
      (fun w : Games n => ∀ z ∈ R.image key, w z = b z) := by
    funext w
    apply propext
    have val (x y : Fin n) (hx : x ∈ S) (hy : y ∈ K) :
        b (key (x,y)) = decide (x < y) := by
      by_cases a : x < y <;> simp [b,key,a,hy,out x hx]
    constructor
    · intro t z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      rw [val x y hx hy]
      exact t x hx y hy
    · intro t x hx y hy
      unfold beats
      rw [← val x y hx hy]
      exact t _ (mem_image_of_mem key (mem_product.mpr ⟨hx,hy⟩))
  rw [eq,prescribed,card_image_of_injOn inj,card_product,Fintype.card_bool,
      mul_comm,pow_mul]
  norm_num

def bad (K : Finset (Fin n)) (w : Games n) := ∀ x ∈ Kᶜ, ¬ sweep K x w
lemma failure (K : Finset (Fin n)) :
    P (uniform (Games n)) (bad K) = (1-(1/2:ℝ)^K.card)^(n-K.card) := by
  unfold bad
  simpa [card_compl] using avoid (uniform (Games n)) (sweep K)
    ((1/2:ℝ)^K.card) Kᶜ (independent K)

def condition (n k : ℕ) := (n.choose k : ℝ) * (1-(1/2:ℝ)^k)^(n-k) < 1

/-- prob.finite.tournament.proof, independent games and the union bound. -/
theorem existsGames (k : ℕ) (_hk : 1 ≤ k) (_hn : k < n) (c : condition n k) :
    ∃ W : Fin n → Fin n → Prop, (∀ x y, x ≠ y → (W x y ↔ ¬ W y x)) ∧
      ∀ K : Finset (Fin n), K.card = k → ∃ x ∉ K, ∀ y ∈ K, W x y := by
  let p := uniform (Games n)
  let sets := powersetCard k (univ : Finset (Fin n))
  have u := unionBound p sets bad
  have lim : (∑ K ∈ sets, P p (bad K)) < 1 := by
    rw [sum_congr rfl (fun K h => (failure K).trans
      (congrArg (fun m => (1-(1/2:ℝ)^m)^(n-m)) (mem_powersetCard.mp h).2))]
    simpa [sets,card_powersetCard,condition] using c
  have good : ∃ w : Games n, ¬ ∃ K ∈ sets, bad K w := by
    by_contra! h
    have t := u.trans_lt lim
    unfold P at t
    simp_rw [show ∀ w, (∃ K ∈ sets, bad K w) = True from fun w => eq_true (h w)] at t
    simp [const] at t
  obtain ⟨w,hw⟩ := good
  refine ⟨beats w,tournament w,fun K hK => ?_⟩
  have a : ¬ bad K w := fun h => hw ⟨K,by simp [sets,hK],h⟩
  unfold bad at a
  push Not at a
  obtain ⟨x,hx,t⟩ := a
  exact ⟨x,mem_compl.mp hx,t⟩

/-- prob.finite.tournament.proof, eventual validity for each fixed positive k. -/
theorem eventually (k : ℕ) (hk : 1 ≤ k) : ∀ᶠ n in atTop, k < n ∧ condition n k := by
  let r := 1-(1/2:ℝ)^k
  have hr : 0 < r := sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hr' : r < 1 := sub_lt_self _ (by positivity)
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one k hr.le hr'
  have small := lim.eventually (gt_mem_nhds (pow_pos hr k))
  filter_upwards [small,eventually_gt_atTop k] with n hn h
  refine ⟨h,?_⟩
  change (n.choose k : ℝ) * r^(n-k) < 1
  have b : (n.choose k : ℝ) ≤ (n:ℝ)^k := by exact_mod_cast Nat.choose_le_pow n k
  refine (mul_le_mul_of_nonneg_right b (pow_nonneg hr.le _)).trans_lt ?_
  rw [pow_sub₀ _ hr.ne' h.le,← div_eq_mul_inv,← mul_div_assoc,div_lt_iff₀ (pow_pos hr k),one_mul]
  exact hn
/-- prob.finite.tournament.proof, both the construction and the large-n assertion. -/
theorem result (k : ℕ) (hk : 1 ≤ k) :
    (∀ m, k < m → condition m k →
      ∃ W : Fin m → Fin m → Prop, (∀ x y, x ≠ y → (W x y ↔ ¬ W y x)) ∧
        ∀ K : Finset (Fin m), K.card = k → ∃ x ∉ K, ∀ y ∈ K, W x y) ∧
    (∀ᶠ m in atTop, k < m ∧ condition m k) :=
  ⟨fun _ => existsGames k hk, eventually k hk⟩

end Arche.Lessons.FiniteChance.Tournament
