import Arche.Lessons.Ramsey.Graphs
import Arche.Lessons.Ramsey.Six
import Arche.Lessons.Ramsey.Monotone
import Arche.Lessons.Counting.Handshake

/-! The numbers `R(s, t)`: the recursion, `R(3, 4) = 9`, `R(4, 4) = 18`, and two consequences. -/

namespace Arche.Lessons.Next.N7Ramsey.Numbers
open Finset Arche.Lessons.Ramsey.Graphs

/-- `n` points are enough: for every colouring of the pairs of a set with `n` elements (`true` is
red, `false` is blue) there are `s` points with only red or `t` points with only blue pairs. -/
def Enough (s t n : ℕ) : Prop :=
  ∀ (V : Type) [DecidableEq V] (c : V → V → Bool), (∀ x y, c x y = c y x) →
    ∀ S : Finset V, S.card = n → Has c S true s ∨ Has c S false t

/-- The least number of points that is enough. -/
noncomputable def R (s t : ℕ) : ℕ := sInf {n | Enough s t n}

section basics
variable {V : Type} [DecidableEq V] {c : V → V → Bool} {S A : Finset V} {b : Bool} {k s t n : ℕ}

omit [DecidableEq V] in
lemma has_mono (h : Has c A b k) (sub : A ⊆ S) : Has c S b k := by
  obtain ⟨U, hU, r⟩ := h
  exact ⟨U, hU.trans sub, r⟩

lemma enough_mono {m : ℕ} (h : Enough s t n) (le : n ≤ m) : Enough s t m := by
  intro V _ c sym S hS
  obtain ⟨A, sub, hA⟩ := exists_subset_card_eq (show n ≤ S.card by omega)
  exact (h V c sym A hA).imp (has_mono · sub) (has_mono · sub)

/-- The number exists: this is Ramsey's theorem for two colours. -/
lemma enough_R (hs : 1 ≤ s) (ht : 1 ≤ t) : Enough s t (R s t) := by
  refine Nat.sInf_mem (s := {n | Enough s t n}) ⟨((s-1)+(t-1)).choose (s-1), ?_⟩
  intro V _ c sym S hS
  have h := graphs c sym (s-1) (t-1) S hS.ge
  rwa [show s-1+1 = s by omega, show t-1+1 = t by omega] at h

lemma R_le (h : Enough s t n) : R s t ≤ n := Nat.sInf_le h

lemma R_eq (h : Enough s t (n + 1)) (h' : ¬ Enough s t n) : R s t = n + 1 := by
  refine le_antisymm (R_le h) (not_lt.mp fun lt => h' (enough_mono ?_ (Nat.lt_succ_iff.mp lt)))
  exact Nat.sInf_mem (s := {n | Enough s t n}) ⟨_, h⟩

omit [DecidableEq V] in
/-- Exchange the colours. -/
lemma has_not : Has (fun x y => !c x y) S b k ↔ Has c S (!b) k := by
  unfold Has
  refine exists_congr fun U => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor <;> intro h i hi j hj ne <;> have := h hi hj ne <;> cases b <;> simpa using this

lemma enough_swap (h : Enough s t n) : Enough t s n := by
  intro V _ c sym S hS
  have := h V (fun x y => !c x y) (fun x y => by rw [sym]) S hS
  rw [has_not, has_not] at this
  exact this.symm

lemma R_swap (s t : ℕ) : R s t = R t s := by
  unfold R
  congr 1
  ext n
  exact ⟨enough_swap, enough_swap⟩

/-- A point joined to all points of a set in one colour can be added. -/
lemma add_point (sym : ∀ x y, c x y = c y x) {x : V} (hx : x ∈ S) (sub : A ⊆ S.erase x)
    (col : ∀ y ∈ A, c x y = b) (h : Has c A b k) : Has c S b (k + 1) := by
  obtain ⟨U, hU, size, one⟩ := h
  have out : x ∉ U := fun e => notMem_erase _ _ (sub (hU e))
  refine ⟨insert x U, insert_subset hx (hU.trans (sub.trans (erase_subset _ _))),
    by rw [card_insert_of_notMem out, size], ?_⟩
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl | hi' <;> rcases mem_insert.mp hj with rfl | hj'
  · exact (ne rfl).elim
  · exact col _ (hU hj')
  · rw [sym]; exact col _ (hU hi')
  · exact one hi' hj' ne

/-- The lines of the colour `b` at `x`. -/
def lines (c : V → V → Bool) (S : Finset V) (x : V) (b : Bool) : Finset V :=
  (S.erase x).filter (fun y => c x y = b)

lemma lines_add {x : V} (hx : x ∈ S) :
    (lines c S x true).card + (lines c S x false).card = S.card - 1 := by
  rw [← card_erase_of_mem hx, ← card_filter_add_card_filter_not (s := S.erase x) (fun y => c x y = true)]
  simp [lines]

/-- Step 1. A point with many red or many blue lines gives a good set. -/
lemma step1 (hs : 2 ≤ s) (ht : 2 ≤ t) (sym : ∀ x y, c x y = c y x) {x : V} (hx : x ∈ S)
    (h : R (s-1) t ≤ (lines c S x true).card ∨ R s (t-1) ≤ (lines c S x false).card) :
    Has c S true s ∨ Has c S false t := by
  have sub (b) : lines c S x b ⊆ S.erase x := filter_subset _ _
  have col (b) : ∀ y ∈ lines c S x b, c x y = b := fun y hy => (mem_filter.mp hy).2
  rcases h with h | h
  · rcases enough_mono (enough_R (by omega) (by omega)) h V c sym _ rfl with g | g
    · exact .inl (by simpa [show s-1+1 = s by omega] using add_point sym hx (sub _) (col _) g)
    · exact .inr (has_mono g ((sub _).trans (erase_subset _ _)))
  · rcases enough_mono (enough_R (by omega) (by omega)) h V c sym _ rfl with g | g
    · exact .inl (has_mono g ((sub _).trans (erase_subset _ _)))
    · exact .inr (by simpa [show t-1+1 = t by omega] using add_point sym hx (sub _) (col _) g)

/-- The sum of the red degrees is even: the red pairs are the lines of a graph, and the handshake
lemma applies to them. -/
lemma red_sum (sym : ∀ x y, c x y = c y x) (S : Finset V) :
    Even (∑ x ∈ S, (lines c S x true).card) := by
  classical
  let e := S.equivFin
  let E := {p : S × S // e p.1 < e p.2 ∧ c p.1 p.2 = true}
  have key := (Counting.Handshake.handshake (V := S) (E := E) (fun p => p.1.1) (fun p => p.1.2)
    (fun p h => by have := p.2.1; rw [h] at this; exact lt_irrefl _ this)).1
  have deg (x : S) : Counting.Handshake.degree (E := E) (fun p => p.1.1) (fun p => p.1.2) x =
      (lines c S x true).card := by
    unfold Counting.Handshake.degree
    rw [← card_filter]
    refine card_bij (fun p _ => if x = p.1.1 then (p.1.2 : V) else p.1.1) ?_ ?_ ?_
    · rintro ⟨⟨u, v⟩, lt, red⟩ hp
      have uv : u ≠ v := by rintro rfl; exact lt_irrefl _ lt
      simp only [mem_filter, mem_univ, true_and] at hp
      rcases hp with rfl | rfl
      · simp only [ite_true, lines, mem_filter, mem_erase]
        exact ⟨⟨fun h => uv (Subtype.ext h.symm), v.2⟩, red⟩
      · simp only [ite_eq_right uv.symm, lines, mem_filter, mem_erase]
        exact ⟨⟨fun h => uv (Subtype.ext h), u.2⟩, (sym _ _).trans red⟩
    · rintro ⟨⟨u, v⟩, lt, red⟩ hp ⟨⟨u', v'⟩, lt', red'⟩ hp' h
      have uv : u ≠ v := by rintro rfl; exact lt_irrefl _ lt
      have uv' : u' ≠ v' := by rintro rfl; exact lt_irrefl _ lt'
      simp only [mem_filter, mem_univ, true_and] at hp hp'
      rcases hp with rfl | rfl <;> rcases hp' with h1 | h1
      · subst h1
        simp only [ite_true] at h
        obtain rfl := Subtype.ext h
        rfl
      · subst h1
        simp only [ite_true, ite_eq_right uv'.symm] at h
        rw [Subtype.ext h] at lt
        exact (lt_asymm lt lt').elim
      · subst h1
        simp only [ite_true, ite_eq_right uv.symm] at h
        rw [Subtype.ext h] at lt
        exact (lt_asymm lt lt').elim
      · subst h1
        simp only [ite_eq_right uv.symm, ite_eq_right uv'.symm] at h
        obtain rfl := Subtype.ext h
        rfl
    · intro y hy
      simp only [lines, mem_filter, mem_erase] at hy
      obtain ⟨⟨yx, yS⟩, red⟩ := hy
      have ne : x ≠ ⟨y, yS⟩ := fun h => yx (congrArg Subtype.val h).symm
      rcases lt_or_gt_of_ne (e.injective.ne ne) with lt | lt
      · exact ⟨⟨(x, ⟨y, yS⟩), lt, red⟩, by simp, by simp⟩
      · exact ⟨⟨(⟨y, yS⟩, x), lt, (sym _ _).trans red⟩, by simp, by simp [ne]⟩
  rw [← sum_coe_sort S, ← sum_congr rfl (fun x _ => deg x), key]
  exact even_two_mul _

end basics

/-- comb.disorder.recursion.proof. -/
theorem recursion (s t : ℕ) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    R s t ≤ R (s-1) t + R s (t-1) ∧
    (Even (R (s-1) t) → Even (R s (t-1)) → R s t < R (s-1) t + R s (t-1)) := by
  -- a set of no points is not enough
  have pos : ∀ s t, 1 ≤ s → 1 ≤ t → 0 < R s t := by
    intro s t hs ht
    refine Nat.pos_of_ne_zero fun z => ?_
    have h := enough_R hs ht
    rw [z] at h
    rcases h ℕ (fun _ _ => true) (fun _ _ => rfl) ∅ rfl with ⟨U, sub, size, -⟩ | ⟨U, sub, size, -⟩ <;>
      rw [subset_empty.mp sub, card_empty] at size <;> omega
  have hp := pos (s-1) t (by omega) (by omega)
  have hq := pos s (t-1) (by omega) (by omega)
  generalize ep : R (s-1) t = p at *
  generalize eq : R s (t-1) = q at *
  constructor
  · -- Step 2
    refine R_le fun V _ c sym S hS => ?_
    obtain ⟨x, hx⟩ : S.Nonempty := card_pos.mp (by omega)
    have := lines_add (c := c) hx
    exact step1 hs ht sym hx (by rw [ep, eq]; omega)
  · -- Step 3
    intro pe qe
    have : Enough s t (p + q - 1) := by
      intro V _ c sym S hS
      by_contra bad
      have red : ∀ x ∈ S, (lines c S x true).card = p - 1 := by
        intro x hx
        have sum := lines_add (c := c) hx
        have no := mt (step1 hs ht sym hx) bad
        rw [ep, eq] at no
        omega
      have even := red_sum sym S
      rw [sum_congr rfl red, sum_const, hS, smul_eq_mul] at even
      have o1 : Odd (p + q - 1) := Nat.Even.sub_odd (by omega) (pe.add qe) odd_one
      have o2 : Odd (p - 1) := Nat.Even.sub_odd hp pe odd_one
      exact (Nat.not_even_iff_odd.mpr (o1.mul o2)) even
    have := R_le this
    omega

/-! ## Three or four among nine -/

/-- `R(2, 4) = 4`. -/
lemma R_two_four : R 2 4 = 4 := by
  refine R_eq (n := 3) ?_ ?_
  · intro V _ c sym S hS
    by_cases h : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ c x y = true
    · obtain ⟨x, hx, y, hy, ne, red⟩ := h
      refine .inl ⟨{x, y}, by simp [insert_subset_iff, hx, hy], card_pair ne, ?_⟩
      intro i hi j hj ij
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact (ij rfl).elim
      · exact red
      · exact (sym _ _).trans red
      · exact (ij rfl).elim
    · push Not at h
      exact .inr ⟨S, Subset.rfl, hS, fun i hi j hj ij => by simpa using h i hi j hj ij⟩
  · intro h
    rcases h (Fin 3) (fun _ _ => false) (fun _ _ => rfl) univ rfl with ⟨U, -, size, one⟩ | ⟨U, -, size, -⟩
    · obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (show 1 < U.card by omega)
      exact Bool.noConfusion (one hx hy ne)
    · have := card_le_univ U
      simp at this
      omega

/-- A set of three points with pairs of one colour from its three pairs. -/
lemma has_three {V : Type} [DecidableEq V] {c : V → V → Bool} (sym : ∀ x y, c x y = c y x)
    {S : Finset V} {b : Bool} {x y z : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (h : c x y = b) (h' : c x z = b) (h'' : c y z = b) :
    Has c S b 3 := by
  refine ⟨{x, y, z}, by simp [insert_subset_iff, hx, hy, hz], card_eq_three.mpr
    ⟨x, y, z, xy, xz, yz, rfl⟩, ?_⟩
  intro i hi j hj ij
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    first | exact (ij rfl).elim | assumption | rwa [sym]

lemma triple {V : Type} [DecidableEq V] {c : V → V → Bool} {S : Finset V} {b : Bool}
    (h : Has c S b 3) : ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ c x y = b ∧ c x z = b ∧ c y z = b := by
  obtain ⟨U, sub, size, one⟩ := h
  obtain ⟨x, y, z, xy, xz, yz, rfl⟩ := card_eq_three.mp size
  exact ⟨x, sub (by simp), y, sub (by simp), z, sub (by simp), xy, xz, yz,
    one (by simp) (by simp) xy, one (by simp) (by simp) xz, one (by simp) (by simp) yz⟩

/-- `R(3, 3) = 6`: the theorem on six points, for sets instead of the numbers `0, …, 5`. -/
lemma three_three : Enough 3 3 6 ∧ ¬ Enough 3 3 5 := by
  constructor
  · intro V _ c sym S hS
    let e : Fin 6 ≃ S := (S.equivFinOfCardEq hS).symm
    obtain ⟨i, j, k, ij, jk, h⟩ := Ramsey.Six.onePoint.1 (fun i j => c (e i) (e j))
    simp only [Ramsey.Six.mono, Bool.and_eq_true, beq_iff_eq] at h
    have ne {i j : Fin 6} (h : i < j) : (e i : V) ≠ e j :=
      fun g => h.ne (e.injective (Subtype.ext g))
    have := has_three (b := c (e i) (e j)) sym (e i).2 (e j).2 (e k).2 (ne ij) (ne (ij.trans jk))
      (ne jk) rfl h.1.symm h.2.symm
    cases hb : c (e i) (e j) <;> rw [hb] at this
    · exact .inr this
    · exact .inl this
  · intro h
    obtain ⟨c, hc⟩ := Ramsey.Six.onePoint.2
    let d : Fin 5 → Fin 5 → Bool := fun i j => c (min i j) (max i j)
    have sym : ∀ x y, d x y = d y x := fun x y => by simp only [d, min_comm, max_comm]
    have no : ∀ b, ¬ Has d univ b 3 := by
      intro b hb
      obtain ⟨U, -, size, one⟩ := hb
      let e := U.orderEmbOfFin size
      have mem (i : Fin 3) : e i ∈ U := U.orderEmbOfFin_mem size i
      have col (i j : Fin 3) (lt : i < j) : c (e i) (e j) = b := by
        have l := e.strictMono lt
        have := one (mem i) (mem j) l.ne
        simpa [d, l.le] using this
      refine hc ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
      simp [Ramsey.Six.mono, col 0 1 (by decide), col 0 2 (by decide), col 1 2 (by decide)]
    exact (h _ d sym univ (by simp)).elim (no _) (no _)

/-- Step 1. -/
lemma nine_enough : Enough 3 4 9 := by
  have h := (recursion 3 4 (by decide) (by decide)).2
  rw [show 3 - 1 = 2 from rfl, show 4 - 1 = 3 from rfl, R_two_four,
    R_eq (n := 5) three_three.1 three_three.2] at h
  exact enough_mono (enough_R (by decide) (by decide))
    (Nat.lt_succ_iff.mp (h (by decide) (by decide)))

/-- The red differences on the circle of eight. -/
def D : Finset (ZMod 8) := {1, 4, 7}

def circle (x y : ZMod 8) : Bool := decide (y - x ∈ D)

lemma circle_sym (x y : ZMod 8) : circle x y = circle y x := by
  have : ∀ d : ZMod 8, d ∈ D ↔ -d ∈ D := by decide
  simp only [circle, this (y - x), neg_sub]

/-- Step 2, the red pairs. -/
lemma circle_red : ¬ Has circle univ true 3 := by
  have sums : ∀ a ∈ D, ∀ b ∈ D, a + b ∈ ({0, 2, 3, 5, 6} : Finset (ZMod 8)) := by decide
  have apart : ∀ a ∈ ({0, 2, 3, 5, 6} : Finset (ZMod 8)), a ∉ D := by decide
  intro h
  obtain ⟨x, -, y, -, z, -, -, -, -, a, b, c⟩ := triple h
  simp only [circle, decide_eq_true_eq] at a b c
  have := sums _ a _ c
  rw [show y - x + (z - y) = z - x by ring] at this
  exact apart _ this b

/-- Four points without two neighbours are the four even or the four odd points: together with
their right neighbours they fill the circle, so that a point `x` is followed by `x + 2`. -/
lemma even_or_odd (U : Finset (ZMod 8)) (size : U.card = 4) (h : ∀ x ∈ U, x + 1 ∉ U) :
    U = {0, 2, 4, 6} ∨ U = {1, 3, 5, 7} := by
  let W := U.image (· + 1)
  have cW : W.card = 4 := by rw [card_image_of_injective _ (add_left_injective 1), size]
  have disj : Disjoint U W := by
    rw [disjoint_left]
    intro x hx hW
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hW
    exact h y hy hx
  have all : U ∪ W = univ := by
    rw [← card_eq_iff_eq_univ, card_union_of_disjoint disj, size, cW]; rfl
  have next : ∀ x ∈ U, x + 2 ∈ U := by
    intro x hx
    have : x + 2 ∈ U ∪ W := all ▸ mem_univ _
    refine (mem_union.mp this).resolve_right fun hW => ?_
    obtain ⟨y, hy, e⟩ := mem_image.mp hW
    have : y = x + 1 := by linear_combination e
    exact h x hx (this ▸ hy)
  have from_ (x : ZMod 8) (hx : x ∈ U) : ({x, x+2, x+2+2, x+2+2+2} : Finset (ZMod 8)) = U := by
    refine eq_of_subset_of_card_le ?_ ?_
    · have a := next _ hx
      have b := next _ a
      simp [insert_subset_iff, hx, a, b, next _ b]
    · rw [size]
      exact (show ∀ x : ZMod 8, 4 ≤ ({x, x+2, x+2+2, x+2+2+2} : Finset (ZMod 8)).card by decide) x
  obtain ⟨x, hx⟩ : U.Nonempty := card_pos.mp (by omega)
  rw [← from_ x hx]
  exact (show ∀ x : ZMod 8, ({x, x+2, x+2+2, x+2+2+2} : Finset (ZMod 8)) = {0, 2, 4, 6} ∨
    ({x, x+2, x+2+2, x+2+2+2} : Finset (ZMod 8)) = {1, 3, 5, 7} by decide) x

/-- Step 2, the blue pairs. -/
lemma circle_blue : ¬ Has circle univ false 4 := by
  rintro ⟨U, -, size, one⟩
  have no : ∀ x ∈ U, ∀ d ∈ D, x + d ∉ U := by
    intro x hx d hd hy
    have ne : x ≠ x + d := by
      intro e
      have : d = 0 := by linear_combination -e
      exact (show ∀ d ∈ D, d ≠ 0 by decide) d hd this
    have := one hx hy ne
    simp [circle, hd] at this
  rcases even_or_odd U size (fun x hx => no x hx 1 (by decide)) with rfl | rfl
  · exact no 0 (by decide) 4 (by decide) (by decide)
  · exact no 1 (by decide) 4 (by decide) (by decide)

/-- comb.disorder.nine.proof. -/
theorem nine : Enough 3 4 9 ∧ ¬ Enough 3 4 8 ∧ R 3 4 = 9 := by
  have no : ¬ Enough 3 4 8 := fun h =>
    (h (ZMod 8) circle circle_sym univ rfl).elim circle_red circle_blue
  exact ⟨nine_enough, no, R_eq nine_enough no⟩

/-! ## Four or four among eighteen -/

/-- The nonzero squares modulo `17`. -/
def Q : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}

def paley (x y : ZMod 17) : Bool := decide (y - x ∈ Q)

instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- Step 2. The facts on `Q` that are used. -/
lemma Q_facts : (∀ a, a ∈ Q ↔ a ≠ 0 ∧ ∃ b, a = b ^ 2) ∧ (-1 : ZMod 17) = 4 ^ 2 ∧
    (∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q) ∧ (∀ a ∈ Q, a⁻¹ ∈ Q) ∧
    (∀ a, a ≠ 0 → a ∉ Q → ∃ b ∈ Q, a = 3 * b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma paley_sym (x y : ZMod 17) : paley x y = paley y x := by
  have neg : ∀ a ∈ Q, -a ∈ Q := by
    intro a ha
    have := Q_facts.2.2.1 (-1) (by decide) a ha
    rwa [neg_one_mul] at this
  have : y - x ∈ Q ↔ x - y ∈ Q := ⟨fun h => by simpa using neg _ h, fun h => by simpa using neg _ h⟩
  simp only [paley, this]

/-- Step 3, in the form of differences. -/
lemma no_red {x y z w : ZMod 17} (xy : y - x ∈ Q) (xz : z - x ∈ Q) (xw : w - x ∈ Q)
    (yz : z - y ∈ Q) (yw : w - y ∈ Q) (zw : w - z ∈ Q) : False := by
  have mul := Q_facts.2.2.1
  -- subtract `x` and divide by `y - x`
  let r := (y - x)⁻¹
  have hr : r ∈ Q := Q_facts.2.2.2.1 _ xy
  have one : r * (y - x) = 1 := inv_mul_cancel₀ ((Q_facts.1 _).mp xy).1
  let a := r * (z - x)
  let b := r * (w - x)
  have ha : a ∈ Q := mul _ hr _ xz
  have hb : b ∈ Q := mul _ hr _ xw
  have ha' : a - 1 ∈ Q := by
    have := mul _ hr _ yz
    rwa [show r * (z - y) = a - 1 by simp only [a]; linear_combination -one] at this
  have hb' : b - 1 ∈ Q := by
    have := mul _ hr _ yw
    rwa [show r * (w - y) = b - 1 by simp only [b]; linear_combination -one] at this
  have hab : b - a ∈ Q := by
    have := mul _ hr _ zw
    rwa [show r * (w - z) = b - a by simp only [a, b]; ring] at this
  have three : ∀ a ∈ Q, a - 1 ∈ Q → a ∈ ({2, 9, 16} : Finset (ZMod 17)) := by decide
  have last : ∀ a ∈ ({2, 9, 16} : Finset (ZMod 17)), ∀ b ∈ ({2, 9, 16} : Finset (ZMod 17)),
      b - a ∉ Q := by decide
  exact last _ (three a ha ha') _ (three b hb hb') hab

lemma paley_red : ¬ Has paley univ true 4 := by
  rintro ⟨U, -, size, one⟩
  obtain ⟨x, y, z, w, xy, xz, xw, yz, yw, zw, rfl⟩ := card_eq_four.mp size
  have get {i j : ZMod 17} (hi : i ∈ ({x, y, z, w} : Finset (ZMod 17)))
      (hj : j ∈ ({x, y, z, w} : Finset (ZMod 17))) (ij : i ≠ j) : j - i ∈ Q := by
    simpa [paley] using one hi hj ij
  exact no_red (get (by simp) (by simp) xy) (get (by simp) (by simp) xz)
    (get (by simp) (by simp) xw) (get (by simp) (by simp) yz) (get (by simp) (by simp) yw)
    (get (by simp) (by simp) zw)

/-- Step 4: multiply four points with only blue pairs by `3`. -/
lemma paley_blue : ¬ Has paley univ false 4 := by
  rintro ⟨U, -, size, one⟩
  have inj : Function.Injective (fun x : ZMod 17 => 3 * x) := mul_right_injective₀ (by decide)
  refine paley_red ⟨U.image (3 * ·), subset_univ _, by rw [card_image_of_injective _ inj, size], ?_⟩
  intro i hi j hj ij
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hj
  have ne : x ≠ y := fun h => ij (h ▸ rfl)
  have blue : y - x ∉ Q := by simpa [paley] using one hx hy ne
  obtain ⟨a, ha, e⟩ := Q_facts.2.2.2.2 _ (sub_ne_zero.mpr ne.symm) blue
  have := Q_facts.2.2.1 9 (by decide) a ha
  rw [show 9 * a = 3 * y - 3 * x by linear_combination -3 * e] at this
  simpa [paley] using this

/-- comb.disorder.eighteen.proof. -/
theorem eighteen : Enough 4 4 18 ∧ ¬ Enough 4 4 17 ∧ R 4 4 = 18 := by
  have yes : Enough 4 4 18 := by
    have h := (recursion 4 4 (by decide) (by decide)).1
    rw [show 4 - 1 = 3 from rfl, R_swap 4 3, nine.2.2] at h
    exact enough_mono (enough_R (by decide) (by decide)) h
  have no : ¬ Enough 4 4 17 := fun h =>
    (h (ZMod 17) paley paley_sym univ rfl).elim paley_red paley_blue
  exact ⟨yes, no, R_eq yes no⟩

/-! ## Equal tables -/

/-- The colouring of the pairs of terms of a sequence: red if the later number is larger. -/
noncomputable def rising {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : Bool :=
  decide (x (min i j) < x (max i j))

lemma rising_lt {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (h : i < j) :
    rising x i j = decide (x i < x j) := by simp only [rising, min_eq_left h.le, max_eq_right h.le]

lemma rising_gt {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (h : j < i) :
    rising x i j = decide (x j < x i) := by simp only [rising, min_eq_right h.le, max_eq_left h.le]

/-- The people at `m` tables with `m` seats; friends sit at the same table. -/
def tables (m : ℕ) (p q : Fin m × Fin m) : Bool := decide (p.1 = q.1)

/-- comb.disorder.false-tables.witness. The refutation, with the examples for `k = 3` and `k = 4`,
and the remarks on the place where the argument breaks. -/
theorem falseTables :
    (¬ ∀ k, 2 ≤ k → ∀ n, (k-1)^2 < n → Enough k k n) ∧
    ((3-1)^2 < 5 ∧ ¬ Enough 3 3 5) ∧ ((4-1)^2 < 10 ∧ ¬ Enough 4 4 10 ∧ ¬ Enough 4 4 17) ∧
    -- the tables contain no `k` of one kind
    (∀ k, 2 ≤ k → Fintype.card (Fin (k-1) × Fin (k-1)) = (k-1)^2 ∧
      ∀ b, ¬ Has (tables (k-1)) univ b k) ∧
    -- for sequences more points are not possible, and red pairs can be continued
    (∀ k, 2 ≤ k → ∀ n, (k-1)^2 < n → ∀ x : Fin n → ℝ, Function.Injective x →
      Has (rising x) univ true k ∨ Has (rising x) univ false k) ∧
    (∀ n (x : Fin n → ℝ) (i j l : Fin n), i < j → j < l →
      rising x i j = true → rising x j l = true → rising x i l = true) ∧
    -- a friend of a friend can be a stranger
    (∃ c : Fin 3 → Fin 3 → Bool, (∀ x y, c x y = c y x) ∧
      c 0 1 = true ∧ c 1 2 = true ∧ c 0 2 = false) := by
  have ten : ¬ Enough 4 4 10 := fun h => eighteen.2.1 (enough_mono h (by decide))
  refine ⟨fun h => three_three.2 (h 3 (by decide) 5 (by decide)),
    ⟨by decide, three_three.2⟩, ⟨by decide, ten, eighteen.2.1⟩, ?_, ?_, ?_, ?_⟩
  · intro k hk
    refine ⟨by simp [sq], ?_⟩
    have small (U : Finset (Fin (k-1) × Fin (k-1))) (size : U.card = k)
        (f : Fin (k-1) × Fin (k-1) → Fin (k-1)) (inj : Set.InjOn f U) : False := by
      have := card_le_card_of_injOn f (fun _ _ => mem_univ _) inj
      rw [card_univ, Fintype.card_fin] at this
      omega
    rintro (_ | _) ⟨U, -, size, one⟩
    · refine small U size Prod.fst fun p hp q hq e => ?_
      by_contra ne
      simpa [tables, e] using one hp hq ne
    · refine small U size Prod.snd fun p hp q hq e => ?_
      by_contra ne
      have : p.1 = q.1 := by simpa [tables] using one hp hq ne
      exact ne (Prod.ext this e)
  · intro k hk n hn x inj
    have le : (k-1)*(k-1)+1 ≤ n := by rw [← sq]; exact hn
    let e : Fin ((k-1)*(k-1)+1) ↪o Fin n := Fin.castLEOrderEmb le
    have size (S : Finset (Fin ((k-1)*(k-1)+1))) (h : S.card = k-1+1) :
        (S.map e.toEmbedding).card = k := by rw [card_map, h]; omega
    rcases Ramsey.Monotone.monotone (k-1) (k-1) (x ∘ e) (inj.comp e.injective) with
      ⟨S, hS, m⟩ | ⟨S, hS, m⟩
    · refine .inl ⟨S.map e.toEmbedding, subset_univ _, size S hS, ?_⟩
      intro i hi j hj ij
      obtain ⟨i, hi', rfl⟩ := mem_map.mp hi
      obtain ⟨j, hj', rfl⟩ := mem_map.mp hj
      rcases lt_or_gt_of_ne ij with lt | lt
      · exact (rising_lt x lt).trans (decide_eq_true (m hi' hj' (e.lt_iff_lt.mp lt)))
      · exact (rising_gt x lt).trans (decide_eq_true (m hj' hi' (e.lt_iff_lt.mp lt)))
    · refine .inr ⟨S.map e.toEmbedding, subset_univ _, size S hS, ?_⟩
      intro i hi j hj ij
      obtain ⟨i, hi', rfl⟩ := mem_map.mp hi
      obtain ⟨j, hj', rfl⟩ := mem_map.mp hj
      rcases lt_or_gt_of_ne ij with lt | lt
      · exact (rising_lt x lt).trans (decide_eq_false (not_lt.mpr (m hi' hj' (e.lt_iff_lt.mp lt)).le))
      · exact (rising_gt x lt).trans (decide_eq_false (not_lt.mpr (m hj' hi' (e.lt_iff_lt.mp lt)).le))
  · intro n x i j l ij jl a b
    simp only [rising, min_eq_left ij.le, max_eq_right ij.le, min_eq_left jl.le, max_eq_right jl.le,
      min_eq_left (ij.trans jl).le, max_eq_right (ij.trans jl).le, decide_eq_true_eq] at *
    exact a.trans b
  · exact ⟨fun x y => decide (x = 1 ∨ y = 1), by decide, by decide, by decide, by decide⟩

/-! ## A hundred people -/

/-- The pairs of `n` points. A colouring is a map from `Pairs n` to `Bool`. -/
abbrev Pairs (n : ℕ) := {e : Finset (Fin n) // e.card = 2}

/-- The colourings in which all pairs inside `U` have the same colour. -/
def bad {n : ℕ} (U : Finset (Fin n)) : Finset (Pairs n → Bool) :=
  univ.filter fun f => ∃ b, ∀ e : Pairs n, e.1 ⊆ U → f e = b

lemma mem_bad {n : ℕ} {U : Finset (Fin n)} {f : Pairs n → Bool} :
    f ∈ bad U ↔ ∃ b, ∀ e : Pairs n, e.1 ⊆ U → f e = b := by simp [bad]

/-- The colouring with only red pairs is counted for every group. -/
lemma red_bad (n : ℕ) : ∃ f : Pairs n → Bool, ∀ U, f ∈ bad U :=
  ⟨fun _ => true, fun _ => mem_bad.mpr ⟨true, fun _ _ => rfl⟩⟩

/-- If the bad colourings, counted for each group of ten, are fewer than all colourings, then
some colouring is left over. -/
lemma left_over (n : ℕ)
    (h : ∑ U ∈ powersetCard 10 univ, (bad (n := n) U).card < Fintype.card (Pairs n → Bool)) :
    ∃ c : Fin n → Fin n → Bool, (∀ x y, c x y = c y x) ∧ ∀ b, ¬ Has c univ b 10 := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ (powersetCard 10 univ).biUnion (bad (n := n)) := by
    by_contra! all
    rw [← card_univ, ← eq_univ_iff_forall.mpr all] at h
    exact absurd card_biUnion_le (not_le.mpr h)
  let c : Fin n → Fin n → Bool := fun x y =>
    if h : ({x, y} : Finset (Fin n)).card = 2 then f ⟨_, h⟩ else true
  refine ⟨c, fun x y => by simp only [c, pair_comm], ?_⟩
  rintro b ⟨U, -, size, one⟩
  refine hf (mem_biUnion.mpr ⟨U, mem_powersetCard.mpr ⟨subset_univ _, size⟩, mem_bad.mpr ⟨b, ?_⟩⟩)
  rintro ⟨e, he⟩ sub
  obtain ⟨x, y, ne, rfl⟩ := card_eq_two.mp he
  have := one (sub (mem_insert_self _ _)) (sub (mem_insert_of_mem (mem_singleton_self _))) ne
  simpa only [c, he, dite_true] using this

/-- A group of ten has `45` pairs, and `2 · 2 ^ (N - 45)` colourings give them one colour. -/
lemma bad_card {n : ℕ} (U : Finset (Fin n)) (hU : U.card = 10) :
    (bad U).card = 2 * 2 ^ (n.choose 2 - 45) := by
  have inside : (univ.filter fun e : Pairs n => e.1 ⊆ U).card = 45 := by
    rw [show 45 = (powersetCard 2 U).card by rw [card_powersetCard, hU]; rfl]
    refine card_bij (fun e _ => e.1) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
    · exact fun e he => mem_powersetCard.mpr ⟨(mem_filter.mp he).2, e.2⟩
    · intro e he
      obtain ⟨sub, two⟩ := mem_powersetCard.mp he
      exact ⟨⟨e, two⟩, mem_filter.mpr ⟨mem_univ _, sub⟩, rfl⟩
  have outside : (univ.filter fun e : Pairs n => ¬ e.1 ⊆ U).card = n.choose 2 - 45 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Pairs n))) (fun e => e.1 ⊆ U)
    rw [inside, card_univ, Fintype.card_finset_len, Fintype.card_fin] at this
    omega
  let A (b : Bool) : Finset (Pairs n → Bool) :=
    Fintype.piFinset fun e => if e.1 ⊆ U then {b} else univ
  have mem (b : Bool) (f) : f ∈ A b ↔ ∀ e : Pairs n, e.1 ⊆ U → f e = b := by
    simp only [A, Fintype.mem_piFinset]
    refine forall_congr' fun e => ?_
    split <;> simp_all
  have card (b : Bool) : (A b).card = 2 ^ (n.choose 2 - 45) := by
    rw [Fintype.card_piFinset, ← outside, ← prod_const, prod_filter]
    refine prod_congr rfl fun e _ => ?_
    split <;> simp_all
  have split : bad U = A true ∪ A false := by
    ext f
    simp only [bad, mem_filter, mem_univ, true_and, mem_union, mem, Bool.exists_bool]
    exact or_comm
  have disj : Disjoint (A true) (A false) := by
    rw [disjoint_left]
    intro f h h'
    obtain ⟨e, he⟩ := card_pos.mp (inside ▸ (by decide : 0 < 45))
    have := ((mem _ _).mp h e (mem_filter.mp he).2).symm.trans ((mem _ _).mp h' e (mem_filter.mp he).2)
    exact Bool.noConfusion this
  rw [split, card_union_of_disjoint disj, card, card]
  ring

/-- x.comb.disorder.hundred.solution. The numbers of the problem, part (a) with the count of its
proof, and the calculation for `101` points: the bound is larger than the number of all colourings,
and it counts some colourings several times. -/
theorem hundred :
    (Nat.choose 100 10 = 17310309456440 ∧ 2 ^ 44 = 17592186044416) ∧
    -- (a)
    (∃ c : Fin 100 → Fin 100 → Bool, (∀ x y, c x y = c y x) ∧ ∀ b, ¬ Has c univ b 10) ∧
    (Fintype.card (Pairs 100 → Bool) = 2 ^ 4950 ∧
      ∑ U ∈ powersetCard 10 univ, (bad (n := 100) U).card =
        2 * Nat.choose 100 10 * 2 ^ (4950 - 45) ∧
      2 * Nat.choose 100 10 * 2 ^ (4950 - 45) < 2 ^ 4950) ∧
    -- (b)
    (91 * Nat.choose 101 10 = 101 * Nat.choose 100 10 ∧ Nat.choose 101 10 = 19212541264840 ∧
      2 ^ 44 < Nat.choose 101 10) ∧
    (Fintype.card (Pairs 101 → Bool) <
      ∑ U ∈ powersetCard 10 univ, (bad (n := 101) U).card) ∧
    (∃ f : Pairs 101 → Bool, ∀ U, f ∈ bad U) := by
  have c100 : Nat.choose 100 10 = 17310309456440 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have c101 : Nat.choose 101 10 = 19212541264840 := by
    rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
  have total (n : ℕ) : Fintype.card (Pairs n → Bool) = 2 ^ n.choose 2 := by
    rw [Fintype.card_fun, Fintype.card_finset_len, Fintype.card_fin, Fintype.card_bool]
  have sum (n : ℕ) : ∑ U ∈ powersetCard 10 univ, (bad (n := n) U).card =
      2 * n.choose 10 * 2 ^ (n.choose 2 - 45) := by
    rw [sum_congr rfl (fun U hU => bad_card U (mem_powersetCard.mp hU).2), sum_const,
      card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have p100 : Nat.choose 100 2 = 4950 := by decide +kernel
  have p101 : Nat.choose 101 2 = 5050 := by decide +kernel
  -- the bound for the bad colourings is `2 C / 2 ^ 45` times the number of all colourings
  have split (n : ℕ) (h : 45 ≤ n) : (2 : ℕ) ^ n = 2 * 2 ^ 44 * 2 ^ (n - 45) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have below (n C : ℕ) (h : 45 ≤ n) (hC : C < 2 ^ 44) : 2 * C * 2 ^ (n - 45) < 2 ^ n := by
    rw [split n h]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  have above (n C : ℕ) (h : 45 ≤ n) (hC : 2 ^ 44 < C) : 2 ^ n < 2 * C * 2 ^ (n - 45) := by
    rw [split n h]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  have less := below 4950 (Nat.choose 100 10) (by norm_num) (by rw [c100]; norm_num)
  have s100 := sum 100
  have t100 := total 100
  rw [p100] at s100 t100
  refine ⟨⟨c100, by norm_num⟩, ?_, ⟨t100, s100, less⟩, ⟨by rw [c100, c101], c101,
    by rw [c101]; norm_num⟩, ?_, ?_⟩
  · exact left_over 100 (by rw [s100, t100]; exact less)
  · rw [sum, total, p101]
    exact above 5050 _ (by norm_num) (by rw [c101]; norm_num)
  · exact red_bad 101

end Arche.Lessons.Next.N7Ramsey.Numbers
