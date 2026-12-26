import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Colours of edges: two sides, and tournaments in rounds. -/

namespace Arche.Lessons.Next.N7Colours.Rounds

open Finset
open scoped Classical

/-! ### Two sides -/

section Konig

variable {V : Type*}

/-- `f` colours the edges of `H` with the colours `0, …, D - 1`, and any two edges with a
common end have different colours. -/
structure Good (H : SimpleGraph V) (D : ℕ) (f : V → V → ℕ) : Prop where
  symm : ∀ x y, H.Adj x y → f x y = f y x
  lt : ∀ x y, H.Adj x y → f x y < D
  ne : ∀ x y z, H.Adj x y → H.Adj x z → f x y = f x z → y = z

/-- The colour `c` does not occur at `x`. -/
def Missing (H : SimpleGraph V) (f : V → V → ℕ) (c : ℕ) (x : V) : Prop :=
  ∀ y, H.Adj x y → f x y ≠ c

/-- `On H f c d v n x`: the way that begins at `v` and uses edges of the colours
`c, d, c, d, …` in turn is at `x` after `n` edges. -/
inductive On (H : SimpleGraph V) (f : V → V → ℕ) (c d : ℕ) (v : V) : ℕ → V → Prop
  | start : On H f c d v 0 v
  | odd {n x y} (p : On H f c d v n x) (hn : Even n) (e : H.Adj x y) (h : f x y = c) :
      On H f c d v (n + 1) y
  | even {n x y} (p : On H f c d v n x) (hn : ¬ Even n) (e : H.Adj x y) (h : f x y = d) :
      On H f c d v (n + 1) y

variable {H : SimpleGraph V} {f : V → V → ℕ} {D c d : ℕ} {u v : V}

/-- The last edge of the way has the colour `c` after an odd number of edges, and `d` after an
even one. -/
lemma last_edge {n : ℕ} {x : V} (p : On H f c d v (n + 1) x) :
    ∃ w, On H f c d v n w ∧ H.Adj w x ∧ f w x = if Even n then c else d := by
  cases p with
  | odd p hn e h => exact ⟨_, p, e, by simp [hn, h]⟩
  | even p hn e h => exact ⟨_, p, e, by simp [hn, h]⟩

/-- After an even number of edges the way is on the side of `v`, otherwise on the other. -/
lemma side_of (s : V → Bool) (hs : ∀ x y, H.Adj x y → s x ≠ s y) {n : ℕ} {x : V}
    (p : On H f c d v n x) : s x = s v ↔ Even n := by
  induction p with
  | start => simp
  | odd p hn e h ih | even p hn e h ih =>
    have := hs _ _ e
    rw [Nat.even_add_one, ← ih]
    revert this
    generalize s _ = a, s _ = b, s v = t
    revert a b t
    decide

/-- Step 2. The way is a path: it does not come back to a vertex. -/
lemma way_is_path (g : Good H D f) (s : V → Bool) (hs : ∀ x y, H.Adj x y → s x ≠ s y)
    (hd : Missing H f d v) {n m : ℕ} {x : V} (p : On H f c d v n x) (q : On H f c d v m x) :
    n = m := by
  have back : ∀ {k}, ¬ On H f c d v (k + 1) v := by
    intro k r
    have ev := (side_of s hs r).mp rfl
    obtain ⟨w, _, e, h⟩ := last_edge r
    rw [ite_eq_right (Nat.even_add_one.mp ev)] at h
    exact hd w e.symm ((g.symm _ _ e).symm.trans h)
  induction n generalizing m x with
  | zero =>
    cases p
    cases m with
    | zero => rfl
    | succ k => exact (back q).elim
  | succ n ih =>
    cases m with
    | zero => cases q; exact (back p).elim
    | succ m =>
      have par : Even n ↔ Even m := by
        have := (side_of s hs p).symm.trans (side_of s hs q)
        rw [Nat.even_add_one, Nat.even_add_one] at this
        exact not_iff_not.mp this
      obtain ⟨w, pw, e, h⟩ := last_edge p
      obtain ⟨z, qz, e', h'⟩ := last_edge q
      have : w = z := g.ne x w z e.symm e'.symm (by
        rw [← g.symm _ _ e, ← g.symm _ _ e', h, h']; simp [par])
      subst this
      rw [ih pw qz]

/-- Step 2. The path contains every edge of the two colours at each of its vertices. -/
lemma way_closed (g : Good H D f) (hd : Missing H f d v) {n : ℕ} {x y : V}
    (p : On H f c d v n x) (e : H.Adj x y) (h : f x y = c ∨ f x y = d) :
    ∃ m, On H f c d v m y := by
  by_cases hn : Even n
  · rcases h with h | h
    · exact ⟨_, .odd p hn e h⟩
    cases n with
    | zero => cases p; exact (hd y e h).elim
    | succ n =>
      obtain ⟨w, pw, e', h'⟩ := last_edge p
      rw [ite_eq_right (Nat.even_add_one.mp hn)] at h'
      obtain rfl := g.ne x y w e e'.symm (by rw [h, ← g.symm _ _ e', h'])
      exact ⟨_, pw⟩
  · rcases h with h | h
    · cases n with
      | zero => simp at hn
      | succ n =>
        obtain ⟨w, pw, e', h'⟩ := last_edge p
        rw [ite_eq_left (by simpa [Nat.even_add_one] using hn)] at h'
        obtain rfl := g.ne x y w e e'.symm (by rw [h, ← g.symm _ _ e', h'])
        exact ⟨_, pw⟩
    · exact ⟨_, .even p hn e h⟩

/-- Step 2. Exchange `c` and `d` on the edges of the path `W`. The colouring is still correct,
`c` is missing at `v`, and nothing changes at a vertex outside `W`. -/
lemma exchange (g : Good H D f) (hcD : c < D) (hdD : d < D) (hd : Missing H f d v) :
    ∃ f', Good H D f' ∧ Missing H f' c v ∧
      ∀ x, (∀ n, ¬ On H f c d v n x) → ∀ y, f' x y = f x y := by
  let W : Set V := {x | ∃ n, On H f c d v n x}
  let f' : V → V → ℕ := fun x y => if x ∈ W then Equiv.swap c d (f x y) else f x y
  -- an edge that leaves `W` has neither colour
  have leave {x y} (e : H.Adj x y) (hx : x ∈ W) (hy : y ∉ W) :
      Equiv.swap c d (f x y) = f x y := by
    obtain ⟨n, p⟩ := hx
    exact Equiv.swap_apply_of_ne_of_ne (fun h => hy (way_closed g hd p e (.inl h)))
      (fun h => hy (way_closed g hd p e (.inr h)))
  refine ⟨f', ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x y e
    by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;> simp only [f', hx, hy, ite_true, ite_false]
    · rw [g.symm x y e]
    · rw [leave e hx hy, g.symm x y e]
    · rw [leave e.symm hy hx, g.symm x y e]
    · exact g.symm x y e
  · intro x y e
    have := g.lt x y e
    simp only [f']
    split
    · rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    · exact this
  · intro x y z e e' h
    simp only [f'] at h
    split at h
    · exact g.ne x y z e e' ((Equiv.swap c d).injective h)
    · exact g.ne x y z e e' h
  · intro y e h
    have hv : v ∈ W := ⟨0, .start⟩
    simp only [f', hv, ite_true] at h
    exact hd y e ((Equiv.swap c d).injective (h.trans (Equiv.swap_apply_right c d).symm))
  · intro x hx y
    have : x ∉ W := fun ⟨n, p⟩ => hx n p
    simp [f', this]

/-- Step 3. The vertex `u` does not lie on `W`: otherwise the last edge has the colour `d`, the
number of edges is even, and `u`, `v` are on the same side. -/
lemma not_on (g : Good H D f) (s : V → Bool) (hs : ∀ x y, H.Adj x y → s x ≠ s y)
    (huv : s u ≠ s v) (hc : Missing H f c u) (n : ℕ) : ¬ On H f c d v n u := by
  intro p
  have odd : ¬ Even n := fun h => huv ((side_of s hs p).mpr h)
  cases n with
  | zero => simp at odd
  | succ n =>
    obtain ⟨w, _, e, h⟩ := last_edge p
    rw [ite_eq_left (by simpa [Nat.even_add_one] using odd)] at h
    exact hc w e.symm ((g.symm _ _ e).symm.trans h)

/-- Step 1. If fewer than `D` edges meet `x`, some colour is missing there. -/
lemma exists_missing [Fintype V] (h : H.degree x < D) : ∃ c < D, Missing H f c x := by
  obtain ⟨c, hc, out⟩ := exists_mem_notMem_of_card_lt_card
    (show ((H.neighborFinset x).image (f x)).card < (range D).card from
      card_image_le.trans_lt (by simpa using h))
  exact ⟨c, mem_range.mp hc, fun y e he => out (mem_image.mpr ⟨y, by simpa using e, he⟩)⟩

/-- The edge `uv` gets a colour that is missing at both ends. -/
lemma add_edge {G : SimpleGraph V} (uv : G.Adj u v) (g : Good (G.deleteEdges {s(u, v)}) D f)
    (hcD : c < D) (hu : Missing (G.deleteEdges {s(u, v)}) f c u)
    (hv : Missing (G.deleteEdges {s(u, v)}) f c v) : ∃ f', Good G D f' := by
  let f' : V → V → ℕ := fun x y => if s(x, y) = s(u, v) then c else f x y
  have old {x y} (e : G.Adj x y) (h : s(x, y) ≠ s(u, v)) :
      (G.deleteEdges {s(u, v)}).Adj x y := by simpa [SimpleGraph.deleteEdges_adj, e] using h
  have clash {x y z} (h : s(x, y) = s(u, v)) (e : G.Adj x z) (h' : s(x, z) ≠ s(u, v)) :
      f x z ≠ c := by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu z (old e h')
    · exact hv z (old e h')
  refine ⟨f', ⟨?_, ?_, ?_⟩⟩
  · intro x y e
    by_cases h : s(x, y) = s(u, v)
    · have h' : s(y, x) = s(u, v) := Sym2.eq_swap.trans h
      simp only [f', h, h', ite_true]
    · have h' : s(y, x) ≠ s(u, v) := fun k => h (Sym2.eq_swap.trans k)
      simp only [f', h, h', ite_false]
      exact g.symm x y (old e h)
  · intro x y e
    by_cases h : s(x, y) = s(u, v)
    · simpa only [f', h, ite_true] using hcD
    · simpa only [f', h, ite_false] using g.lt x y (old e h)
  · intro x y z e e' he
    by_cases h : s(x, y) = s(u, v) <;> by_cases h' : s(x, z) = s(u, v) <;>
      simp only [f', h, h', ite_true, ite_false] at he
    · exact Sym2.congr_right.mp (h.trans h'.symm)
    · exact (clash h e' h' he.symm).elim
    · exact (clash h' e h he).elim
    · exact g.ne x y z (old e h) (old e' h') he

/-- `comb.colours.konig-edges.proof` (König). If the edges of a finite graph join two sides and
every vertex has at most `D` neighbours, the edges have a colouring with `D` colours in which
any two edges with a common end have different colours. -/
theorem konig_edges [Fintype V] (G : SimpleGraph V) (s : V → Bool)
    (hs : ∀ x y, G.Adj x y → s x ≠ s y) (D : ℕ) (hD : ∀ x, G.degree x ≤ D) :
    ∃ col : G.edgeSet → Fin D, ∀ e e' : G.edgeSet, e ≠ e' →
      (∃ x, x ∈ (e : Sym2 V) ∧ x ∈ (e' : Sym2 V)) → col e ≠ col e' := by
  -- induction on the edges
  have main : ∃ f, Good G D f := by
    induction G using WellFoundedLT.induction with
    | ind G ih =>
    by_cases ex : ∃ u v, G.Adj u v
    swap
    · push Not at ex
      exact ⟨fun _ _ => 0, ⟨fun x y e => (ex x y e).elim, fun x y e => (ex x y e).elim,
        fun x y _ e => (ex x y e).elim⟩⟩
    obtain ⟨u, v, uv⟩ := ex
    obtain ⟨H, hH⟩ : ∃ H, H = G.deleteEdges {s(u, v)} := ⟨_, rfl⟩
    have le : H ≤ G := hH ▸ G.deleteEdges_le _
    have gone : ¬ H.Adj u v := by simp [hH]
    have lt : H < G := lt_of_le_not_ge le fun ge => gone (ge uv)
    have hsH : ∀ x y, H.Adj x y → s x ≠ s y := fun x y e => hs x y (le e)
    obtain ⟨f, g⟩ := ih H lt hsH fun x => (SimpleGraph.degree_le_of_le le).trans (hD x)
    -- Step 1
    have fewer {x y} (e : G.Adj x y) (h : ¬ H.Adj x y) : H.degree x < D := by
      refine lt_of_lt_of_le (card_lt_card ?_) (hD x)
      refine (ssubset_iff_of_subset fun z hz => ?_).mpr ⟨y, by simpa using e, by simpa using h⟩
      simp only [SimpleGraph.mem_neighborFinset] at hz ⊢
      exact le hz
    obtain ⟨c, hcD, hc⟩ := exists_missing (f := f) (fewer uv gone)
    obtain ⟨d, hdD, hd⟩ := exists_missing (f := f) (fewer uv.symm fun h => gone h.symm)
    by_cases easy : Missing H f c v
    · exact add_edge uv (hH ▸ g) hcD (hH ▸ hc) (hH ▸ easy)
    -- Steps 2 and 3
    obtain ⟨f', g', hv, same⟩ := exchange g hcD hdD hd
    refine add_edge uv (hH ▸ g') hcD (hH ▸ fun y e => ?_) (hH ▸ hv)
    rw [same u (not_on g s hsH (hs u v uv) hc)]
    exact hc y e
  obtain ⟨f, g⟩ := main
  have look (e : G.edgeSet) (x : V) (hx : x ∈ (e : Sym2 V)) :
      ∃ y, (e : Sym2 V) = s(x, y) ∧ G.Adj x y := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy, by simpa [hy] using e.2⟩
  have value (e : G.edgeSet) : ∃ k : Fin D, ∀ x y, (e : Sym2 V) = s(x, y) → f x y = k := by
    obtain ⟨⟨x, y⟩, h⟩ := e
    have h : G.Adj x y := h
    refine ⟨⟨f x y, g.lt x y h⟩, fun a b hab => ?_⟩
    rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (g.symm _ _ h).symm
  choose col hcol using value
  refine ⟨col, ?_⟩
  rintro e e' ne ⟨x, hx, hx'⟩ eq
  obtain ⟨y, hy, a⟩ := look e x hx
  obtain ⟨z, hz, a'⟩ := look e' x hx'
  have : y = z := g.ne x y z a a' (by rw [hcol e x y hy, hcol e' x z hz, eq])
  exact ne (Subtype.ext (by rw [hy, hz, this]))

end Konig

/-! ### Everybody against everybody -/

/-- A plan with `r` rounds: `p i j < r` is the round in which `i` and `j` play, and no team plays
two games in one round. -/
def IsPlan (T : Type*) (r : ℕ) (p : T → T → ℕ) : Prop :=
  (∀ i j, p i j = p j i) ∧ (∀ i j, i ≠ j → p i j < r) ∧
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → p i j ≠ p i k

/-- Step 1. A team has `n - 1` games, so there are at least `n - 1` rounds. -/
lemma rounds_ge {T : Type*} [Fintype T] [Nonempty T] {r : ℕ} {p : T → T → ℕ}
    (h : IsPlan T r p) : Fintype.card T - 1 ≤ r := by
  obtain ⟨i⟩ := ‹Nonempty T›
  have := card_le_card_of_injOn (s := univ.erase i) (t := range r) (p i)
    (fun j hj => by simpa using h.2.1 i j (by simpa [eq_comm] using hj))
    (fun j hj k hk e => by
      by_contra ne
      exact h.2.2 i j k (by simpa [eq_comm] using hj) (by simpa [eq_comm] using hk) ne e)
  simpa using this

/-- Step 1. The round of a game: `i + j` for two numbers, `2 i` for `i` and `∞ = none`. -/
def meet (m : ℕ) : Option (ZMod m) → Option (ZMod m) → ZMod m
  | some i, some j => i + j
  | some i, none => 2 * i
  | none, some i => 2 * i
  | none, none => 0

lemma meet_isPlan (m : ℕ) (hm : Odd m) :
    IsPlan (Option (ZMod m)) m fun i j => (meet m i j).val := by
  have : NeZero m := ⟨hm.pos.ne'⟩
  -- the numbers `2 i` are different because `m` is odd
  have two : Function.Injective fun i : ZMod m => 2 * i := by
    have : IsUnit (2 : ZMod m) := by
      exact_mod_cast (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hm)
    exact this.mul_right_injective
  refine ⟨?_, fun i j _ => ZMod.val_lt _, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [meet, add_comm]
  · rintro (_ | i) (_ | j) (_ | k) ij ik jk h <;> simp only [ne_eq, not_true] at ij ik jk
    · exact jk (congrArg some (two (ZMod.val_injective m h)))
    · have h : 2 * i = i + k := ZMod.val_injective m h
      exact ik (congrArg some (by linear_combination h))
    · have h : i + j = 2 * i := ZMod.val_injective m h
      exact ij (congrArg some (by linear_combination -h))
    · have h : i + j = i + k := ZMod.val_injective m h
      exact jk (congrArg some (add_left_cancel h))

/-- Step 1. For even `n` there is a plan with `n - 1` rounds. -/
lemma plan_even {T : Type*} [Fintype T] (h2 : 2 ≤ Fintype.card T) (ev : Even (Fintype.card T)) :
    ∃ p, IsPlan T (Fintype.card T - 1) p := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card T = m + 1 := ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  have odd : Odd m := by rw [hm, Nat.even_add_one] at ev; exact Nat.not_even_iff_odd.mp ev
  have : NeZero m := ⟨odd.pos.ne'⟩
  let e : T ≃ Option (ZMod m) := Fintype.equivOfCardEq (by simp [hm, ZMod.card])
  have h := meet_isPlan m odd
  refine ⟨fun i j => (meet m (e i) (e j)).val, fun i j => h.1 _ _, fun i j ne => ?_,
    fun i j k a b c => h.2.2 _ _ _ (e.injective.ne a) (e.injective.ne b) (e.injective.ne c)⟩
  simpa [hm] using h.2.1 (e i) (e j) (e.injective.ne ne)

/-- Step 2. For odd `n` add one team; who should play it has a break. -/
lemma plan_odd {T : Type*} [Fintype T] (h2 : 2 ≤ Fintype.card T) (odd : Odd (Fintype.card T)) :
    ∃ p, IsPlan T (Fintype.card T) p := by
  obtain ⟨p, h⟩ := plan_even (T := Option T) (by simp; omega)
    (by simpa [Nat.even_add_one] using odd)
  have inj := Option.some_injective T
  exact ⟨fun i j => p (some i) (some j), fun i j => h.1 _ _,
    fun i j ne => by simpa using h.2.1 _ _ (inj.ne ne),
    fun i j k a b c => h.2.2 _ _ _ (inj.ne a) (inj.ne b) (inj.ne c)⟩

/-- The games of the round `t`, as the edges of a graph. -/
def roundGraph {T : Type*} (p : T → T → ℕ) (hp : ∀ i j, p i j = p j i) (t : ℕ) :
    SimpleGraph T where
  Adj i j := i ≠ j ∧ p i j = t
  symm := ⟨fun i j h => ⟨h.1.symm, (hp j i).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Step 2. For odd `n` there are at most `(n - 1) / 2` games in a round and `n (n - 1) / 2`
games in all, so `n` rounds are necessary. -/
lemma rounds_ge_odd {T : Type*} [Fintype T] (h2 : 2 ≤ Fintype.card T)
    (odd : Odd (Fintype.card T)) {r : ℕ} {p : T → T → ℕ} (h : IsPlan T r p) :
    Fintype.card T ≤ r := by
  let R := roundGraph p h.1
  -- one round
  have one (t : ℕ) : 2 * (R t).edgeFinset.card ≤ Fintype.card T - 1 := by
    have deg (i : T) : (R t).degree i ≤ 1 := by
      refine card_le_one.mpr fun j hj k hk => ?_
      simp only [SimpleGraph.mem_neighborFinset] at hj hk
      by_contra ne
      exact h.2.2 i j k hj.1 hk.1 ne (hj.2.trans hk.2.symm)
    have : 2 * (R t).edgeFinset.card ≤ Fintype.card T := by
      rw [← (R t).sum_degrees_eq_twice_card_edges]
      exact (sum_le_sum fun i _ => deg i).trans (by simp)
    obtain ⟨k, hk⟩ := odd
    omega
  -- all rounds
  have all : ∑ t ∈ range r, 2 * (R t).edgeFinset.card
      = Fintype.card T * (Fintype.card T - 1) := by
    simp_rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    rw [sum_comm]
    have (i : T) : ∑ t ∈ range r, (R t).degree i = Fintype.card T - 1 := by
      have := card_eq_sum_card_fiberwise (s := univ.erase i) (t := range r) (f := p i)
        (fun j hj => by simpa using h.2.1 i j (by simpa [eq_comm] using hj))
      rw [card_erase_of_mem (mem_univ i), card_univ] at this
      rw [this]
      refine sum_congr rfl fun t _ => congrArg card ?_
      ext j
      rw [SimpleGraph.mem_neighborFinset]
      simp [R, roundGraph, eq_comm]
    simp [this]
  have le : Fintype.card T * (Fintype.card T - 1) ≤ r * (Fintype.card T - 1) := by
    rw [← all]
    exact (sum_le_sum fun t _ => one t).trans (by simp)
  exact Nat.le_of_mul_le_mul_right le (by omega)

/-- `comb.colours.round-robin.proof`. For `n ≥ 2` teams the least number of rounds in which any two
play one game, and each team at most one game in a round, is `n - 1` for even `n` and `n` for
odd `n`. -/
theorem round_robin (n : ℕ) (hn : 2 ≤ n) (T : Type*) [Fintype T] (hT : Fintype.card T = n) :
    (Even n → IsLeast {r | ∃ p, IsPlan T r p} (n - 1)) ∧
    (Odd n → IsLeast {r | ∃ p, IsPlan T r p} n) := by
  subst hT
  have : Nonempty T := Fintype.card_pos_iff.mp (by omega)
  exact ⟨fun ev => ⟨plan_even hn ev, fun r ⟨_, h⟩ => rounds_ge h⟩,
    fun odd => ⟨plan_odd hn odd, fun r ⟨_, h⟩ => rounds_ge_odd hn odd h⟩⟩

end Arche.Lessons.Next.N7Colours.Rounds
