import Arche.Lessons.Graphs.Friendship
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

/-!
# Common friends: an infinite example, and the closed walks of length 2, 3 and 5
-/

open SimpleGraph Finset
namespace Arche.Lessons.Next.N7Degrees.Friends

open Arche.Lessons.Graphs.Friendship

/-! ### Introduce a new friend for every pair -/

section Infinite

/-- `c` is a common friend of `a` and `b`. -/
def Common {V : Type} (G : SimpleGraph V) (a b c : V) : Prop := G.Adj a c ∧ G.Adj b c

/-- The pairs `{a, b}` of different elements without a common friend. -/
def Missing {V : Type} (G : SimpleGraph V) : Type :=
  {e : Sym2 V // ∃ a b, e = s(a, b) ∧ a ≠ b ∧ ∀ c, ¬ Common G a b c}

/-- Add for each such pair one new person, whose only friends are `a` and `b`. -/
def extend {V : Type} (G : SimpleGraph V) : SimpleGraph (V ⊕ Missing G) where
  Adj
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr w => a ∈ w.1
    | .inr w, .inl a => a ∈ w.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (a | w) (b | w') h
    · exact (show G.Adj a b from h).symm
    all_goals exact h⟩
  loopless := ⟨by rintro (a | w) h <;> first | exact G.loopless.irrefl _ h | exact h⟩

/-- `V₀` is the ring of five people, and `V_{k+1}` is `V_k` with the new people. -/
def stage : ℕ → Σ V : Type, SimpleGraph V
  | 0 => ⟨Fin 5, cycleGraph 5⟩
  | k + 1 => ⟨(stage k).1 ⊕ Missing (stage k).2, extend (stage k).2⟩

/-- The people who come in round `k`. -/
def Newcomer : ℕ → Type
  | 0 => Fin 5
  | k + 1 => Missing (stage k).2

/-- The union of all `V_k`. -/
abbrev Everyone : Type := Σ k, Newcomer k

/-- The people of `V_k` as elements of the union. -/
def into : (k : ℕ) → (stage k).1 → Everyone
  | 0, x => ⟨0, x⟩
  | k + 1, .inl x => into k x
  | k + 1, .inr w => ⟨k + 1, w⟩

lemma into_le : ∀ (k : ℕ) (x : (stage k).1), (into k x).1 ≤ k
  | 0, _ => le_rfl
  | k + 1, .inl x => (into_le k x).trans (Nat.le_succ k)
  | _ + 1, .inr _ => le_rfl

lemma into_injective : ∀ k, Function.Injective (into k)
  | 0 => fun x y h => eq_of_heq (Sigma.mk.inj (show (⟨0, x⟩ : Everyone) = ⟨0, y⟩ from h)).2
  | k + 1 => by
    rintro (x | w) (y | w') h
    · exact congrArg _ (into_injective k h)
    · have := into_le k x
      rw [show into k x = ⟨k + 1, w'⟩ from h] at this
      exact absurd this (by simp)
    · have := into_le k y
      rw [show into k y = ⟨k + 1, w⟩ from h.symm] at this
      exact absurd this (by simp)
    · have h : (⟨k + 1, w⟩ : Everyone) = ⟨k + 1, w'⟩ := h
      exact congrArg _ (eq_of_heq (Sigma.mk.inj h).2)

/-- Everybody lies in some `V_k`. -/
lemma born : ∀ x : Everyone, ∃ y, into x.1 y = x
  | ⟨0, x⟩ => ⟨x, rfl⟩
  | ⟨_ + 1, w⟩ => ⟨.inr w, rfl⟩

/-- Whoever is in `V_k` is in every later `V_m`. -/
lemma later {k m : ℕ} (h : k ≤ m) (x : (stage k).1) : ∃ y, into m y = into k x := by
  induction m, h using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ m _ ih => exact ih.imp' Sum.inl fun _ h => h

lemma stay {k m : ℕ} (h : k ≤ m) {x : Everyone} (hx : ∃ y, into k y = x) :
    ∃ y, into m y = x := by
  obtain ⟨y, rfl⟩ := hx
  exact later h y

/-- Friends are all pairs that are friends in some `V_k`. -/
def friends : SimpleGraph Everyone where
  Adj x y := ∃ k a b, into k a = x ∧ into k b = y ∧ (stage k).2.Adj a b
  symm := ⟨by rintro x y ⟨k, a, b, ha, hb, h⟩; exact ⟨k, b, a, hb, ha, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨k, a, b, ha, hb, h⟩
    exact h.ne (into_injective k (ha.trans hb.symm))⟩

/-- No two people who are in `V_k` become friends later. -/
lemma adj_later {k m : ℕ} (h : k ≤ m) {a b : (stage k).1} {a' b' : (stage m).1}
    (ha : into m a' = into k a) (hb : into m b' = into k b) :
    (stage m).2.Adj a' b' ↔ (stage k).2.Adj a b := by
  induction m, h using Nat.le_induction with
  | base => rw [into_injective k ha, into_injective k hb]
  | succ m hm ih =>
    obtain ⟨a₁, h₁⟩ := later hm a
    obtain ⟨b₁, h₂⟩ := later hm b
    obtain rfl : a' = .inl a₁ := into_injective (m + 1) (ha.trans h₁.symm)
    obtain rfl : b' = .inl b₁ := into_injective (m + 1) (hb.trans h₂.symm)
    exact ih h₁ h₂

lemma adj_into {k : ℕ} {a b : (stage k).1} :
    friends.Adj (into k a) (into k b) ↔ (stage k).2.Adj a b := by
  refine ⟨fun ⟨m, a', b', ha, hb, h⟩ => ?_, fun h => ⟨k, a, b, rfl, rfl, h⟩⟩
  rcases le_total k m with le | le
  · exact (adj_later le ha hb).mp h
  · exact (adj_later le ha.symm hb.symm).mpr h

/-! #### Never two common friends -/

/-- Two different people have at most one common friend. -/
def AtMostOne {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c d, a ≠ b → Common G a b c → Common G a b d → c = d

lemma ring_atMostOne : AtMostOne (cycleGraph 5) := by
  unfold AtMostOne Common
  decide

/-- An old person and the new friend of `a` and `b` never have two common friends. -/
lemma old_new {V : Type} {G : SimpleGraph V} {c : V} {w : Missing G} {u v : V ⊕ Missing G}
    (hu : Common (extend G) (.inl c) (.inr w) u) (hv : Common (extend G) (.inl c) (.inr w) v) :
    u = v := by
  obtain ⟨_, a, b, rfl, ne, none⟩ := w
  rcases u with u | u
  swap; · exact hu.2.elim
  rcases v with v | v
  swap; · exact hv.2.elim
  by_contra uv
  have uv : u ≠ v := fun e => uv (congrArg _ e)
  have cu : G.Adj c u := hu.1
  have cv : G.Adj c v := hv.1
  -- The common friends would be `a` and `b`, and `c` would be a common friend of `a` and `b`.
  rcases Sym2.mem_iff.mp hu.2 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv.2 with rfl | rfl
  · exact uv rfl
  · exact none c ⟨cu.symm, cv.symm⟩
  · exact none c ⟨cv.symm, cu.symm⟩
  · exact uv rfl

lemma extend_atMostOne {V : Type} {G : SimpleGraph V} (h : AtMostOne G) :
    AtMostOne (extend G) := by
  rintro (a | w) (b | w') c d ne hc hd
  · -- Two old people get a new common friend only if they had none, and then only one.
    have ab : a ≠ b := fun e => ne (congrArg _ e)
    have made (w : Missing G) (hw : Common (extend G) (.inl a) (.inl b) (.inr w)) :
        w.1 = s(a, b) ∧ ∀ c, ¬ Common G a b c := by
      have e : w.1 = s(a, b) := (Sym2.mem_and_mem_iff ab).mp hw
      obtain ⟨a', b', e', _, none⟩ := w.2
      refine ⟨e, fun c hc => ?_⟩
      rcases Sym2.eq_iff.mp (e.symm.trans e') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact none c hc
      · exact none c hc.symm
    rcases c with c | c <;> rcases d with d | d
    · exact congrArg _ (h a b c d ab hc hd)
    · exact ((made d hd).2 c hc).elim
    · exact ((made c hc).2 d hd).elim
    · exact congrArg _ (Subtype.ext ((made c hc).1.trans (made d hd).1.symm))
  · exact old_new hc hd
  · exact old_new hc.symm hd.symm
  · -- Two new people belong to different pairs, and these have at most one common element.
    rcases c with c | c
    swap; · exact hc.1.elim
    rcases d with d | d
    swap; · exact hd.1.elim
    by_contra cd
    have cd : c ≠ d := fun e => cd (congrArg _ e)
    apply ne
    congr 1
    exact Subtype.ext (((Sym2.mem_and_mem_iff cd).mp ⟨hc.1, hd.1⟩).trans
      ((Sym2.mem_and_mem_iff cd).mp ⟨hc.2, hd.2⟩).symm)

lemma stage_atMostOne : ∀ k, AtMostOne (stage k).2
  | 0 => ring_atMostOne
  | k + 1 => extend_atMostOne (stage_atMostOne k)

/-! #### Exactly one, and nobody knows all -/

/-- Two different people of `V_k` have a common friend in `V_{k+1}`. -/
lemma common_next {k : ℕ} {a b : (stage k).1} (ne : a ≠ b) :
    ∃ c, Common (stage (k + 1)).2 (.inl a) (.inl b) c := by
  by_cases h : ∃ c, Common (stage k).2 a b c
  · exact h.imp' Sum.inl fun _ h => h
  · push Not at h
    exact ⟨.inr ⟨s(a, b), a, b, rfl, ne, h⟩, Sym2.mem_mk_left a b, Sym2.mem_mk_right a b⟩

lemma uniqueCommon : UniqueCommon friends := by
  intro x y ne
  obtain ⟨k, ⟨a, ha⟩, b, hb⟩ : ∃ k, (∃ a, into k a = x) ∧ ∃ b, into k b = y :=
    ⟨max x.1 y.1, stay (le_max_left _ _) (born x), stay (le_max_right _ _) (born y)⟩
  subst ha hb
  have ab : a ≠ b := fun e => ne (congrArg _ e)
  obtain ⟨c, hc⟩ := common_next ab
  refine ⟨into (k + 1) c,
    ⟨⟨k + 1, .inl a, c, rfl, rfl, hc.1⟩, ⟨k + 1, .inl b, c, rfl, rfl, hc.2⟩⟩, ?_⟩
  -- They never have two.
  rintro z ⟨xz, yz⟩
  obtain ⟨m, hm, z', rfl⟩ : ∃ m, k + 1 ≤ m ∧ ∃ z', into m z' = z :=
    ⟨max (k + 1) z.1, le_max_left _ _, stay (le_max_right _ _) (born z)⟩
  obtain ⟨a', ha⟩ := later hm (.inl a)
  obtain ⟨b', hb⟩ := later hm (.inl b)
  obtain ⟨c', hc'⟩ := later hm c
  have xz : (stage m).2.Adj a' z' := adj_into.mp (ha.symm ▸ xz)
  have yz : (stage m).2.Adj b' z' := adj_into.mp (hb.symm ▸ yz)
  have ab' : a' ≠ b' := by
    rintro rfl
    exact ne (ha.symm.trans hb)
  rw [← hc', stage_atMostOne m a' b' z' c' ab' ⟨xz, yz⟩
    ⟨(adj_later hm ha hc').mpr hc.1, (adj_later hm hb hc').mpr hc.2⟩]

/-- The five people of the ring. -/
def first (i : Fin 5) : Everyone := ⟨0, i⟩

/-- Nobody is a friend of all others. -/
lemma not_universal : ¬ Universal friends := by
  rintro ⟨x, hx⟩
  rcases x with ⟨_ | k, x⟩
  · -- In `V₀` everybody has two people who are not friends.
    have ring : ∀ x : Fin 5, ∃ y, x ≠ y ∧ ¬ (cycleGraph 5).Adj x y := by decide
    obtain ⟨y, ne, no⟩ := ring x
    refine no ((adj_into (k := 0) (a := x) (b := y)).mp (hx (into 0 y) fun e => ne ?_))
    exact into_injective 0 e
  · -- A new person has only two friends among the five people of the ring.
    obtain ⟨a, b, pair, _, _⟩ := x.2
    have few (i : Fin 5) : into k a = first i ∨ into k b = first i := by
      obtain ⟨y, hy⟩ := later (Nat.zero_le k) i
      have adj := hx (into (k + 1) (.inl y)) fun e =>
        absurd (into_le k y) (by rw [show into k y = _ from e.symm]; simp)
      have mem : y ∈ x.1 := (adj_into (k := k + 1) (a := .inr x)).mp adj
      rw [pair, Sym2.mem_iff] at mem
      rw [show first i = into k y from hy.symm]
      exact mem.imp (fun e => congrArg _ e.symm) fun e => congrArg _ e.symm
    have inj {i j : Fin 5} (e : first i = first j) : i = j := into_injective 0 e
    rcases few 0 with h | h <;> rcases few 1 with h' | h' <;> rcases few 2 with h'' | h'' <;>
      first
      | exact absurd (inj (h.symm.trans h')) (by decide)
      | exact absurd (inj (h.symm.trans h'')) (by decide)
      | exact absurd (inj (h'.symm.trans h'')) (by decide)

/-- By the friendship theorem the set of all people is infinite. -/
lemma everyone_infinite : Infinite Everyone := by
  by_contra fin
  rw [not_infinite_iff_finite] at fin
  classical
  have := Fintype.ofFinite Everyone
  have : Nonempty Everyone := ⟨first 0⟩
  obtain ⟨x, hx, _⟩ := byWalks friends uniqueCommon
  exact not_universal ⟨x, hx⟩

/-- Two people who are not friends have equally many friends, in the sense of cardinality. It is
enough that the friends of `x` are sent to different friends of `y`. -/
lemma friends_infinite_of_not_adj {V : Type} {G : SimpleGraph V} (h : UniqueCommon G) {x y : V}
    (no : ¬ G.Adj x y) (inf : (G.neighborSet x).Infinite) : (G.neighborSet y).Infinite := by
  have ex (u : V) (hu : G.Adj x u) : ∃ z, G.Adj u z ∧ G.Adj y z :=
    (h u y (by rintro rfl; exact no hu)).exists
  choose! f hf using ex
  refine Set.infinite_of_injOn_mapsTo (f := f) ?_ (fun u hu => (hf u hu).2) inf
  intro u hu v hv e
  by_contra ne
  have eq := (h u v ne).unique ⟨hu.symm, hv.symm⟩ ⟨(hf u hu).1, e.symm ▸ (hf v hv).1⟩
  exact no (eq.symm ▸ (hf u hu).2.symm)

/-- In an infinite set in which any two have exactly one common friend and nobody knows all,
everybody has infinitely many friends. -/
lemma infinitely_many {V : Type} [Infinite V] {G : SimpleGraph V} (h : UniqueCommon G)
    (no : ¬ Universal G) (x : V) : (G.neighborSet x).Infinite := by
  by_contra fin
  rw [Set.not_infinite] at fin
  -- Some friend `u` of `x` has infinitely many friends, since all others are friends of these.
  obtain ⟨u, hu⟩ : ∃ u, (G.neighborSet u).Infinite := by
    by_contra! all
    refine Set.infinite_univ (α := V) (((fin.biUnion fun u _ => all u).insert x).subset ?_)
    intro y _
    by_cases e : y = x
    · exact Or.inl e
    · obtain ⟨u, a, b⟩ := (h x y (Ne.symm e)).exists
      exact Or.inr (Set.mem_biUnion a b.symm)
  -- So has some `z` that is not a friend of `u`.
  unfold Universal at no
  push Not at no
  obtain ⟨z, uz, nz⟩ := no u
  have hz := friends_infinite_of_not_adj h nz hu
  -- All others with finitely many friends are common friends of `u` and `z`.
  have most : (G.neighborSet x)ᶜ ⊆ {y | G.Adj u y ∧ G.Adj z y} := by
    intro y hy
    have few : ¬ (G.neighborSet y).Infinite := fun inf =>
      friends_infinite_of_not_adj h (fun a => hy a.symm) inf fin
    exact ⟨not_not.mp fun a => few (friends_infinite_of_not_adj h a hu),
      not_not.mp fun a => few (friends_infinite_of_not_adj h a hz)⟩
  obtain ⟨c, hc, d, hd, ne⟩ := (fin.infinite_compl.mono most).nontrivial
  exact ne ((h u z uz).unique hc hd)

/-- `comb.degrees.false-infinite-friends.witness`. The set of all people is infinite, any two
different people have exactly one common friend, and nobody is a friend of all others. So the
claim is false. Moreover everybody has infinitely many friends. -/
theorem infiniteFriends :
    (Infinite Everyone ∧ (∀ x y : Everyone, x ≠ y → ∃! c, friends.Adj x c ∧ friends.Adj y c) ∧
      ¬ ∃ x, ∀ y, x ≠ y → friends.Adj x y) ∧
    (∀ k, ∀ a b c d : (stage k).1, a ≠ b → Common (stage k).2 a b c → Common (stage k).2 a b d →
      c = d) ∧
    (∀ x, (friends.neighborSet x).Infinite) ∧
    ¬ ∀ (V : Type) [Infinite V] (G : SimpleGraph V),
      (∀ x y, x ≠ y → ∃! c, G.Adj x c ∧ G.Adj y c) → ∃ x, ∀ y, x ≠ y → G.Adj x y := by
  have := everyone_infinite
  exact ⟨⟨this, uniqueCommon, not_universal⟩, stage_atMostOne,
    infinitely_many uniqueCommon not_universal,
    fun claim => not_universal (claim Everyone friends uniqueCommon)⟩

end Infinite

/-! ### Rounds of two, three and five -/

section Rounds

/-- The number of people if everybody has `d` friends. -/
def people (d : ℕ) : ℕ := d * (d - 1) + 1

/-- The numbers `c_k` that the recurrence `c_k = n d^(k-2) + (d-1) c_{k-2}` gives, with `c₀ = n`
and `c₁ = 0`. -/
def closed (d : ℕ) : ℕ → ℕ
  | 0 => people d
  | 1 => 0
  | k + 2 => people d * d ^ k + (d - 1) * closed d k

/-- Step 1. `c₂ = c₃ = nd` and `c₅ = nd(d² + d - 1)`. -/
lemma closed_eq {d : ℕ} (hd : 1 ≤ d) :
    closed d 2 = people d * d ∧ closed d 3 = people d * d ∧
      closed d 5 = people d * d * (d ^ 2 + d - 1) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [show (e + 1) ^ 2 + (e + 1) - 1 = (e + 1) ^ 2 + e by omega]
  simp only [closed, Nat.add_sub_cancel]
  refine ⟨?_, ?_, ?_⟩ <;> ring

section Group
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The closed walks of length `k` are counted by the trace of the `k`-th power. -/
lemma trace_eq [DecidableEq V] (k : ℕ) : (G.adjMatrix ℕ ^ k).trace = Nat.card (Closed G k) := by
  rw [Nat.card_eq_fintype_card]
  simp [Closed, Fintype.card_sigma, Matrix.trace, adjMatrix_pow_apply_eq_card_walk]

/-- The number of closed walks satisfies the recurrence: a walk `v₀, …, v_{k-2}` is completed by a
common friend of its ends, and there is one if these are different and `d` if they are equal. -/
lemma card_closed (h : UniqueCommon G) {d : ℕ} (hd : 1 ≤ d) (reg : ∀ x, G.degree x = d)
    (size : Fintype.card V = people d) (k : ℕ) : Nat.card (Closed G k) = closed d k := by
  classical
  induction k using Nat.twoStepInduction with
  | zero => rw [← trace_eq, closed, ← size]; simp
  | one => rw [← trace_eq, closed]; simp
  | more k ih _ =>
    rw [← trace_eq, closed, ← ih, ← trace_eq, ← size]
    let A := G.adjMatrix ℕ
    have choices (x y : V) : (A * A) y x = 1 + if y = x then d - 1 else 0 := by
      split
      · subst y
        unfold A
        rw [adjMatrix_mul_self_apply_self, reg x, Nat.cast_id]
        omega
      · rename_i ne
        unfold A
        rw [entry, single G h ne]
        simp
    have start (x : V) : (A ^ (k + 2)) x x = d ^ k + (d - 1) * (A ^ k) x x := by
      rw [pow_add, sq, Matrix.mul_apply]
      simp_rw [choices, mul_add, mul_one, mul_ite, mul_zero]
      rw [sum_add_distrib, rows G ℕ reg]
      simp [mul_comm]
    change (A ^ (k + 2)).trace = _ + (d - 1) * (A ^ k).trace
    simp only [Matrix.trace, Matrix.diag_apply, start, sum_add_distrib, sum_const, card_univ,
      smul_eq_mul, ← mul_sum]

/-- Each pair of friends gives `2` closed walks of length `2`, and each group of three friends
gives `6` closed walks of length `3`. -/
lemma rounds [DecidableEq V] : Nat.card (Closed G 2) = 2 * #G.edgeFinset ∧
    Nat.card (Closed G 3) = 6 * #(G.cliqueFinset 3) := by
  constructor
  · rw [← trace_eq, ← G.sum_degrees_eq_twice_card_edges, sq, Matrix.trace]
    refine sum_congr rfl fun x _ => ?_
    rw [Matrix.diag_apply, adjMatrix_mul_self_apply_self, Nat.cast_id]
  · rw [← trace_eq, G.trace_adjMatrix_pow_three]
    simp

end Group

/-- Step 3. The remainders of `nd` and of `nd(d² + d - 1)`. -/
lemma remainders {d : ℕ} (hd : 1 ≤ d) :
    (2 ∣ closed d 2 ↔ Even d) ∧ (3 ∣ closed d 3 ↔ d % 3 = 0 ∨ d % 3 = 2) ∧
      (5 ∣ closed d 5 ↔ d % 5 = 0 ∨ d % 5 = 2) := by
  obtain ⟨two, three, five⟩ := closed_eq hd
  have cast (p : ℕ) : (people d : ZMod p) = d * (d - 1) + 1 := by
    rw [people]
    push_cast [Nat.cast_sub hd]
    ring
  have table (p r : ℕ) : d % p = r % p ↔ (d : ZMod p) = r :=
    (ZMod.natCast_eq_natCast_iff' d r p).symm
  refine ⟨?_, ?_, ?_⟩
  · -- The number `n` is odd.
    have odd : ¬ 2 ∣ people d := by
      have := (Nat.even_mul_pred_self d).two_dvd
      rw [people]
      omega
    rw [two, Nat.Prime.dvd_mul Nat.prime_two, even_iff_two_dvd]
    tauto
  · rw [three, show d % 3 = 0 ↔ _ from table 3 0, show d % 3 = 2 ↔ _ from table 3 2,
      ← ZMod.natCast_eq_zero_iff]
    push_cast [cast]
    generalize (d : ZMod 3) = x
    revert x
    decide
  · rw [five, show d % 5 = 0 ↔ _ from table 5 0, show d % 5 = 2 ↔ _ from table 5 2,
      ← ZMod.natCast_eq_zero_iff]
    push_cast [cast, Nat.cast_sub (show 1 ≤ d ^ 2 + d by omega)]
    generalize (d : ZMod 5) = x
    revert x
    decide

/-- `x.comb.degrees.twelve-friends.solution`.
Step 1: in a group of `n = d(d-1)+1` people in which everybody has `d` friends and any two people
have exactly one common friend, the numbers `c_k` of closed walks are given by the recurrence, and
`c_p` is divisible by `p` for every prime `p`; moreover `c₂` is twice the number of pairs of
friends and `c₃` is six times the number of groups of three friends. (The step is stated for all
`d ≥ 1`, where three mutual friends are an example with `d = 2`.)
(a) For `d = 8` there would be `228` pairs and `76` groups of three. But `c₅ = 32376` is not
divisible by `5`, so there is no such group.
(b) The lengths `2`, `3`, `5` give no contradiction exactly if `d` is even and leaves the
remainder `0` or `2` after division by `3` and by `5`. The smallest such `d ≥ 3` is `12`. -/
theorem twelveFriends :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      1 ≤ d → (∀ x y, x ≠ y → ∃! u, G.Adj x u ∧ G.Adj y u) → (∀ x, G.degree x = d) →
      Fintype.card V = d * (d - 1) + 1 →
      (∀ k, Nat.card (Closed G k) = closed d k) ∧ (∀ p, p.Prime → p ∣ closed d p) ∧
      closed d 2 = 2 * #G.edgeFinset ∧ closed d 3 = 6 * #(G.cliqueFinset 3) ∧
      (d = 8 → #G.edgeFinset = 228 ∧ #(G.cliqueFinset 3) = 76)) ∧
    (∀ d, 1 ≤ d → closed d 2 = people d * d ∧ closed d 3 = people d * d ∧
      closed d 5 = people d * d * (d ^ 2 + d - 1)) ∧
    (closed 8 2 = 2 * 228 ∧ closed 8 3 = 6 * 76 ∧ closed 8 5 = 32376 ∧ ¬ 5 ∣ closed 8 5) ∧
    (¬ ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = 57 ∧ (∀ x, G.degree x = 8) ∧
        ∀ x y, x ≠ y → ∃! u, G.Adj x u ∧ G.Adj y u) ∧
    (∀ d, 3 ≤ d → ((2 ∣ closed d 2 ∧ 3 ∣ closed d 3 ∧ 5 ∣ closed d 5) ↔
      Even d ∧ (d % 3 = 0 ∨ d % 3 = 2) ∧ (d % 5 = 0 ∨ d % 5 = 2))) ∧
    IsLeast {d | 3 ≤ d ∧ 2 ∣ closed d 2 ∧ 3 ∣ closed d 3 ∧ 5 ∣ closed d 5} 12 := by
  have eight : closed 8 2 = 2 * 228 ∧ closed 8 3 = 6 * 76 ∧ closed 8 5 = 32376 := by
    obtain ⟨two, three, five⟩ := closed_eq (d := 8) (by norm_num)
    rw [two, three, five]
    simp [people]
  have not_five : ¬ 5 ∣ closed 8 5 := by
    rw [eight.2.2]
    norm_num
  have prime {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
      (hd : 1 ≤ d) (h : UniqueCommon G) (reg : ∀ x, G.degree x = d)
      (size : Fintype.card V = people d) (p : ℕ) (hp : p.Prime) : p ∣ closed d p := by
    classical
    have : Fact p.Prime := ⟨hp⟩
    rw [← card_closed h hd reg size, ← trace_eq]
    exact rotateCount G p
  have rule (d : ℕ) (hd : 3 ≤ d) : (2 ∣ closed d 2 ∧ 3 ∣ closed d 3 ∧ 5 ∣ closed d 5) ↔
      Even d ∧ (d % 3 = 0 ∨ d % 3 = 2) ∧ (d % 5 = 0 ∨ d % 5 = 2) := by
    obtain ⟨a, b, c⟩ := remainders (d := d) (by omega)
    rw [a, b, c]
  refine ⟨?_, fun d hd => closed_eq hd, ⟨eight.1, eight.2.1, eight.2.2, not_five⟩, ?_, rule, ?_⟩
  · intro V _ _ G _ d hd h reg size
    have c := card_closed h hd reg size
    obtain ⟨pairs, threes⟩ := rounds (G := G)
    rw [c] at pairs threes
    refine ⟨c, prime hd h reg size, pairs, threes, ?_⟩
    rintro rfl
    omega
  · rintro ⟨V, _, G, _, size, reg, h⟩
    exact not_five (prime (by norm_num) h reg size 5 Nat.prime_five)
  · refine ⟨⟨by norm_num, (rule 12 (by norm_num)).mpr (by decide)⟩, ?_⟩
    rintro d ⟨three, hd⟩
    obtain ⟨⟨e, he⟩, a, b⟩ := (rule d three).mp hd
    omega

end Rounds

end Arche.Lessons.Next.N7Degrees.Friends
