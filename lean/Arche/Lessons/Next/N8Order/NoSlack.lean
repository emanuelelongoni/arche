import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! `x.set.order.no-slack.solution`: the earliest and the latest round of a job, the jobs with only
one possible round, and these jobs for the numbers from 1 to 100 under divisibility. -/

namespace Arche.Lessons.Next.N8Order.NoSlack

open Finset

section General

variable {P : Type*} [PartialOrder P]

/-- The numbers of elements of chains. -/
def Lengths (P : Type*) [PartialOrder P] : Set ℕ :=
  {k | ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = k}

/-- The numbers of elements of chains with the greatest element `x`. -/
def LengthsTo (x : P) : Set ℕ :=
  {k | ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ IsGreatest (C : Set P) x ∧ C.card = k}

/-- The numbers of elements of chains with the least element `x`. -/
def LengthsFrom (x : P) : Set ℕ :=
  {k | ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ IsLeast (C : Set P) x ∧ C.card = k}

/-- `n`: the number of elements of a longest chain. -/
noncomputable def longest (P : Type*) [PartialOrder P] : ℕ := sSup (Lengths P)

/-- `u(x)`: the number of elements of a longest chain with the greatest element `x`. -/
noncomputable def u (x : P) : ℕ := sSup (LengthsTo x)

/-- `d(x)`: the number of elements of a longest chain with the least element `x`. -/
noncomputable def d (x : P) : ℕ := sSup (LengthsFrom x)

/-- A plan in `longest P` rounds: a round from `1` to `n` for every job, rising along the order. -/
structure Plan (r : P → ℕ) : Prop where
  one_le : ∀ x, 1 ≤ r x
  le_n : ∀ x, r x ≤ longest P
  rises : ∀ x y, x < y → r x < r y

variable [Finite P]

omit [PartialOrder P] in
lemma card_le (C : Finset P) : C.card ≤ Nat.card P := by
  have := Fintype.ofFinite P
  rw [Nat.card_eq_fintype_card]
  exact C.card_le_univ

lemma longest_spec : IsGreatest (Lengths P) (longest P) := by
  have hb : BddAbove (Lengths P) := ⟨Nat.card P, fun k ⟨C, _, h⟩ => h ▸ card_le C⟩
  exact ⟨Nat.sSup_mem ⟨0, ∅, by simp, by simp⟩ hb, fun _ h => le_csSup hb h⟩

lemma u_spec (x : P) : IsGreatest (LengthsTo x) (u x) := by
  have hb : BddAbove (LengthsTo x) := ⟨Nat.card P, fun k ⟨C, _, _, h⟩ => h ▸ card_le C⟩
  exact ⟨Nat.sSup_mem ⟨1, {x}, by simp, by simp, by simp⟩ hb, fun _ h => le_csSup hb h⟩

lemma d_spec (x : P) : IsGreatest (LengthsFrom x) (d x) := by
  have hb : BddAbove (LengthsFrom x) := ⟨Nat.card P, fun k ⟨C, _, _, h⟩ => h ▸ card_le C⟩
  exact ⟨Nat.sSup_mem ⟨1, {x}, by simp, by simp, by simp⟩ hb, fun _ h => le_csSup hb h⟩

/-- Both numbers lie between `1` and `n`. -/
lemma u_bounds (x : P) : 1 ≤ u x ∧ u x ≤ longest P := by
  obtain ⟨C, hC, _, h⟩ := (u_spec x).1
  exact ⟨(u_spec x).2 ⟨{x}, by simp, by simp, by simp⟩, longest_spec.2 ⟨C, hC, h⟩⟩

lemma d_bounds (x : P) : 1 ≤ d x ∧ d x ≤ longest P := by
  obtain ⟨C, hC, _, h⟩ := (d_spec x).1
  exact ⟨(d_spec x).2 ⟨{x}, by simp, by simp, by simp⟩, longest_spec.2 ⟨C, hC, h⟩⟩

/-- Step 1. A chain up to `x` can be continued by `y`. -/
lemma u_lt {x y : P} (hxy : x < y) : u x < u y := by
  classical
  obtain ⟨C, hC, hx, h⟩ := (u_spec x).1
  have below : ∀ c ∈ C, c < y := fun c hc => (hx.2 hc).trans_lt hxy
  have hy : y ∉ C := fun h => lt_irrefl y (below y h)
  refine Nat.lt_of_succ_le ((u_spec y).2 ⟨insert y C, ?_, ⟨by simp, ?_⟩, ?_⟩)
  · rw [coe_insert]
    exact hC.insert fun c hc _ => Or.inr (below c hc).le
  · intro c hc
    rcases mem_insert.1 (mem_coe.1 hc) with rfl | hc
    · exact le_rfl
    · exact (below c hc).le
  · rw [card_insert_of_notMem hy, h]

/-- Step 1. A chain from `y` can be preceded by `x`. -/
lemma d_lt {x y : P} (hxy : x < y) : d y < d x := by
  classical
  obtain ⟨C, hC, hy, h⟩ := (d_spec y).1
  have above : ∀ c ∈ C, x < c := fun c hc => hxy.trans_le (hy.2 hc)
  have hx : x ∉ C := fun h => lt_irrefl x (above x h)
  refine Nat.lt_of_succ_le ((d_spec x).2 ⟨insert x C, ?_, ⟨by simp, ?_⟩, ?_⟩)
  · rw [coe_insert]
    exact hC.insert fun c hc _ => Or.inl (above c hc).le
  · intro c hc
    rcases mem_insert.1 (mem_coe.1 hc) with rfl | hc
    · exact le_rfl
    · exact (above c hc).le
  · rw [card_insert_of_notMem hx, h]

omit [Finite P] in
/-- Step 1. The rounds in a plan rise along every chain, so they are different. -/
lemma rounds_injOn {r : P → ℕ} (hr : Plan r) {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) :
    Set.InjOn r (C : Set P) := by
  intro a ha b hb hab
  by_contra hne
  rcases hC ha hb hne with h | h
  · exact (hr.rises a b (lt_of_le_of_ne h hne)).ne hab
  · exact (hr.rises b a (lt_of_le_of_ne h (Ne.symm hne))).ne hab.symm

omit [Finite P] in
lemma mono {r : P → ℕ} (hr : Plan r) {a b : P} (h : a ≤ b) : r a ≤ r b := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (hr.rises a b h).le

/-- Step 1. `r(x) ≥ u(x)` in every plan. -/
lemma u_le {r : P → ℕ} (hr : Plan r) (x : P) : u x ≤ r x := by
  obtain ⟨C, hC, hx, h⟩ := (u_spec x).1
  have := card_le_card_of_injOn (s := C) (t := Icc 1 (r x)) r
    (fun c hc => mem_coe.2 (mem_Icc.2 ⟨hr.one_le c, mono hr (hx.2 hc)⟩)) (rounds_injOn hr hC)
  rw [Nat.card_Icc] at this
  omega

/-- Step 1. `r(x) ≤ n + 1 - d(x)` in every plan, by a chain that begins with `x`. -/
lemma add_d_le {r : P → ℕ} (hr : Plan r) (x : P) : r x + d x ≤ longest P + 1 := by
  obtain ⟨C, hC, hx, h⟩ := (d_spec x).1
  have := card_le_card_of_injOn (s := C) (t := Icc (r x) (longest P)) r
    (fun c hc => mem_coe.2 (mem_Icc.2 ⟨mono hr (hx.2 hc), hr.le_n c⟩)) (rounds_injOn hr hC)
  rw [Nat.card_Icc] at this
  have := hr.le_n x
  omega

/-- Step 1. `r(x) = u(x)` is a plan. -/
lemma plan_u : Plan (u : P → ℕ) :=
  ⟨fun x => (u_bounds x).1, fun x => (u_bounds x).2, fun _ _ => u_lt⟩

/-- Step 1. `r(x) = n + 1 - d(x)` is a plan. -/
lemma plan_d : Plan (fun x : P => longest P + 1 - d x) where
  one_le x := by have := d_bounds x; omega
  le_n x := by have := d_bounds x; omega
  rises x y h := by
    have := d_lt h
    have := d_bounds x
    change longest P + 1 - d x < longest P + 1 - d y
    omega

/-- Step 1, part (a). -/
theorem part_a (x : P) :
    IsLeast {k | ∃ r : P → ℕ, Plan r ∧ r x = k} (u x) ∧
    IsGreatest {k | ∃ r : P → ℕ, Plan r ∧ r x = k} (longest P + 1 - d x) := by
  refine ⟨⟨⟨_, plan_u, rfl⟩, ?_⟩, ⟨⟨_, plan_d, rfl⟩, ?_⟩⟩
  · rintro k ⟨r, hr, rfl⟩
    exact u_le hr x
  · rintro k ⟨r, hr, rfl⟩
    have := add_d_le hr x
    omega

/-- Step 2. The round of `x` is the same in all plans if and only if `u(x) + d(x) = n + 1`. -/
lemma same_iff (x : P) :
    (∀ r s : P → ℕ, Plan r → Plan s → r x = s x) ↔ u x + d x = longest P + 1 := by
  constructor
  · intro h
    have h1 : u x = longest P + 1 - d x := h _ _ plan_u plan_d
    have := d_bounds x
    omega
  · intro h r s hr hs
    have := u_le hr x
    have := u_le hs x
    have := add_d_le hr x
    have := add_d_le hs x
    omega

/-- Step 2. A longest chain up to `x` and a longest chain from `x` form together a chain with
`u(x) + d(x) - 1` elements. -/
lemma glue (x : P) : ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ x ∈ C ∧
    C.card + 1 = u x + d x := by
  classical
  obtain ⟨A, hA, hxA, a⟩ := (u_spec x).1
  obtain ⟨B, hB, hxB, b⟩ := (d_spec x).1
  refine ⟨A ∪ B, ?_, mem_union_left _ hxA.1, ?_⟩
  · intro p hp q hq hne
    rcases mem_union.1 (mem_coe.1 hp) with hp | hp <;> rcases mem_union.1 (mem_coe.1 hq) with hq | hq
    · exact hA hp hq hne
    · exact Or.inl ((hxA.2 hp).trans (hxB.2 hq))
    · exact Or.inr ((hxA.2 hq).trans (hxB.2 hp))
    · exact hB hp hq hne
  · have : A ∩ B = {x} := by
      ext y
      rw [mem_inter, mem_singleton]
      constructor
      · exact fun h => le_antisymm (hxA.2 h.1) (hxB.2 h.2)
      · rintro rfl
        exact ⟨hxA.1, hxB.1⟩
    have h := card_union_add_card_inter A B
    rw [this, card_singleton, a, b] at h
    exact h

/-- Step 2. No chain through `x` has more elements. -/
lemma through_le {x : P} {C : Finset P} (hC : IsChain (· ≤ ·) (C : Set P)) (hx : x ∈ C) :
    C.card + 1 ≤ u x + d x := by
  classical
  have h1 : (C.filter (· ≤ x)).card ≤ u x :=
    (u_spec x).2 ⟨_, hC.mono (coe_subset.2 (filter_subset _ _)), ⟨by simpa using hx, fun c hc => by simp at hc; exact hc.2⟩,
      rfl⟩
  have h2 : (C.filter (x ≤ ·)).card ≤ d x :=
    (d_spec x).2 ⟨_, hC.mono (coe_subset.2 (filter_subset _ _)), ⟨by simpa using hx, fun c hc => by simp at hc; exact hc.2⟩,
      rfl⟩
  have hu : C.filter (· ≤ x) ∪ C.filter (x ≤ ·) = C := by
    ext c
    simp only [mem_union, mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · exact fun h => (hC.total h hx).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩
  have hi : 0 < (C.filter (· ≤ x) ∩ C.filter (x ≤ ·)).card :=
    card_pos.2 ⟨x, by simp [hx]⟩
  have := card_union_add_card_inter (C.filter (· ≤ x)) (C.filter (x ≤ ·))
  rw [hu] at this
  omega

/-- Step 2, part (b). -/
theorem part_b (x : P) :
    (∀ r s : P → ℕ, Plan r → Plan s → r x = s x) ↔
      ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ x ∈ C ∧ C.card = longest P := by
  rw [same_iff]
  constructor
  · intro h
    obtain ⟨C, hC, hx, hc⟩ := glue x
    exact ⟨C, hC, hx, by omega⟩
  · rintro ⟨C, hC, hx, hc⟩
    have h1 := through_le hC hx
    obtain ⟨D, hD, -, hd⟩ := glue x
    have : D.card ≤ longest P := longest_spec.2 ⟨D, hD, rfl⟩
    omega

end General

/-! ### Step 3: the numbers from 1 to 100 -/

/-- The numbers from `1` to `100`. -/
@[ext] structure Num where
  val : ℕ
  mem : val ∈ Icc 1 100

/-- The order by divisibility. -/
instance : PartialOrder Num where
  le a b := a.val ∣ b.val
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ h h' := Num.ext (Nat.dvd_antisymm h h')

lemma val_injective : Function.Injective Num.val := fun _ _ h => Num.ext h

instance : Finite Num :=
  Finite.of_injective (fun a : Num => (⟨a.val, a.mem⟩ : {x // x ∈ Icc 1 100}))
    fun _ _ h => Num.ext (congrArg Subtype.val h)

/-- A chain of numbers from `1` to `100`, given by the numbers themselves. -/
def NumChain (C : Finset ℕ) : Prop := C ⊆ Icc 1 100 ∧ ∀ a ∈ C, ∀ b ∈ C, a ∣ b ∨ b ∣ a

/-- Chains of the ordered set `Num` are the same as chains of numbers. -/
lemma chain_iff (k m : ℕ) (hm : m ∈ Icc 1 100) :
    (∃ C : Finset Num, IsChain (· ≤ ·) (C : Set Num) ∧ ⟨m, hm⟩ ∈ C ∧ C.card = k) ↔
      ∃ C, NumChain C ∧ m ∈ C ∧ C.card = k := by
  classical
  constructor
  · rintro ⟨C, hC, h, hk⟩
    refine ⟨C.image Num.val, ⟨?_, ?_⟩, mem_image_of_mem Num.val h, ?_⟩
    · intro a ha
      obtain ⟨a, _, rfl⟩ := mem_image.1 ha
      exact a.mem
    · intro a ha b hb
      obtain ⟨a, ha', rfl⟩ := mem_image.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
      exact hC.total (mem_coe.2 ha') (mem_coe.2 hb')
    · rw [card_image_of_injective _ val_injective, hk]
  · rintro ⟨C, ⟨h1, h2⟩, h, hk⟩
    refine ⟨C.attach.image fun a => ⟨a.1, h1 a.2⟩, ?_, ?_, ?_⟩
    · intro a ha b hb _
      obtain ⟨a, _, rfl⟩ := mem_image.1 (mem_coe.1 ha)
      obtain ⟨b, _, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      exact h2 a a.2 b b.2
    · exact mem_image.2 ⟨⟨m, h⟩, mem_attach _ _, rfl⟩
    · rw [card_image_of_injective _ fun a b h => Subtype.ext (congrArg Num.val h), card_attach, hk]

/-- Step 3. A chain of numbers in increasing order: each number divides all later ones, and each is
the one before times a whole number greater than `1`. -/
lemma listed {C : Finset ℕ} {k : ℕ} (hC : NumChain C) (hk : C.card = k + 1) :
    ∃ c : ℕ → ℕ, (∀ i ≤ k, c i ∈ C) ∧ (∀ i < k, ∃ q, 2 ≤ q ∧ c (i + 1) = c i * q) ∧
      ∀ y ∈ C, c 0 ≤ y ∧ y ∣ c k := by
  let e := C.orderEmbOfFin hk
  have em : ∀ i, e i ∈ C := C.orderEmbOfFin_mem hk
  have pos : ∀ i, 0 < e i := fun i => (mem_Icc.1 (hC.1 (em i))).1
  have dv : ∀ i j, i ≤ j → e i ∣ e j := by
    intro i j hij
    rcases hC.2 _ (em i) _ (em j) with h | h
    · exact h
    · rw [le_antisymm (e.monotone hij) (Nat.le_of_dvd (pos i) h)]
  refine ⟨fun i => e (Fin.ofNat (k + 1) i), fun i _ => em _, fun i hi => ?_, fun y hy => ?_⟩
  · have hlt : (Fin.ofNat (k + 1) i) < Fin.ofNat (k + 1) (i + 1) := by
      rw [Fin.lt_def]
      simp only [Fin.ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    obtain ⟨q, hq⟩ := dv _ _ hlt.le
    refine ⟨q, ?_, hq⟩
    have h1 : e (Fin.ofNat (k + 1) i) < e (Fin.ofNat (k + 1) (i + 1)) := e.strictMono hlt
    rw [hq] at h1
    by_contra h
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> simp at h1
  · obtain ⟨i, rfl⟩ : ∃ i, e i = y := by
      have : y ∈ Set.range e := by rw [C.range_orderEmbOfFin hk]; exact hy
      exact this
    refine ⟨e.monotone (Fin.zero_le _), dv _ _ ?_⟩
    rw [Fin.le_def]
    simp only [Fin.ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- Step 3. In a chain each number is at least twice the one before, and `2 ^ 7 > 100`; so a chain
has at most `7` numbers. -/
lemma chain_le {C : Finset ℕ} (hC : NumChain C) : C.card ≤ 7 := by
  by_contra h
  obtain ⟨k, hk⟩ : ∃ k, C.card = k + 1 := ⟨C.card - 1, by omega⟩
  obtain ⟨c, h1, h2, -⟩ := listed hC hk
  have grow : ∀ i ≤ k, 2 ^ i ≤ c i := by
    intro i
    induction i with
    | zero => exact fun _ => (mem_Icc.1 (hC.1 (h1 0 (Nat.zero_le _)))).1
    | succ i ih =>
      intro hi
      obtain ⟨q, hq, he⟩ := h2 i (by omega)
      rw [he, pow_succ]
      exact Nat.mul_le_mul (ih (by omega)) hq
  have := grow 7 (by omega)
  have := (mem_Icc.1 (hC.1 (h1 7 (by omega)))).2
  omega

/-- Step 3. A chain with `7` numbers begins with `1`, as otherwise `1` could be added. -/
lemma one_mem {C : Finset ℕ} (hC : NumChain C) (hk : C.card = 7) : 1 ∈ C := by
  by_contra h
  have : NumChain (insert 1 C) := by
    refine ⟨insert_subset (by simp) hC.1, fun a ha b hb => ?_⟩
    rcases mem_insert.1 ha with rfl | ha
    · exact Or.inl (one_dvd _)
    rcases mem_insert.1 hb with rfl | hb
    · exact Or.inr (one_dvd _)
    exact hC.2 a ha b hb
  have := chain_le this
  rw [card_insert_of_notMem h] at this
  omega

/-- Step 3. A product `y` of `k` whole numbers greater than `1`: all factors are `2`, or one is `3`
and the others are `2`, or one is at least `4` or two are at least `3`, and then `y ≥ 2 ^ (k+1)`. -/
lemma products {c : ℕ → ℕ} {k : ℕ} (h0 : c 0 = 1)
    (h : ∀ i < k, ∃ q, 2 ≤ q ∧ c (i + 1) = c i * q) :
    ∀ i ≤ k, c i = 2 ^ i ∨ 2 * c i = 3 * 2 ^ i ∨ 2 ^ (i + 1) ≤ c i := by
  intro i
  induction i with
  | zero => exact fun _ => Or.inl h0
  | succ i ih =>
    intro hi
    obtain ⟨q, hq, he⟩ := h i (by omega)
    have e1 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have e2 : 2 ^ (i + 1 + 1) = 4 * 2 ^ i := by ring
    rw [he, e1, e2]
    rcases ih (by omega) with h | h | h
    · rw [h]
      obtain rfl | rfl | h4 : q = 2 ∨ q = 3 ∨ 4 ≤ q := by omega
      · left; ring
      · right; left; ring
      · right; right; nlinarith [Nat.two_pow_pos i]
    · obtain rfl | h3 : q = 2 ∨ 3 ≤ q := by omega
      · right; left; omega
      · right; right; nlinarith
    · rw [e1] at h
      right; right; nlinarith

/-- The thirteen numbers. -/
def thirteen : Finset ℕ := {1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96}

/-- Step 3. The last number of a chain with `7` numbers is `64` or `96`, and all numbers of the
chain divide it. -/
lemma mem_thirteen {C : Finset ℕ} (hC : NumChain C) (hk : C.card = 7) {m : ℕ} (hm : m ∈ C) :
    m ∈ thirteen := by
  obtain ⟨c, h1, h2, h3⟩ := listed (k := 6) hC hk
  have h0 : c 0 = 1 :=
    le_antisymm (h3 1 (one_mem hC hk)).1 (mem_Icc.1 (hC.1 (h1 0 (by norm_num)))).1
  have hy := (mem_Icc.1 (hC.1 (h1 6 le_rfl))).2
  have hd := (h3 m hm).2
  have hr := mem_Icc.1 (hC.1 hm)
  have last : c 6 = 64 ∨ c 6 = 96 := by
    rcases products h0 h2 6 le_rfl with h | h | h
    · left; simpa using h
    · right; omega
    · omega
  have key : ∀ m ∈ Icc 1 100, (m ∣ 64 ∨ m ∣ 96) → m ∈ thirteen := by decide
  exact key m (hC.1 hm) (last.imp (fun h => by rwa [h] at hd) fun h => by rwa [h] at hd)

/-- Step 3. The chain `1, 2, …, 2 ^ a, 3 · 2 ^ a, …, 96`. -/
def through (a : ℕ) : Finset ℕ :=
  (range (a + 1)).image (2 ^ ·) ∪ (Icc a 5).image (3 * 2 ^ ·)

/-- Step 3. Each of these is a chain with `7` numbers, and so are the powers of `2`. -/
lemma chains : (∀ a ≤ 5, NumChain (through a) ∧ (through a).card = 7) ∧
    NumChain ((range 7).image (2 ^ ·)) ∧ ((range 7).image (2 ^ ·)).card = 7 := by
  unfold NumChain through
  decide

/-- Step 3. Conversely each of the thirteen numbers lies in a chain with `7` numbers. -/
lemma chain_of_mem {m : ℕ} (hm : m ∈ thirteen) : ∃ C, NumChain C ∧ m ∈ C ∧ C.card = 7 := by
  have key : ∀ m ∈ thirteen, m = 64 ∨ ∃ a ≤ 5, m = 2 ^ a ∨ m = 3 * 2 ^ a := by decide
  rcases key m hm with rfl | ⟨a, ha, h⟩
  · exact ⟨_, chains.2.1, mem_image.2 ⟨6, by simp, by norm_num⟩, chains.2.2⟩
  · refine ⟨_, (chains.1 a ha).1, ?_, (chains.1 a ha).2⟩
    rcases h with rfl | rfl
    · exact mem_union_left _ (mem_image.2 ⟨a, by simp, rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨a, by simpa using ha, rfl⟩)

/-- Step 3. Here `n = 7`. -/
lemma longest_num : longest Num = 7 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, h⟩ := (longest_spec (P := Num)).1
    rcases C.eq_empty_or_nonempty with rfl | ⟨⟨m, hm⟩, hmC⟩
    · simp at h; omega
    · obtain ⟨D, hD, -, hc⟩ := (chain_iff _ m hm).1 ⟨C, hC, hmC, h⟩
      exact hc ▸ chain_le hD
  · obtain ⟨C, hC, -, h⟩ := (chain_iff 7 1 (by simp)).2 (chain_of_mem (by decide))
    exact longest_spec.2 ⟨C, hC, h⟩

/-- Step 3, part (c). -/
theorem part_c (x : Num) :
    (∀ r s : Num → ℕ, Plan r → Plan s → r x = s x) ↔ x.val ∈ thirteen := by
  rw [part_b, longest_num]
  obtain ⟨m, hm⟩ := x
  rw [chain_iff 7 m hm]
  exact ⟨fun ⟨C, hC, h, hk⟩ => mem_thirteen hC hk h, chain_of_mem⟩

/-- `x.set.order.no-slack.solution`. For a finite partially ordered set with a longest chain of `n`
elements, and longest chains of `u x` elements up to `x` and of `d x` elements from `x`:
(a) the earliest round of `x` in a plan with `n` rounds is `u x` and the latest is `n + 1 - d x`;
(b) `x` has the same round in all plans if and only if it lies in a chain with `n` elements;
(c) for the numbers from `1` to `100` under divisibility `n = 7`, and exactly the thirteen numbers
`1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96` have only one possible round. -/
theorem no_slack :
    (∀ (P : Type*) [PartialOrder P] [Finite P] [Nonempty P],
      IsGreatest (Lengths P) (longest P) ∧
      ∀ x : P, IsGreatest (LengthsTo x) (u x) ∧ IsGreatest (LengthsFrom x) (d x) ∧
        IsLeast {k | ∃ r : P → ℕ, Plan r ∧ r x = k} (u x) ∧
        IsGreatest {k | ∃ r : P → ℕ, Plan r ∧ r x = k} (longest P + 1 - d x) ∧
        ((∀ r s : P → ℕ, Plan r → Plan s → r x = s x) ↔
          ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ x ∈ C ∧ C.card = longest P)) ∧
    longest Num = 7 ∧
    (∀ x : Num, (∀ r s : Num → ℕ, Plan r → Plan s → r x = s x) ↔
      x.val ∈ ({1, 2, 4, 8, 16, 32, 64, 3, 6, 12, 24, 48, 96} : Finset ℕ)) :=
  ⟨fun _ _ _ _ => ⟨longest_spec, fun x =>
    ⟨u_spec x, d_spec x, (part_a x).1, (part_a x).2, part_b x⟩⟩, longest_num, part_c⟩

end Arche.Lessons.Next.N8Order.NoSlack
