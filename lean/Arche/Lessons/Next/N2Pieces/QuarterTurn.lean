import Mathlib.NumberTheory.Wilson
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Module.ZMod
import Mathlib.Order.RelSeries
import Mathlib.Tactic

/-!
# A quarter turn of three small planes

`grp.pieces.quarter-turn.proof`. The plane is `V = 𝔽_p × 𝔽_p` with `A (x, y) = (-y, x)`.
-/

namespace Arche.Lessons.Next.N2Pieces.QuarterTurn

open Submodule Module
open scoped Nat

/-- The plane `𝔽_p²`. -/
abbrev V (p : ℕ) := ZMod p × ZMod p

/-- The quarter turn `A (x, y) = (-y, x)`. -/
def A (p : ℕ) : V p →ₗ[ZMod p] V p where
  toFun v := (-v.2, v.1)
  map_add' v w := by ext <;> simp [add_comm]
  map_smul' c v := by ext <;> simp

@[simp] lemma A_apply {p : ℕ} (v : V p) : A p v = (-v.2, v.1) := rfl

/-- `A` maps `U` into itself. -/
def Kept {p : ℕ} (U : Submodule (ZMod p) (V p)) : Prop := ∀ v ∈ U, A p v ∈ U

/-- The map that `A` induces on `V / U`. -/
def onQuotient {p : ℕ} (U : Submodule (ZMod p) (V p)) (k : Kept U) :
    (V p ⧸ U) →ₗ[ZMod p] (V p ⧸ U) := U.mapQ U (A p) fun v hv => k v hv

lemma onQuotient_mk {p : ℕ} (U : Submodule (ZMod p) (V p)) (k : Kept U) (w : V p) :
    onQuotient U k (U.mkQ w) = U.mkQ (A p w) := rfl

/-- A kept subspace of dimension one. -/
def KeptLine {p : ℕ} (U : Submodule (ZMod p) (V p)) : Prop := finrank (ZMod p) U = 1 ∧ Kept U

/-- The line of the vector `(a, 1)`. -/
def line {p : ℕ} (a : ZMod p) : Submodule (ZMod p) (V p) := span (ZMod p) {(a, 1)}

lemma mem_line {p : ℕ} {a : ZMod p} {v : V p} : v ∈ line a ↔ v.1 = v.2 * a := by
  rw [line, mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; simp
  · intro h; exact ⟨v.2, by ext <;> simp [h]⟩

/-! ### Step 1: kept lines and square roots of `-1` -/

section Lines

variable {p : ℕ}

/-- On the line of `(c, 1)` with `c² = -1` the map `A` multiplies by `c`. -/
lemma A_on_line {c : ZMod p} (hc : c ^ 2 = -1) {v : V p} (hv : v ∈ line c) : A p v = c • v := by
  rw [mem_line] at hv
  ext
  · simp only [A_apply, Prod.smul_fst, smul_eq_mul, hv]; linear_combination (-v.2) * hc
  · simp only [A_apply, Prod.smul_snd, smul_eq_mul, hv]; ring

/-- Different numbers give different lines. -/
lemma line_injective : Function.Injective (line (p := p)) := fun a b h => by
  have : ((a, 1) : V p) ∈ line b := h ▸ mem_line.mpr (by simp)
  simpa using mem_line.mp this

variable [Fact p.Prime]

lemma keptLine_iff (U : Submodule (ZMod p) (V p)) :
    KeptLine U ↔ ∃ c : ZMod p, c ^ 2 = -1 ∧ U = line c := by
  constructor
  · rintro ⟨h1, hU⟩
    -- the line is spanned by a vector `v ≠ 0`, and `A v = c v`
    obtain ⟨⟨v, hvU⟩, hv0, hv⟩ := finrank_eq_one_iff'.mp h1
    obtain ⟨c, hc⟩ := hv ⟨A p v, hU v hvU⟩
    replace hc : c • v = A p v := congrArg Subtype.val hc
    have hx : c * v.1 = -v.2 := congrArg Prod.fst hc
    have hy : c * v.2 = v.1 := congrArg Prod.snd hc
    have hy0 : v.2 ≠ 0 := fun h => hv0 (Subtype.ext (Prod.ext (by simp [← hy, h]) h))
    refine ⟨c, mul_right_cancel₀ hy0 (by rw [← hy] at hx; linear_combination hx), ?_⟩
    ext w
    rw [mem_line]
    constructor
    · intro hw
      obtain ⟨t, ht⟩ := hv ⟨w, hw⟩
      replace ht : t • v = w := congrArg Subtype.val ht
      rw [← ht]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← hy]; ring
    · intro hw
      have : w = (w.2 * v.2⁻¹) • v := by
        ext
        · simp only [Prod.smul_fst, smul_eq_mul, ← hy, hw]; field_simp
        · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
      exact this ▸ U.smul_mem _ hvU
  · rintro ⟨c, hc, rfl⟩
    exact ⟨finrank_span_singleton (by simp), fun v hv => A_on_line hc hv ▸ smul_mem _ _ hv⟩

end Lines

/-! ### Step 2: the three cases -/

/-- For `p = 2` the equation has the one solution `1`. -/
lemma roots_two : ∀ c : ZMod 2, c ^ 2 = -1 ↔ c = 1 := by decide

lemma roots_two_sub : ∀ x y : ZMod 2, -y - x = (x - y) * 1 := by decide

section Cases

variable {p : ℕ} [Fact p.Prime]

/-- For `p ≡ 1 (mod 4)`, Wilson's theorem and the pairs `k`, `p - k` give a root of `-1`: the
factorial of `(p - 1) / 2`. -/
lemma exists_root (h1 : p % 4 = 1) : ∃ a : ZMod p, a ^ 2 = -1 := by
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * (2 * m) + 1 := ⟨p / 4, by omega⟩
  set h := 2 * m with hh
  have second : ∏ i ∈ Finset.range h, ((h + i + 1 : ℕ) : ZMod p) = (h ! : ZMod p) := by
    rw [← Finset.prod_range_reflect]
    have pair : ∀ i ∈ Finset.range h, ((h + (h - 1 - i) + 1 : ℕ) : ZMod p) =
        (-1) * ((i + 1 : ℕ) : ZMod p) := by
      intro i hi
      have hi := Finset.mem_range.mp hi
      have e : ((h + (h - 1 - i) + 1 + (i + 1) : ℕ) : ZMod p) = 0 := by
        rw [show h + (h - 1 - i) + 1 + (i + 1) = p by omega]
        exact ZMod.natCast_self p
      rw [Nat.cast_add] at e
      linear_combination e
    rw [Finset.prod_congr rfl pair, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      hh, pow_mul, neg_one_sq, one_pow, one_mul, ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
  refine ⟨(h ! : ZMod p), ?_⟩
  rw [← ZMod.wilsons_lemma p, show p - 1 = h + h by omega,
    ← Finset.prod_range_add_one_eq_factorial (h + h), Finset.prod_range_add, Nat.cast_mul,
    Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, second, sq]

/-- The equation `c² = -1` has no other solutions than `a` and `-a`. -/
lemma roots {a : ZMod p} (ha : a ^ 2 = -1) (c : ZMod p) : c ^ 2 = -1 ↔ c = a ∨ c = -a := by
  constructor
  · intro hc
    have : (c - a) * (c + a) = 0 := by linear_combination hc - ha
    exact (mul_eq_zero.mp this).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  · rintro (rfl | rfl) <;> simp [ha]

lemma two_mul_root_ne (h1 : p % 4 = 1) {a : ZMod p} (ha : a ^ 2 = -1) : 2 * a ≠ 0 := by
  refine mul_ne_zero ?_ (by rintro rfl; simp at ha)
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  have := (Fact.out : p.Prime).two_le
  omega

/-- For `p ≡ 3 (mod 4)` a root of `-1` would have order `4` among `p - 1` units. -/
lemma no_root (h3 : p % 4 = 3) (c : ZMod p) : c ^ 2 ≠ -1 := by
  intro hc
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hne : (-1 : ZMod p) ≠ 1 := by
    have : Fact (2 < p) := ⟨by have := (Fact.out : p.Prime).two_le; omega⟩
    exact ZMod.neg_one_ne_one
  have ho : orderOf (Units.mk0 c hc0) = 2 ^ (1 + 1) := by
    refine orderOf_eq_prime_pow ?_ ?_
    · intro h
      exact hne (hc ▸ by simpa using congrArg Units.val h)
    · ext
      push_cast
      simp only [Units.val_mk0]
      linear_combination (c ^ 2 - 1) * hc
  have h4 := orderOf_dvd_card (x := Units.mk0 c hc0)
  rw [ho, ZMod.card_units] at h4
  omega

end Cases

/-! ### Step 3: kept subspaces and ideals -/

section Ideals

variable {p : ℕ}

/-- `x + yi ↦ (x, y)` modulo `p`. -/
def red (p : ℕ) : GaussianInt →+ V p where
  toFun z := (z.re, z.im)
  map_zero' := by simp
  map_add' z w := by ext <;> simp

@[simp] lemma red_apply (z : GaussianInt) : red p z = ((z.re : ZMod p), (z.im : ZMod p)) := rfl

lemma red_surjective : Function.Surjective (red p) := fun v => by
  obtain ⟨x, hx⟩ := ZMod.intCast_surjective v.1
  obtain ⟨y, hy⟩ := ZMod.intCast_surjective v.2
  exact ⟨⟨x, y⟩, Prod.ext hx hy⟩

/-- The kernel is `p ℤ[i]`. -/
lemma red_eq_zero_iff (z : GaussianInt) : red p z = 0 ↔ (p : GaussianInt) ∣ z := by
  rw [red_apply, Prod.mk_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (by exact_mod_cast (Zsqrtd.intCast_dvd (d := -1) (p : ℤ) z).symm)

/-- `i`. -/
def I : GaussianInt := ⟨0, 1⟩

/-- Multiplication by `i` becomes `A`. -/
lemma red_I_mul (z : GaussianInt) : red p (I * z) = A p (red p z) := by
  ext <;> simp [I]

lemma red_mul (w z : GaussianInt) :
    red p (w * z) = (w.re : ZMod p) • red p z + (w.im : ZMod p) • red p (I * z) := by
  ext <;> simp [I]

/-- The ideals that contain `p` correspond to the kept subspaces. -/
def keptEquiv (p : ℕ) :
    {U : Submodule (ZMod p) (V p) // Kept U} ≃o {J : Ideal GaussianInt // (p : GaussianInt) ∈ J} where
  toFun U := ⟨{ carrier := {z | red p z ∈ U.1}
                add_mem' := fun {a b} ha hb => by
                  simpa only [Set.mem_ofPred_eq, map_add] using U.1.add_mem ha hb
                zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using U.1.zero_mem
                smul_mem' := fun w z hz => by
                  change red p (w * z) ∈ U.1
                  rw [red_mul, red_I_mul]
                  exact U.1.add_mem (U.1.smul_mem _ hz) (U.1.smul_mem _ (U.2 _ hz)) }, by
    change red p p ∈ U.1
    rw [(red_eq_zero_iff _).mpr dvd_rfl]
    exact U.1.zero_mem⟩
  -- the image of an ideal is a subgroup, and so a subspace, since multiples are repeated sums
  invFun J := ⟨AddSubgroup.toZModSubmodule p (J.1.toAddSubgroup.map (red p)), by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨I * z, J.1.mul_mem_left I hz, red_I_mul z⟩⟩
  left_inv U := by
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hv
      obtain ⟨z, rfl⟩ := red_surjective v
      exact ⟨z, hv, rfl⟩
  right_inv J := by
    ext z
    constructor
    · rintro ⟨w, hw, h⟩
      have : (p : GaussianInt) ∣ z - w := by rw [← red_eq_zero_iff, map_sub, h, sub_self]
      obtain ⟨t, ht⟩ := this
      rw [sub_eq_iff_eq_add.mp ht]
      exact J.1.add_mem (J.1.mul_mem_right t J.2) hw
    · intro hz; exact ⟨z, hz, rfl⟩
  map_rel_iff' := by
    intro U U'
    constructor
    · intro h v hv
      obtain ⟨z, rfl⟩ := red_surjective v
      exact h (show z ∈ _ from hv)
    · intro h z hz; exact h hz

lemma mem_keptEquiv (U : {U : Submodule (ZMod p) (V p) // Kept U}) (z : GaussianInt) :
    z ∈ (keptEquiv p U).1 ↔ red p z ∈ U.1 := Iff.rfl

lemma keptEquiv_lt {U U' : {U : Submodule (ZMod p) (V p) // Kept U}} :
    (keptEquiv p U).1 < (keptEquiv p U').1 ↔ U.1 < U'.1 := (keptEquiv p).lt_iff_lt

end Ideals

/-! ### Step 4: the number of steps -/

section Chains

/-- A chain of kept subspaces from `V` to `0` with `n` steps, each term smaller than the one
before it. -/
structure IsChain (p n : ℕ) (c : Fin (n + 1) → Submodule (ZMod p) (V p)) : Prop where
  first : c 0 = ⊤
  last : c (Fin.last n) = ⊥
  kept : ∀ j, Kept (c j)
  lt : ∀ j : Fin n, c j.succ < c j.castSucc

/-- No kept subspace can be inserted. -/
def Full (p n : ℕ) (c : Fin (n + 1) → Submodule (ZMod p) (V p)) : Prop :=
  ∀ (j : Fin n) (U : Submodule (ZMod p) (V p)), Kept U → ¬ (c j.succ < U ∧ U < c j.castSucc)

lemma telescope {M : Type*} [CommMonoid M] : ∀ {n : ℕ} (d : Fin (n + 1) → M) (q : Fin n → M),
    (∀ j, d j.succ = d j.castSucc * q j) → d (Fin.last n) = d 0 * ∏ j, q j
  | 0, d, q, _ => by simp
  | n + 1, d, q, h => by
    have ih := telescope (fun j => d j.castSucc) (fun j => q j.castSucc) fun j => h j.castSucc
    rw [Fin.prod_univ_castSucc, ← mul_assoc, ← Fin.succ_last, h, ih, Fin.castSucc_zero]

variable {p : ℕ} [hp : Fact p.Prime]

lemma p_ne_zero : (p : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero

/-- A chain into which nothing can be inserted has as many steps as `p` has prime factors. -/
lemma steps_eq {n : ℕ} {c : Fin (n + 1) → Submodule (ZMod p) (V p)} (hc : IsChain p n c)
    (full : Full p n c) (s : Multiset GaussianInt) (hs : ∀ q ∈ s, Prime q)
    (hsp : Associated s.prod (p : GaussianInt)) : n = Multiset.card s := by
  -- the chain of ideals, each with one generator `d j`
  let J := fun j => keptEquiv p ⟨c j, hc.kept j⟩
  have gen : ∀ j, ∃ d, (J j).1 = Ideal.span {d} := fun j =>
    (IsPrincipalIdealRing.principal (J j).1).principal
  choose d hd using gen
  have hlt : ∀ j : Fin n, Ideal.span {d j.succ} < Ideal.span {d j.castSucc} := fun j => by
    rw [← hd, ← hd]
    exact keptEquiv_lt.mpr (hc.lt j)
  have step : ∀ j : Fin n, d j.castSucc ≠ 0 ∧ ∃ q, ¬ IsUnit q ∧ d j.succ = d j.castSucc * q :=
    fun j => Ideal.span_singleton_lt_span_singleton.mp (hlt j)
  choose hd0 q hq hdq using step
  -- each `q j` is prime
  have prime : ∀ j, Prime (q j) := fun j => by
    refine Irreducible.prime ⟨hq j, fun {r t} hrt => ?_⟩
    by_contra hno
    obtain ⟨hr, ht⟩ := not_or.mp hno
    have low : Ideal.span {d j.succ} < Ideal.span {d j.castSucc * r} := by
      refine Ideal.span_singleton_lt_span_singleton.mpr ⟨mul_ne_zero (hd0 j) ?_, t, ht, ?_⟩
      · rintro rfl
        have : d j.succ = 0 := by rw [hdq, hrt, zero_mul, mul_zero]
        have h0 : (p : GaussianInt) ∈ (J j.succ).1 := (J j.succ).2
        rw [hd, this, Ideal.mem_span_singleton, zero_dvd_iff] at h0
        exact p_ne_zero h0
      · rw [hdq, hrt, mul_assoc]
    have high : Ideal.span {d j.castSucc * r} < Ideal.span {d j.castSucc} :=
      Ideal.span_singleton_lt_span_singleton.mpr ⟨hd0 j, r, hr, rfl⟩
    have hpK : (p : GaussianInt) ∈ Ideal.span {d j.castSucc * r} :=
      low.le (hd j.succ ▸ (J j.succ).2)
    let U := (keptEquiv p).symm ⟨_, hpK⟩
    have hU : (keptEquiv p U).1 = Ideal.span {d j.castSucc * r} := by simp [U]
    refine full j U.1 U.2 ⟨?_, ?_⟩
    · refine keptEquiv_lt (U := ⟨c j.succ, hc.kept _⟩).mp ?_
      rw [hU]
      exact (hd j.succ).trans_lt low
    · refine keptEquiv_lt (U' := ⟨c j.castSucc, hc.kept _⟩).mp ?_
      rw [hU]
      exact high.trans_eq (hd j.castSucc).symm
  -- the first ideal is everything and the last one is `(p)`
  have unit : IsUnit (d 0) := by
    rw [← Ideal.span_singleton_eq_top, ← hd, Ideal.eq_top_iff_one]
    refine (mem_keptEquiv _ _).mpr ?_
    change _ ∈ c 0
    rw [hc.first]
    exact mem_top
  have last : Associated (d (Fin.last n)) (p : GaussianInt) := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← hd]
    ext z
    rw [Ideal.mem_span_singleton, ← red_eq_zero_iff]
    refine (mem_keptEquiv _ _).trans ?_
    change _ ∈ c (Fin.last n) ↔ _
    rw [hc.last, mem_bot]
  have prod : Associated (Finset.univ.val.map q).prod s.prod := by
    refine Associated.trans ?_ (last.trans hsp.symm)
    rw [telescope d q hdq]
    exact (associated_unit_mul_left _ _ unit).symm
  have := Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_unique
    (fun x hx => by
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp hx
      exact (prime j).irreducible) (fun x hx => (hs x hx).irreducible) prod)
  simpa using this

/-- Inserting a term gives a longer chain. -/
lemma insert {n : ℕ} {c : Fin (n + 1) → Submodule (ZMod p) (V p)} (hc : IsChain p n c)
    (h : ¬ Full p n c) : ∃ c', IsChain p (n + 1) c' := by
  simp only [Full, not_forall, not_not] at h
  obtain ⟨j, U, hU, h1, h2⟩ := h
  let S : RelSeries {x : Submodule (ZMod p) (V p) × Submodule (ZMod p) (V p) | x.2 < x.1} :=
    ⟨n, c, hc.lt⟩
  let S' := S.insertNth j U h2 h1
  have hS' : S'.toFun = (Fin.castSucc j.succ).insertNth U c := rfl
  refine ⟨S'.toFun, ?_, ?_, ?_, S'.step⟩
  · have e : (0 : Fin (n + 2)) = (Fin.castSucc j.succ).succAbove 0 := by
      simp [Fin.succAbove, Fin.lt_def]
    rw [hS', e, Fin.insertNth_apply_succAbove, hc.first]
  · have e : Fin.last (n + 1) = (Fin.castSucc j.succ).succAbove (Fin.last n) := by
      have := j.isLt
      simp [Fin.ext_iff, Fin.succAbove, Fin.lt_def]
    change S'.toFun (Fin.last (n + 1)) = ⊥
    rw [hS', e, Fin.insertNth_apply_succAbove, hc.last]
  · rw [hS']
    intro k
    refine Fin.succAboveCases (Fin.castSucc j.succ) ?_ (fun k => ?_) k
    · rwa [Fin.insertNth_apply_same]
    · rw [Fin.insertNth_apply_succAbove]
      exact hc.kept k

/-- A longest chain has as many steps as `p` has prime factors. -/
lemma longest (s : Multiset GaussianInt) (hs : ∀ q ∈ s, Prime q)
    (hsp : Associated s.prod (p : GaussianInt)) :
    IsGreatest {n | ∃ c, IsChain p n c} (Multiset.card s) := by
  have bdd : BddAbove {n | ∃ c, IsChain p n c} := by
    refine ⟨Nat.card (Submodule (ZMod p) (V p)), ?_⟩
    rintro n ⟨c, hc⟩
    have := Nat.card_le_card_of_injective c (Fin.strictAnti_iff_succ_lt.mpr hc.lt).injective
    rw [Nat.card_fin] at this
    omega
  have ne : {n | ∃ c, IsChain p n c}.Nonempty := by
    refine ⟨1, ![⊤, ⊥], rfl, rfl, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact fun _ _ => mem_top
      · intro v hv
        have : v = 0 := hv
        simp [this]
    · intro j
      fin_cases j
      exact bot_lt_top
  obtain ⟨c, hc⟩ := Nat.sSup_mem ne bdd
  have full : Full p _ c := by
    by_contra h
    exact absurd (le_csSup bdd (insert hc h)) (by simp)
  rw [← steps_eq hc full s hs hsp]
  exact ⟨⟨c, hc⟩, fun n hn => le_csSup bdd hn⟩

end Chains

/-! ### The remarks on pieces, and the theorem -/

section Pieces

variable {p : ℕ} [hp : Fact p.Prime]

/-- On the quotient by the line of `(c, 1)` the map `A` multiplies by `-c`. -/
lemma A_on_quotient {c : ZMod p} (hc : c ^ 2 = -1) (v : V p) : A p v + c • v ∈ line c := by
  rw [mem_line]
  simp only [A_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add, Prod.smul_snd]
  linear_combination (-v.2) * hc

lemma finrank_quotient {U : Submodule (ZMod p) (V p)} (h : finrank (ZMod p) U = 1) :
    finrank (ZMod p) (V p ⧸ U) = 1 := by
  have h2 := U.finrank_quotient_add_finrank
  rw [h, finrank_prod, finrank_self] at h2
  omega

lemma cards {U : Submodule (ZMod p) (V p)} (h : finrank (ZMod p) U = 1) :
    Nat.card U = p ∧ Nat.card (V p ⧸ U) = p := by
  have hq := finrank_quotient h
  constructor
  · rw [Module.natCard_eq_pow_finrank (K := ZMod p), h, Nat.card_zmod, pow_one]
  · rw [Module.natCard_eq_pow_finrank (K := ZMod p), hq, Nat.card_zmod, pow_one]

/-- With two different factors no isomorphism of the pieces respects `A`. -/
lemma no_iso (h1 : p % 4 = 1) {c : ZMod p} (hc : c ^ 2 = -1) (k : Kept (line c)) :
    ¬ ∃ e : line c ≃+ (V p ⧸ line c), ∀ v : line c,
      e ⟨A p v, k v v.2⟩ = onQuotient (line c) k (e v) := by
  rintro ⟨e, he⟩
  let v : line c := ⟨(c, 1), mem_line.mpr (by simp)⟩
  have hv : e v ≠ 0 := by
    rw [Ne, EmbeddingLike.map_eq_zero_iff]
    intro h
    simpa [v] using congrArg (fun x : line c => (x : V p).2) h
  have left : e ⟨A p v, k v v.2⟩ = c • e v := by
    rw [← ZMod.map_smul e c v]
    exact congrArg e (Subtype.ext (A_on_line hc v.2))
  have right : onQuotient (line c) k (e v) = -(c • e v) := by
    obtain ⟨w, hw⟩ := (line c).mkQ_surjective (e v)
    rw [← hw, onQuotient_mk, eq_neg_iff_add_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (A_on_quotient hc w)
  have : (2 * c) • e v = 0 := by
    rw [mul_smul, two_smul]
    nth_rw 1 [← left]
    rw [he, right, neg_add_cancel]
  exact (smul_eq_zero.mp this).elim (two_mul_root_ne h1 hc) hv

/-- `grp.pieces.quarter-turn.proof`. Parts (a) to (d), then the remarks after them. -/
theorem quarter_turn (p : ℕ) [Fact p.Prime] :
    -- (a), with the existence of `a`
    (p % 4 = 1 → (∃ a : ZMod p, a ^ 2 = -1) ∧ ∀ a : ZMod p, a ^ 2 = -1 →
      (∀ U : Submodule (ZMod p) (V p), KeptLine U ↔ U = line a ∨ U = line (-a)) ∧
      line a ≠ line (-a) ∧ (∀ v ∈ line a, A p v = a • v) ∧
      (∀ v ∈ line (-a), A p v = (-a) • v) ∧ a ≠ -a) ∧
    -- (b)
    (p % 4 = 3 → ¬ ∃ U : Submodule (ZMod p) (V p), KeptLine U) ∧
    -- (c)
    (p = 2 → (∀ U : Submodule (ZMod p) (V p), KeptLine U ↔ U = line 1) ∧
      (∀ v ∈ line (1 : ZMod p), A p v = v) ∧
      (∃ k : Kept (line (1 : ZMod p)), onQuotient (line 1) k = LinearMap.id) ∧
      A p ≠ LinearMap.id) ∧
    -- (d), the correspondence
    (∃ e : {U : Submodule (ZMod p) (V p) // Kept U} ≃o
        {J : Ideal GaussianInt // (p : GaussianInt) ∈ J},
      ∀ U (z : GaussianInt), z ∈ (e U).1 ↔ ((z.re : ZMod p), (z.im : ZMod p)) ∈ U.1) ∧
    -- (d), the number of steps: `s` is any list of the prime factors of `p` in `ℤ[i]`
    (∃ s : Multiset GaussianInt, (∀ q ∈ s, Prime q) ∧ Associated s.prod (p : GaussianInt)) ∧
    (∀ s : Multiset GaussianInt, (∀ q ∈ s, Prime q) → Associated s.prod (p : GaussianInt) →
      IsGreatest {n | ∃ c, IsChain p n c} (Multiset.card s) ∧
      ∀ n c, IsChain p n c → Full p n c → n = Multiset.card s) ∧
    -- the group `V` has two pieces of order `p`, whatever line is taken
    (∀ U : Submodule (ZMod p) (V p), finrank (ZMod p) U = 1 →
      Nat.card U = p ∧ Nat.card (V p ⧸ U) = p) ∧
    -- in case (b) there is one piece with `A` as an operator
    (p % 4 = 3 → ∀ U : Submodule (ZMod p) (V p), Kept U → U = ⊥ ∨ U = ⊤) ∧
    -- in case (a) the two pieces are isomorphic groups, but no isomorphism respects `A`
    (p % 4 = 1 → ∀ (U : Submodule (ZMod p) (V p)) (k : Kept U), finrank (ZMod p) U = 1 →
      Nonempty (U ≃+ (V p ⧸ U)) ∧
      ¬ ∃ e : U ≃+ (V p ⧸ U), ∀ v : U, e ⟨A p v, k v v.2⟩ = onQuotient U k (e v)) := by
  refine ⟨fun h1 => ⟨exists_root h1, fun a ha => ?_⟩, ?_, ?_, ⟨keptEquiv p, mem_keptEquiv⟩,
    UniqueFactorizationMonoid.exists_prime_factors _ p_ne_zero,
    fun s hs hsp => ⟨longest s hs hsp, fun n c hc hf => steps_eq hc hf s hs hsp⟩,
    fun U => cards, ?_, ?_⟩
  · have hne : a ≠ -a := fun h => two_mul_root_ne h1 ha (by linear_combination h)
    refine ⟨fun U => ?_, fun h => hne (line_injective h), fun v => A_on_line ha,
      fun v => A_on_line (by simpa using ha), hne⟩
    rw [keptLine_iff]
    simp only [roots ha, or_and_right, exists_or, exists_eq_left]
  · rintro h3 ⟨U, hU⟩
    obtain ⟨c, hc, -⟩ := (keptLine_iff U).mp hU
    exact no_root h3 c hc
  · rintro rfl
    have one := (roots_two 1).mpr rfl
    have k : Kept (line (1 : ZMod 2)) := ((keptLine_iff _).mpr ⟨1, one, rfl⟩).2
    refine ⟨fun U => ?_, fun v hv => ?_, ⟨k, ?_⟩, fun h => ?_⟩
    · rw [keptLine_iff]
      simp only [roots_two, exists_eq_left]
    · simpa using A_on_line (c := (1 : ZMod 2)) one hv
    · refine LinearMap.ext fun q => ?_
      obtain ⟨w, rfl⟩ := (line (1 : ZMod 2)).mkQ_surjective q
      rw [onQuotient_mk, LinearMap.id_apply]
      refine (Submodule.Quotient.eq _).mpr ?_
      exact mem_line.mpr (roots_two_sub w.1 w.2)
    · have := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
      revert this
      simp
  · intro h3 U hU
    have le : finrank (ZMod p) U ≤ 2 := by
      simpa [finrank_prod] using U.finrank_le
    interval_cases h : finrank (ZMod p) U
    · exact Or.inl (finrank_eq_zero.mp h)
    · obtain ⟨c, hc, -⟩ := (keptLine_iff U).mp ⟨h, hU⟩
      exact absurd hc (no_root h3 c)
    · exact Or.inr (eq_top_of_finrank_eq (by simp [h, finrank_prod]))
  · intro h1 U k hU
    refine ⟨?_, ?_⟩
    · exact ⟨(LinearEquiv.ofFinrankEq U (V p ⧸ U)
        (hU.trans (finrank_quotient hU).symm)).toAddEquiv⟩
    · obtain ⟨c, hc, rfl⟩ := (keptLine_iff U).mp ⟨hU, k⟩
      exact no_iso h1 hc k

end Pieces

end Arche.Lessons.Next.N2Pieces.QuarterTurn
