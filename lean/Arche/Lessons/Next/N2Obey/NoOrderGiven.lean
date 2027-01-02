import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Index
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Relations that never mention the order of `a`

The theorem grp.obey.no-order-given. The cited count of the group `⟨a, b | a^m, b^n, b a b⁻¹ a^(-t)⟩`
(grp.free.metacyclic-presentation) is proved here with a permutation model.
-/

namespace Arche.Lessons.Next.N2Obey.NoOrderGiven

/-- The relators `b ^ n` and `b a b⁻¹ a ^ (-t)`. -/
def rels (n : ℕ) (t : ℤ) : Set (FreeGroup (Fin 2)) :=
  {.of 1 ^ n, .of 1 * .of 0 * (.of 1)⁻¹ * .of 0 ^ (-t)}
/-- The group `G = ⟨a, b | b ^ n, b a b⁻¹ a ^ (-t)⟩`. -/
abbrev G (n : ℕ) (t : ℤ) := PresentedGroup (rels n t)
/-- The generator `a`. -/
def a (n : ℕ) (t : ℤ) : G n t := PresentedGroup.of 0
/-- The generator `b`. -/
def b (n : ℕ) (t : ℤ) : G n t := PresentedGroup.of 1

/-- The relators `a ^ m`, `b ^ n` and `b a b⁻¹ a ^ (-t)`. -/
def relsM (m n : ℕ) (t : ℤ) : Set (FreeGroup (Fin 2)) := insert (.of 0 ^ m) (rels n t)
/-- The group `⟨a, b | a ^ m, b ^ n, b a b⁻¹ a ^ (-t)⟩`. -/
abbrev GM (m n : ℕ) (t : ℤ) := PresentedGroup (relsM m n t)
/-- Its generator `a`. -/
def aM (m n : ℕ) (t : ℤ) : GM m n t := PresentedGroup.of 0
/-- Its generator `b`. -/
def bM (m n : ℕ) (t : ℤ) : GM m n t := PresentedGroup.of 1

section
variable (m n : ℕ) (t : ℤ)
lemma b_pow : b n t ^ n = 1 :=
  PresentedGroup.one_of_mem (rels := rels n t) (x := .of 1 ^ n) (by simp [rels])
lemma conj : b n t * a n t * (b n t)⁻¹ = a n t ^ t := by
  have := PresentedGroup.one_of_mem (rels := rels n t)
    (x := .of 1 * .of 0 * (.of 1)⁻¹ * .of 0 ^ (-t)) (by simp [rels])
  change b n t * a n t * (b n t)⁻¹ * a n t ^ (-t) = 1 at this
  rwa [zpow_neg, mul_inv_eq_one] at this
lemma aM_pow : aM m n t ^ m = 1 :=
  PresentedGroup.one_of_mem (rels := relsM m n t) (x := .of 0 ^ m) (by simp [relsM])
lemma bM_pow : bM m n t ^ n = 1 :=
  PresentedGroup.one_of_mem (rels := relsM m n t) (x := .of 1 ^ n) (by simp [relsM, rels])
lemma conjM : bM m n t * aM m n t * (bM m n t)⁻¹ = aM m n t ^ t := by
  have := PresentedGroup.one_of_mem (rels := relsM m n t)
    (x := .of 1 * .of 0 * (.of 1)⁻¹ * .of 0 ^ (-t)) (by simp [relsM, rels])
  change bM m n t * aM m n t * (bM m n t)⁻¹ * aM m n t ^ (-t) = 1 at this
  rwa [zpow_neg, mul_inv_eq_one] at this
end

/-- Von Dyck's theorem for `G`. -/
def hom {H : Type*} [Group H] {n : ℕ} {t : ℤ} (x y : H) (hy : y ^ n = 1)
    (h : y * x * y⁻¹ = x ^ t) : G n t →* H :=
  PresentedGroup.toGroup (f := ![x, y]) (by
    rintro r (rfl | rfl)
    · simp [hy]
    · simp [h])

/-- Von Dyck's theorem for the group with the third relator. -/
def homM {H : Type*} [Group H] {m n : ℕ} {t : ℤ} (x y : H) (hx : x ^ m = 1) (hy : y ^ n = 1)
    (h : y * x * y⁻¹ = x ^ t) : GM m n t →* H :=
  PresentedGroup.toGroup (f := ![x, y]) (by
    rintro r (rfl | rfl | rfl)
    · simp [hx]
    · simp [hy]
    · simp [h])

/-! ### Step 1 -/

section
variable {H : Type*} [Group H] {x y : H} {t : ℤ}

/-- `b a ^ k b⁻¹ = a ^ (t k)`. -/
lemma conj_zpow' (h : y * x * y⁻¹ = x ^ t) (k : ℤ) : y * x ^ k * y⁻¹ = x ^ (t * k) := by
  rw [← conj_zpow, h, ← zpow_mul]

/-- Applied `j` times: `b ^ j a b ^ (-j) = a ^ (t ^ j)`. -/
lemma conj_iterate (h : y * x * y⁻¹ = x ^ t) (j : ℕ) : y ^ j * x * (y ^ j)⁻¹ = x ^ (t ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc y ^ (j + 1) * x * (y ^ (j + 1))⁻¹ = y * (y ^ j * x * (y ^ j)⁻¹) * y⁻¹ := by
          rw [pow_succ']; group
      _ = _ := by rw [ih, conj_zpow' h, ← pow_succ']

/-- With `b ^ n = e` this gives `a ^ (t ^ n - 1) = e`. -/
lemma power_one (h : y * x * y⁻¹ = x ^ t) {n : ℕ} (hy : y ^ n = 1) : x ^ (t ^ n - 1) = 1 := by
  have := conj_iterate h n
  rw [hy, one_mul, inv_one, mul_one] at this
  rw [zpow_sub_one, ← this, mul_inv_cancel]
end

/-- Step 1. `a ^ m = e` in `G` for `m = |t ^ n - 1|`. -/
lemma step_one (n : ℕ) (t : ℤ) : a n t ^ (t ^ n - 1).natAbs = 1 := by
  have h := power_one (conj n t) (b_pow n t)
  rw [← zpow_natCast, Int.natCast_natAbs]
  rcases abs_choice (t ^ n - 1) with e | e <;> rw [e]
  · exact h
  · rw [zpow_neg, h, inv_one]

/-! ### Step 2: the relator `a ^ m` may be added -/

/-- Step 2. `G` is the group with the additional relator `a ^ m`. -/
def add (n : ℕ) (t : ℤ) : G n t ≃* GM (t ^ n - 1).natAbs n t :=
  MonoidHom.toMulEquiv (hom (aM _ n t) (bM _ n t) (bM_pow _ n t) (conjM _ n t))
    (homM (a n t) (b n t) (step_one n t) (b_pow n t) (conj n t))
    (PresentedGroup.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
    (PresentedGroup.ext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

section
variable {d n : ℕ} {t : ℤ}

/-- The permutation `(u, v) ↦ (u + 1, v)` of `ℤ/d × ℤ/n`. -/
def α : Equiv.Perm (ZMod d × ZMod n) := (Equiv.addRight 1).prodCongr (Equiv.refl _)

/-- The permutation `(u, v) ↦ (s u, v + 1)` of `ℤ/d × ℤ/n`, for a unit `s`. -/
def β (s : (ZMod d)ˣ) : Equiv.Perm (ZMod d × ZMod n) :=
  (Units.mulLeft s).prodCongr (Equiv.addRight 1)

lemma α_pow (k : ℕ) (q : ZMod d × ZMod n) : (α ^ k) q = (q.1 + k, q.2) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [α, add_assoc]

lemma α_zpow (k : ℤ) (q : ZMod d × ZMod n) : (α ^ k) q = (q.1 + k, q.2) := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, α_pow]; simp
  · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, α_pow]; simp

lemma β_pow (s : (ZMod d)ˣ) (k : ℕ) (q : ZMod d × ZMod n) :
    (β s ^ k) q = ((s ^ k : (ZMod d)ˣ) * q.1, q.2 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [β, pow_succ', mul_assoc, add_assoc]

/-- The cited theorem grp.free.metacyclic-presentation, part 1: for `m, n ≥ 1` and
`d = gcd(m, t ^ n - 1)` the group `⟨a, b | a ^ m, b ^ n, b a b⁻¹ a ^ (-t)⟩` has `n d` elements, and `a` has
the order `d`. The elements are `a ^ u b ^ v`, and the model consists of two permutations of
`ℤ/d × ℤ/n`. -/
theorem metacyclic_aux [NeZero d] [NeZero n] {m : ℕ} (hd : d = Int.gcd m (t ^ n - 1)) :
    Nat.card (GM m n t) = n * d ∧ orderOf (aM m n t) = d := by
  have hn : n ≠ 0 := NeZero.ne n
  have dm : d ∣ m := by
    have := Int.gcd_dvd_left (a := (m : ℤ)) (b := t ^ n - 1); rw [← hd] at this; exact_mod_cast this
  have dt : (d : ℤ) ∣ t ^ n - 1 := hd ▸ Int.gcd_dvd_right ..
  -- the relators give `a ^ d = e`
  have ad : aM m n t ^ d = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hd]
    exact Int.natCast_dvd_natCast.1 (Int.dvd_coe_gcd
      (by exact_mod_cast orderOf_dvd_of_pow_eq_one (aM_pow m n t))
      (orderOf_dvd_iff_zpow_eq_one.2 (power_one (conjM m n t) (bM_pow m n t))))
  -- the model
  have tn : (t : ZMod d) ^ n = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (t ^ n - 1) d).2 dt
    push_cast at this; exact sub_eq_zero.1 this
  let s : (ZMod d)ˣ := Units.ofPowEqOne (t : ZMod d) n tn hn
  have hs : (s : ZMod d) = t := rfl
  have sn : s ^ n = 1 := Units.pow_ofPowEqOne tn hn
  let f : GM m n t →* Equiv.Perm (ZMod d × ZMod n) := homM α (β s)
    (by
      ext1 q
      rw [α_pow, (ZMod.natCast_eq_zero_iff m d).2 dm]; simp)
    (by ext1 q; rw [β_pow, sn]; simp)
    (by
      rw [mul_inv_eq_iff_eq_mul]
      ext1 q
      obtain ⟨u, v⟩ := q
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, α_zpow]
      simp [α, β, hs, mul_add])
  have fa : f (aM m n t) = α := PresentedGroup.toGroup.of _
  have fb : f (bM m n t) = β s := PresentedGroup.toGroup.of _
  -- the elements `a ^ u b ^ v`
  let e : ZMod d × ZMod n → GM m n t := fun q => aM m n t ^ q.1.val * bM m n t ^ q.2.val
  have fe (q) : f (e q) (0, 0) = q := by
    simp only [e]
    rw [map_mul, map_pow, map_pow, fa, fb, Equiv.Perm.mul_apply, β_pow, α_pow]
    simp
  have inj : Function.Injective e := fun q r h => by rw [← fe q, h, fe]
  have e_nat (i j : ℕ) : aM m n t ^ i * bM m n t ^ j = e (i, j) := by
    simp only [e, ZMod.val_natCast]
    rw [← pow_eq_pow_mod i ad, ← pow_eq_pow_mod j (bM_pow m n t)]
  have sur : Function.Surjective e := by
    -- the products `a ^ u b ^ v` are closed under multiplication by `a` and `b` on the left
    have la (i j : ℕ) : aM m n t * (aM m n t ^ i * bM m n t ^ j) ∈ Set.range e :=
      ⟨_, by rw [← mul_assoc, ← pow_succ']; exact (e_nat (i + 1) j).symm⟩
    have lb (i j : ℕ) : bM m n t * (aM m n t ^ i * bM m n t ^ j) ∈ Set.range e := by
      have c := conj_zpow' (conjM m n t) i
      rw [zpow_natCast, mul_inv_eq_iff_eq_mul] at c
      obtain ⟨k, hk⟩ : ∃ k : ℕ, aM m n t ^ (t * i) = aM m n t ^ k := by
        refine ⟨((t * i) % d).toNat, ?_⟩
        have p : 0 ≤ (t * i) % (d : ℤ) := Int.emod_nonneg _ (by exact_mod_cast NeZero.ne d)
        rw [← zpow_natCast, Int.toNat_of_nonneg p]
        nth_rw 1 [← Int.emod_add_mul_ediv (t * i) d]
        rw [zpow_add, zpow_mul, zpow_natCast, ad, one_zpow, mul_one]
      refine ⟨((k : ZMod d), ((j + 1 : ℕ) : ZMod n)), ?_⟩
      rw [← mul_assoc, c, hk, mul_assoc, ← pow_succ']
      exact (e_nat k (j + 1)).symm
    have fin : (Set.range e).Finite := Set.finite_range e
    have key : ∀ g : GM m n t, ∀ y ∈ Set.range e, g * y ∈ Set.range e := by
      intro g
      have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := relsM m n t))) :=
        PresentedGroup.closure_range_of _ ▸ Subgroup.mem_top g
      induction hg using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rintro _ ⟨q, rfl⟩
        revert i
        exact Fin.forall_fin_two.2 ⟨la _ _, lb _ _⟩
      | one => intro y hy; simpa using hy
      | mul x y _ _ hx hy => intro z hz; rw [mul_assoc]; exact hx _ (hy _ hz)
      | inv x _ hx =>
        intro y hy
        have b := (fin.injOn_iff_bijOn_of_mapsTo (f := fun y => x * y) hx).1
          (mul_right_injective x).injOn
        obtain ⟨z, hz, rfl⟩ := b.surjOn hy
        simpa using hz
    intro g
    have := key g 1 ⟨(0, 0), by simp [e]⟩
    rwa [mul_one] at this
  constructor
  · rw [← Nat.card_congr (Equiv.ofBijective e ⟨inj, sur⟩)]
    simp [mul_comm]
  · refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ad) ?_
    have h := congrArg f (pow_orderOf_eq_one (aM m n t))
    rw [map_pow, fa, map_one] at h
    have := congrArg Prod.fst (DFunLike.congr_fun h ((0 : ZMod d), (0 : ZMod n)))
    rw [α_pow] at this
    exact (ZMod.natCast_eq_zero_iff _ d).1 (by simpa using this)
end

/-- See `metacyclic_aux`. -/
theorem metacyclic {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t : ℤ) :
    Nat.card (GM m n t) = n * Int.gcd m (t ^ n - 1) ∧
      orderOf (aM m n t) = Int.gcd m (t ^ n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (Int.gcd m (t ^ n - 1)) := ⟨by
    rw [Ne, Int.gcd_eq_zero_iff]; rintro ⟨h, -⟩; omega⟩
  exact metacyclic_aux rfl

/-- Steps 1 and 2: `a` has the order `|t ^ n - 1|`, and `G` has `n |t ^ n - 1|` elements. -/
theorem finite_case {n : ℕ} (hn : 1 ≤ n) {t : ℤ} (ht : t ^ n ≠ 1) :
    orderOf (a n t) = (t ^ n - 1).natAbs ∧ Nat.card (G n t) = n * (t ^ n - 1).natAbs := by
  have hm : 1 ≤ (t ^ n - 1).natAbs := Int.natAbs_pos.2 (sub_ne_zero.2 ht)
  have g : Int.gcd (t ^ n - 1).natAbs (t ^ n - 1) = (t ^ n - 1).natAbs := by
    rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_self]
  obtain ⟨c, o⟩ := metacyclic hm hn t
  rw [g] at c o
  refine ⟨?_, by rw [Nat.card_congr (add n t).toEquiv, c]⟩
  have e : add n t (a n t) = aM _ n t := rfl
  have h := (add n t).orderOf_eq (a n t)
  rw [e, o] at h
  exact h.symm

/-! ### Step 3 -/

/-- The map `x ↦ x + 1` of `ℤ`. -/
def shift : Equiv.Perm ℤ := Equiv.addRight 1

lemma shift_pow (k : ℕ) (x : ℤ) : (shift ^ k) x = x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [shift, add_assoc]

lemma shift_zpow (k : ℤ) (x : ℤ) : (shift ^ k) x = x + k := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, shift_pow]
  · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_eq_iff_eq, shift_pow]; ring

/-- Step 3. If `t ^ n = 1`, then `t = 1`, or `t = -1` and `n` is even; the maps `x ↦ x + 1` and
`x ↦ t x` are bijections of `ℤ` that obey the relations, and `a` has infinite order. -/
theorem infinite_case {n : ℕ} (hn : 1 ≤ n) {t : ℤ} (ht : t ^ n = 1) :
    (t = 1 ∨ t = -1 ∧ Even n) ∧
    (∃ β : Equiv.Perm ℤ, (∀ x, β x = t * x) ∧ β ^ n = 1 ∧ β * shift * β⁻¹ = shift ^ t) ∧
    ¬ IsOfFinOrder (a n t) := by
  have cases : t = 1 ∨ t = -1 ∧ Even n := by
    rcases Int.isUnit_iff.1 (IsUnit.of_pow_eq_one ht (by omega)) with h | h
    · exact .inl h
    · refine .inr ⟨h, ?_⟩
      by_contra c
      rw [h, (Nat.not_even_iff_odd.1 c).neg_one_pow] at ht
      norm_num at ht
  have tt : t * t = 1 := by rcases cases with h | ⟨h, -⟩ <;> rw [h] <;> norm_num
  let β : Equiv.Perm ℤ := ⟨fun x => t * x, fun x => t * x,
    fun x => by simp only []; rw [← mul_assoc, tt, one_mul],
    fun x => by simp only []; rw [← mul_assoc, tt, one_mul]⟩
  have hβ (x : ℤ) : β x = t * x := rfl
  have pow (k : ℕ) (x : ℤ) : (β ^ k) x = t ^ k * x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hβ, pow_succ', mul_assoc]
  have bn : β ^ n = 1 := by ext x; rw [pow, ht, one_mul]; rfl
  have rel : β * shift * β⁻¹ = shift ^ t := by
    rw [mul_inv_eq_iff_eq_mul]
    ext x
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shift_zpow, hβ, hβ]
    simp [shift, mul_add]
  refine ⟨cases, ⟨β, hβ, bn, rel⟩, fun fin => ?_⟩
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 fin
  have e := congrArg (hom shift β bn rel) e
  have fa : hom shift β bn rel (a n t) = shift := PresentedGroup.toGroup.of _
  rw [map_pow, fa, map_one] at e
  have := DFunLike.congr_fun e 0
  rw [shift_pow, Equiv.Perm.one_apply] at this
  omega

/-- grp.obey.no-order-given.proof. For `n ≥ 1`, an integer `t` and `G = ⟨a, b | b ^ n, b a b⁻¹ a ^ (-t)⟩`:
if `t ^ n ≠ 1`, then `a` has the order `|t ^ n - 1|`, and `G` has `n |t ^ n - 1|` elements; for
`n = 2`, `t = 2` these are `6`, and for `n = 3`, `t = 10` they are `2997`. If `t ^ n = 1`, then `a` has
infinite order, and the maps `x ↦ x + 1` and `x ↦ t x` of `ℤ` obey the two relations. -/
theorem no_order_given :
    (∀ (n : ℕ) (t : ℤ), 1 ≤ n → t ^ n ≠ 1 →
      orderOf (a n t) = (t ^ n - 1).natAbs ∧ Nat.card (G n t) = n * (t ^ n - 1).natAbs) ∧
    Nat.card (G 2 2) = 6 ∧ Nat.card (G 3 10) = 2997 ∧
    (∀ (n : ℕ) (t : ℤ), 1 ≤ n → t ^ n = 1 →
      ¬ IsOfFinOrder (a n t) ∧
      ∃ α β : Equiv.Perm ℤ, (∀ x, α x = x + 1) ∧ (∀ x, β x = t * x) ∧
        β ^ n = 1 ∧ β * α * β⁻¹ * α ^ (-t) = 1) := by
  refine ⟨fun n t hn ht => finite_case hn ht, ?_, ?_, fun n t hn ht => ?_⟩
  · rw [(finite_case (by norm_num) (by norm_num)).2]; norm_num
  · rw [(finite_case (by norm_num) (by norm_num)).2]; norm_num
  · obtain ⟨-, ⟨β, h1, h2, h3⟩, h⟩ := infinite_case hn ht
    exact ⟨h, shift, β, fun x => rfl, h1, h2, by rw [h3, zpow_neg, mul_inv_cancel]⟩

end Arche.Lessons.Next.N2Obey.NoOrderGiven
