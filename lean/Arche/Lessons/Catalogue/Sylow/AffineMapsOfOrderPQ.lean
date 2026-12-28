import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # The affine maps `x ↦ c x + d` on `ℤ/q` with `c ^ p = 1` -/

namespace Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ

open Subgroup

/-- The map `f_{c,d} : x ↦ c x + d` of `ℤ/q`, as a permutation. -/
def f {q : ℕ} (c : (ZMod q)ˣ) (d : ZMod q) : Equiv.Perm (ZMod q) where
  toFun x := c * x + d
  invFun x := (c⁻¹ : (ZMod q)ˣ) * (x - d)
  left_inv x := by simp
  right_inv x := by simp

@[simp] lemma f_apply {q : ℕ} (c : (ZMod q)ˣ) (d x : ZMod q) : f c d x = c * x + d := rfl

lemma f_mul {q : ℕ} (c c' : (ZMod q)ˣ) (d d' : ZMod q) :
    f c d * f c' d' = f (c * c') (c * d' + d) := by
  ext x
  simp only [Equiv.Perm.mul_apply, f_apply, Units.val_mul]
  ring

lemma f_one (q : ℕ) : f (1 : (ZMod q)ˣ) 0 = 1 := by ext x; simp

lemma f_inv {q : ℕ} (c : (ZMod q)ˣ) (d : ZMod q) :
    (f c d)⁻¹ = f c⁻¹ (-((c⁻¹ : (ZMod q)ˣ) * d)) := by
  rw [inv_eq_iff_mul_eq_one, f_mul, mul_inv_cancel, ← f_one]
  congr 1
  simp

/-- The pair `(c, d)` is determined by the map: `d = f 0` and `c = f 1 - f 0`. -/
lemma f_injective {q : ℕ} {c c' : (ZMod q)ˣ} {d d' : ZMod q} (h : f c d = f c' d') :
    c = c' ∧ d = d' := by
  have h0 := Equiv.congr_fun h 0
  have h1 := Equiv.congr_fun h 1
  simp only [f_apply, mul_zero, zero_add, mul_one] at h0 h1
  subst h0
  exact ⟨Units.ext (add_right_cancel h1), rfl⟩

/-- `Aff_p(q)`: the maps `f_{c,d}` with `c ^ p = 1`. -/
def Aff (p q : ℕ) : Subgroup (Equiv.Perm (ZMod q)) where
  carrier := {σ | ∃ c : (ZMod q)ˣ, c ^ p = 1 ∧ ∃ d : ZMod q, σ = f c d}
  one_mem' := ⟨1, one_pow p, 0, (f_one q).symm⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, d, rfl⟩ ⟨c', hc', d', rfl⟩
    exact ⟨c * c', by rw [mul_pow, hc, hc', one_mul], _, f_mul c c' d d'⟩
  inv_mem' := by
    rintro _ ⟨c, hc, d, rfl⟩
    exact ⟨c⁻¹, by rw [inv_pow, hc, inv_one], _, f_inv c d⟩

/-- The `p`-th roots of one modulo `q` are `p` in number, and each of them other than `1` has order
`p` and generates them all. -/
lemma roots {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (d : p ∣ q - 1) :
    Nat.card {c : (ZMod q)ˣ // c ^ p = 1} = p ∧
    ∀ u : (ZMod q)ˣ, u ^ p = 1 → u ≠ 1 → orderOf u = p ∧
      ∀ c : (ZMod q)ˣ, c ^ p = 1 → ∃ j : ℕ, u ^ j = c := by
  have := Fact.mk hp
  have := Fact.mk hq
  have : NeZero p := ⟨hp.ne_zero⟩
  let R : Subgroup (ZMod q)ˣ := rootsOfUnity p (ZMod q)
  have mem (c : (ZMod q)ˣ) : c ∈ R ↔ c ^ p = 1 := mem_rootsOfUnity p c
  have order (u : (ZMod q)ˣ) (hu : u ^ p = 1) (ne : u ≠ 1) : orderOf u = p :=
    orderOf_eq_prime hu ne
  have whole (u : (ZMod q)ˣ) (hu : u ^ p = 1) (ho : orderOf u = p) : zpowers u = R :=
    eq_of_le_of_card_ge (zpowers_le.mpr ((mem u).mpr hu)) (by
      rw [Nat.card_zpowers, ho]
      exact card_rootsOfUnity (ZMod q) p)
  have card : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod q)ˣ) p (card ▸ d)
  constructor
  · have : Nat.card R = p := by
      rw [← whole v (hv ▸ pow_orderOf_eq_one v) hv, Nat.card_zpowers, hv]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun c => (mem c).symm)).trans this
  · intro u hu ne
    refine ⟨order u hu ne, fun c hc => ?_⟩
    have : c ∈ zpowers u := by
      rw [whole u hu (order u hu ne)]
      exact (mem c).mpr hc
    exact (mem_powers_iff_mem_zpowers.mpr this)

lemma shift_pow {q : ℕ} (i : ℕ) : f (1 : (ZMod q)ˣ) 1 ^ i = f 1 i := by
  induction i with
  | zero => simp [f_one]
  | succ i ih =>
    rw [pow_succ, ih, f_mul]
    congr 1
    · simp
    · push_cast; simp [add_comm]

lemma scale_pow {q : ℕ} (u : (ZMod q)ˣ) (j : ℕ) : f u 0 ^ j = f (u ^ j) 0 := by
  induction j with
  | zero => simp [f_one]
  | succ j ih => rw [pow_succ, ih, f_mul, ← pow_succ]; simp

/-- Let `p < q` be primes with `p ∣ q - 1`. (1) The maps `f_{c,d}` with `c ^ p = 1` form a subgroup
of order `p q` of the permutations of `ℤ/q`, with the stated product. (2) For `u ≠ 1` with
`u ^ p = 1`, the maps `α = f_{1,1}` and `β = f_{u,0}` have orders `q` and `p`, `β α β⁻¹ = α ^ u` (for
every integer in the class `u`), `α ^ i β ^ j = f_{u ^ j, i}`, and `α`, `β` generate the group; and
there is such a `u`. (3) The group is not abelian.
Atom: `grp.sylow.affine-group-of-order-pq.proof-compose-and-count`. -/
theorem certificate {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (_hpq : p < q) (d : p ∣ q - 1) :
    ((∀ σ, σ ∈ Aff p q ↔ ∃ c : (ZMod q)ˣ, c ^ p = 1 ∧ ∃ d : ZMod q, σ = f c d) ∧
      Nat.card (Aff p q) = p * q ∧
      ∀ (c c' : (ZMod q)ˣ) (d d' : ZMod q), f c d * f c' d' = f (c * c') (c * d' + d)) ∧
    ((∃ u : (ZMod q)ˣ, u ^ p = 1 ∧ u ≠ 1) ∧
      ∀ u : (ZMod q)ˣ, u ^ p = 1 → u ≠ 1 →
        orderOf (f (1 : (ZMod q)ˣ) 1) = q ∧ orderOf (f u 0) = p ∧
        (∀ n : ℤ, (n : ZMod q) = u → f u 0 * f 1 1 * (f u 0)⁻¹ = f 1 1 ^ n) ∧
        (∀ i j : ℕ, f 1 1 ^ i * f u 0 ^ j = f (u ^ j) i) ∧
        closure {f 1 1, f u 0} = Aff p q) ∧
    ¬ ∀ σ ∈ Aff p q, ∀ τ ∈ Aff p q, σ * τ = τ * σ := by
  have := Fact.mk hp
  have := Fact.mk hq
  obtain ⟨cR, gen⟩ := roots hp hq d
  have ex : ∃ u : (ZMod q)ˣ, u ^ p = 1 ∧ u ≠ 1 := by
    by_contra h
    push Not at h
    have : Subsingleton {c : (ZMod q)ˣ // c ^ p = 1} :=
      ⟨fun a b => Subtype.ext ((h a a.2).trans (h b b.2).symm)⟩
    have le := Finite.card_le_one_iff_subsingleton (α := {c : (ZMod q)ˣ // c ^ p = 1}) |>.mpr this
    rw [cR] at le
    exact absurd hp.one_lt (by omega)
  have prod (u : (ZMod q)ˣ) (i j : ℕ) : f 1 1 ^ i * f u 0 ^ j = f (u ^ j) i := by
    rw [shift_pow, scale_pow, f_mul]
    simp
  have alpha : f (1 : (ZMod q)ˣ) 1 ∈ Aff p q := ⟨1, one_pow p, 1, rfl⟩
  have beta (u : (ZMod q)ˣ) (hu : u ^ p = 1) : f u 0 ∈ Aff p q := ⟨u, hu, 0, rfl⟩
  refine ⟨⟨fun _ => Iff.rfl, ?_, f_mul⟩, ⟨ex, fun u hu ne => ⟨?_, ?_, ?_, prod u, ?_⟩⟩, ?_⟩
  · -- the maps are counted by the pairs `(c, d)`
    let e : {c : (ZMod q)ˣ // c ^ p = 1} × ZMod q → Aff p q := fun x =>
      ⟨f x.1 x.2, x.1, x.1.2, x.2, rfl⟩
    have bij : Function.Bijective e := by
      constructor
      · rintro ⟨⟨c, hc⟩, d⟩ ⟨⟨c', hc'⟩, d'⟩ h
        obtain ⟨rfl, rfl⟩ := f_injective (congrArg Subtype.val h)
        rfl
      · rintro ⟨_, c, hc, d, rfl⟩
        exact ⟨⟨⟨c, hc⟩, d⟩, rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective e bij), Nat.card_prod, cR, Nat.card_zmod]
  · refine orderOf_eq_prime ?_ fun h => ?_
    · rw [shift_pow, ZMod.natCast_self, f_one]
    · rw [← f_one] at h
      exact one_ne_zero (f_injective h).2
  · refine orderOf_eq_prime ?_ fun h => ?_
    · rw [scale_pow, hu, f_one]
    · rw [← f_one] at h
      exact ne (f_injective h).1
  · intro n hn
    have conj : f u 0 * f 1 1 * (f u 0)⁻¹ = f 1 u := by
      rw [mul_inv_eq_iff_eq_mul, f_mul, f_mul]
      simp
    have power : ∀ n : ℤ, f (1 : (ZMod q)ˣ) 1 ^ n = f 1 n := by
      intro n
      obtain ⟨i, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [zpow_natCast, shift_pow, Int.cast_natCast]
      · rw [zpow_neg, zpow_natCast, shift_pow, f_inv]
        simp
    rw [conj, power, hn]
  · apply le_antisymm
    · rw [closure_le]
      rintro _ (rfl | rfl)
      · exact alpha
      · exact beta u hu
    · rintro _ ⟨c, hc, d, rfl⟩
      obtain ⟨j, rfl⟩ := (gen u hu ne).2 c hc
      have e := prod u d.val j
      rw [ZMod.natCast_zmod_val] at e
      rw [← e]
      exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)
  · intro comm
    obtain ⟨u, hu, ne⟩ := ex
    have h := comm _ alpha _ (beta u hu)
    rw [f_mul, f_mul] at h
    have := (f_injective h).2
    apply ne
    apply Units.ext
    simpa using this.symm

end Arche.Lessons.Catalogue.Sylow.AffineMapsOfOrderPQ
