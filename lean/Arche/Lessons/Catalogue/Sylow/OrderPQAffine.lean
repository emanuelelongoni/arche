import Arche.Lessons.Catalogue.Sylow.OrderPQPresentation

/-! The theorem on the presented groups of order `p * q` again, by mapping every group in it onto
the group of affine maps `x ↦ c * x + d` of the residues modulo `q` with `c ^ p = 1`. -/

namespace Arche.Lessons.Catalogue.Sylow.OrderPQAffine

open Subgroup OrderPQPresentation

universe u

variable {p q : ℕ}

/-! ### Proof B: everything is the group of affine maps -/

/-- The map `x ↦ x + 1`. -/
def alpha (q : ℕ) : Equiv.Perm (ZMod q) := Equiv.addRight 1

/-- The map `x ↦ u * x`. -/
def beta (q : ℕ) [Fact q.Prime] (u : ZMod q) (hu : u ≠ 0) : Equiv.Perm (ZMod q) :=
  Equiv.mulLeft₀ u hu

/-- The group `Aff_p(q)` of the maps `x ↦ c * x + d` with `c ^ p = 1`. -/
def Aff (p q : ℕ) [NeZero p] : Subgroup (Equiv.Perm (ZMod q)) where
  carrier := {f | ∃ c d : ZMod q, c ^ p = 1 ∧ ∀ x, f x = c * x + d}
  one_mem' := ⟨1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro f g ⟨c, d, hc, hf⟩ ⟨c', d', hc', hg⟩
    refine ⟨c * c', c * d' + d, by rw [mul_pow, hc, hc', one_mul], fun x => ?_⟩
    rw [Equiv.Perm.mul_apply, hg, hf]
    ring
  inv_mem' := by
    rintro f ⟨c, d, hc, hf⟩
    have hp : c ^ (p - 1) * c = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (NeZero.one_le), hc]
    refine ⟨c ^ (p - 1), -(c ^ (p - 1) * d), by rw [← pow_mul, mul_comm, pow_mul, hc, one_pow],
      fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hf]
    linear_combination (d - x) * hp

theorem affine_formula [Fact q.Prime] {u : ZMod q} (hu : u ≠ 0) (i j : ℕ) (x : ZMod q) :
    (alpha q ^ i * beta q u hu ^ j) x = u ^ j * x + i := by
  have h1 (n : ℕ) (y : ZMod q) : (alpha q ^ n) y = y + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [alpha, add_assoc]
  have h2 (n : ℕ) (y : ZMod q) : (beta q u hu ^ n) y = u ^ n * y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [beta, pow_succ', mul_assoc]
  rw [Equiv.Perm.mul_apply, h1, h2]

theorem alpha_pow (q : ℕ) [Fact q.Prime] : alpha q ^ q = 1 := by
  ext x : 1
  have := affine_formula (q := q) one_ne_zero q 0 x
  simpa using this

/-- A group whose elements are the `a ^ i * b ^ j`, with `a ^ q = 1` and `b ^ p = 1`, and a
homomorphism to the permutations of the residues sending `a` to `x ↦ x + 1` and `b` to `x ↦ u * x`,
is mapped isomorphically onto `Aff_p(q)`. -/
theorem onto_affine [NeZero p] [Fact q.Prime] {H : Type*} [Group H] {a b : H}
    (ha : a ^ q = 1) (hb : b ^ p = 1) (all : ∀ g : H, ∃ i j : ℕ, g = a ^ i * b ^ j)
    {u : ZMod q} (hu : u ≠ 0) (ou : orderOf u = p) (hp : p.Prime)
    (φ : H →* Equiv.Perm (ZMod q)) (h1 : φ a = alpha q) (h2 : φ b = beta q u hu) :
    ∃ e : H ≃* Aff p q, (e a : Equiv.Perm (ZMod q)) = alpha q ∧
      (e b : Equiv.Perm (ZMod q)) = beta q u hu := by
  have f (i j : ℕ) (x : ZMod q) : φ (a ^ i * b ^ j) x = u ^ j * x + i := by
    rw [map_mul, map_pow, map_pow, h1, h2, affine_formula]
  have inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    obtain ⟨i, j, rfl⟩ := all g
    have e0 := f i j 0
    have e1 := f i j 1
    rw [hg, Equiv.Perm.one_apply, mul_zero, zero_add] at e0
    rw [hg, Equiv.Perm.one_apply, ← e0, add_zero, mul_one] at e1
    have d1 : q ∣ i := (ZMod.natCast_eq_zero_iff i q).mp e0.symm
    have d2 : p ∣ j := ou ▸ orderOf_dvd_of_pow_eq_one e1.symm
    obtain ⟨m, rfl⟩ := d1
    obtain ⟨n, rfl⟩ := d2
    rw [pow_mul, pow_mul, ha, hb, one_pow, one_pow, one_mul]
  have ran : φ.range = Aff p q := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      obtain ⟨i, j, rfl⟩ := all g
      refine ⟨u ^ j, i, ?_, f i j⟩
      rw [← pow_mul, mul_comm, pow_mul, ← ou, pow_orderOf_eq_one, one_pow]
    · rintro s ⟨c, d, hc, hs⟩
      obtain ⟨j, _, rfl⟩ := root_is_power hp Fact.out ou hc
      refine ⟨a ^ d.val * b ^ j, ?_⟩
      ext x : 1
      rw [f, hs, ZMod.natCast_zmod_val]
  exact ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr ran), h1, h2⟩

/-- The homomorphism `φ_t` from `G_t` to the affine maps, for `t` of order `p`. -/
theorem phi [Fact q.Prime] {t : ℤ} (ht : orderOf (t : ZMod q) = p)
    (hu : (t : ZMod q) ≠ 0) :
    ∃ φ : Gt p q t →* Equiv.Perm (ZMod q), φ (ga p q t) = alpha q ∧
      φ (gb p q t) = beta q (t : ZMod q) hu := by
  apply von_dyck
  · exact alpha_pow q
  · ext x : 1
    have := affine_formula hu 0 p x
    rw [show (t : ZMod q) ^ p = 1 from ht ▸ pow_orderOf_eq_one _] at this
    simpa using this
  · obtain ⟨n, e, c⟩ := zpow_as_pow (Fact.out : q.Prime).pos (alpha_pow q) t
    rw [mul_inv_eq_iff_eq_mul, e]
    ext x : 1
    have := affine_formula hu n 1 x
    rw [pow_one, pow_one, c] at this
    rw [this]
    change (t : ZMod q) * (x + 1) = t * x + t
    ring

/-- The presented group with `t` of order `p` is the affine group. -/
theorem presented_affine (hp : p.Prime) (hq : q.Prime) [NeZero p] [Fact q.Prime] {t : ℤ}
    (ht : orderOf (t : ZMod q) = p) (hu : (t : ZMod q) ≠ 0) :
    ∃ e : Gt p q t ≃* Aff p q, (e (ga p q t) : Equiv.Perm (ZMod q)) = alpha q ∧
      (e (gb p q t) : Equiv.Perm (ZMod q)) = beta q (t : ZMod q) hu := by
  obtain ⟨φ, h1, h2⟩ := phi ht hu
  refine onto_affine (ga_pow t) (gb_pow t) (fun g => ?_) hu ht hp φ h1 h2
  obtain ⟨i, j, _, _, h⟩ := normal_form hp hq t g
  exact ⟨i, j, h⟩

/-- For `t` of order `p` the normal forms go to the `pq` different maps `x ↦ t ^ j * x + i`. -/
theorem distinct_by_affine (hp : p.Prime) (hq : q.Prime) {t : ℤ}
    (ht : orderOf (t : ZMod q) = p) : Function.Injective (nf p q (ga p q t) (gb p q t)) := by
  have : Fact q.Prime := ⟨hq⟩
  have hu := ne_zero_of_order hp hq ht
  obtain ⟨φ, h1, h2⟩ := phi ht hu
  apply nf_injective_of_hom φ
  rw [h1, h2]
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  have h (x : ZMod q) : (t : ZMod q) ^ (j : ℕ) * x + (i : ℕ) = (t : ZMod q) ^ (j' : ℕ) * x + (i' : ℕ) := by
    rw [← affine_formula hu, ← affine_formula hu]
    exact congrArg (fun s : Equiv.Perm (ZMod q) => s x) h
  have e0 := h 0
  rw [mul_zero, mul_zero, zero_add, zero_add] at e0
  have e1 := h 1
  rw [e0, add_left_inj, mul_one, mul_one] at e1
  have f1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp e0).eq_of_lt_of_lt i.2 i'.2
  have f2 := pow_injOn_Iio_orderOf (x := (t : ZMod q)) (by simp [ht]) (by simp [ht]) e1
  exact Prod.ext (Fin.ext f1) (Fin.ext f2)

/-- The model for `t` in the class of `1`: the product of the two cyclic groups. -/
theorem to_product {t : ℤ} (ht : t ≡ 1 [ZMOD q]) :
    ∃ f : Gt p q t →* Multiplicative (ZMod q × ZMod p),
      f (ga p q t) = Multiplicative.ofAdd (1, 0) ∧ f (gb p q t) = Multiplicative.ofAdd (0, 1) := by
  have hx : (Multiplicative.ofAdd ((1, 0) : ZMod q × ZMod p)) ^ q = 1 := by
    rw [← ofAdd_nsmul]; simp
  apply von_dyck hx
  · rw [← ofAdd_nsmul]; simp
  · rw [mul_comm, inv_mul_cancel_left, zpow_class hx ht, zpow_one]

theorem product_nf_injective : Function.Injective (nf p q
    (Multiplicative.ofAdd ((1, 0) : ZMod q × ZMod p)) (Multiplicative.ofAdd (0, 1))) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  rw [nf, nf, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add,
    ← ofAdd_add] at h
  have h := Multiplicative.ofAdd.injective h
  simp only [Prod.smul_mk, nsmul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
    Prod.mk.injEq] at h
  have e1 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h.1).eq_of_lt_of_lt i.2 i'.2
  have e2 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h.2).eq_of_lt_of_lt j.2 j'.2
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

theorem distinct_by_product {t : ℤ} (ht : t ≡ 1 [ZMOD q]) :
    Function.Injective (nf p q (ga p q t) (gb p q t)) := by
  obtain ⟨f, h1, h2⟩ := to_product (p := p) ht
  apply nf_injective_of_hom f
  rw [h1, h2]
  exact product_nf_injective

/-- `G_1` is the product of the two cyclic groups, in which `(1, 1)` has order `pq`. -/
theorem cyclic_by_product (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : IsCyclic (Gt p q 1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨f, h1, h2⟩ := to_product (p := p) (q := q) (Int.ModEq.refl 1)
  have c : Nat.card (Multiplicative (ZMod q × ZMod p)) = p * q := by
    change Nat.card (ZMod q × ZMod p) = p * q
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, mul_comm]
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨z, rfl⟩ := (product_nf_injective.bijective_of_nat_card_le
      (c.trans card_pairs.symm).le).2 y
    exact ⟨nf p q (ga p q 1) (gb p q 1) z, by simp [nf, h1, h2]⟩
  have := (order_le hp hq 1).1
  let e := MulEquiv.ofBijective f (surj.bijective_of_nat_card_le (c ▸ (order_le hp hq 1).2))
  have cyc : IsCyclic (Multiplicative (ZMod q × ZMod p)) := by
    apply isCyclic_of_orderOf_eq_card (Multiplicative.ofAdd (1, 1))
    rw [orderOf_ofAdd_eq_addOrderOf, Prod.addOrderOf, ZMod.addOrderOf_one, ZMod.addOrderOf_one, c,
      Nat.Coprime.lcm_eq_mul (OrderPQ.coprime hp hq hpq).symm, mul_comm]
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- A non-abelian group of order `pq` acts on the cosets `a ^ i P` as the group of affine maps. -/
theorem group_affine (hp : p.Prime) (hq : q.Prime) (hpq : p < q) [NeZero p] [Fact q.Prime]
    {G : Type*} [Group G] (hG : Nat.card G = p * q) {a b : G} (ha : orderOf a = q)
    (hb : orderOf b = p) {s : ℤ} (h : b * a * b⁻¹ = a ^ s) (os : orderOf (s : ZMod q) = p)
    (hu : (s : ZMod q) ≠ 0) :
    ∃ e : G ≃* Aff p q, (e a : Equiv.Perm (ZMod q)) = alpha q ∧
      (e b : Equiv.Perm (ZMod q)) = beta q (s : ZMod q) hu := by
  have := OrderPQ.finite_of_order hp hq hG
  have cP : Nat.card (zpowers b) = p := by rw [Nat.card_zpowers, hb]
  have cQ : Nat.card (zpowers a) = q := by rw [Nat.card_zpowers, ha]
  -- the label of a coset
  let c : ZMod q → G ⧸ zpowers b := fun i => ((a ^ i.val : G) : G ⧸ zpowers b)
  have c_int (n : ℤ) : c (n : ZMod q) = ((a ^ n : G) : G ⧸ zpowers b) := by
    change ((a ^ (n : ZMod q).val : G) : G ⧸ zpowers b) = _
    congr 1
    rw [← zpow_natCast]
    apply zpow_class (ha ▸ pow_orderOf_eq_one a)
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have c_inj : Function.Injective c := by
    intro i j e
    have m : (a ^ i.val)⁻¹ * a ^ j.val ∈ zpowers b ⊓ zpowers a :=
      ⟨QuotientGroup.eq.mp e, (zpowers a).mul_mem ((zpowers a).inv_mem (npow_mem_zpowers a _)) (npow_mem_zpowers a _)⟩
    rw [OrderPQ.meet hp hq hpq cP cQ, mem_bot, inv_mul_eq_one] at m
    exact ZMod.val_injective q (pow_injOn_Iio_orderOf (x := a)
      (by rw [ha]; exact ZMod.val_lt i) (by rw [ha]; exact ZMod.val_lt j) m)
  have c_bij : Function.Bijective c := by
    apply c_inj.bijective_of_nat_card_le
    have e := (zpowers b).card_mul_index
    rw [cP, hG] at e
    rw [← index_eq_card, Nat.eq_of_mul_eq_mul_left hp.pos e, Nat.card_zmod]
  let C := Equiv.ofBijective c c_bij
  let L : G →* Equiv.Perm (ZMod q) :=
    (C.symm.permCongrHom.toMonoidHom).comp (MulAction.toPermHom G (G ⧸ zpowers b))
  have hL (g : G) (x y : ZMod q) (e : g • c x = c y) : L g x = y := by
    change C.symm (g • C x) = y
    rw [Equiv.symm_apply_eq]
    exact e
  have rep (x : ZMod q) : ((x.val : ℤ) : ZMod q) = x := by simp
  have La : L a = alpha q := by
    ext x : 1
    apply hL
    have e : alpha q x = (((x.val : ℤ) + 1 : ℤ) : ZMod q) := by
      rw [Int.cast_add, rep, Int.cast_one]; rfl
    rw [e, c_int]
    nth_rewrite 1 [← rep x]
    rw [c_int]
    change ((a * a ^ (x.val : ℤ) : G) : G ⧸ zpowers b) = _
    rw [add_comm, zpow_add, zpow_one]
  have Lb : L b = beta q (s : ZMod q) hu := by
    ext x : 1
    apply hL
    have e : beta q (s : ZMod q) hu x = ((s * (x.val : ℤ) : ℤ) : ZMod q) := by
      rw [Int.cast_mul, rep]; rfl
    rw [e, c_int]
    nth_rewrite 1 [← rep x]
    rw [c_int]
    change ((b * a ^ (x.val : ℤ) : G) : G ⧸ zpowers b) = _
    have e := OrderPQ.conjugate_powers h (x.val : ℤ) 1
    rw [pow_one, pow_one, mul_inv_eq_iff_eq_mul] at e
    rw [e, mul_comm s]
    exact QuotientGroup.mk_mul_of_mem _ (mem_zpowers b)
  refine onto_affine (ha ▸ pow_orderOf_eq_one a) (hb ▸ pow_orderOf_eq_one b) (fun g => ?_)
    hu os hp L La Lb
  obtain ⟨z, rfl⟩ := (OrderPQ.normal_form hp hq hpq hG ha hb).2 g
  exact ⟨_, _, rfl⟩

/-- Proof B: every group in the theorem is the group of affine maps.
Atom: `grp.sylow.order-pq-presentation.proof-map-onto-the-affine-group`. -/
theorem by_affine_group (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : Presented.{u} p q := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  have ord (t : ℤ) (ht : t ^ p ≡ 1 [ZMOD q]) := order_of_injective hp hq t (by
    by_cases h : t ≡ 1 [ZMOD q]
    · exact distinct_by_product h
    · exact distinct_by_affine hp hq (orderOf_eq_prime (pow_class_iff.mp ht)
        (fun e => h (class_iff_one.mpr e))))
  have same_explicit (s t : ℤ) (hs : orderOf (s : ZMod q) = p) (ht : orderOf (t : ZMod q) = p)
      (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ p - 1) (h : s ≡ t ^ k [ZMOD q]) :
      ∃ e : Gt p q s ≃* Gt p q t, e (ga p q s) = ga p q t ∧ e (gb p q s) = gb p q t ^ k := by
    have us := ne_zero_of_order hp hq hs
    have ut := ne_zero_of_order hp hq ht
    obtain ⟨e, h1, h2⟩ := presented_affine hp hq hs us
    obtain ⟨e', h1', h2'⟩ := presented_affine hp hq ht ut
    refine ⟨e.trans e'.symm, ?_, ?_⟩
    · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
      exact Subtype.ext (h1.trans h1'.symm)
    · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq, map_pow]
      apply Subtype.ext
      rw [h2, SubgroupClass.coe_pow, h2']
      ext x : 1
      have e1 := affine_formula ut 0 k x
      rw [pow_zero, one_mul, Nat.cast_zero, add_zero] at e1
      rw [e1]
      have e2 : (s : ZMod q) = (t : ZMod q) ^ k := by
        rw [← Int.cast_pow, ZMod.intCast_eq_intCast_iff]; exact h
      simp [beta, e2]
  exact {
    class_only := fun s t h => le_antisymm (closure_le_of_class h) (closure_le_of_class h.symm)
    normal_form := normal_form hp hq
    order_le := order_le hp hq
    order := ord
    cyclic_one := cyclic_by_product hp hq hpq
    nonabelian := fun t ht h1 => nonabelian_of (ord t ht).2.2.1 h1
    same := fun s t hs ht => by
      obtain ⟨e, _⟩ := presented_affine hp hq hs (ne_zero_of_order hp hq hs)
      obtain ⟨e', _⟩ := presented_affine hp hq ht (ne_zero_of_order hp hq ht)
      exact ⟨e.trans e'.symm⟩
    exponent := exponent hp hq
    same_explicit := same_explicit
    complete := fun G _ hG hn => by
      obtain ⟨a, b, s, ha, hb, h⟩ := some_exponent hp hq hpq hG
      obtain ⟨os, d⟩ := order_of_exponent hp hq hpq hG hn ha hb h
      refine ⟨d, fun t ht => ?_⟩
      obtain ⟨l, _⟩ := group_affine hp hq hpq hG ha hb h os (ne_zero_of_order hp hq os)
      obtain ⟨e, _⟩ := presented_affine hp hq ht (ne_zero_of_order hp hq ht)
      exact ⟨l.trans e.symm⟩
    complete_explicit := fun G _ hG hn a b ha hb s h => by
      obtain ⟨os, _⟩ := order_of_exponent hp hq hpq hG hn ha hb h
      have us := ne_zero_of_order hp hq os
      obtain ⟨l, l1, l2⟩ := group_affine hp hq hpq hG ha hb h os us
      obtain ⟨e, h1, h2⟩ := presented_affine hp hq os us
      refine ⟨e.trans l.symm, ?_, ?_⟩
      · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
        exact Subtype.ext (h1.trans l1.symm)
      · rw [MulEquiv.trans_apply, MulEquiv.symm_apply_eq]
        exact Subtype.ext (h2.trans l2.symm) }

end Arche.Lessons.Catalogue.Sylow.OrderPQAffine
