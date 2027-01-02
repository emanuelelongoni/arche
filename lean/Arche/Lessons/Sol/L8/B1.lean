import Mathlib
import Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1.Seven

/-!
Witnesses of eight false claims about groups (zoo cluster).
-/

namespace Arche.Lessons.Sol.L8.B1

open Matrix
open scoped MatrixGroups

/-! ### Simple groups and inverses -/

open Arche.Lessons.Astra.ZooMatrixGroupsOverSmallFields1 in
/-- `grp.zoo.false-elements-of-simple-groups-are-conjugate-to-their-inverses.witness` -/
theorem elements_not_conjugate_to_inverses :
    (IsSimpleGroup (Seven.P 7) ∧ (∃ a b : Seven.P 7, a * b ≠ b * a) ∧
      orderOf (Seven.proj 7 (Seven.T 1)) = 7 ∧
      ¬ IsConj (Seven.proj 7 (Seven.T 1)) (Seven.proj 7 (Seven.T 1))⁻¹) ∧
    (¬ ∀ (G : Type) [Group G], IsSimpleGroup G → (∃ a b : G, a * b ≠ b * a) →
      ∀ x : G, IsConj x x⁻¹) ∧
    (∀ (F : Type) [Field F] (g : SL(2, F)),
      g.val * !![1, 1; 0, 1] = !![1, -1; 0, 1] * g.val →
        g.val 1 0 = 0 ∧ g.val 1 1 = -g.val 0 0 ∧ -(g.val 0 0) ^ 2 = 1) ∧
    (¬ ∃ α : ZMod 7, α ^ 2 = -1) ∧
    (Matrix.trace (-(!![1, -1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7))) = -2 ∧
      Matrix.trace (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 2 ∧
      (-2 : ZMod 7) ≠ 2) ∧
    (∀ p : ℕ, [Fact p.Prime] → p % 4 = 1 → (∃ α : ZMod p, α ^ 2 = -1) ∧
      ∃ g : SL(2, ZMod p), g.val * !![1, 1; 0, 1] = !![1, -1; 0, 1] * g.val) := by
  obtain ⟨-, -, hv, hu, -, -, -, h2, -, h5, h3, -, -, -, hs⟩ := Seven.seven
  have e4 : Seven.v 4 = Seven.proj 7 (Seven.T 1) := rfl
  have o7 : orderOf (Seven.v 4) = 7 := (hv 4).2
  have nc : ¬ IsConj (Seven.v 4) (Seven.v 4)⁻¹ := by
    intro h
    rw [← h5] at h
    obtain ⟨i, -, hi⟩ := hu (Seven.v 5)
    have a := hi 4 h
    have b := hi 5 (IsConj.refl _)
    exact absurd (a.trans b.symm) (by decide)
  have na : ∃ a b : Seven.P 7, a * b ≠ b * a := by
    by_contra hc
    push Not at hc
    obtain ⟨c, hc'⟩ := isConj_iff.mp h2
    rw [hc c, mul_inv_cancel_right] at hc'
    have : Seven.v 4 = 1 := by
      rw [pow_two] at hc'
      exact mul_left_cancel (a := Seven.v 4) (by rw [mul_one]; exact hc'.symm)
    rw [this, orderOf_one] at o7
    exact absurd o7 (by decide)
  refine ⟨⟨hs, na, e4 ▸ o7, e4 ▸ nc⟩, ?_, ?_, by decide, ⟨?_, ?_, by decide⟩, ?_⟩
  · intro h
    exact nc (h (Seven.P 7) hs na _)
  · intro F _ g h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    have c0 : g.val 1 0 = 0 := by exact h00
    have d0 : g.val 1 1 = -g.val 0 0 := by linear_combination h01
    have dt := g.det_coe
    rw [det_fin_two, c0, d0] at dt
    exact ⟨c0, d0, by linear_combination dt⟩
  · simp [Matrix.trace_fin_two]; decide
  · simp [Matrix.trace_fin_two]; decide
  · intro p _ hp
    obtain ⟨α, hα⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    have hα2 : α ^ 2 = -1 := by rw [hα]; ring
    refine ⟨⟨α, hα2⟩, ⟨!![α, 0; 0, -α], by rw [det_fin_two_of]; linear_combination -hα2⟩, ?_⟩
    change !![α, 0; 0, -α] * !![1, 1; 0, 1] = !![1, -1; 0, 1] * !![α, 0; 0, -α]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Index two -/

/-- `grp.zoo.false-even-order-group-has-index-two-subgroup.witness` -/
theorem a4_no_index_two :
    Nat.card (alternatingGroup (Fin 4)) = 12 ∧
    (∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6 ∧ H.index ≠ 2) ∧
    (∀ x : alternatingGroup (Fin 4),
      (∃ y, y * y = x) ↔ x = 1 ∨ (x ^ 3 = 1 ∧ x ≠ 1)) ∧
    (Finset.univ.filter fun x : alternatingGroup (Fin 4) => x ^ 3 = 1 ∧ x ≠ 1).card = 8 ∧
    Subgroup.closure {x : alternatingGroup (Fin 4) | ∃ y, y * y = x} = ⊤ ∧
    (∀ x : alternatingGroup (Fin 4), orderOf x = 2 →
      Nat.card (Subgroup.zpowers x) = 2 ∧ (Subgroup.zpowers x).index ≠ 2) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G), H.index = 2 →
      ∃ f : G →* Multiplicative (ZMod 2),
        Function.Surjective f ∧ f.ker = H ∧ ∀ x, f (x * x) = 1) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) →
      ∃ H : Subgroup G, H.index = 2) := by
  have card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have two : ∀ x : alternatingGroup (Fin 4),
      ∃ a b : alternatingGroup (Fin 4), x = (a * a) * (b * b) := by decide +kernel
  have cl : Subgroup.closure {x : alternatingGroup (Fin 4) | ∃ y, y * y = x} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, rfl⟩ := two x
    exact mul_mem (Subgroup.subset_closure ⟨a, rfl⟩) (Subgroup.subset_closure ⟨b, rfl⟩)
  have noidx : ∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2 := by
    intro H h
    have : H = ⊤ := by
      rw [eq_top_iff, ← cl, Subgroup.closure_le]
      rintro x ⟨y, rfl⟩
      exact Subgroup.mul_self_mem_of_index_two h y
    rw [this, Subgroup.index_top] at h
    exact absurd h (by decide)
  refine ⟨card, fun H => ⟨fun h => noidx H ?_, noidx H⟩, by decide +kernel, by decide +kernel,
    cl, fun x hx => ⟨(Nat.card_zpowers x).trans hx, noidx _⟩, ?_, ?_⟩
  · have := H.card_mul_index
    rw [h, card] at this
    omega
  · intro G _ H h
    classical
    have key : ∀ a b : G, a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) := fun a b =>
      Subgroup.mul_mem_iff_of_index_two h
    let f : G →* Multiplicative (ZMod 2) :=
      MonoidHom.mk' (fun x => if x ∈ H then 1 else Multiplicative.ofAdd 1) (by
        intro a b
        simp only [key a b]
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;> simp [ha, hb]
        decide)
    have fk : ∀ x, f x = 1 ↔ x ∈ H := by
      intro x
      change (if x ∈ H then _ else _) = _ ↔ _
      split <;> simp [*]
    refine ⟨f, ?_, ?_, fun x => (fk _).mpr (Subgroup.mul_self_mem_of_index_two h x)⟩
    · have : ∃ a, a ∉ H := by
        by_contra hc
        push Not at hc
        have : H = ⊤ := (Subgroup.eq_top_iff' H).mpr hc
        rw [this, Subgroup.index_top] at h
        exact absurd h (by decide)
      obtain ⟨a, ha⟩ := this
      intro y
      have hy : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
      rcases hy y with rfl | rfl
      · exact ⟨1, map_one f⟩
      · exact ⟨a, ite_eq_right ha⟩
    · ext x; exact fk x
  · intro h
    obtain ⟨H, hH⟩ := h (alternatingGroup (Fin 4)) (by rw [card]; decide)
    exact noidx H hH

/-! ### The rationals -/

lemma rat_fg_cyclic (H : Subgroup (Multiplicative ℚ)) (h : H.FG) : IsCyclic H := by
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff H).mp h
  obtain ⟨S, rfl⟩ := hfin.exists_finset_coe
  set N : ℕ := ∏ s ∈ S, (Multiplicative.toAdd s).den with hN
  have N0 : (N : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero, hN, Finset.prod_ne_zero_iff]
    exact fun s _ => Rat.den_nz _
  have le : H ≤ Subgroup.zpowers (Multiplicative.ofAdd (1 / (N : ℚ))) := by
    rw [← hS, Subgroup.closure_le]
    intro s hs
    obtain ⟨m, hm⟩ : (Multiplicative.toAdd s).den ∣ N := Finset.dvd_prod_of_mem _ hs
    refine Subgroup.mem_zpowers_iff.mpr ⟨(Multiplicative.toAdd s).num * m, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul]
    have m0 : (m : ℚ) ≠ 0 := by
      intro h0
      apply N0
      rw [hm, Nat.cast_mul, h0, mul_zero]
    have d0 : ((Multiplicative.toAdd s).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    conv_rhs => rw [← Rat.num_div_den (Multiplicative.toAdd s)]
    rw [hm]
    push_cast
    field_simp
  exact Subgroup.isCyclic_of_le le

lemma rat_not_cyclic : ¬ IsCyclic (Multiplicative ℚ) := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_generator
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
    (hg (Multiplicative.ofAdd (Multiplicative.toAdd g / 2)))
  have e := congrArg Multiplicative.toAdd hn
  rw [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at e
  have g0 : Multiplicative.toAdd g = 0 := by
    have : ((2 * n - 1 : ℤ) : ℚ) * Multiplicative.toAdd g = 0 := by
      push_cast; linear_combination 2 * e
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (Int.cast_eq_zero.mp h) (by omega)
    · exact h
  have g1 : g = 1 := Multiplicative.toAdd.injective g0
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Multiplicative.ofAdd 1))
  rw [g1, _root_.one_zpow] at hm
  exact one_ne_zero (congrArg Multiplicative.toAdd hm).symm

lemma rat_not_fg : ¬ Group.FG (Multiplicative ℚ) := by
  intro h
  have : IsCyclic (⊤ : Subgroup (Multiplicative ℚ)) := rat_fg_cyclic ⊤ ((Group.fg_iff_subgroup_fg ⊤).mp inferInstance)
  exact rat_not_cyclic (isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective)

/-- `grp.zoo.false-every-finitely-generated-subgroup-cyclic-means-cyclic.witness` -/
theorem rat_locally_cyclic_not_cyclic :
    (∀ H : Subgroup (Multiplicative ℚ), H.FG → IsCyclic H) ∧
    ¬ IsCyclic (Multiplicative ℚ) ∧ ¬ Group.FG (Multiplicative ℚ) ∧
    AddSubgroup.closure ({3 / 4, 5 / 6, 7 / 10} : Set ℚ) = AddSubgroup.zmultiples (1 / 60) ∧
    ¬ (∀ (G : Type) [Group G], (∀ H : Subgroup G, H.FG → IsCyclic H) → IsCyclic G) := by
  refine ⟨rat_fg_cyclic, rat_not_cyclic, rat_not_fg, ?_,
    fun h => rat_not_cyclic (h _ rat_fg_cyclic)⟩
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro x (rfl | rfl | rfl)
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨45, by norm_num⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨50, by norm_num⟩
    · exact AddSubgroup.mem_zmultiples_iff.mpr ⟨42, by norm_num⟩
  · rw [AddSubgroup.zmultiples_le]
    have e : (1 / 60 : ℚ) = (17 : ℤ) • (5 / 6 : ℚ) - (17 : ℤ) • (3 / 4 : ℚ)
        - (2 : ℤ) • (7 / 10 : ℚ) := by norm_num
    rw [e]
    refine sub_mem (sub_mem (zsmul_mem ?_ _) (zsmul_mem ?_ _)) (zsmul_mem ?_ _) <;>
      exact AddSubgroup.subset_closure (by simp)

/-! ### Prüfer groups, maximal and minimal subgroups -/

/-- The Prüfer group `ℤ(p^∞)`: the `p`-primary part of `ℚ/ℤ`, written multiplicatively. -/
abbrev Pruefer (p : ℕ) [Fact p.Prime] :=
  CommGroup.primaryComponent (Multiplicative (AddCircle (1 : ℚ))) p

/-- The class of the rational `r` in `ℚ/ℤ`, written multiplicatively. -/
def cl (r : ℚ) : Multiplicative (AddCircle (1 : ℚ)) := Multiplicative.ofAdd (r : AddCircle (1 : ℚ))

lemma cl_pow (r : ℚ) (n : ℕ) : cl r ^ n = cl (n * r) := by
  unfold cl
  rw [← ofAdd_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]

lemma cl_surj (x : Multiplicative (AddCircle (1 : ℚ))) : ∃ r, cl r = x := by
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd x)
  exact ⟨r, Multiplicative.toAdd.injective hr⟩

lemma cl_eq_one (r : ℚ) : cl r = 1 ↔ ∃ m : ℤ, (m : ℚ) = r := by
  unfold cl
  rw [ofAdd_eq_one, AddCircle.coe_eq_zero_iff]
  simp

lemma orderOf_cl (p n : ℕ) [Fact p.Prime] : orderOf (cl (1 / (p ^ n : ℕ))) = p ^ n := by
  have hp : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos _
  unfold cl
  rw [orderOf_ofAdd_eq_addOrderOf]
  exact AddCircle.addOrderOf_period_div hp

lemma mem_pruefer (p : ℕ) [Fact p.Prime] (x : Multiplicative (AddCircle (1 : ℚ))) (n : ℕ)
    (h : x ^ p ^ n = 1) : x ∈ Pruefer p := by
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one h)
  exact (CommGroup.mem_primaryComponent_iff_orderOf).mpr ⟨k, hk⟩

/-- A generator of the subgroup `L_n`. -/
def gen (p n : ℕ) [Fact p.Prime] : Pruefer p :=
  ⟨cl (1 / (p ^ n : ℕ)), mem_pruefer p _ n (by
    have := pow_orderOf_eq_one (cl (1 / (p ^ n : ℕ)))
    rwa [orderOf_cl] at this)⟩

lemma orderOf_gen (p n : ℕ) [Fact p.Prime] : orderOf (gen p n) = p ^ n := by
  rw [← Subgroup.orderOf_coe]
  exact orderOf_cl p n

lemma pruefer_order (p : ℕ) [Fact p.Prime] (x : Pruefer p) : ∃ n, orderOf x = p ^ n := by
  obtain ⟨n, hn⟩ := (CommGroup.mem_primaryComponent_iff_orderOf).mp x.2
  exact ⟨n, by rw [← Subgroup.orderOf_coe]; exact hn⟩

instance (p : ℕ) [Fact p.Prime] : Nontrivial (Pruefer p) := by
  refine ⟨gen p 1, 1, fun h => ?_⟩
  have := orderOf_gen p 1
  rw [h, orderOf_one, pow_one] at this
  exact (Fact.out : p.Prime).ne_one this.symm

lemma pruefer_divisible (p : ℕ) [Fact p.Prime] (q : ℕ) (hq : q.Prime) (x : Pruefer p) :
    ∃ y : Pruefer p, y ^ q = x := by
  obtain ⟨n, hn⟩ := pruefer_order p x
  by_cases h : q = p
  · subst h
    obtain ⟨r, hr⟩ := cl_surj x.1
    have e : cl (r / q) ^ q = x.1 := by
      rw [cl_pow, ← hr]
      congr 1
      have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
      field_simp
    have m : cl (r / q) ∈ Pruefer q := by
      refine mem_pruefer q _ (n + 1) ?_
      rw [pow_succ', pow_mul, e, ← hn, ← Subgroup.orderOf_coe, pow_orderOf_eq_one]
    exact ⟨⟨_, m⟩, Subtype.ext e⟩
  · have c : q.Coprime (orderOf x) := by
      rw [hn]
      exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hq Fact.out).mpr h)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime c
    exact ⟨x ^ m, by rw [← pow_mul, mul_comm, pow_mul]; exact hm⟩

lemma rat_divisible (q : ℕ) (hq : q.Prime) (x : Multiplicative ℚ) : ∃ y, y ^ q = x := by
  refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd x / q), ?_⟩
  apply Multiplicative.toAdd.injective
  have : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
  field_simp

lemma no_coatom_of_divisible {A : Type*} [CommGroup A]
    (hd : ∀ q : ℕ, q.Prime → ∀ x : A, ∃ y, y ^ q = x) (H : Subgroup A) : ¬ IsCoatom H := by
  intro h
  have nt : Nontrivial (A ⧸ H) := by
    obtain ⟨x, hx⟩ : ∃ x, x ∉ H := by
      by_contra hc
      push Not at hc
      exact h.1 ((Subgroup.eq_top_iff' H).mpr hc)
    exact ⟨(x : A ⧸ H), 1, fun e => hx ((QuotientGroup.eq_one_iff x).mp e)⟩
  have simple : IsSimpleGroup (A ⧸ H) := by
    refine { eq_bot_or_eq_top_of_normal := fun K _ => ?_ }
    have le : H ≤ K.comap (QuotientGroup.mk' H) := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem K
    have s := QuotientGroup.mk'_surjective H
    rcases le.lt_or_eq with lt | eq
    · right
      apply Subgroup.comap_injective s
      rw [h.2 _ lt, Subgroup.comap_top]
    · left
      apply Subgroup.comap_injective s
      rw [← eq, MonoidHom.comap_bot, QuotientGroup.ker_mk']
  have pr : (Nat.card (A ⧸ H)).Prime := IsSimpleGroup.prime_card
  apply h.1
  rw [Subgroup.eq_top_iff']
  intro x
  obtain ⟨y, hy⟩ := hd _ pr x
  apply (QuotientGroup.eq_one_iff x).mp
  rw [← hy, QuotientGroup.mk_pow]
  exact pow_card_eq_one'

/-- `grp.zoo.false-every-nontrivial-group-has-a-maximal-subgroup.witness` -/
theorem no_maximal_subgroup :
    (Nontrivial (Multiplicative ℚ) ∧ ∀ H : Subgroup (Multiplicative ℚ), ¬ IsCoatom H) ∧
    (∀ p : ℕ, [Fact p.Prime] → Nontrivial (Pruefer p) ∧ ∀ H : Subgroup (Pruefer p), ¬ IsCoatom H) ∧
    (let c : ℕ → AddSubgroup ℚ := fun n => AddSubgroup.zmultiples (1 / (n.factorial : ℚ));
      Monotone c ∧ (∀ n, c n ≠ ⊤) ∧ ∀ x : ℚ, ∃ n, x ∈ c n) ∧
    (∀ p : ℕ, [Fact p.Prime] →
      let L : ℕ → Subgroup (Pruefer p) := fun n => (powMonoidHom (p ^ n)).ker;
      Monotone L ∧ (∀ n, L n ≠ ⊤) ∧ ∀ x : Pruefer p, ∃ n, x ∈ L n) ∧
    ¬ (∀ (G : Type) [Group G], Nontrivial G → ∃ H : Subgroup G, IsCoatom H) := by
  have q : ∀ H : Subgroup (Multiplicative ℚ), ¬ IsCoatom H :=
    no_coatom_of_divisible rat_divisible
  have nq : Nontrivial (Multiplicative ℚ) := inferInstance
  refine ⟨⟨nq, q⟩, fun p _ => ⟨inferInstance, no_coatom_of_divisible (pruefer_divisible p)⟩,
    ?_, ?_, ?_⟩
  · intro c
    have f0 : ∀ n : ℕ, (n.factorial : ℚ) ≠ 0 := fun n =>
      Nat.cast_ne_zero.mpr n.factorial_ne_zero
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hab
      change AddSubgroup.zmultiples _ ≤ AddSubgroup.zmultiples _
      rw [AddSubgroup.zmultiples_le]
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m, ?_⟩
      have : (m : ℚ) ≠ 0 := by
        intro h0
        apply f0 b
        rw [hm, Nat.cast_mul, h0, mul_zero]
      have := f0 a
      rw [hm, zsmul_eq_mul]
      push_cast
      field_simp
    · intro n h
      have m : (1 / (2 * n.factorial) : ℚ) ∈ c n := by rw [h]; trivial
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp m
      rw [zsmul_eq_mul] at hk
      have := f0 n
      field_simp at hk
      have : (2 * k : ℤ) = 1 := by
        have h' : ((2 * k : ℤ) : ℚ) = 1 := by push_cast; linear_combination hk
        exact_mod_cast h'
      omega
    · intro x
      refine ⟨x.den, AddSubgroup.mem_zmultiples_iff.mpr ?_⟩
      obtain ⟨m, hm⟩ := Nat.dvd_factorial x.pos (le_refl x.den)
      refine ⟨x.num * m, ?_⟩
      have : (m : ℚ) ≠ 0 := by
        intro h0
        apply f0 x.den
        rw [hm, Nat.cast_mul, h0, mul_zero]
      have d0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
      rw [zsmul_eq_mul, hm]
      conv_rhs => rw [← Rat.num_div_den x]
      push_cast
      field_simp
  · intro p _ L
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab x hx
      change x ^ p ^ a = 1 at hx
      change x ^ p ^ b = 1
      obtain ⟨m, hm⟩ := pow_dvd_pow p hab
      rw [hm, pow_mul, hx, one_pow]
    · intro n h
      have m : gen p (n + 1) ∈ L n := by rw [h]; trivial
      change gen p (n + 1) ^ p ^ n = 1 at m
      have d := orderOf_dvd_of_pow_eq_one m
      rw [orderOf_gen, Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at d
      omega
    · intro x
      obtain ⟨n, hn⟩ := pruefer_order p x
      refine ⟨n, ?_⟩
      change x ^ p ^ n = 1
      rw [← hn, pow_orderOf_eq_one]
  · intro h
    obtain ⟨H, hH⟩ := h (Multiplicative ℚ) nq
    exact q H hH

lemma atom_cyclic {G : Type*} [Group G] {H : Subgroup G} (h : IsAtom H) {x : G}
    (hx : x ∈ H) (x1 : x ≠ 1) : Subgroup.zpowers x = H := by
  rcases h.le_iff.mp ((Subgroup.zpowers_le (H := H)).mpr hx) with e | e
  · exact absurd (Subgroup.zpowers_eq_bot.mp e) x1
  · exact e

lemma atom_prime {G : Type*} [Group G] {H : Subgroup G} (h : IsAtom H) :
    (Nat.card H).Prime ∧ ∀ x ∈ H, x ≠ 1 → Subgroup.zpowers x = H ∧ orderOf x = Nat.card H := by
  obtain ⟨x, hx, x1⟩ : ∃ x ∈ H, x ≠ 1 := by
    by_contra hc
    push Not at hc
    exact h.1 ((Subgroup.eq_bot_iff_forall H).mpr hc)
  have gen : ∀ y ∈ H, y ≠ 1 → Subgroup.zpowers y = H := fun y hy y1 => atom_cyclic h hy y1
  have key : ∀ y ∈ H, y ≠ 1 → (orderOf y).Prime := by
    intro y hy y1
    have fin : orderOf y ≠ 0 := by
      intro h0
      have y2 : y ^ (2 : ℤ) ≠ 1 := by
        intro e
        exact absurd (orderOf_eq_zero_iff'.mp h0 2 (by decide)) (by simpa using e)
      have e := gen _ (zpow_mem hy 2) y2
      rw [← gen y hy y1] at e
      have : y ∈ Subgroup.zpowers (y ^ (2 : ℤ)) := e ▸ Subgroup.mem_zpowers y
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp this
      rw [← _root_.zpow_mul] at hk
      have z : y ^ (2 * k - 1) = 1 := by rw [_root_.zpow_sub, hk, zpow_one, mul_inv_cancel]
      have := orderOf_dvd_iff_zpow_eq_one.mpr z
      rw [h0] at this
      simp at this
      omega
    have n1 : orderOf y ≠ 1 := fun e => y1 (orderOf_eq_one_iff.mp e)
    have qp : (orderOf y).minFac.Prime := Nat.minFac_prime n1
    set q := (orderOf y).minFac with hq
    have qd : q ∣ orderOf y := Nat.minFac_dvd _
    by_cases yq : y ^ q = 1
    · have : orderOf y = q := Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one yq) qd
      rw [this]; exact qp
    · have e := gen _ (pow_mem hy q) yq
      have : y ∈ Subgroup.zpowers (y ^ q) := e ▸ hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp this
      rw [← zpow_natCast, ← _root_.zpow_mul] at hk
      have z : y ^ ((q : ℤ) * k - 1) = 1 := by rw [_root_.zpow_sub, hk, zpow_one, mul_inv_cancel]
      have d := orderOf_dvd_iff_zpow_eq_one.mpr z
      have d1 : (q : ℤ) ∣ (q : ℤ) * k - 1 := (Int.natCast_dvd_natCast.mpr qd).trans d
      have d2 : (q : ℤ) ∣ 1 := by
        have := dvd_sub (dvd_mul_right (q : ℤ) k) d1
        simpa using this
      exact absurd (Int.natCast_dvd_natCast.mp (show (q : ℤ) ∣ ((1 : ℕ) : ℤ) by simpa using d2))
        qp.not_dvd_one
  have card : ∀ y ∈ H, y ≠ 1 → orderOf y = Nat.card H := fun y hy y1 => by
    rw [← gen y hy y1, Nat.card_zpowers]
  exact ⟨card x hx x1 ▸ key x hx x1, fun y hy y1 => ⟨gen y hy y1, card y hy y1⟩⟩

/-- `grp.zoo.false-every-nontrivial-group-has-a-minimal-subgroup.witness` -/
theorem no_minimal_subgroup :
    (Nontrivial (Multiplicative ℤ) ∧ ∀ H : Subgroup (Multiplicative ℤ), ¬ IsAtom H) ∧
    (Nontrivial (Multiplicative ℚ) ∧ ∀ H : Subgroup (Multiplicative ℚ), ¬ IsAtom H) ∧
    (∀ n : ℤ, n ≠ 0 → StrictAnti fun k : ℕ => AddSubgroup.zmultiples (2 ^ k * n)) ∧
    (∀ p : ℕ, [Fact p.Prime] → ∃ H : Subgroup (Pruefer p),
      IsAtom H ∧ Nat.card H = p ∧ ∀ x, x ∈ H ↔ x ^ p = 1) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G), IsAtom H → (Nat.card H).Prime ∧
      ∀ x ∈ H, x ≠ 1 → Subgroup.zpowers x = H ∧ orderOf x = Nat.card H) ∧
    (∀ (G : Type) [Group G], (∀ x : G, ¬ (orderOf x).Prime) →
      ∀ H : Subgroup G, ¬ IsAtom H) ∧
    ¬ (∀ (G : Type) [Group G], Nontrivial G → ∃ H : Subgroup G, IsAtom H) := by
  have noprime : ∀ (G : Type) [Group G], (∀ x : G, ¬ (orderOf x).Prime) →
      ∀ H : Subgroup G, ¬ IsAtom H := by
    intro G _ hG H h
    obtain ⟨x, hx, x1⟩ : ∃ x ∈ H, x ≠ 1 := by
      by_contra hc
      push Not at hc
      exact h.1 ((Subgroup.eq_bot_iff_forall H).mpr hc)
    have a := atom_prime h
    exact hG x ((a.2 x hx x1).2 ▸ a.1)
  have tf : ∀ {M : Type} [AddGroup M] [IsAddTorsionFree M] (x : Multiplicative M),
      ¬ (orderOf x).Prime := by
    intro M _ _ x h
    have e := pow_orderOf_eq_one x
    have : x = 1 := (pow_eq_one_iff_left h.ne_zero).mp e
    rw [this, orderOf_one] at h
    exact Nat.not_prime_one h
  have z := noprime (Multiplicative ℤ) tf
  have q := noprime (Multiplicative ℚ) tf
  refine ⟨⟨inferInstance, z⟩, ⟨inferInstance, q⟩, ?_, ?_, fun G _ H h => atom_prime h, noprime, ?_⟩
  · intro n n0
    apply strictAnti_nat_of_succ_lt
    intro k
    refine lt_of_le_of_ne ?_ ?_
    · rw [AddSubgroup.zmultiples_le]
      exact Int.mem_zmultiples_iff.mpr ⟨2, by ring⟩
    · intro e
      have m : (2 ^ k * n) ∈ AddSubgroup.zmultiples (2 ^ (k + 1) * n) := by
        rw [e]; exact AddSubgroup.mem_zmultiples _
      have d := Int.mem_zmultiples_iff.mp m
      rw [pow_succ, mul_right_comm] at d
      have : (2 ^ k * n) ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) n0
      have d' : (2 ^ k * n) * 2 ∣ (2 ^ k * n) * 1 := by rwa [mul_one]
      have := (mul_dvd_mul_iff_left this).mp d'
      omega
  · intro p _
    have pp : p.Prime := Fact.out
    have og : orderOf (gen p 1) = p := by rw [orderOf_gen, pow_one]
    have card : Nat.card (Subgroup.zpowers (gen p 1)) = p := by rw [Nat.card_zpowers, og]
    refine ⟨Subgroup.zpowers (gen p 1), ⟨?_, ?_⟩, card, ?_⟩
    · intro e
      rw [Subgroup.zpowers_eq_bot] at e
      rw [e, orderOf_one] at og
      exact pp.ne_one og.symm
    · intro K hK
      have fin : Finite (Subgroup.zpowers (gen p 1)) :=
        Nat.finite_of_card_ne_zero (by rw [card]; exact pp.ne_zero)
      have d := Subgroup.card_dvd_of_le hK.le
      rw [card] at d
      rcases (Nat.dvd_prime pp).mp d with h | h
      · exact Subgroup.eq_bot_of_card_eq K h
      · exact absurd (Subgroup.eq_of_le_of_card_ge hK.le (by rw [card, h])) hK.ne
    · intro x
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
        rw [← hk, ← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast]
        have : gen p 1 ^ p = 1 := by
          have := pow_orderOf_eq_one (gen p 1)
          rwa [og] at this
        rw [this, _root_.one_zpow]
      · intro hx
        obtain ⟨r, hr⟩ := cl_surj x.1
        have e : cl (p * r) = 1 := by
          rw [← cl_pow, hr]
          exact congrArg Subtype.val hx
        obtain ⟨m, hm⟩ := (cl_eq_one _).mp e
        refine Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext ?_⟩
        change cl (1 / (p ^ 1 : ℕ)) ^ m = x.1
        rw [← hr]
        unfold cl
        rw [← ofAdd_zsmul, ← AddCircle.coe_zsmul, zsmul_eq_mul]
        congr 2
        have : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pp.ne_zero
        rw [hm, pow_one]
        field_simp
  · intro h
    obtain ⟨H, hH⟩ := h (Multiplicative ℤ) inferInstance
    exact z H hH

/-! ### Normal subgroups and exponent in S₃ -/

lemma small_normal (G : Type*) [Group G] [Finite G] (h : Nat.card G < 6) (H : Subgroup G) :
    H.Normal := by
  have comm : ∀ a b : G, a * b = b * a := by
    have pos : 0 < Nat.card G := Nat.card_pos
    have cases : Nat.card G = 1 ∨ (Nat.card G).Prime ∨ Nat.card G = 2 ^ 2 := by
      interval_cases Nat.card G <;> decide
    rcases cases with c | c | c
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp c).1
      exact fun a b => Subsingleton.elim _ _
    · have : Fact (Nat.card G).Prime := ⟨c⟩
      have : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
      let := IsCyclic.commGroup (α := G)
      exact fun a b => mul_comm a b
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have := IsPGroup.isMulCommutative_of_card_eq_prime_sq c
      exact fun a b => this.is_comm.comm a b
  exact ⟨fun n hn g => by rw [comm g n, mul_inv_cancel_right]; exact hn⟩

/-- `grp.zoo.false-every-subgroup-is-normal.witness` -/
theorem s3_not_normal :
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    (Subgroup.zpowers a).map (MulAut.conj b).toMonoidHom = Subgroup.zpowers c ∧
    b * a * b⁻¹ = c ∧ c ∉ Subgroup.zpowers a ∧ ¬ (Subgroup.zpowers a).Normal ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 6 → ∀ H : Subgroup G, H.Normal) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), H.Normal) := by
  intro a b c
  have e : b * a * b⁻¹ = c := by decide
  have nm : c ∉ Subgroup.zpowers a := by
    rw [mem_zpowers_iff_mem_range_orderOf]
    have o : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
    rw [o]
    decide
  have nn : ¬ (Subgroup.zpowers a).Normal := fun h =>
    nm (e ▸ h.conj_mem a (Subgroup.mem_zpowers a) b)
  refine ⟨?_, e, nm, nn, by rw [Nat.card_eq_fintype_card]; decide,
    fun G _ _ h H => small_normal G h H, fun h => nn (h _ _)⟩
  rw [MonoidHom.map_zpowers]
  exact congrArg _ e

/-- `grp.zoo.false-exponent-is-an-element-order.witness` -/
theorem s3_exponent :
    Monoid.exponent (Equiv.Perm (Fin 3)) = 6 ∧
    (∀ n, (∃ x : Equiv.Perm (Fin 3), orderOf x = n) ↔ n = 1 ∨ n = 2 ∨ n = 3) ∧
    (∀ x y : Equiv.Perm (Fin 3), orderOf x = 2 → orderOf y = 3 → x * y ≠ y * x) ∧
    (∀ y x : Equiv.Perm (Fin 3), orderOf y = 3 → (x * y = y * x ↔ x ∈ Subgroup.zpowers y)) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], ∃ x : G, orderOf x = Monoid.exponent G) := by
  have types : ∀ x : Equiv.Perm (Fin 3), x = 1 ∨ (x ^ 2 = 1 ∧ x ≠ 1) ∨ (x ^ 3 = 1 ∧ x ≠ 1) := by
    decide
  have o2 : ∀ x : Equiv.Perm (Fin 3), x ^ 2 = 1 → x ≠ 1 → orderOf x = 2 := fun x h h' =>
    orderOf_eq_prime h h'
  have o3 : ∀ x : Equiv.Perm (Fin 3), x ^ 3 = 1 → x ≠ 1 → orderOf x = 3 := fun x h h' =>
    orderOf_eq_prime h h'
  have orders : ∀ n, (∃ x : Equiv.Perm (Fin 3), orderOf x = n) ↔ n = 1 ∨ n = 2 ∨ n = 3 := by
    intro n
    constructor
    · rintro ⟨x, rfl⟩
      rcases types x with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · left; rw [h, orderOf_one]
      · exact Or.inr (Or.inl (o2 x h h'))
      · exact Or.inr (Or.inr (o3 x h h'))
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, orderOf_one⟩
      · exact ⟨Equiv.swap 0 1, o2 _ (by decide) (by decide)⟩
      · exact ⟨finRotate 3, o3 _ (by decide) (by decide)⟩
  have ex : Monoid.exponent (Equiv.Perm (Fin 3)) = 6 := by
    apply Nat.dvd_antisymm
    · apply Monoid.exponent_dvd_of_forall_pow_eq_one
      decide
    · have a := Monoid.order_dvd_exponent (Equiv.swap (0 : Fin 3) 1)
      have b := Monoid.order_dvd_exponent (finRotate 3)
      rw [o2 _ (by decide) (by decide)] at a
      rw [o3 _ (by decide) (by decide)] at b
      exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2) (n := 3) (by decide) a b
  have zp : ∀ y x : Equiv.Perm (Fin 3), orderOf y = 3 →
      (x * y = y * x ↔ x ∈ Subgroup.zpowers y) := by
    intro y x hy
    have dec : ∀ y x : Equiv.Perm (Fin 3), y ^ 3 = 1 → y ≠ 1 →
        (x * y = y * x ↔ x = 1 ∨ x = y ∨ x = y ^ 2) := by decide
    have y3 : y ^ 3 = 1 := by
      have := pow_orderOf_eq_one y
      rwa [hy] at this
    have y1 : y ≠ 1 := by
      intro h; rw [h, orderOf_one] at hy; exact absurd hy (by decide)
    rw [dec y x y3 y1, mem_zpowers_iff_mem_range_orderOf, hy]
    simp [Finset.range_add_one, eq_comm]
    tauto
  refine ⟨ex, orders, ?_, zp, ?_⟩
  · intro x y hx hy h
    obtain h' := (zp y x hy).mp h
    have d := orderOf_dvd_of_mem_zpowers h'
    rw [hx, hy] at d
    exact absurd d (by decide)
  · intro h
    obtain ⟨x, hx⟩ := h (Equiv.Perm (Fin 3))
    rw [ex] at hx
    have := (orders 6).mp ⟨x, hx⟩
    omega

/-! ### Symmetries of the regular n-gon -/

section Polygon

variable (n : ℕ) [NeZero n]

/-- The vertices of a regular `n`-gon in the plane `ℂ`. -/
noncomputable def vtx (k : ZMod n) : ℂ := ZMod.stdAddChar k

/-- The permutation `σ` of the vertices comes from an isometry of the plane. -/
def FromSymmetry (σ : Equiv.Perm (ZMod n)) : Prop :=
  ∃ f : ℂ ≃ᵢ ℂ, ∀ k, f (vtx n k) = vtx n (σ k)

lemma vtx_inj : Function.Injective (vtx n) := ZMod.injective_stdAddChar

lemma vtx_add (a b : ZMod n) : vtx n (a + b) = vtx n a * vtx n b :=
  AddChar.map_add_eq_mul _ _ _

lemma vtx_norm (a : ZMod n) : ‖vtx n a‖ = 1 := by
  unfold vtx
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma vtx_zero : vtx n 0 = 1 := AddChar.map_zero_eq_one _

lemma vtx_neg (a : ZMod n) : vtx n (-a) = (starRingEnd ℂ) (vtx n a) := by
  rw [← Complex.inv_eq_conj (vtx_norm n a)]
  exact AddChar.map_neg_eq_inv _ _

lemma vtx_dist (a b : ZMod n) : dist (vtx n b) (vtx n a) = ‖vtx n (b - a) - 1‖ := by
  have e : vtx n b - vtx n a = vtx n a * (vtx n (b - a) - 1) := by
    rw [mul_sub, mul_one, ← vtx_add, add_sub_cancel]
  rw [dist_eq_norm, e, norm_mul, vtx_norm, one_mul]

lemma two_points {x z : ℂ} (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (h : ‖x - 1‖ = ‖z - 1‖) :
    x = z ∨ x = (starRingEnd ℂ) z := by
  have key : ∀ w : ℂ, ‖w‖ = 1 → ((‖w - 1‖ ^ 2 : ℝ) : ℂ) = 2 - (w + w⁻¹) := by
    intro w hw
    have w0 : w ≠ 0 := by rintro rfl; simp at hw
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, map_one, ← Complex.inv_eq_conj hw]
    field_simp
    ring
  have x0 : x ≠ 0 := by rintro rfl; simp at hx
  have z0 : z ≠ 0 := by rintro rfl; simp at hz
  have e : x + x⁻¹ = z + z⁻¹ := by
    have := (key x hx).symm.trans ((by rw [h]) : ((‖x - 1‖ ^ 2 : ℝ) : ℂ) = _)
    rw [key z hz] at this
    linear_combination -this
  have p : (x - z) * (x * z - 1) = 0 := by
    have : (x - z) * (x * z - 1) = x * z * ((x + x⁻¹) - (z + z⁻¹)) := by
      field_simp
      ring
    rw [this, e, sub_self, mul_zero]
  rcases mul_eq_zero.mp p with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    rw [← Complex.inv_eq_conj hz]
    exact eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h)

lemma rot (a : ZMod n) : FromSymmetry n (Equiv.addLeft a) := by
  let c : Circle := ZMod.toCircle a
  refine ⟨(rotation c).toIsometryEquiv, fun k => ?_⟩
  change rotation c (vtx n k) = vtx n (a + k)
  rw [rotation_apply, vtx_add]
  rfl

lemma refl (a : ZMod n) : FromSymmetry n (Equiv.subLeft a) := by
  let c : Circle := ZMod.toCircle a
  refine ⟨(Complex.conjLIE.trans (rotation c)).toIsometryEquiv, fun k => ?_⟩
  change rotation c ((starRingEnd ℂ) (vtx n k)) = vtx n (a - k)
  rw [rotation_apply, ← vtx_neg, sub_eq_add_neg, vtx_add]
  rfl

/-- Two vertices are adjacent. -/
def Adj (a b : ZMod n) : Prop := b - a = 1 ∨ b - a = -1

lemma adj_of_sym {σ : Equiv.Perm (ZMod n)} (h : FromSymmetry n σ) (a b : ZMod n)
    (hab : b - a = 1) : Adj n (σ a) (σ b) := by
  obtain ⟨f, hf⟩ := h
  have d := f.isometry.dist_eq (vtx n b) (vtx n a)
  rw [hf, hf, vtx_dist, vtx_dist, hab] at d
  rcases two_points (vtx_norm n _) (vtx_norm n _) d with e | e
  · exact Or.inl (vtx_inj n e)
  · rw [← vtx_neg] at e
    exact Or.inr (vtx_inj n e)

omit [NeZero n] in
lemma two_ne (h3 : 3 ≤ n) : (2 : ZMod n) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by decide) this
  omega

lemma dihedral_of_adj (h3 : 3 ≤ n) (σ : Equiv.Perm (ZMod n))
    (h : ∀ a b, b - a = 1 → Adj n (σ a) (σ b)) :
    (∀ k, σ k = σ 0 + k) ∨ (∀ k, σ k = σ 0 - k) := by
  obtain ⟨e, he, h1⟩ : ∃ e : ZMod n, (e = 1 ∨ e = -1) ∧ σ 1 - σ 0 = e :=
    ⟨_, h 0 1 (by ring), rfl⟩
  have step : ∀ k : ℕ, σ (k + 1) - σ k = e := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ k ih =>
      have s := h ((k : ZMod n) + 1) ((k : ZMod n) + 1 + 1) (by ring)
      have ne : σ ((k : ZMod n) + 1 + 1) ≠ σ k := by
        intro c
        have := σ.injective c
        exact two_ne n h3 (by linear_combination this)
      push_cast
      have s' : σ ((k : ZMod n) + 1 + 1) - σ ((k : ZMod n) + 1) = 1 ∨
          σ ((k : ZMod n) + 1 + 1) - σ ((k : ZMod n) + 1) = -1 := s
      rcases he with rfl | rfl <;> rcases s' with s' | s'
      · exact s'
      · exact absurd (by linear_combination s' + ih) ne
      · exact absurd (by linear_combination s' + ih) ne
      · exact s'
  have all : ∀ k : ℕ, σ k = σ 0 + k * e := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      linear_combination step k + ih
  have all' : ∀ k : ZMod n, σ k = σ 0 + k * e := by
    intro k
    have := all k.val
    rwa [ZMod.natCast_zmod_val] at this
  rcases he with rfl | rfl
  · left; intro k; rw [all' k]; ring
  · right; intro k; rw [all' k]; ring

lemma sym_iff (h3 : 3 ≤ n) (σ : Equiv.Perm (ZMod n)) :
    (FromSymmetry n σ ↔ (∃ a, σ = Equiv.addLeft a) ∨ (∃ a, σ = Equiv.subLeft a)) ∧
    (FromSymmetry n σ ↔ ∀ a b, Adj n a b → Adj n (σ a) (σ b)) := by
  have A : FromSymmetry n σ → ∀ a b, b - a = 1 → Adj n (σ a) (σ b) :=
    fun h a b => adj_of_sym n h a b
  have B : (∀ a b, b - a = 1 → Adj n (σ a) (σ b)) →
      (∃ a, σ = Equiv.addLeft a) ∨ (∃ a, σ = Equiv.subLeft a) := by
    intro h
    rcases dihedral_of_adj n h3 σ h with h | h
    · exact Or.inl ⟨σ 0, Equiv.ext h⟩
    · exact Or.inr ⟨σ 0, Equiv.ext h⟩
  have C : (∃ a, σ = Equiv.addLeft a) ∨ (∃ a, σ = Equiv.subLeft a) → FromSymmetry n σ := by
    rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact rot n a
    · exact refl n a
  refine ⟨⟨fun h => B (A h), C⟩, ⟨fun h a b hab => ?_, fun h => C (B fun a b e => h a b (Or.inl e))⟩⟩
  rcases hab with e | e
  · exact A h a b e
  · have := A h b a (by linear_combination -e)
    rcases this with t | t
    · exact Or.inr (by linear_combination -t)
    · exact Or.inl (by linear_combination -t)

lemma card_sym (h3 : 3 ≤ n) : Nat.card {σ // FromSymmetry n σ} = 2 * n := by
  let F : ZMod n ⊕ ZMod n → {σ // FromSymmetry n σ} :=
    Sum.elim (fun a => ⟨_, rot n a⟩) (fun a => ⟨_, refl n a⟩)
  have bij : Function.Bijective F := by
    constructor
    · have mix : ∀ a b : ZMod n, Equiv.addLeft a ≠ Equiv.subLeft b := by
        intro a b h
        have h0 : a + 0 = b - 0 := Equiv.congr_fun h 0
        have h1 : a + 1 = b - 1 := Equiv.congr_fun h 1
        exact two_ne n h3 (by linear_combination h1 - h0)
      rintro (a | a) (b | b) h <;> have h' := congrArg Subtype.val h
      · have e : a + 0 = b + 0 := Equiv.congr_fun h' 0
        rw [add_zero, add_zero] at e
        rw [e]
      · exact absurd h' (mix a b)
      · exact absurd h'.symm (mix b a)
      · have e : a - 0 = b - 0 := Equiv.congr_fun h' 0
        rw [sub_zero, sub_zero] at e
        rw [e]
    · rintro ⟨σ, h⟩
      rcases (sym_iff n h3 σ).1.mp h with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr a, rfl⟩
  rw [← Nat.card_eq_of_bijective F bij, Nat.card_sum, Nat.card_zmod]
  omega

/-- A symmetry of the polygon is determined by what it does to the vertices. -/
lemma sym_unique (h3 : 3 ≤ n) (f g : ℂ ≃ᵢ ℂ) (h : ∀ k, f (vtx n k) = g (vtx n k)) : f = g := by
  apply IsometryEquiv.ext
  intro z
  set w := g.symm (f z) with hw
  have d : ∀ k, ‖w - vtx n k‖ = ‖z - vtx n k‖ := by
    intro k
    rw [← dist_eq_norm, ← dist_eq_norm, ← g.isometry.dist_eq, hw, g.apply_symm_apply, ← h k,
      f.isometry.dist_eq]
  have key : ∀ k, (starRingEnd ℂ) (w - z) * vtx n k ^ 2
      - (w * (starRingEnd ℂ) w - z * (starRingEnd ℂ) z) * vtx n k + (w - z) = 0 := by
    intro k
    have e : (w - vtx n k) * (starRingEnd ℂ) (w - vtx n k)
        = (z - vtx n k) * (starRingEnd ℂ) (z - vtx n k) := by
      rw [Complex.mul_conj', Complex.mul_conj', d k]
    have u : vtx n k ≠ 0 := by
      intro h0
      have := vtx_norm n k
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    rw [map_sub, map_sub, ← Complex.inv_eq_conj (vtx_norm n k)] at e
    rw [map_sub]
    field_simp at e
    linear_combination -e
  have d01 : vtx n 0 ≠ vtx n 1 := by
    intro c
    have := vtx_inj n c
    exact two_ne n h3 (by linear_combination (-2 : ZMod n) * this)
  have d02 : vtx n 0 ≠ vtx n 2 := fun c => two_ne n h3 (vtx_inj n c).symm
  have d12 : vtx n 1 ≠ vtx n 2 := by
    intro c
    have := vtx_inj n c
    exact d01 (by rw [show (0 : ZMod n) = 1 by linear_combination this])
  set A := (starRingEnd ℂ) (w - z) with hA
  set C := w * (starRingEnd ℂ) w - z * (starRingEnd ℂ) z
  have two : ∀ a b : ZMod n, vtx n a ≠ vtx n b → A * (vtx n a + vtx n b) - C = 0 := by
    intro a b ne
    have : (vtx n a - vtx n b) * (A * (vtx n a + vtx n b) - C) = 0 := by
      linear_combination key a - key b
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr ne)
  have a0 : A = 0 := by
    have : A * (vtx n 1 - vtx n 2) = 0 := by linear_combination two 0 1 d01 - two 0 2 d02
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr d12)
  have wz : w = z := by
    rw [hA] at a0
    exact sub_eq_zero.mp ((map_eq_zero _).mp a0)
  have := congrArg g wz
  rwa [hw, g.apply_symm_apply] at this

lemma card_isometries (h3 : 3 ≤ n) :
    Nat.card {f : ℂ ≃ᵢ ℂ // f '' Set.range (vtx n) = Set.range (vtx n)} = 2 * n := by
  rw [← card_sym n h3]
  have ex : ∀ f : {f : ℂ ≃ᵢ ℂ // f '' Set.range (vtx n) = Set.range (vtx n)},
      ∃ σ : Equiv.Perm (ZMod n), ∀ k, f.1 (vtx n k) = vtx n (σ k) := by
    rintro ⟨f, hf⟩
    have m : ∀ k, ∃ j, vtx n j = f (vtx n k) := by
      intro k
      have : f (vtx n k) ∈ Set.range (vtx n) := by
        rw [← hf]; exact ⟨_, ⟨k, rfl⟩, rfl⟩
      exact this
    choose s hs using m
    have inj : Function.Injective s := by
      intro a b h
      apply vtx_inj n
      apply f.injective
      rw [← hs a, ← hs b, h]
    exact ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp inj), fun k => (hs k).symm⟩
  choose S hS using ex
  refine Nat.card_eq_of_bijective (fun f => ⟨S f, f.1, hS f⟩) ⟨?_, ?_⟩
  · intro f g h
    have h' : S f = S g := congrArg Subtype.val h
    apply Subtype.ext
    exact sym_unique n h3 _ _ fun k => by rw [hS f, hS g, h']
  · rintro ⟨σ, f, hf⟩
    have img : f '' Set.range (vtx n) = Set.range (vtx n) := by
      rw [← Set.range_comp]
      have : (f ∘ vtx n) = vtx n ∘ σ := funext hf
      rw [this]
      exact σ.surjective.range_comp _
    refine ⟨⟨f, img⟩, Subtype.ext (Equiv.ext fun k => ?_)⟩
    apply vtx_inj n
    change vtx n (S ⟨f, img⟩ k) = vtx n (σ k)
    rw [← hS ⟨f, img⟩, hf]

end Polygon

/-- `grp.zoo.false-every-vertex-permutation-is-a-symmetry.witness` -/
theorem square_not_every_permutation :
    Nat.card (Equiv.Perm (ZMod 4)) = 24 ∧
    Nat.card {f : ℂ ≃ᵢ ℂ // f '' Set.range (vtx 4) = Set.range (vtx 4)} = 8 ∧
    Nat.card {σ // FromSymmetry 4 σ} = 8 ∧
    ¬ FromSymmetry 4 (Equiv.swap 0 1) ∧
    (Adj 4 1 2 ∧ Equiv.swap (0 : ZMod 4) 1 1 = 0 ∧ Equiv.swap (0 : ZMod 4) 1 2 = 2 ∧
      ¬ Adj 4 0 2) ∧
    (∀ σ : Equiv.Perm (ZMod 3), FromSymmetry 3 σ) ∧
    (∀ (n : ℕ) [NeZero n], 3 ≤ n →
      (∀ a b : ZMod n, ∃ σ, FromSymmetry n σ ∧ σ a = b) ∧
      (∀ σ : Equiv.Perm (ZMod n), FromSymmetry n σ ↔ ∀ a b, Adj n a b → Adj n (σ a) (σ b)) ∧
      Nat.card {f : ℂ ≃ᵢ ℂ // f '' Set.range (vtx n) = Set.range (vtx n)} = 2 * n ∧
      Nat.card {σ // FromSymmetry n σ} = 2 * n ∧
      Nat.card (Equiv.Perm (ZMod n)) = n.factorial ∧
      ((∀ a b : ZMod n, a ≠ b → Adj n a b) ↔ n = 3)) ∧
    ¬ (∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ σ : Equiv.Perm (ZMod n), FromSymmetry n σ) := by
  have perm : ∀ (n : ℕ) [NeZero n], Nat.card (Equiv.Perm (ZMod n)) = n.factorial := by
    intro n _
    rw [Nat.card_perm, Nat.card_zmod]
  have adj : Adj 4 1 2 ∧ Equiv.swap (0 : ZMod 4) 1 1 = 0 ∧ Equiv.swap (0 : ZMod 4) 1 2 = 2 ∧
      ¬ Adj 4 0 2 := by unfold Adj; decide
  have no : ¬ FromSymmetry 4 (Equiv.swap 0 1) := by
    intro h
    have := ((sym_iff 4 (by decide) _).2.mp h) 1 2 adj.1
    rw [adj.2.1, adj.2.2.1] at this
    exact adj.2.2.2 this
  have tri : ∀ σ : Equiv.Perm (ZMod 3), FromSymmetry 3 σ := by
    intro σ
    refine (sym_iff 3 (le_refl _) σ).2.mpr fun a b h => ?_
    have dec : ∀ a b : ZMod 3, a ≠ b → (b - a = 1 ∨ b - a = -1) := by decide
    have ne : a ≠ b := by
      rintro rfl
      have : ∀ a : ZMod 3, ¬ (a - a = 1 ∨ a - a = -1) := by decide
      exact this a h
    exact dec _ _ (fun c => ne (σ.injective c))
  refine ⟨by rw [perm]; rfl, card_isometries 4 (by decide), card_sym 4 (by decide), no, adj, tri,
    ?_, fun h => no (h 4 (by decide) _)⟩
  intro n _ h3
  refine ⟨fun a b => ⟨_, rot n (b - a), sub_add_cancel b a⟩, fun σ => (sym_iff n h3 σ).2,
    card_isometries n h3, card_sym n h3, perm n, ?_⟩
  constructor
  · intro h
    by_contra hn
    have ne : (0 : ZMod n) ≠ 2 := fun c => two_ne n h3 c.symm
    rcases h 0 2 ne with c | c
    · have : ((1 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination c
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by decide) this
      omega
    · have : ((3 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination c
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd (by decide) this
      omega
  · rintro rfl
    unfold Adj
    decide

end Arche.Lessons.Sol.L8.B1
