import Mathlib.Algebra.Group.Commutator
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic

/-!
# The calculus of commutators

The commutator is `⁅a, b⁆ = a * b * a⁻¹ * b⁻¹`, as in `grp.solvable.commutator`. The file proves that
it measures the failure to commute, the six identities, the criteria for `⁅H, K⁆`, and, in two ways,
the rule `⁅x ^ m, y ^ n⁆ = ⁅x, y⁆ ^ (m * n)` for a commutator that commutes with `x` and `y`.
-/

namespace Arche.Lessons.Solvable.CommutatorCalculus

open Subgroup
open scoped commutatorElement

variable {G : Type*} [Group G]

/-! ### Commutators of elements -/

theorem exchange (a b : G) : a * b = ⁅a, b⁆ * (b * a) := by
  rw [commutatorElement_def]
  calc a * b = a * b * a⁻¹ * a := (inv_mul_cancel_right _ _).symm
    _ = a * b * a⁻¹ * b⁻¹ * (b * a) := by simp only [mul_assoc, inv_mul_cancel_left]

theorem eq_one_iff (a b : G) : ⁅a, b⁆ = 1 ↔ a * b = b * a := by
  constructor
  · intro h
    have e := exchange a b
    rwa [h, one_mul] at e
  · intro h
    have e := exchange a b
    rw [h] at e
    exact (mul_eq_right.mp e.symm)

/-- `grp.solvable.commutator-trivial-iff-commute.proof-multiply-out` -/
theorem multiply_out (G : Type*) [Group G] :
    (∀ a b : G, a * b = ⁅a, b⁆ * (b * a)) ∧
    (∀ a b : G, ⁅a, b⁆ = 1 ↔ a * b = b * a) ∧
    (∀ a b : G, ⁅a, b⁆ = 1 ↔ ⁅b, a⁆ = 1) ∧
    ((∀ a b : G, a * b = b * a) ↔ ∀ a b : G, ⁅a, b⁆ = 1) :=
  ⟨exchange, eq_one_iff, fun a b => by rw [eq_one_iff, eq_one_iff, eq_comm],
    forall₂_congr fun a b => (eq_one_iff a b).symm⟩

theorem inverse_rule (a b : G) : ⁅a, b⁆⁻¹ = ⁅b, a⁆ := by
  simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]

theorem product_left (a b c : G) : ⁅a * b, c⁆ = (a * ⁅b, c⁆ * a⁻¹) * ⁅a, c⁆ := by
  have l : ⁅a * b, c⁆ = a * b * c * b⁻¹ * a⁻¹ * c⁻¹ := by
    rw [commutatorElement_def, mul_inv_rev, ← mul_assoc]
  have r : (a * ⁅b, c⁆ * a⁻¹) * ⁅a, c⁆ = a * b * c * b⁻¹ * c⁻¹ * (a⁻¹ * a) * c * a⁻¹ * c⁻¹ := by
    simp only [commutatorElement_def, mul_assoc]
  rw [l, r, inv_mul_cancel, mul_one, inv_mul_cancel_right]

theorem product_right (a b c : G) : ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by
  have l : ⁅a, b * c⁆ = a * b * c * a⁻¹ * c⁻¹ * b⁻¹ := by
    simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
  have r : ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) = a * b * a⁻¹ * (b⁻¹ * b) * a * c * a⁻¹ * c⁻¹ * b⁻¹ := by
    simp only [commutatorElement_def, mul_assoc]
  rw [l, r, inv_mul_cancel, mul_one, inv_mul_cancel_right]

theorem image_rule {K : Type*} [Group K] (f : G →* K) (a b : G) : f ⁅a, b⁆ = ⁅f a, f b⁆ := by
  simp only [commutatorElement_def, map_mul, map_inv]

/-- The case of `image_rule` in which the homomorphism is conjugation by `g`. -/
theorem conjugation_rule (g a b : G) :
    g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆ :=
  image_rule (MulAut.conj g).toMonoidHom a b

/-- `grp.solvable.commutator-identities.proof-expand-the-definition`. The last three clauses are the
closing sentence of the statement, for the set of commutators `{⁅a, b⁆}`. -/
theorem identities (G : Type*) [Group G] {K : Type*} [Group K] (f : G →* K) :
    (∀ a b : G, ⁅a, b⁆⁻¹ = ⁅b, a⁆) ∧
    (∀ a b : G, a * b = ⁅a, b⁆ * (b * a)) ∧
    (∀ a b c : G, ⁅a * b, c⁆ = (a * ⁅b, c⁆ * a⁻¹) * ⁅a, c⁆) ∧
    (∀ a b c : G, ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹)) ∧
    (∀ g a b : G, g * ⁅a, b⁆ * g⁻¹ = ⁅g * a * g⁻¹, g * b * g⁻¹⁆) ∧
    (∀ a b : G, f ⁅a, b⁆ = ⁅f a, f b⁆) ∧
    (∀ z ∈ {z : G | ∃ a b : G, ⁅a, b⁆ = z}, z⁻¹ ∈ {z : G | ∃ a b : G, ⁅a, b⁆ = z}) ∧
    (∀ z ∈ {z : G | ∃ a b : G, ⁅a, b⁆ = z}, ∀ g : G,
      g * z * g⁻¹ ∈ {z : G | ∃ a b : G, ⁅a, b⁆ = z}) ∧
    (∀ z ∈ {z : G | ∃ a b : G, ⁅a, b⁆ = z}, f z ∈ {z : K | ∃ a b : K, ⁅a, b⁆ = z}) := by
  refine ⟨inverse_rule, exchange, product_left, product_right, conjugation_rule, image_rule f,
    ?_, ?_, ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    exact ⟨b, a, (inverse_rule a b).symm⟩
  · rintro _ ⟨a, b, rfl⟩ g
    exact ⟨_, _, (conjugation_rule g a b).symm⟩
  · rintro _ ⟨a, b, rfl⟩
    exact ⟨_, _, (image_rule f a b).symm⟩

/-! ### Commutators of subgroups -/

/-- The subgroup `g H g⁻¹`. -/
abbrev conj (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

theorem conj_le_iff {g : G} {H K : Subgroup G} : conj g H ≤ K ↔ ∀ h ∈ H, g * h * g⁻¹ ∈ K := by
  rw [map_le_iff_le_comap]; rfl

/-- If a set of elements closed under inverses conjugates `K` into itself, it conjugates `K` onto
itself. -/
theorem conj_eq_of_le {H K : Subgroup G} (h : ∀ g ∈ H, conj g K ≤ K) : ∀ g ∈ H, conj g K = K :=
  fun g hg => le_antisymm (h g hg) fun k hk =>
    ⟨g⁻¹ * k * g, by simpa using conj_le_iff.1 (h g⁻¹ (inv_mem hg)) k hk, by simp [mul_assoc]⟩

/-- Conjugation carries `⁅H, K⁆` into `L` if it carries the generators into `L`. -/
theorem conj_commutator_le {g : G} {H K L : Subgroup G}
    (h : ∀ x ∈ H, ∀ y ∈ K, g * ⁅x, y⁆ * g⁻¹ ∈ L) : conj g ⁅H, K⁆ ≤ L := by
  rw [map_le_iff_le_comap, commutator_le]
  exact h

theorem commutator_le_symm (H K : Subgroup G) : ⁅H, K⁆ ≤ ⁅K, H⁆ := commutator_le.2 fun h hh k hk => by
  rw [← inverse_rule]
  exact inv_mem (commutator_mem_commutator hk hh)

theorem trivial_iff (H K : Subgroup G) : ⁅H, K⁆ = ⊥ ↔ ∀ h ∈ H, ∀ k ∈ K, h * k = k * h := by
  rw [eq_bot_iff, commutator_le]
  exact forall₄_congr fun h _ k _ => mem_bot.trans (eq_one_iff h k)

/-- `grp.solvable.commutator-subgroup-criteria.proof-check-on-generators`. Here `⁅H, K⁆` is by
definition the subgroup generated by the `⁅h, k⁆`, and `conj h K` is `h K h⁻¹`. -/
theorem criteria (H K : Subgroup G) :
    ⁅H, K⁆ = ⁅K, H⁆ ∧
    (⁅H, K⁆ = ⊥ ↔ ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) ∧
    ((∀ h ∈ H, conj h K = K) ↔ ⁅H, K⁆ ≤ K) ∧
    ((∀ h ∈ H, conj h ⁅H, K⁆ = ⁅H, K⁆) ∧ (∀ k ∈ K, conj k ⁅H, K⁆ = ⁅H, K⁆) ∧
      ⁅H, K⁆ ≤ closure (H ∪ K : Set G) ∧ (⁅H, K⁆.subgroupOf (closure (H ∪ K : Set G))).Normal) ∧
    (H.Normal → K.Normal → ⁅H, K⁆.Normal ∧ ⁅H, K⁆ ≤ H ⊓ K) ∧
    (∀ N : Subgroup G, N ≤ center G ↔ ⁅N, (⊤ : Subgroup G)⁆ = ⊥) := by
  have hH : ∀ h ∈ H, conj h ⁅H, K⁆ = ⁅H, K⁆ := conj_eq_of_le fun h hh =>
    conj_commutator_le fun h' hh' k hk => by
      rw [eq_mul_inv_of_mul_eq (product_left h h' k).symm]
      exact mul_mem (commutator_mem_commutator (mul_mem hh hh') hk)
        (inv_mem (commutator_mem_commutator hh hk))
  have hK : ∀ k ∈ K, conj k ⁅H, K⁆ = ⁅H, K⁆ := conj_eq_of_le fun k hk =>
    conj_commutator_le fun h hh k' hk' => by
      rw [eq_inv_mul_of_mul_eq (product_right h k k').symm]
      exact mul_mem (inv_mem (commutator_mem_commutator hh hk))
        (commutator_mem_commutator hh (mul_mem hk hk'))
  have hle : ⁅H, K⁆ ≤ closure (H ∪ K : Set G) := commutator_le.2 fun h hh k hk => by
    have h1 : h ∈ closure (H ∪ K : Set G) := subset_closure (Or.inl hh)
    have k1 : k ∈ closure (H ∪ K : Set G) := subset_closure (Or.inr hk)
    exact mul_mem (mul_mem (mul_mem h1 k1) (inv_mem h1)) (inv_mem k1)
  refine ⟨le_antisymm (commutator_le_symm H K) (commutator_le_symm K H), trivial_iff H K,
    ⟨fun h => ?_, fun h => ?_⟩, ⟨hH, hK, hle, ?_⟩, fun nH nK => ⟨?_, ?_⟩, fun N => ?_⟩
  · exact commutator_le.2 fun a ha k hk =>
      mul_mem (conj_le_iff.1 (h a ha).le k hk) (inv_mem hk)
  · refine conj_eq_of_le fun a ha => conj_le_iff.2 fun k hk => ?_
    have e : a * k * a⁻¹ = ⁅a, k⁆ * k := by rw [commutatorElement_def, inv_mul_cancel_right]
    rw [e]
    exact mul_mem (h (commutator_mem_commutator ha hk)) hk
  · -- the normaliser is a subgroup that contains `H` and `K`
    rw [normal_subgroupOf_iff_le_normalizer hle, closure_le]
    have key : ∀ g : G, conj g ⁅H, K⁆ = ⁅H, K⁆ → g ∈ normalizer ((⁅H, K⁆ : Subgroup G) : Set G) := fun g hg => by
      refine mem_normalizer_iff.2 fun x => ⟨fun hx => conj_le_iff.1 hg.le x hx, fun hx => ?_⟩
      obtain ⟨y, hy, e⟩ := hg.symm.le hx
      have : y = x := (MulAut.conj g).injective e
      exact this ▸ hy
    rintro g (hg | hg)
    · exact key g (hH g hg)
    · exact key g (hK g hg)
  · refine ⟨fun x hx g => ?_⟩
    refine conj_le_iff.1 (conj_commutator_le fun h hh k hk => ?_) x hx
    rw [conjugation_rule]
    exact commutator_mem_commutator (nH.conj_mem h hh g) (nK.conj_mem k hk g)
  · refine commutator_le.2 fun h hh k hk => ⟨?_, K.mul_mem (nK.conj_mem k hk h) (K.inv_mem hk)⟩
    have e : ⁅h, k⁆ = h * (k * h⁻¹ * k⁻¹) := by simp only [commutatorElement_def, mul_assoc]
    rw [e]
    exact mul_mem hh (nH.conj_mem _ (inv_mem hh) k)
  · rw [trivial_iff]
    exact ⟨fun h n hn g _ => (mem_center_iff.1 (h hn) g).symm,
      fun h n hn => mem_center_iff.2 fun g => (h n hn g (mem_top g)).symm⟩

/-! ### Powers of a central commutator -/

/-- The claim of `grp.solvable.central-commutator-powers` for `x` and `y`: the rule, its two
particular cases, and these written out. -/
def PowerRule (x y : G) : Prop :=
  (∀ m n : ℤ, ⁅x ^ m, y ^ n⁆ = ⁅x, y⁆ ^ (m * n)) ∧
  (∀ k : ℤ, ⁅x, y⁆ ^ k = ⁅x ^ k, y⁆ ∧ ⁅x, y⁆ ^ k = ⁅x, y ^ k⁆) ∧
  ∀ k : ℤ, (x * y * x⁻¹ * y⁻¹) ^ k = x * y ^ k * x⁻¹ * y ^ (-k) ∧
    x * y ^ k * x⁻¹ * y ^ (-k) = x ^ k * y * x ^ (-k) * y⁻¹

/-- The particular cases are `m = k`, `n = 1` and `m = 1`, `n = k`. -/
theorem powerRule_of_forall {x y : G} (h : ∀ m n : ℤ, ⁅x ^ m, y ^ n⁆ = ⁅x, y⁆ ^ (m * n)) :
    PowerRule x y := by
  have h1 (k : ℤ) : ⁅x, y⁆ ^ k = ⁅x ^ k, y⁆ := by simpa using (h k 1).symm
  have h2 (k : ℤ) : ⁅x, y⁆ ^ k = ⁅x, y ^ k⁆ := by simpa using (h 1 k).symm
  refine ⟨h, fun k => ⟨h1 k, h2 k⟩, fun k => ⟨?_, ?_⟩⟩
  · rw [zpow_neg]; exact h2 k
  · rw [zpow_neg, zpow_neg]; exact (h2 k).symm.trans (h1 k)

/-- `grp.solvable.central-commutator-powers.proof-induct-on-the-exponents` -/
theorem powers_by_induction (x y : G) (hx : Commute ⁅x, y⁆ x) (hy : Commute ⁅x, y⁆ y) :
    PowerRule x y := by
  generalize hc : ⁅x, y⁆ = c at hx hy
  -- step 1
  have s1 : x * y * x⁻¹ = c * y := by
    rw [exchange x y, hc]; group
  -- step 2
  have s2' : ∀ n : ℕ, x * y ^ n * x⁻¹ = c ^ n * y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc x * y ^ (n + 1) * x⁻¹ = (x * y ^ n * x⁻¹) * (x * y * x⁻¹) := by rw [pow_succ]; group
        _ = c ^ n * (y ^ n * c) * y := by rw [ih, s1]; group
        _ = c ^ (n + 1) * y ^ (n + 1) := by
          rw [← (hy.pow_right n).eq, pow_succ, pow_succ]; simp only [mul_assoc]
  have s2 : ∀ n : ℤ, x * y ^ n * x⁻¹ = c ^ n * y ^ n := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using s2' k
    · calc x * y ^ (-(k : ℤ)) * x⁻¹ = (x * y ^ k * x⁻¹)⁻¹ := by
            rw [zpow_neg, zpow_natCast]; group
        _ = (c ^ k * y ^ k)⁻¹ := by rw [s2']
        _ = c ^ (-(k : ℤ)) * y ^ (-(k : ℤ)) := by
            rw [((hy.pow_pow k k).eq), mul_inv_rev, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  -- step 3
  have s3' : ∀ (n : ℤ) (m : ℕ), x ^ m * y ^ n * (x ^ m)⁻¹ = c ^ ((m : ℤ) * n) * y ^ n := by
    intro n m
    induction m with
    | zero => simp
    | succ m ih =>
      calc x ^ (m + 1) * y ^ n * (x ^ (m + 1))⁻¹ = x * (x ^ m * y ^ n * (x ^ m)⁻¹) * x⁻¹ := by
            rw [pow_succ']; group
        _ = (x * c ^ ((m : ℤ) * n)) * y ^ n * x⁻¹ := by rw [ih]; group
        _ = c ^ ((m : ℤ) * n) * (x * y ^ n * x⁻¹) := by
            rw [← (hx.zpow_left _).eq]; simp only [mul_assoc]
        _ = c ^ (((m + 1 : ℕ) : ℤ) * n) * y ^ n := by
            rw [s2, ← mul_assoc, ← zpow_add]; congr 2; push_cast; ring
  have s3 : ∀ m n : ℤ, x ^ m * y ^ n * (x ^ m)⁻¹ = c ^ (m * n) * y ^ n := by
    intro m n
    obtain ⟨k, rfl | rfl⟩ := m.eq_nat_or_neg
    · simpa using s3' n k
    · -- conjugate the equation for `k` by `x⁻ᵏ`
      have hk : Commute (c ^ ((k : ℤ) * n)) (x ^ k) := (hx.zpow_left _).pow_right k
      have e : y ^ n = c ^ ((k : ℤ) * n) * ((x ^ k)⁻¹ * y ^ n * x ^ k) := by
        calc y ^ n = (x ^ k)⁻¹ * (x ^ k * y ^ n * (x ^ k)⁻¹) * x ^ k := by group
          _ = ((x ^ k)⁻¹ * c ^ ((k : ℤ) * n)) * y ^ n * x ^ k := by rw [s3']; group
          _ = _ := by rw [← hk.inv_right.eq]; simp only [mul_assoc]
      rw [zpow_neg, zpow_natCast, inv_inv, neg_mul, zpow_neg]
      exact eq_inv_mul_of_mul_eq e.symm
  refine powerRule_of_forall fun m n => ?_
  rw [commutatorElement_def, s3, hc, mul_inv_cancel_right]

/-- The lemma of Proof B: if `d = ⁅u, v⁆` commutes with `u` and `v`, then `h ↦ ⁅u, h⁆` is a
homomorphism from the subgroup generated by `u` and `v` to the powers of `d`. -/
theorem commutation_hom (u v : G) (hu : Commute ⁅u, v⁆ u) (hv : Commute ⁅u, v⁆ v) :
    ∃ φ : closure {u, v} →* zpowers ⁅u, v⁆, ∀ h, (φ h : G) = ⁅u, (h : G)⁆ := by
  generalize hd : ⁅u, v⁆ = d at hu hv
  -- `d` is centralised by `L`
  have hL : closure {u, v} ≤ centralizer {d} := by
    rw [closure_le]
    rintro z (rfl | rfl)
    · exact mem_centralizer_singleton_iff.2 hu.eq.symm
    · exact mem_centralizer_singleton_iff.2 hv.eq.symm
  have hcomm : ∀ h ∈ closure {u, v}, ∀ z ∈ zpowers d, h * z * h⁻¹ = z := by
    rintro h hh _ ⟨i, rfl⟩
    have : Commute h d := mem_centralizer_singleton_iff.1 (hL hh)
    exact mul_inv_eq_of_eq_mul (this.zpow_right i).eq
  have star : ∀ h ∈ closure {u, v}, ∀ k, ⁅u, k⁆ ∈ zpowers d → ⁅u, h * k⁆ = ⁅u, h⁆ * ⁅u, k⁆ :=
    fun h hh k hk => by rw [product_right, hcomm h hh _ hk]
  let S : Subgroup G :=
    { carrier := {h | h ∈ closure {u, v} ∧ ⁅u, h⁆ ∈ zpowers d}
      one_mem' := ⟨one_mem _, by rw [commutatorElement_one_right]; exact one_mem _⟩
      mul_mem' := fun {h k} hh hk => ⟨mul_mem hh.1 hk.1, by
        rw [star h hh.1 k hk.2]; exact mul_mem hh.2 hk.2⟩
      inv_mem' := fun {h} hh => ⟨inv_mem hh.1, by
        have e := product_right u h⁻¹ h
        rw [inv_mul_cancel, commutatorElement_one_right, hcomm _ (inv_mem hh.1) _ hh.2] at e
        rw [eq_inv_of_mul_eq_one_left e.symm]
        exact inv_mem hh.2⟩ }
  have hS : closure {u, v} ≤ S := by
    rw [closure_le]
    rintro z (rfl | rfl)
    · exact ⟨subset_closure (Or.inl rfl), by rw [commutatorElement_self]; exact one_mem _⟩
    · exact ⟨subset_closure (Or.inr rfl), by rw [hd]; exact mem_zpowers d⟩
  exact ⟨MonoidHom.mk' (fun h => ⟨⁅u, (h : G)⁆, (hS h.2).2⟩)
    fun h k => Subtype.ext (star h h.2 k (hS k.2).2), fun _ => rfl⟩

/-- `(∗∗)` of Proof B. -/
theorem commutator_zpow_right (u v : G) (hu : Commute ⁅u, v⁆ u) (hv : Commute ⁅u, v⁆ v) (n : ℤ) :
    ⁅u, v ^ n⁆ = ⁅u, v⁆ ^ n := by
  obtain ⟨φ, hφ⟩ := commutation_hom u v hu hv
  let v' : closure {u, v} := ⟨v, subset_closure (Or.inr rfl)⟩
  have h := congrArg Subtype.val (map_zpow φ v' n)
  rw [hφ] at h
  simpa [hφ, v'] using h

/-- `grp.solvable.central-commutator-powers.proof-commutator-map-is-a-homomorphism` -/
theorem powers_by_homomorphism (x y : G) (hx : Commute ⁅x, y⁆ x) (hy : Commute ⁅x, y⁆ y) :
    PowerRule x y := by
  refine powerRule_of_forall fun m n => ?_
  have h1 : ⁅x, y ^ n⁆ = ⁅x, y⁆ ^ n := commutator_zpow_right x y hx hy n
  have hd : ⁅y ^ n, x⁆ = ⁅x, y⁆ ^ (-n) := by rw [← inverse_rule, h1, zpow_neg]
  have h2 : ⁅y ^ n, x ^ m⁆ = ⁅y ^ n, x⁆ ^ m := by
    apply commutator_zpow_right
    · rw [hd]; exact hy.zpow_zpow _ _
    · rw [hd]; exact hx.zpow_left _
  rw [← inverse_rule, h2, hd, ← zpow_mul, ← zpow_neg]
  congr 1; ring

end Arche.Lessons.Solvable.CommutatorCalculus
