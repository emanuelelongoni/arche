import Mathlib
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms2.Stabilizer

/-! Witnesses of false claims about permutations. -/

namespace Arche.Lessons.Sol.L3.B22

open Equiv Equiv.Perm

/-- grp.permutations.false-every-permutation-is-a-square.witness -/
theorem every_permutation_square :
    (∀ σ : Perm (Fin 2), σ ^ 2 = 1) ∧
    (¬ ∃ σ : Perm (Fin 2), σ ^ 2 = swap 0 1) ∧
    (∀ τ : Perm (Fin 4), (∃ σ : Perm (Fin 4), σ ^ 2 = τ) ↔
      τ = 1 ∨ τ.cycleType = {3} ∨ τ.cycleType = {2, 2}) ∧
    (Finset.univ.filter fun τ : Perm (Fin 4) => τ.cycleType = {3}).card = 8 ∧
    (Finset.univ.filter fun τ : Perm (Fin 4) => τ.cycleType = {2, 2}).card = 3 ∧
    (Finset.univ.filter fun τ : Perm (Fin 4) => τ.cycleType = {2}).card = 6 ∧
    (Finset.univ.filter fun τ : Perm (Fin 4) => τ.cycleType = {4}).card = 6 ∧
    (∀ τ : Perm (Fin 4), τ.cycleType = {2} ∨ τ.cycleType = {4} → ¬ ∃ σ, σ ^ 2 = τ) ∧
    (∀ (G : Type) [Group G] (c : G), Odd (orderOf c) → ∃ m : ℕ, (c ^ m) ^ 2 = c) ∧
    (∀ (α : Type) [Fintype α] [DecidableEq α] (σ : Perm α),
      ¬ ((σ ^ 2).IsCycle ∧ Even (σ ^ 2).supportFinset.card)) ∧
    ¬ ∀ (n : ℕ) (τ : Perm (Fin n)), ∃ σ : Perm (Fin n), σ ^ 2 = τ := by
  have h2 : ∀ σ : Perm (Fin 2), σ ^ 2 = 1 := by decide
  have h2' : ¬ ∃ σ : Perm (Fin 2), σ ^ 2 = swap 0 1 := by decide
  have h4 : ∀ τ : Perm (Fin 4), (∃ σ : Perm (Fin 4), σ ^ 2 = τ) ↔
      τ = 1 ∨ τ.cycleType = {3} ∨ τ.cycleType = {2, 2} := by decide +kernel
  have n24 : ∀ τ : Perm (Fin 4), τ.cycleType = {2} ∨ τ.cycleType = {4} →
      ¬ ∃ σ, σ ^ 2 = τ := by decide +kernel
  refine ⟨h2, h2', h4, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, n24, ?_, ?_, fun h => h2' (h 2 _)⟩
  · intro G _ c ⟨k, hk⟩
    refine ⟨k + 1, ?_⟩
    rw [← pow_mul, show (k + 1) * 2 = orderOf c + 1 by omega, pow_succ,
      pow_orderOf_eq_one, one_mul]
  · intro α _ _ σ ⟨hc, he⟩
    have h1 : sign (σ ^ 2) = 1 := by rw [map_pow, Int.units_sq]
    rw [hc.sign, he.neg_one_pow] at h1
    exact absurd h1 (by decide)

/-- grp.permutations.false-index-n-subgroup-fixes-a-point.witness -/
theorem index_n_fixes_point :
    (∃ e : OnePoint (ZMod 5) ≃ Fin 6,
      ∃ f : Matrix.ProjGenLinGroup (Fin 2) (ZMod 5) →* Perm (Fin 6),
        Function.Injective f ∧
        (∀ g x, f g (e x) = e (g • x)) ∧
        f.range.index = 6 ∧
        (∀ x y : Fin 6, ∃ h ∈ f.range, h x = y) ∧
        ¬ ∃ p : Fin 6, ∀ h ∈ f.range, h p = p) ∧
    ¬ ∀ n : ℕ, 2 ≤ n → ∀ H : Subgroup (Perm (Fin n)), H.index = n →
      ∃ p : Fin n, ∀ h ∈ H, h p = p := by
  open Arche.Lessons.Astra.LinearExceptionalIsomorphisms2 in
  have key : ∃ e : OnePoint (ZMod 5) ≃ Fin 6,
      ∃ f : Matrix.ProjGenLinGroup (Fin 2) (ZMod 5) →* Perm (Fin 6),
        Function.Injective f ∧
        (∀ g x, f g (e x) = e (g • x)) ∧
        f.range.index = 6 ∧
        (∀ x y : Fin 6, ∃ h ∈ f.range, h x = y) ∧
        ¬ ∃ p : Fin 6, ∀ h ∈ f.range, h p = p := by
    obtain ⟨e⟩ := Shared.numbered
    have tr : ∀ x y : Fin 6, ∃ h ∈ (Shared.act e).range, h x = y := by
      intro x y
      have := Shared.transitive e
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Shared.H e) x y
      exact ⟨g.val, g.property, hg⟩
    refine ⟨e, Shared.act e, Shared.faithful e, fun g x => Shared.at_point e g x,
      Shared.idx e, tr, ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨q, ne⟩ := exists_ne p
    obtain ⟨h, hm, hq⟩ := tr p q
    exact ne (hq.symm.trans (hp h hm))
  refine ⟨key, fun all => ?_⟩
  obtain ⟨_, f, _, _, hi, _, nf⟩ := key
  exact nf (all 6 (by norm_num) f.range hi)

/-- A permutation that moves infinitely many points is no product of finitely many
permutations each moving finitely many. -/
lemma not_prod {α : Type*} (σ : Perm α) (hσ : {x | σ x ≠ x}.Infinite)
    (l : List (Perm α)) (hl : ∀ c ∈ l, {x | c x ≠ x}.Finite) : l.prod ≠ σ := by
  have fin : ∀ l : List (Perm α), (∀ c ∈ l, {x | c x ≠ x}.Finite) →
      {x | l.prod x ≠ x}.Finite := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      refine ((h a (by simp)).union (ih fun c hc => h c (by simp [hc]))).subset fun x hx => ?_
      by_cases hb : l.prod x = x
      · left
        show a x ≠ x
        intro ha
        apply hx
        rw [List.prod_cons, Perm.mul_apply, hb, ha]
      · exact Or.inr hb
  intro e
  exact hσ (e ▸ fin l hl)

/-- The permutation exchanging `2j` and `2j+1`. -/
def t : Perm ℤ where
  toFun n := if n % 2 = 0 then n + 1 else n - 1
  invFun n := if n % 2 = 0 then n + 1 else n - 1
  left_inv n := by
    dsimp only
    split_ifs <;> omega
  right_inv n := by
    dsimp only
    split_ifs <;> omega

lemma t_apply (n : ℤ) : t n = if n % 2 = 0 then n + 1 else n - 1 := rfl

/-- grp.permutations.false-infinite-decomposition.witness -/
theorem infinite_decomposition :
    ∃ s : Perm ℤ, (∀ n, s n = n + 1) ∧ (∀ n, s.symm n = n - 1) ∧ (∀ n, s n ≠ n) ∧
      (∀ x y : ℤ, s.SameCycle x y) ∧ (∀ (n : ℤ) (k : ℕ), 1 ≤ k → (s ^ k) n = n + k ∧ (s ^ k) n ≠ n) ∧
      (∀ l : List (Perm ℤ), (∀ c ∈ l, {x | c x ≠ x}.Finite) → l.prod ≠ s) ∧
    (∀ j : ℤ, t (2 * j) = 2 * j + 1 ∧ t (2 * j + 1) = 2 * j) ∧
      (∀ x : ℤ, {y | t.SameCycle x y} = {x, t x} ∧ t x ≠ x) ∧
      {O : Set ℤ | ∃ x, O = {y | t.SameCycle x y}}.Infinite ∧
      (∀ l : List (Perm ℤ), (∀ c ∈ l, {x | c x ≠ x}.Finite) → l.prod ≠ t) ∧
    ¬ ∀ (α : Type) (σ : Perm α), ∃ l : List (Perm α),
      (∀ c ∈ l, c.IsCycle ∧ {x | c x ≠ x}.Finite) ∧ l.prod = σ := by
  have pw : ∀ (k : ℕ) (n : ℤ), ((Equiv.addRight (1 : ℤ)) ^ k) n = n + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro n
      rw [pow_succ, Perm.mul_apply, ih]
      show n + 1 + (k : ℤ) = n + ((k + 1 : ℕ) : ℤ)
      push_cast
      ring
  have zpw : ∀ (k n : ℤ), ((Equiv.addRight (1 : ℤ)) ^ k) n = n + k := by
    intro k n
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [zpow_natCast, pw]
    · rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, pw]
      omega
  have smov : ∀ l : List (Perm ℤ), (∀ c ∈ l, {x | c x ≠ x}.Finite) →
      l.prod ≠ Equiv.addRight (1 : ℤ) := by
    refine fun l hl => not_prod _ ?_ l hl
    have : {x : ℤ | (Equiv.addRight (1 : ℤ)) x ≠ x} = Set.univ := by
      ext x; simp
    rw [this]
    exact Set.infinite_univ
  have tne : ∀ x : ℤ, t x ≠ x := by
    intro x
    rw [t_apply]
    split_ifs <;> omega
  have tt : ∀ x : ℤ, t (t x) = x := fun x => t.left_inv x
  have orb : ∀ x y : ℤ, t.SameCycle x y ↔ y = x ∨ y = t x := by
    intro x y
    constructor
    · rintro ⟨k, rfl⟩
      have sq : t ^ (2 : ℤ) = 1 := by
        rw [zpow_two]
        ext z
        simp [tt]
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · left
        rw [zpow_mul, sq, one_zpow, Perm.one_apply]
      · right
        rw [zpow_add, zpow_mul, sq, one_zpow, one_mul, zpow_one]
    · rintro (h | h)
      · rw [h]
      · exact ⟨1, by rw [zpow_one, h]⟩
  refine ⟨Equiv.addRight 1, fun n => rfl, fun n => by simp [sub_eq_add_neg], fun n => by simp,
    fun x y => ⟨y - x, by rw [zpw]; omega⟩,
    fun n k hk => ⟨pw k n, by rw [pw]; omega⟩, smov, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    constructor
    · rw [t_apply, ite_eq_left (by omega)]
    · rw [t_apply, ite_eq_right (by omega)]
      omega
  · intro x
    refine ⟨?_, tne x⟩
    ext y
    exact orb x y
  · refine Set.infinite_of_injective_forall_mem
      (f := fun j : ℕ => {y | t.SameCycle (2 * (j : ℤ)) y}) ?_ (fun j => ⟨_, rfl⟩)
    intro i j h
    have hm : (2 * (i : ℤ)) ∈ {y | t.SameCycle (2 * (j : ℤ)) y} := by
      have h' : {y | t.SameCycle (2 * (i : ℤ)) y} = {y | t.SameCycle (2 * (j : ℤ)) y} := h
      rw [← h']
      exact SameCycle.refl _ _
    rcases (orb _ _).1 hm with h1 | h1
    · omega
    · rw [t_apply, ite_eq_left (by omega)] at h1
      omega
  · refine fun l hl => not_prod _ ?_ l hl
    have : {x : ℤ | t x ≠ x} = Set.univ := by
      ext x; simp [tne]
    rw [this]
    exact Set.infinite_univ
  · intro all
    obtain ⟨l, hl, e⟩ := all ℤ (Equiv.addRight 1)
    exact smov l (fun c hc => (hl c hc).2) e

/-- grp.permutations.false-isomorphic-subgroups-of-sn-are-conjugate.witness -/
theorem isomorphic_not_conjugate :
    let a : Perm (Fin 4) := swap 0 1
    let b : Perm (Fin 4) := swap 0 1 * swap 2 3
    Nat.card (Subgroup.zpowers a) = 2 ∧ Nat.card (Subgroup.zpowers b) = 2 ∧
    Nonempty (Subgroup.zpowers a ≃* Multiplicative (ZMod 2)) ∧
    Nonempty (Subgroup.zpowers b ≃* Multiplicative (ZMod 2)) ∧
    (∀ g x : Perm (Fin 4), (g * x * g⁻¹).cycleType = x.cycleType) ∧
    (∀ g : Perm (Fin 4), g * a * g⁻¹ ≠ b) ∧
    (¬ ∃ g : Perm (Fin 4), (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers b) ∧
    ¬ ∀ (n : ℕ) (H K : Subgroup (Perm (Fin n))), Nonempty (H ≃* K) →
      ∃ g : Perm (Fin n), H.map (MulAut.conj g).toMonoidHom = K := by
  intro a b
  have two : ∀ x : Perm (Fin 4), x ^ 2 = 1 → x ≠ 1 → Nat.card (Subgroup.zpowers x) = 2 :=
    fun x h1 h2 => (Nat.card_zpowers x).trans (orderOf_eq_prime h1 h2)
  have ha : Nat.card (Subgroup.zpowers a) = 2 := two a (by decide) (by decide)
  have hb : Nat.card (Subgroup.zpowers b) = 2 := two b (by decide) (by decide)
  have iso : ∀ x : Perm (Fin 4), Nat.card (Subgroup.zpowers x) = 2 →
      Nonempty (Subgroup.zpowers x ≃* Multiplicative (ZMod 2)) := by
    intro x hx
    exact ⟨mulEquivOfPrimeCardEq (p := 2) hx (by simp)⟩
  have ne : ∀ g : Perm (Fin 4), g * a * g⁻¹ ≠ b := by
    intro g h
    have := congrArg cycleType h
    rw [cycleType_conj] at this
    exact absurd this (by decide)
  have nc : ¬ ∃ g : Perm (Fin 4), (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom =
      Subgroup.zpowers b := by
    rintro ⟨g, hg⟩
    have mem : g * a * g⁻¹ ∈ Subgroup.zpowers b :=
      hg ▸ Subgroup.mem_map_of_mem _ (Subgroup.mem_zpowers a)
    rw [mem_zpowers_iff_mem_range_orderOf, orderOf_eq_prime (p := 2)
      (show b ^ 2 = 1 by decide) (show b ≠ 1 by decide), Finset.mem_image] at mem
    obtain ⟨k, hk, e⟩ := mem
    rw [Finset.mem_range] at hk
    interval_cases k
    · rw [pow_zero] at e
      have : a = 1 := by
        have h' := congrArg (fun z => g⁻¹ * z * g) e
        simpa [mul_assoc] using h'.symm
      exact absurd this (by decide)
    · rw [pow_one] at e
      exact ne g e.symm
  refine ⟨ha, hb, iso a ha, iso b hb, fun g x => cycleType_conj, ne, nc, fun all => ?_⟩
  obtain ⟨u⟩ := iso a ha
  obtain ⟨v⟩ := iso b hb
  exact nc (all 4 _ _ ⟨u.trans v.symm⟩)

/-- grp.permutations.false-k-cycles-generate-an.witness -/
theorem k_cycles_generate :
    (∀ σ : Perm (Fin 4), σ.IsCycle → σ.supportFinset.card = 4 → sign σ = -1) ∧
    Subgroup.closure {σ : Perm (Fin 4) | σ.IsCycle ∧ σ.supportFinset.card = 4} = ⊤ ∧
    ¬ Subgroup.closure {σ : Perm (Fin 4) | σ.IsCycle ∧ σ.supportFinset.card = 4} ≤
      alternatingGroup (Fin 4) ∧
    (∀ n k : ℕ, 2 ≤ k → k ≤ n →
      ((∀ σ : Perm (Fin n), σ.IsCycle → σ.supportFinset.card = k →
        σ ∈ alternatingGroup (Fin n)) ↔ Odd k)) ∧
    ¬ ∀ n k : ℕ, 3 ≤ k → k ≤ n →
      Subgroup.closure {σ : Perm (Fin n) | σ.IsCycle ∧ σ.supportFinset.card = k} =
        alternatingGroup (Fin n) := by
  have odd4 : ∀ σ : Perm (Fin 4), σ.IsCycle → σ.supportFinset.card = 4 → sign σ = -1 := by
    intro σ h h4
    rw [h.sign, h4]
    decide
  set S := {σ : Perm (Fin 4) | σ.IsCycle ∧ σ.supportFinset.card = 4} with hS
  have mem : ∀ σ : Perm (Fin 4), σ.cycleType = {4} → σ ∈ S := by
    intro σ h
    have hc : σ.IsCycle := card_cycleType_eq_one.1 (by rw [h]; rfl)
    refine ⟨hc, ?_⟩
    rw [← sum_cycleType, h]
    rfl
  have gen : ∀ i : Fin 3, ∃ σ τ υ : Perm (Fin 4), σ.cycleType = {4} ∧ τ.cycleType = {4} ∧
      υ.cycleType = {4} ∧ σ * τ * υ = swap i.castSucc i.succ := by decide +kernel
  have top : Subgroup.closure S = ⊤ := by
    rw [eq_top_iff, ← Subgroup.toSubmonoid_le]
    change (⊤ : Submonoid (Perm (Fin 4))) ≤ (Subgroup.closure S).toSubmonoid
    rw [← mclosure_swap_castSucc_succ 3, Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨σ, τ, υ, h1, h2, h3, e⟩ := gen i
    change swap i.castSucc i.succ ∈ Subgroup.closure S
    rw [← e]
    exact mul_mem (mul_mem (Subgroup.subset_closure (mem _ h1))
      (Subgroup.subset_closure (mem _ h2))) (Subgroup.subset_closure (mem _ h3))
  have nle : ¬ Subgroup.closure S ≤ alternatingGroup (Fin 4) := by
    rw [top]
    intro h
    have := h (Subgroup.mem_top (swap (0 : Fin 4) 1))
    rw [mem_alternatingGroup, sign_swap (by decide)] at this
    exact absurd this (by decide)
  refine ⟨odd4, top, nle, ?_, fun all => nle (all 4 4 (by norm_num) le_rfl).le⟩
  intro n k hk hn
  constructor
  · intro h
    have : ∃ σ : Perm (Fin n), σ.IsCycle ∧ σ.supportFinset.card = k := by
      have nd : (List.finRange k |>.map (Fin.castLE hn)).Nodup :=
        (List.nodup_finRange k).map (Fin.castLE_injective hn)
      refine ⟨(List.finRange k |>.map (Fin.castLE hn)).formPerm,
        List.isCycle_formPerm nd (by simpa using hk), ?_⟩
      rw [List.supportFinset_formPerm_of_nodup _ nd, List.toFinset_card_of_nodup nd]
      · simp
      · intro x hx
        have := congrArg List.length hx
        simp at this
        omega
    obtain ⟨σ, hc, hs⟩ := this
    have := h σ hc hs
    rw [mem_alternatingGroup, hc.sign, hs] at this
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow] at this
      exact absurd this (by decide)
    · exact ho
  · intro ho σ hc hs
    rw [mem_alternatingGroup, hc.sign, hs, ho.neg_one_pow, neg_neg]

/-- grp.permutations.false-lcm-for-overlapping-cycles.witness -/
theorem lcm_overlapping :
    let a : Perm (Fin 3) := swap 0 1
    let b : Perm (Fin 3) := swap 1 2
    let c : Perm (Fin 5) := c[0, 1, 2]
    let d : Perm (Fin 5) := c[2, 3, 4]
    a * b = c[0, 1, 2] ∧ orderOf (a * b) = 3 ∧ Nat.lcm 2 2 = 2 ∧
    c.cycleType = {3} ∧ d.cycleType = {3} ∧ c * d = c[0, 1, 2, 3, 4] ∧
    orderOf (c * d) = 5 ∧ Nat.lcm 3 3 = 3 ∧
    ¬ ∀ (n : ℕ) (l : List (Perm (Fin n))), (∀ x ∈ l, x.IsCycle) →
      orderOf l.prod = (l.map fun x => x.supportFinset.card).foldr Nat.lcm 1 := by
  intro a b c d
  have o3 : orderOf (a * b) = 3 := orderOf_eq_prime (by decide) (by decide)
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have o5 : orderOf (c * d) = 5 := orderOf_eq_prime (by decide) (by decide)
  refine ⟨by decide, o3, by decide, by decide, by decide, by decide, o5, by decide, fun all => ?_⟩
  have := all 3 [a, b] (by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact isCycle_swap (by decide)
    · exact isCycle_swap (by decide))
  rw [show [a, b].prod = a * b by simp, o3] at this
  exact absurd this (by decide)

def d1 : Perm (Fin 4) := swap 0 1 * swap 2 3
def d2 : Perm (Fin 4) := swap 0 2 * swap 1 3
def d3 : Perm (Fin 4) := swap 0 3 * swap 1 2

def V : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = d1 ∨ x = d2 ∨ x = d3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ x y : Perm (Fin 4), (x = 1 ∨ x = d1 ∨ x = d2 ∨ x = d3) →
        (y = 1 ∨ y = d1 ∨ y = d2 ∨ y = d3) →
        (x * y = 1 ∨ x * y = d1 ∨ x * y = d2 ∨ x * y = d3) := by decide +kernel
    exact fun {x y} hx hy => h x y hx hy
  inv_mem' := by
    have h : ∀ x : Perm (Fin 4), (x = 1 ∨ x = d1 ∨ x = d2 ∨ x = d3) →
        (x⁻¹ = 1 ∨ x⁻¹ = d1 ∨ x⁻¹ = d2 ∨ x⁻¹ = d3) := by decide +kernel
    exact fun {x} hx => h x hx

def K : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = d1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have h : ∀ x y : Perm (Fin 4), (x = 1 ∨ x = d1) → (y = 1 ∨ y = d1) →
        (x * y = 1 ∨ x * y = d1) := by decide +kernel
    exact fun {x y} hx hy => h x y hx hy
  inv_mem' := by
    have h : ∀ x : Perm (Fin 4), (x = 1 ∨ x = d1) → (x⁻¹ = 1 ∨ x⁻¹ = d1) := by decide +kernel
    exact fun {x} hx => h x hx

instance : DecidablePred (· ∈ V) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = d1 ∨ x = d2 ∨ x = d3))
instance : DecidablePred (· ∈ K) := fun x => inferInstanceAs (Decidable (x = 1 ∨ x = d1))

/-- grp.permutations.false-normal-in-normal-in-a4.witness -/
theorem normal_in_normal :
    (K < V ∧ V < alternatingGroup (Fin 4) ∧ alternatingGroup (Fin 4) < ⊤ ∧ ⊥ < K) ∧
    (K.subgroupOf V).Normal ∧ (V.subgroupOf (alternatingGroup (Fin 4))).Normal ∧
    (alternatingGroup (Fin 4)).Normal ∧
    ((∀ a ∈ K, ∀ b ∈ K, a * b * a⁻¹ * b⁻¹ = 1) ∧
      (∀ a ∈ V, ∀ b ∈ V, a * b = b * a) ∧
      (∀ a ∈ V, ∀ b ∈ V, a * b * a⁻¹ * b⁻¹ ∈ K) ∧
      (∀ a ∈ alternatingGroup (Fin 4), ∀ b ∈ alternatingGroup (Fin 4), a * b * a⁻¹ * b⁻¹ ∈ V) ∧
      (∀ a b : Perm (Fin 4), a * b * a⁻¹ * b⁻¹ ∈ alternatingGroup (Fin 4))) ∧
    ((c[0, 1, 2] : Perm (Fin 4)) ∈ alternatingGroup (Fin 4) ∧
      c[0, 1, 2] * d1 * (c[0, 1, 2] : Perm (Fin 4))⁻¹ = d3 ∧
      c[0, 1, 2] * d3 * (c[0, 1, 2] : Perm (Fin 4))⁻¹ = d2 ∧
      c[0, 1, 2] * d2 * (c[0, 1, 2] : Perm (Fin 4))⁻¹ = d1 ∧ d3 ∉ K) ∧
    ¬ (K.subgroupOf (alternatingGroup (Fin 4))).Normal ∧ ¬ K.Normal ∧
    ¬ ∀ (H : Subgroup (alternatingGroup (Fin 4))) (L : Subgroup H), H.Normal → L.Normal →
      (L.map H.subtype).Normal := by
  have kv : K ≤ V := fun x (h : x = 1 ∨ x = d1) => h.elim Or.inl fun h => Or.inr (Or.inl h)
  have va : V ≤ alternatingGroup (Fin 4) := by
    have h : ∀ x : Perm (Fin 4), x ∈ V → sign x = 1 := by decide +kernel
    exact fun x hx => mem_alternatingGroup.2 (h x hx)
  have nKV : (K.subgroupOf V).Normal := by
    have h : ∀ x g : Perm (Fin 4), x ∈ V → g ∈ V → x ∈ K → g * x * g⁻¹ ∈ K := by decide +kernel
    exact ⟨fun x hx g => h x.1 g.1 x.2 g.2 hx⟩
  have nVA : (V.subgroupOf (alternatingGroup (Fin 4))).Normal := by
    have h : ∀ x g : Perm (Fin 4), x ∈ V → g * x * g⁻¹ ∈ V := by decide +kernel
    exact ⟨fun x hx g => h x.1 g.1 hx⟩
  have nK : ¬ (K.subgroupOf (alternatingGroup (Fin 4))).Normal := by
    intro n
    have := n.conj_mem ⟨d1, va (kv (Or.inr rfl))⟩ (show d1 ∈ K from Or.inr rfl)
      ⟨c[0, 1, 2], by rw [mem_alternatingGroup]; decide⟩
    have h' : c[0, 1, 2] * d1 * (c[0, 1, 2] : Perm (Fin 4))⁻¹ ∈ K := this
    exact absurd h' (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, nKV, nVA, inferInstance, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, nK, ?_, ?_⟩
  · exact lt_of_le_not_ge kv fun h =>
      absurd (h (show d2 ∈ V from Or.inr (Or.inr (Or.inl rfl)))) (by decide)
  · refine lt_of_le_not_ge va fun h => ?_
    have m : (c[0, 1, 2] : Perm (Fin 4)) ∈ alternatingGroup (Fin 4) := by
      rw [mem_alternatingGroup]; decide
    exact absurd (h m) (by decide)
  · refine lt_top_iff_ne_top.2 fun h => ?_
    have m : (swap 0 1 : Perm (Fin 4)) ∈ alternatingGroup (Fin 4) := h ▸ Subgroup.mem_top _
    rw [mem_alternatingGroup, sign_swap (by decide)] at m
    exact absurd m (by decide)
  · refine bot_lt_iff_ne_bot.2 fun h => ?_
    have m : d1 ∈ (⊥ : Subgroup (Perm (Fin 4))) := h ▸ (show d1 ∈ K from Or.inr rfl)
    exact absurd (Subgroup.mem_bot.1 m) (by decide)
  · have h : ∀ a b : Perm (Fin 4), a ∈ K → b ∈ K → a * b * a⁻¹ * b⁻¹ = 1 := by decide +kernel
    exact fun a ha b hb => h a b ha hb
  · have h : ∀ a b : Perm (Fin 4), a ∈ V → b ∈ V → a * b = b * a := by decide +kernel
    exact fun a ha b hb => h a b ha hb
  · have h : ∀ a b : Perm (Fin 4), a ∈ V → b ∈ V → a * b * a⁻¹ * b⁻¹ ∈ K := by decide +kernel
    exact fun a ha b hb => h a b ha hb
  · have h : ∀ a b : Perm (Fin 4), sign a = 1 → sign b = 1 → a * b * a⁻¹ * b⁻¹ ∈ V := by
      decide +kernel
    exact fun a ha b hb => h a b (mem_alternatingGroup.1 ha) (mem_alternatingGroup.1 hb)
  · have h : ∀ a b : Perm (Fin 4), sign (a * b * a⁻¹ * b⁻¹) = 1 := by decide +kernel
    exact fun a b => mem_alternatingGroup.2 (h a b)
  · refine ⟨by rw [mem_alternatingGroup]; decide, by decide, by decide, by decide, by decide⟩
  · intro n
    have := n.conj_mem d1 (Or.inr rfl) c[0, 1, 2]
    exact absurd this (by decide)
  · intro all
    have := all (V.subgroupOf (alternatingGroup (Fin 4)))
      ((K.subgroupOf (alternatingGroup (Fin 4))).subgroupOf _) nVA
      ⟨fun x hx g => by
        have h : ∀ x g : Perm (Fin 4), x ∈ V → g ∈ V → x ∈ K → g * x * g⁻¹ ∈ K := by
          decide +kernel
        exact h x.1.1 g.1.1 x.2 g.2 hx⟩
    rw [Subgroup.map_subgroupOf_eq_of_le] at this
    · exact nK this
    · exact fun x hx => kv hx

/-- grp.permutations.false-normal-subgroup-contains-all-elements-of-order-p.witness -/
theorem normal_contains_order_p :
    ∃ N : Subgroup V, ∃ _ : N.Normal,
      (∀ x : V, x ∈ N ↔ x.1 = 1 ∨ x.1 = d1) ∧
      (∀ a b : V, a * b = b * a) ∧
      Nat.card V = 4 ∧ Nat.card N = 2 ∧ 2 ∣ Nat.card N ∧ N.index = 2 ∧
      (∀ x : V, x.1 = d2 ∨ x.1 = d3 → orderOf x = 2 ∧ x ∉ N ∧ orderOf (x : V ⧸ N) = 2) ∧
      (∀ (G : Type) [Group G] [Finite G] (M : Subgroup G) (p : ℕ), p.Prime → p ∣ Nat.card G →
        ¬ p ^ 2 ∣ Nat.card G → (p ∣ Nat.card M ↔ ¬ p ∣ M.index)) ∧
      (5 ∣ 60 ∧ ¬ 5 ^ 2 ∣ 60) ∧
      ¬ ∀ (G : Type) [Group G] [Finite G] (M : Subgroup G), M.Normal → ∀ p : ℕ, p.Prime →
        p ∣ Nat.card M → ∀ x : G, orderOf x = p → x ∈ M := by
  have comm : ∀ a b : V, a * b = b * a := by
    have h : ∀ a b : Perm (Fin 4), a ∈ V → b ∈ V → a * b = b * a := by decide +kernel
    exact fun a b => Subtype.ext (h a.1 b.1 a.2 b.2)
  let N : Subgroup V := K.subgroupOf V
  have : DecidablePred (· ∈ N) := fun x => inferInstanceAs (Decidable (x.1 ∈ K))
  have nN : N.Normal := ⟨fun x hx g => by
    rw [comm g x, mul_inv_cancel_right]; exact hx⟩
  have cV : Nat.card V = 4 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have cN : Nat.card N = 2 := by
    have kv : K ≤ V := fun x (h : x = 1 ∨ x = d1) => h.elim Or.inl fun h => Or.inr (Or.inl h)
    refine (Nat.card_congr (Subgroup.subgroupOfEquivOfLe kv).toEquiv).trans ?_
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have iN : N.index = 2 := by
    have := N.card_mul_index
    rw [cN, cV] at this
    omega
  have el : ∀ x : V, x.1 = d2 ∨ x.1 = d3 →
      orderOf x = 2 ∧ x ∉ N ∧ orderOf (x : V ⧸ N) = 2 := by
    intro x hx
    have sq : x ^ 2 = 1 := by
      apply Subtype.ext
      rcases hx with h | h <;> rw [SubmonoidClass.coe_pow, h] <;> decide
    have ne : x ≠ 1 := by
      rintro rfl
      rcases hx with h | h <;> exact absurd h (by decide)
    have nm : x ∉ N := by
      intro m
      have m' : x.1 ∈ K := m
      rcases hx with h | h <;> rw [h] at m' <;> exact absurd m' (by decide)
    refine ⟨orderOf_eq_prime sq ne, nm, orderOf_eq_prime ?_ ?_⟩
    · rw [← QuotientGroup.mk_pow, sq, QuotientGroup.mk_one]
    · rw [Ne, QuotientGroup.eq_one_iff]
      exact nm
  refine ⟨N, nN, fun x => Iff.rfl, comm, cV, cN, by rw [cN], iN, el, ?_, by norm_num, ?_⟩
  · intro G _ _ M p hp hd h2
    have e := M.card_mul_index
    constructor
    · intro h1 h3
      apply h2
      rw [← e, pow_two]
      exact mul_dvd_mul h1 h3
    · intro h3
      rw [← e] at hd
      exact (hp.dvd_mul.1 hd).resolve_right h3
  · intro all
    have m : d2 ∈ V := Or.inr (Or.inr (Or.inl rfl))
    have h := el ⟨d2, m⟩ (Or.inl rfl)
    exact h.2.1 (all V N nN 2 Nat.prime_two (by rw [cN]) _ h.1)

end Arche.Lessons.Sol.L3.B22
