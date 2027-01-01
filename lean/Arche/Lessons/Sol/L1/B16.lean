import Mathlib

/-!
# Solutions of exercises on cyclic groups and exponents
-/

namespace Arche.Lessons.Sol.L1.B16

open scoped Equiv.Perm

/-- Atom `x.grp.foundations.cyclic-groups.17.solution`. -/
theorem isomorphisms_of_zmod :
    (∀ (n : ℕ) [NeZero n],
      (∀ (k : ℤ) (x y : ZMod n), (k : ZMod n) * (x + y) = k * x + k * y) ∧
      (∀ k : ℤ, Function.Bijective (fun x : ZMod n => (k : ZMod n) * x) ↔ Int.gcd k n = 1) ∧
      (∀ f : ZMod n ≃+ ZMod n, ∃! k : ℕ, k < n ∧ ∀ x, f x = (k : ZMod n) * x) ∧
      (∀ (f : ZMod n ≃+ ZMod n) (k : ℕ), k < n → f 1 = (k : ZMod n) →
        (∀ x, f x = (k : ZMod n) * x) ∧ Nat.Coprime k n) ∧
      (∀ k : ℕ, Nat.Coprime k n → ∃ f : ZMod n ≃+ ZMod n, ∀ x, f x = (k : ZMod n) * x) ∧
      Nat.card (ZMod n ≃+ ZMod n) = ((Finset.range n).filter (fun k => Nat.Coprime n k)).card ∧
      (∀ k : ℕ, AddSubgroup.zmultiples (k : ZMod n) = ⊤ ↔ Nat.Coprime k n)) ∧
    (∀ f : ZMod 12 ≃+ ZMod 12, (∀ x, f x = x) ∨ (∀ x, f x = 5 * x) ∨ (∀ x, f x = 7 * x) ∨
      (∀ x, f x = 11 * x)) ∧
    (∀ k ∈ ({1, 5, 7, 11} : Finset (ZMod 12)),
      (∃ f : ZMod 12 ≃+ ZMod 12, ∀ x, f x = k * x) ∧ ∀ x : ZMod 12, k * (k * x) = x) := by
  have bij : ∀ (n : ℕ) [NeZero n] (k : ℤ),
      Function.Bijective (fun x : ZMod n => (k : ZMod n) * x) ↔ Int.gcd k n = 1 := by
    intro n _ k
    have h1 : Function.Bijective (fun x : ZMod n => (k : ZMod n) * x) ↔ IsUnit (k : ZMod n) := by
      rw [← Finite.injective_iff_bijective]
      constructor
      · intro h
        obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 h 1
        exact IsUnit.of_mul_eq_one y hy
      · intro h a b hab
        exact h.mul_left_cancel hab
    rw [h1, ZMod.isUnit_intCast_iff_isCoprime, isCoprime_comm, Int.isCoprime_iff_gcd_eq_one]
  have hf : ∀ (n : ℕ) [NeZero n] (f : ZMod n ≃+ ZMod n) (x : ZMod n), f x = f 1 * x := by
    intro n _ f x
    have h := map_nsmul f x.val (1 : ZMod n)
    simp only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] at h
    rw [h, mul_comm]
  have cop : ∀ (n : ℕ) [NeZero n] (k : ℕ),
      Function.Bijective (fun x : ZMod n => (k : ZMod n) * x) ↔ Nat.Coprime k n := by
    intro n _ k
    have := bij n (k : ℤ)
    simpa [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using this
  have mk : ∀ (n : ℕ) [NeZero n] (k : ℕ), Nat.Coprime k n →
      ∃ f : ZMod n ≃+ ZMod n, ∀ x, f x = (k : ZMod n) * x := by
    intro n _ k hk
    refine ⟨AddEquiv.ofBijective (AddMonoidHom.mulLeft (k : ZMod n)) ((cop n k).2 hk), fun x => rfl⟩
  have part : ∀ (n : ℕ) [NeZero n] (f : ZMod n ≃+ ZMod n) (k : ℕ), k < n → f 1 = (k : ZMod n) →
      (∀ x, f x = (k : ZMod n) * x) ∧ Nat.Coprime k n := by
    intro n _ f k _ h1
    have h : ∀ x, f x = (k : ZMod n) * x := fun x => by rw [hf n f x, h1]
    refine ⟨h, (cop n k).1 ?_⟩
    have e : (fun x : ZMod n => (k : ZMod n) * x) = f := funext fun x => (h x).symm
    rw [e]; exact f.bijective
  have uniq : ∀ (n : ℕ) [NeZero n] (f : ZMod n ≃+ ZMod n),
      ∃! k : ℕ, k < n ∧ ∀ x, f x = (k : ZMod n) * x := by
    intro n _ f
    refine ⟨(f 1).val, ⟨ZMod.val_lt _, fun x => by rw [ZMod.natCast_zmod_val]; exact hf n f x⟩, ?_⟩
    rintro k ⟨hk, h⟩
    have h1 := h 1
    rw [mul_one] at h1
    rw [h1, ZMod.val_natCast_of_lt hk]
  refine ⟨?_, ?_, ?_⟩
  · intro n _
    refine ⟨fun k x y => mul_add _ _ _, bij n, uniq n, part n, mk n, ?_, ?_⟩
    · have val : ∀ f : ZMod n ≃+ ZMod n, (f 1).val ∈
          (Finset.range n).filter (fun k => Nat.Coprime n k) := by
        intro f
        have := (part n f (f 1).val (ZMod.val_lt _) (by rw [ZMod.natCast_zmod_val])).2
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨ZMod.val_lt _, this.symm⟩
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_eq_of_bijective (fun f => ⟨(f 1).val, val f⟩) ⟨?_, ?_⟩
      · intro f g h
        have h1 : f 1 = g 1 := ZMod.val_injective n (congrArg Subtype.val h)
        ext x
        rw [hf n f x, hf n g x, h1]
      · rintro ⟨k, hk⟩
        rw [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨f, h⟩ := mk n k hk.2.symm
        refine ⟨f, Subtype.ext ?_⟩
        show (f 1).val = k
        rw [h, mul_one, ZMod.val_natCast_of_lt hk.1]
    · intro k
      rw [← cop n k]
      constructor
      · intro h
        refine Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 fun y => ?_)
        have hy : y ∈ AddSubgroup.zmultiples (k : ZMod n) := h ▸ AddSubgroup.mem_top y
        obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
        exact ⟨(m : ZMod n), by rw [← hm, zsmul_eq_mul, mul_comm]⟩
      · intro h
        rw [eq_top_iff]
        intro y _
        obtain ⟨x, hx⟩ := h.2 y
        refine AddSubgroup.mem_zmultiples_iff.2 ⟨(x.val : ℤ), ?_⟩
        rw [natCast_zsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
        exact hx
  · intro f
    have h := (part 12 f (f 1).val (ZMod.val_lt _) (by rw [ZMod.natCast_zmod_val])).2
    have key : ∀ a : ZMod 12, Nat.Coprime a.val 12 → a = 1 ∨ a = 5 ∨ a = 7 ∨ a = 11 := by
      unfold Nat.Coprime; decide
    rcases key _ h with e | e | e | e
    · exact Or.inl fun x => by rw [hf 12 f x, e, one_mul]
    · exact Or.inr (Or.inl fun x => by rw [hf 12 f x, e])
    · exact Or.inr (Or.inr (Or.inl fun x => by rw [hf 12 f x, e]))
    · exact Or.inr (Or.inr (Or.inr fun x => by rw [hf 12 f x, e]))
  · intro k hk
    have inv : ∀ k ∈ ({1, 5, 7, 11} : Finset (ZMod 12)),
        Nat.Coprime k.val 12 ∧ ∀ x : ZMod 12, k * (k * x) = x := by
      unfold Nat.Coprime; decide
    obtain ⟨h1, h2⟩ := inv k hk
    refine ⟨?_, h2⟩
    obtain ⟨f, h⟩ := mk 12 k.val h1
    exact ⟨f, fun x => by rw [h, ZMod.natCast_zmod_val]⟩

/-- Atom `x.grp.foundations.cyclic-groups.18.solution`. -/
theorem commuting_coprime_orders :
    (∀ (G : Type*) [Group G] (a b : G) (m n : ℕ), Commute a b → orderOf a = m → orderOf b = n →
      0 < m → 0 < n → Nat.Coprime m n →
      orderOf (a * b) = m * n ∧ Subgroup.closure {a, b} = Subgroup.zpowers (a * b) ∧
      IsCyclic (Subgroup.closure ({a, b} : Set G)) ∧
      Nat.card (Subgroup.closure ({a, b} : Set G)) = m * n) ∧
    (∃ a b : Equiv.Perm (Fin 3), orderOf a = 2 ∧ orderOf b = 3 ∧ ¬ Commute a b ∧
      Subgroup.closure {a, b} = ⊤ ∧ ¬ IsCyclic (Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3))))) := by
  refine ⟨?_, ?_⟩
  · intro G _ a b m n hc ha hb hm hn hco
    have hab : orderOf (a * b) = m * n := by
      rw [hc.orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [ha, hb]), ha, hb]
    have hfa : IsOfFinOrder a := orderOf_pos_iff.1 (ha ▸ hm)
    have hfb : IsOfFinOrder b := orderOf_pos_iff.1 (hb ▸ hn)
    have hfab : IsOfFinOrder (a * b) := orderOf_pos_iff.1 (hab ▸ Nat.mul_pos hm hn)
    -- a and b are powers of ab
    have mem : ∀ (x y : G) (p q : ℕ), Commute x y → x ^ p = 1 → y ^ q = 1 → Nat.Coprime p q →
        x ∈ Subgroup.zpowers (x * y) := by
      intro x y p q hxy hx hy hpq
      have hb' := Nat.gcd_eq_gcd_ab q p
      rw [Nat.Coprime.symm hpq] at hb'
      have : (x * y) ^ ((q : ℤ) * Nat.gcdA q p) = x := by
        rw [hxy.mul_zpow]
        have h1 : y ^ ((q : ℤ) * Nat.gcdA q p) = 1 := by
          rw [zpow_mul, zpow_natCast, hy, one_zpow]
        have h2 : (q : ℤ) * Nat.gcdA q p = 1 - (p : ℤ) * Nat.gcdB q p := by
          push_cast at hb'; omega
        rw [h1, mul_one, h2, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hx, one_zpow, inv_one,
          mul_one]
      exact ⟨_, this⟩
    have hma : a ^ m = 1 := ha ▸ pow_orderOf_eq_one a
    have hnb : b ^ n = 1 := hb ▸ pow_orderOf_eq_one b
    have m1 : a ∈ Subgroup.zpowers (a * b) := mem a b m n hc hma hnb hco
    have m2 : b ∈ Subgroup.zpowers (a * b) := by
      have := mem b a n m hc.symm hnb hma hco.symm
      rwa [← hc.eq] at this
    have eq : Subgroup.closure {a, b} = Subgroup.zpowers (a * b) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro x (rfl | rfl)
        exacts [m1, m2]
      · rw [Subgroup.zpowers_le]
        exact mul_mem (Subgroup.subset_closure (Set.mem_insert _ _))
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    refine ⟨hab, eq, ?_, ?_⟩
    · rw [eq]; infer_instance
    · rw [eq, Nat.card_zpowers, hab]
  · let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := finRotate 3
    have htop : Subgroup.closure {a, b} = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have key : ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ g = a ∨ g = b ∨ g = b * b ∨ g = a * b ∨
          g = b * a := by
        simp only [a, b]; decide
      have ha : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (Set.mem_insert _ _)
      have hb : b ∈ Subgroup.closure {a, b} :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
      rcases key g with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [one_mem _, ha, hb, mul_mem hb hb, mul_mem ha hb, mul_mem hb ha]
    have hnc : ¬ Commute a b := by
      unfold Commute SemiconjBy; simp only [a, b]; decide
    refine ⟨a, b, ?_, ?_, hnc, htop, ?_⟩
    · exact orderOf_eq_prime (by simp only [a]; decide) (by simp only [a]; decide)
    · exact orderOf_eq_prime (by simp only [b]; decide) (by simp only [b]; decide)
    · intro h
      apply hnc
      have := (IsCyclic.commGroup (α := Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin 3))))).mul_comm
        ⟨a, Subgroup.subset_closure (Set.mem_insert _ _)⟩
        ⟨b, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩
      exact congrArg Subtype.val this

lemma three_roots (n : ℕ) (h0 : 1 ≤ n) (h : ¬ (n = 1 ∨ n = 2 ∨ n = 4 ∨
    ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m))) :
    3 ≤ n ∧ ∃ x : (ZMod n)ˣ, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 := by
  have hn3 : 3 ≤ n := by
    by_contra hc
    have : n = 1 ∨ n = 2 := by omega
    exact h (this.elim Or.inl (fun h => Or.inr (Or.inl h)))
  refine ⟨hn3, ?_⟩
  suffices ∃ x : ZMod n, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 by
    obtain ⟨x, h2, h3, h4⟩ := this
    have hu : x * x = 1 := by rw [← pow_two]; exact h2
    refine ⟨⟨x, x, hu, hu⟩, ?_, ?_, ?_⟩
    · ext; simpa using h2
    · intro e; exact h3 (congrArg Units.val e)
    · intro e; exact h4 (by simpa using congrArg Units.val e)
  have crt : ∀ c d : ℕ, n = c * d → Nat.Coprime c d → 3 ≤ c → 3 ≤ d →
      ∃ x : ZMod n, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1 := by
    intro c d e hco hc hd
    subst e
    have : Fact (2 < c) := ⟨by omega⟩
    have : Fact (2 < d) := ⟨by omega⟩
    let φ := ZMod.chineseRemainder hco
    refine ⟨φ.symm (1, -1), ?_, ?_, ?_⟩
    · rw [← map_pow]
      have : ((1, -1) : ZMod c × ZMod d) ^ 2 = 1 := by
        ext <;> simp
      rw [this, map_one]
    · intro e
      have := congrArg φ e
      rw [φ.apply_symm_apply, map_one] at this
      exact ZMod.neg_one_ne_one (n := d) (congrArg Prod.snd this)
    · intro e
      have := congrArg φ e
      rw [φ.apply_symm_apply, map_neg, map_one] at this
      exact ZMod.neg_one_ne_one (n := c) (congrArg Prod.fst this).symm
  obtain ⟨s, u, hu, e⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  by_cases hu1 : u = 1
  · rw [hu1, mul_one] at e
    have hs : 3 ≤ s := by
      by_contra hc
      have : s = 0 ∨ s = 1 ∨ s = 2 := by omega
      rcases this with rfl | rfl | rfl
      · omega
      · omega
      · exact h (Or.inr (Or.inr (Or.inl (by simpa using e))))
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
    have hn : n = 8 * 2 ^ t := by rw [e, pow_add]; ring
    have ht : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    refine ⟨((4 * 2 ^ t + 1 : ℕ) : ZMod n), ?_, ?_, ?_⟩
    · have : (4 * 2 ^ t + 1) ^ 2 = n * (2 * 2 ^ t + 1) + 1 := by rw [hn]; ring
      rw [← Nat.cast_pow, this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        Nat.cast_one]
    · intro hc
      rw [Nat.cast_add, Nat.cast_one, add_eq_right, ZMod.natCast_eq_zero_iff] at hc
      have := Nat.le_of_dvd (by omega) hc
      omega
    · intro hc
      have hc : ((4 * 2 ^ t + 1 + 1 : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_add, hc, Nat.cast_one, neg_add_cancel]
      rw [ZMod.natCast_eq_zero_iff] at hc
      have := Nat.le_of_dvd (by omega) hc
      omega
  · have hp := Nat.minFac_prime hu1
    have hu0 : u ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hu
    obtain ⟨j, w, hw, ew⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 u.minFac hp.ne_one
    set p := u.minFac with hpdef
    have hpodd : Odd p := hu.of_dvd_nat (Nat.minFac_dvd u)
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      have : p ≠ 2 := fun h2 => by rw [h2] at hpodd; exact absurd hpodd (by decide)
      omega
    have hj : 1 ≤ j := by
      by_contra hc
      have : j = 0 := by omega
      rw [this, pow_zero, one_mul] at ew
      exact hw (ew ▸ Nat.minFac_dvd u)
    have hpj : 3 ≤ p ^ j := le_trans hp3 (Nat.le_self_pow (by omega) p)
    have cop2 : ∀ k, Odd k → Nat.Coprime (2 ^ s) k := fun k hk =>
      Nat.Coprime.pow_left s (Nat.coprime_two_left.2 hk)
    by_cases hw1 : w = 1
    · rw [hw1, mul_one] at ew
      have hs : 2 ≤ s := by
        by_contra hc
        have : s = 0 ∨ s = 1 := by omega
        refine h (Or.inr (Or.inr (Or.inr ⟨p, j, hp, hpodd, hj, ?_⟩)))
        rcases this with rfl | rfl
        · left; rw [e, ew]; simp
        · right; rw [e, ew]; simp
      have h4 : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
      exact crt (2 ^ s) (p ^ j) (by rw [e, ew]) (cop2 _ hpodd.pow) (by omega) hpj
    · have hwodd : Odd w := hu.of_dvd_nat (ew ▸ Dvd.intro_left _ rfl)
      have hw3 : 3 ≤ w := by
        obtain ⟨k, hk⟩ := hwodd
        omega
      have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      refine crt (p ^ j) (2 ^ s * w) (by rw [e, ew]; ring) ?_ hpj
        (le_trans hw3 (Nat.le_mul_of_pos_left w h1))
      refine Nat.Coprime.mul_right (cop2 _ hpodd.pow).symm ?_
      exact Nat.Coprime.pow_left j (hp.coprime_iff_not_dvd.2 hw)

/-- Atom `x.grp.foundations.cyclic-groups.19.solution`. -/
theorem units_mod_cyclic :
    (∀ n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 19, 22, 23, 25, 26, 27, 29} :
      Finset ℕ), IsCyclic (ZMod n)ˣ) ∧
    (∀ n ∈ ({8, 12, 15, 16, 20, 21, 24, 28, 30} : Finset ℕ), ¬ IsCyclic (ZMod n)ˣ) ∧
    (∀ n : ℕ, 1 ≤ n → (IsCyclic (ZMod n)ˣ ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m))) ∧
    (∀ n : ℕ, 1 ≤ n → ¬ (n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m)) →
      (∃ x : (ZMod n)ˣ, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1) ∧ (1 : (ZMod n)ˣ) ≠ -1 ∧
      ¬ IsCyclic (ZMod n)ˣ) ∧
    (∀ (G : Type*) [Group G] [Finite G] [IsCyclic G],
      Nat.card {x : G // x ^ 2 = 1} = Nat.gcd 2 (Nat.card G) ∧ Nat.card {x : G // x ^ 2 = 1} ≤ 2) ∧
    ((∃ u : (ZMod 22)ˣ, (u : ZMod 22) = 7 ∧ ∀ x, x ∈ Subgroup.zpowers u) ∧
     (∃ u : (ZMod 23)ˣ, (u : ZMod 23) = 5 ∧ ∀ x, x ∈ Subgroup.zpowers u) ∧
     (∃ u : (ZMod 25)ˣ, (u : ZMod 25) = 2 ∧ ∀ x, x ∈ Subgroup.zpowers u) ∧
     (∃ u : (ZMod 26)ˣ, (u : ZMod 26) = 7 ∧ ∀ x, x ∈ Subgroup.zpowers u) ∧
     (∃ u : (ZMod 27)ˣ, (u : ZMod 27) = 2 ∧ ∀ x, x ∈ Subgroup.zpowers u) ∧
     (∃ u : (ZMod 29)ˣ, (u : ZMod 29) = 2 ∧ ∀ x, x ∈ Subgroup.zpowers u)) ∧
    (Finset.univ.filter (fun x : ZMod 8 => x ^ 2 = 1) = {1, 3, 5, 7} ∧
     (Finset.univ.filter (fun x : ZMod 12 => x ^ 2 = 1)).card = 4 ∧
     Finset.univ.filter (fun x : ZMod 15 => x ^ 2 = 1) = {1, 4, 11, 14} ∧
     Finset.univ.filter (fun x : ZMod 21 => x ^ 2 = 1) = {1, 8, 13, 20} ∧
     (Finset.univ.filter (fun x : ZMod 24 => x ^ 2 = 1)).card = 8 ∧
     2 < (Finset.univ.filter (fun x : ZMod 16 => x ^ 2 = 1)).card ∧
     2 < (Finset.univ.filter (fun x : ZMod 20 => x ^ 2 = 1)).card ∧
     2 < (Finset.univ.filter (fun x : ZMod 28 => x ^ 2 = 1)).card ∧
     2 < (Finset.univ.filter (fun x : ZMod 30 => x ^ 2 = 1)).card) ∧
    ((∀ x : ZMod 1, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 2, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 3, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 4, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 5, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 6, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 7, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 9, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 10, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 11, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 13, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 14, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 17, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 18, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 19, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 22, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 23, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 25, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 26, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧ (∀ x : ZMod 27, x ^ 2 = 1 → x = 1 ∨ x = -1) ∧
     (∀ x : ZMod 29, x ^ 2 = 1 → x = 1 ∨ x = -1)) := by
  have iff : ∀ n : ℕ, 1 ≤ n → (IsCyclic (ZMod n)ˣ ↔ n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m)) := by
    intro n hn
    rw [ZMod.isCyclic_units_iff]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact Or.inr
  have gc : ∀ (G : Type _) [Group G] [Finite G] [IsCyclic G],
      Nat.card {x : G // x ^ 2 = 1} = Nat.gcd 2 (Nat.card G) := by
    intro G _ _ _
    let _ : CommGroup G := IsCyclic.commGroup
    rw [Nat.gcd_comm, ← IsCyclic.card_powMonoidHom_ker G 2]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)
  have no : ∀ n : ℕ, 1 ≤ n → ¬ (n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m)) →
      (∃ x : (ZMod n)ˣ, x ^ 2 = 1 ∧ x ≠ 1 ∧ x ≠ -1) ∧ (1 : (ZMod n)ˣ) ≠ -1 ∧
      ¬ IsCyclic (ZMod n)ˣ := by
    intro n hn h
    obtain ⟨h3, hx⟩ := three_roots n hn h
    have : Fact (2 < n) := ⟨by omega⟩
    refine ⟨hx, ?_, fun hc => h ((iff n hn).1 hc)⟩
    intro e
    exact ZMod.neg_one_ne_one (n := n) (by simpa using (congrArg Units.val e).symm)
  have cyc : ∀ n p m : ℕ, p.Prime → Odd p → 1 ≤ m → (n = p ^ m ∨ n = 2 * p ^ m) →
      IsCyclic (ZMod n)ˣ := by
    intro n p m h1 h2 h3 h4
    rw [ZMod.isCyclic_units_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, m, h1, h2, h3, h4⟩)))
  refine ⟨?_, ?_, iff, no, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have p3 : Nat.Prime 3 := by norm_num
    have p5 : Nat.Prime 5 := by norm_num
    have p7 : Nat.Prime 7 := by norm_num
    have p11 : Nat.Prime 11 := by norm_num
    have p13 : Nat.Prime 13 := by norm_num
    have p17 : Nat.Prime 17 := by norm_num
    have p19 : Nat.Prime 19 := by norm_num
    have p23 : Nat.Prime 23 := by norm_num
    have p29 : Nat.Prime 29 := by norm_num
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (ZMod.isCyclic_units_iff _).2 (by simp)
    · exact (ZMod.isCyclic_units_iff _).2 (by simp)
    · exact cyc 3 3 1 p3 (by decide) le_rfl (by norm_num)
    · exact (ZMod.isCyclic_units_iff _).2 (by simp)
    · exact cyc 5 5 1 p5 (by decide) le_rfl (by norm_num)
    · exact cyc 6 3 1 p3 (by decide) le_rfl (by norm_num)
    · exact cyc 7 7 1 p7 (by decide) le_rfl (by norm_num)
    · exact cyc 9 3 2 p3 (by decide) (by norm_num) (by norm_num)
    · exact cyc 10 5 1 p5 (by decide) le_rfl (by norm_num)
    · exact cyc 11 11 1 p11 (by decide) le_rfl (by norm_num)
    · exact cyc 13 13 1 p13 (by decide) le_rfl (by norm_num)
    · exact cyc 14 7 1 p7 (by decide) le_rfl (by norm_num)
    · exact cyc 17 17 1 p17 (by decide) le_rfl (by norm_num)
    · exact cyc 18 3 2 p3 (by decide) (by norm_num) (by norm_num)
    · exact cyc 19 19 1 p19 (by decide) le_rfl (by norm_num)
    · exact cyc 22 11 1 p11 (by decide) le_rfl (by norm_num)
    · exact cyc 23 23 1 p23 (by decide) le_rfl (by norm_num)
    · exact cyc 25 5 2 p5 (by decide) (by norm_num) (by norm_num)
    · exact cyc 26 13 1 p13 (by decide) le_rfl (by norm_num)
    · exact cyc 27 3 3 p3 (by decide) (by norm_num) (by norm_num)
    · exact cyc 29 29 1 p29 (by decide) le_rfl (by norm_num)
  · have nc : ∀ n : ℕ, 3 ≤ n → ∀ a : ZMod n, a * a = 1 → a ≠ 1 → a ≠ -1 →
        ¬ IsCyclic (ZMod n)ˣ := by
      intro n hn a ha h1 h2 hc
      have : NeZero n := ⟨by omega⟩
      have : Fact (2 < n) := ⟨by omega⟩
      let u : (ZMod n)ˣ := ⟨a, a, ha, ha⟩
      have hm : (1 : (ZMod n)ˣ) ≠ -1 := fun e =>
        ZMod.neg_one_ne_one (n := n) (by simpa using (congrArg Units.val e).symm)
      have hu1 : u ≠ 1 := fun e => h1 (congrArg Units.val e)
      have hu2 : u ≠ -1 := fun e => h2 (congrArg Units.val e)
      have h3 : ({1, -1, u} : Finset (ZMod n)ˣ) ⊆ Finset.univ.filter (fun x => x ^ 2 = 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases hx with rfl | rfl | rfl
        · simp
        · simp
        · ext; simpa [pow_two] using ha
      have h4 : ({1, -1, u} : Finset (ZMod n)ˣ).card = 3 :=
        Finset.card_eq_three.2 ⟨1, -1, u, hm, hu1.symm, hu2.symm, rfl⟩
      have h5 := IsCyclic.card_pow_eq_one_le (α := (ZMod n)ˣ) (n := 2) (by norm_num)
      have := Finset.card_le_card h3
      omega
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact nc 8 (by norm_num) 3 (by decide) (by decide) (by decide)
    · exact nc 12 (by norm_num) 5 (by decide) (by decide) (by decide)
    · exact nc 15 (by norm_num) 4 (by decide) (by decide) (by decide)
    · exact nc 16 (by norm_num) 7 (by decide) (by decide) (by decide)
    · exact nc 20 (by norm_num) 9 (by decide) (by decide) (by decide)
    · exact nc 21 (by norm_num) 8 (by decide) (by decide) (by decide)
    · exact nc 24 (by norm_num) 5 (by decide) (by decide) (by decide)
    · exact nc 28 (by norm_num) 13 (by decide) (by decide) (by decide)
    · exact nc 30 (by norm_num) 11 (by decide) (by decide) (by decide)
  · intro G _ _ _
    refine ⟨gc G, ?_⟩
    rw [gc G]
    exact Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_left _ _)
  · have gen : ∀ (n : ℕ) [NeZero n] (g h : ZMod n) (e : g * h = 1),
        (∀ x : ZMod n, ∀ y : ZMod n, x * y = 1 → ∃ k : Fin 30, g ^ (k : ℕ) = x) →
        ∃ u : (ZMod n)ˣ, (u : ZMod n) = g ∧ ∀ x, x ∈ Subgroup.zpowers u := by
      intro n _ g h e H
      refine ⟨⟨g, h, e, by rw [mul_comm]; exact e⟩, rfl, fun x => ?_⟩
      obtain ⟨k, hk⟩ := H x.val x.inv x.val_inv
      refine ⟨((k : ℕ) : ℤ), ?_⟩
      apply Units.ext
      show ((_ ^ ((k : ℕ) : ℤ) : (ZMod n)ˣ) : ZMod n) = _
      rw [zpow_natCast, Units.val_pow_eq_pow_val]
      exact hk
    refine ⟨gen 22 7 19 (by decide) (by decide +kernel),
      gen 23 5 14 (by decide) (by decide +kernel),
      gen 25 2 13 (by decide) (by decide +kernel),
      gen 26 7 15 (by decide) (by decide +kernel),
      gen 27 2 14 (by decide) (by decide +kernel),
      gen 29 2 15 (by decide) (by decide +kernel)⟩
  · decide +kernel
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      decide +kernel

/-- Atom `x.grp.foundations.exponents.01.solution`. -/
theorem compute_powers :
    (let c : Equiv.Perm (Fin 5) := c[0, 1, 2, 3, 4];
      c⁻¹ = c[0, 4, 3, 2, 1] ∧ c ^ (-2 : ℤ) = c[0, 3, 1, 4, 2] ∧
      c ^ (23 : ℤ) = c[0, 3, 1, 4, 2] ∧ c ^ (5 : ℕ) = 1 ∧ c ^ (-2 : ℤ) = c ^ (3 : ℕ)) ∧
    (∀ u : (ZMod 7)ˣ, (u : ZMod 7) = 3 →
      ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 5 ∧ ((u ^ (-2 : ℤ) : (ZMod 7)ˣ) : ZMod 7) = 4 ∧
      ((u ^ (-4 : ℤ) : (ZMod 7)ˣ) : ZMod 7) = 2 ∧ ((u ^ (100 : ℤ) : (ZMod 7)ˣ) : ZMod 7) = 4) ∧
    ((-7 : ℤ) • (5 : ZMod 12) = 1) ∧
    (let R : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (Real.pi / 3));
      (∀ k : ℤ, R ^ k = rotation (Circle.exp (k * (Real.pi / 3)))) ∧ R ^ (6 : ℕ) = 1 ∧
      R ^ (-2 : ℤ) = R ^ (4 : ℕ) ∧ R ^ (20 : ℤ) = R ^ (2 : ℕ) ∧
      R ^ (-2 : ℤ) = rotation (Circle.exp (240 * Real.pi / 180)) ∧
      R ^ (20 : ℤ) = rotation (Circle.exp (120 * Real.pi / 180)) ∧
      R ^ (-7 : ℤ) = R ^ (5 : ℕ) ∧ (∀ k : ℕ, 1 ≤ k → R ^ (-7 : ℤ) = R ^ k → 5 ≤ k)) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · intro c
    have h5 : c ^ 5 = 1 := by simp only [c]; decide
    have h3 : c ^ 3 = c[0, 3, 1, 4, 2] := by simp only [c]; decide
    have hm2 : c ^ (-2 : ℤ) = c ^ (3 : ℕ) := by
      rw [zpow_neg, inv_eq_iff_mul_eq_one]
      show c ^ (2 : ℕ) * c ^ (3 : ℕ) = 1
      rw [← pow_add]; exact h5
    refine ⟨by simp only [c]; decide, ?_, ?_, h5, hm2⟩
    · rw [hm2, h3]
    · have : c ^ (23 : ℤ) = c ^ 3 := by
        show c ^ (23 : ℕ) = c ^ (3 : ℕ)
        rw [show (23 : ℕ) = 5 * 4 + 3 from rfl, pow_add, pow_mul, h5, one_pow, one_mul]
      rw [this, h3]
  · intro u hu
    have key : ∀ u : (ZMod 7)ˣ, (u : ZMod 7) = 3 →
        ((u⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 5 ∧ (((u ^ 2)⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 4 ∧
        (((u ^ 4)⁻¹ : (ZMod 7)ˣ) : ZMod 7) = 2 ∧ u ^ 6 = 1 ∧ ((u ^ 4 : (ZMod 7)ˣ) : ZMod 7) = 4 := by
      decide
    obtain ⟨h1, h2, h3, h6, h4⟩ := key u hu
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [zpow_neg]; exact h2
    · rw [zpow_neg]; exact h3
    · have : u ^ (100 : ℤ) = u ^ 4 := by
        show u ^ (100 : ℕ) = u ^ (4 : ℕ)
        rw [show (100 : ℕ) = 6 * 16 + 4 from rfl, pow_add, pow_mul, h6, one_pow, one_mul]
      rw [this]; exact h4
  · intro R
    have hz : ∀ k : ℤ, R ^ k = rotation (Circle.exp (k * (Real.pi / 3))) := by
      intro k
      simp only [R]
      rw [← map_zpow]
      congr 1
      have := map_zsmul Circle.expHom k (Real.pi / 3)
      rw [zsmul_eq_mul] at this
      exact (congrArg Additive.toMul this).symm
    have heq : ∀ x y : ℝ, (∃ m : ℤ, x = y + m * (2 * Real.pi)) →
        rotation (Circle.exp x) = rotation (Circle.exp y) := by
      intro x y h
      rw [Circle.exp_eq_exp.2 h]
    have h7 : R ^ (-7 : ℤ) = R ^ (5 : ℕ) := by
      rw [← zpow_natCast, hz, hz]
      exact heq _ _ ⟨-2, by push_cast; ring⟩
    have h6 : R ^ (6 : ℕ) = 1 := by
      rw [← zpow_natCast, hz, ← map_one rotation, ← Circle.exp_zero]
      exact heq _ _ ⟨1, by push_cast; ring⟩
    have h24 : R ^ (-2 : ℤ) = R ^ (4 : ℕ) := by
      rw [← zpow_natCast, hz, hz]
      exact heq _ _ ⟨-1, by push_cast; ring⟩
    have h20 : R ^ (20 : ℤ) = R ^ (2 : ℕ) := by
      rw [← zpow_natCast, hz, hz]
      exact heq _ _ ⟨3, by push_cast; ring⟩
    refine ⟨hz, h6, h24, h20, ?_, ?_, h7, ?_⟩
    · rw [hz]; exact heq _ _ ⟨-1, by push_cast; ring⟩
    · rw [hz]; exact heq _ _ ⟨3, by push_cast; ring⟩
    · intro k hk h
      by_contra hc
      rw [h7, ← zpow_natCast, ← zpow_natCast, hz, hz] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (rotation_injective h)
      have h2 : (((5 : ℤ) : ℝ) - (k : ℤ) - 6 * m) * Real.pi = 0 := by
        push_cast at hm ⊢
        linear_combination 3 * hm
      have h3 := (mul_eq_zero.1 h2).resolve_right Real.pi_ne_zero
      have h4 : (5 : ℤ) - (k : ℤ) - 6 * m = 0 := by exact_mod_cast h3
      omega

lemma conj_eq_double {A : Type*} [AddCommGroup A] (a b : A) :
    b + a - b = (2 : ℤ) • a ↔ a = 0 := by
  rw [add_sub_cancel_left, two_zsmul, left_eq_add]

/-- Atom `x.grp.foundations.exponents.02.solution`. -/
theorem additive_notation :
    (∀ (A : Type*) [AddCommGroup A] (a b : A) (m n : ℤ),
      m • a + n • a = (m + n) • a ∧ n • (m • a) = (n * m) • a ∧ n • (m • a) = (m * n) • a ∧
      -(a + b) = -b + -a ∧ -b + -a = -a - b ∧
      (b + a + -b = a) ∧ (b + a - b = (2 : ℤ) • a ↔ a = 0)) ∧
    (∀ a : ZMod 12, (∃ b : ZMod 12, b + a - b = (2 : ℤ) • a) ↔ a = 0) ∧
    (∀ a : ZMod 12, 2 * a = a ↔ a = 0) := by
  refine ⟨?_, ?_, by decide⟩
  · intro A _ a b m n
    exact ⟨(add_zsmul a m n).symm, smul_smul n m a,
      by rw [smul_smul, mul_comm], neg_add_rev a b, by abel, by abel, conj_eq_double a b⟩
  · intro a
    constructor
    · rintro ⟨b, h⟩
      exact (conj_eq_double a b).1 h
    · intro h
      exact ⟨0, (conj_eq_double a 0).2 h⟩

/-- Atom `x.grp.foundations.exponents.03.solution`. -/
theorem missing_case {G : Type*} [Group G] (a : G) (m k : ℕ) (h : m < k) :
    a⁻¹ ^ k = a⁻¹ ^ m * a⁻¹ ^ (k - m) ∧
    a ^ m * (a⁻¹ ^ m * a⁻¹ ^ (k - m)) = (a ^ m * a⁻¹ ^ m) * a⁻¹ ^ (k - m) ∧
    a ^ m * a⁻¹ ^ m = 1 ∧
    a⁻¹ ^ (k - m) = a ^ (-(((k - m : ℕ)) : ℤ)) ∧
    a ^ (-(((k - m : ℕ)) : ℤ)) = a ^ ((m : ℤ) - (k : ℤ)) ∧
    a ^ m * a⁻¹ ^ k = a ^ ((m : ℤ) - (k : ℤ)) := by
  have h1 : a⁻¹ ^ k = a⁻¹ ^ m * a⁻¹ ^ (k - m) := by
    rw [← pow_add, Nat.add_sub_cancel' h.le]
  have h3 : a ^ m * a⁻¹ ^ m = 1 := by rw [inv_pow, mul_inv_cancel]
  have h4 : a⁻¹ ^ (k - m) = a ^ (-(((k - m : ℕ)) : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have h5 : a ^ (-(((k - m : ℕ)) : ℤ)) = a ^ ((m : ℤ) - (k : ℤ)) := by
    congr 1; omega
  refine ⟨h1, (mul_assoc _ _ _).symm, h3, h4, h5, ?_⟩
  rw [h1, ← mul_assoc, h3, one_mul, h4, h5]

/-- Atom `x.grp.foundations.exponents.05.solution`. -/
theorem commuting_elements {G : Type*} [Group G] (a : G) :
    let C : Set G := {x | a * x = x * a};
    (1 : G) ∈ C ∧ (∀ x ∈ C, ∀ y ∈ C, x * y ∈ C) ∧ (∀ x ∈ C, x⁻¹ ∈ C) ∧
    (∀ b ∈ C, ∀ n : ℤ, b ^ n ∈ C) ∧
    (∀ l : List G, (∀ y ∈ l, y ∈ C ∨ y⁻¹ ∈ C) → l.prod ∈ C) ∧
    (Subgroup.centralizer ({a} : Set G) : Set G) = C := by
  intro C
  have hC : (Subgroup.centralizer ({a} : Set G) : Set G) = C := by
    ext x
    simp [C, Subgroup.mem_centralizer_iff]
  have mem : ∀ x, x ∈ C ↔ x ∈ Subgroup.centralizer ({a} : Set G) := fun x => by
    rw [← hC]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hC⟩
  · exact (mem _).2 (one_mem _)
  · intro x hx y hy
    exact (mem _).2 (mul_mem ((mem _).1 hx) ((mem _).1 hy))
  · intro x hx
    exact (mem _).2 (inv_mem ((mem _).1 hx))
  · intro b hb n
    exact (mem _).2 (zpow_mem ((mem _).1 hb) n)
  · intro l hl
    refine (mem _).2 (list_prod_mem fun y hy => ?_)
    rcases hl y hy with h | h
    · exact (mem _).1 h
    · exact inv_mem_iff.1 ((mem _).1 h)

/-- Atom `x.grp.foundations.exponents.07.solution`. -/
theorem relation_forces_b80 :
    (∀ (G : Type*) [Group G] (a b : G), a * b * a⁻¹ = b ^ 3 → a ^ 4 = 1 →
      (∀ j : ℕ, a ^ j * b * (a ^ j)⁻¹ = b ^ 3 ^ j) ∧ b = b ^ 81 ∧ b ^ 80 = 1) ∧
    (∃ a b : Equiv.Perm (ZMod 80), (∀ x, a x = 3 * x) ∧ (∀ x, b x = x + 1) ∧
      a * b * a⁻¹ = b ^ 3 ∧ a ^ 4 = 1 ∧ orderOf b = 80 ∧
      ∀ m : ℕ, 1 ≤ m → m < 80 → b ^ m ≠ 1) := by
  refine ⟨?_, ?_⟩
  · intro G _ a b h ha
    have hj : ∀ j : ℕ, a ^ j * b * (a ^ j)⁻¹ = b ^ 3 ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have : a ^ (j + 1) * b * (a ^ (j + 1))⁻¹ = a * (a ^ j * b * (a ^ j)⁻¹) * a⁻¹ := by
          rw [pow_succ']; group
        rw [this, ih, ← conj_pow, h, ← pow_mul, ← pow_succ']
    have h81 : b = b ^ 81 := by
      have := hj 4
      rw [ha] at this
      simpa using this
    refine ⟨hj, h81, ?_⟩
    have : b ^ 80 * b = 1 * b := by rw [one_mul, ← pow_succ]; exact h81.symm
    exact mul_right_cancel this
  · let a : Equiv.Perm (ZMod 80) :=
      ⟨fun x => 3 * x, fun x => 27 * x,
        fun x => by
          show 27 * (3 * x) = x
          rw [← mul_assoc, show (27 : ZMod 80) * 3 = 1 by decide, one_mul],
        fun x => by
          show 3 * (27 * x) = x
          rw [← mul_assoc, show (3 : ZMod 80) * 27 = 1 by decide, one_mul]⟩
    let b : Equiv.Perm (ZMod 80) := Equiv.addRight 1
    have hbk : ∀ (k : ℕ) (x : ZMod 80), (b ^ k) x = x + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro x
        rw [pow_succ, Equiv.Perm.mul_apply, ih]
        simp only [b, Equiv.coe_addRight]
        push_cast; ring
    have hb : ∀ k : ℕ, b ^ k = 1 ↔ 80 ∣ k := by
      intro k
      rw [← ZMod.natCast_eq_zero_iff]
      constructor
      · intro h
        have := congrArg (fun f : Equiv.Perm (ZMod 80) => f 0) h
        simpa [hbk] using this
      · intro h
        ext x
        rw [hbk, h, add_zero, Equiv.Perm.one_apply]
    have hrel : a * b * a⁻¹ = b ^ 3 := by
      rw [mul_inv_eq_iff_eq_mul]
      ext x
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hbk]
      show 3 * (x + 1) = 3 * x + ((3 : ℕ) : ZMod 80)
      push_cast; ring
    have ha4 : a ^ 4 = 1 := by
      ext x
      show 3 * (3 * (3 * (3 * x))) = x
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc,
        show (3 : ZMod 80) * 3 * 3 * 3 = 1 by decide, one_mul]
    have ho : orderOf b = 80 := by
      apply Nat.dvd_antisymm
      · exact orderOf_dvd_of_pow_eq_one ((hb 80).2 dvd_rfl)
      · exact (hb _).1 (pow_orderOf_eq_one b)
    refine ⟨a, b, fun x => rfl, fun x => rfl, hrel, ha4, ho, ?_⟩
    intro m h1 h2 h
    have := Nat.le_of_dvd (by omega) ((hb m).1 h)
    omega

/-- Atom `x.grp.foundations.exponents.09.solution`. -/
theorem order_the_lines :
    (∀ (G : Type*) [Group G] (a b : G) (n : ℤ),
      let law : ℤ → Prop := fun k => (a * b) ^ k = a ^ k * b ^ k;
      let E : ℤ → Prop := fun k => (a * b) ^ (k + 1) = a ^ k * b ^ k * (a * b);
      let B : ℤ → Prop := fun k => (a * b) ^ (k + 1) = a ^ k * a * b ^ k * b;
      let Gl : ℤ → Prop := fun k => b ^ k * a = a * b ^ k;
      let C : Prop := b ^ (n + 1) * a = a * b ^ (n + 1);
      let F : Prop := b ^ n * (b * a) = b ^ (n + 1) * a ∧ b ^ (n + 1) * a = a * b ^ (n + 1) ∧
        a * b ^ (n + 1) = a * b ^ n * b ∧ a * b ^ n * b = b ^ n * a * b ∧
        b ^ n * a * b = b ^ n * (a * b);
      law n → law (n + 1) → law (n + 2) →
      -- E, from the law at n
      (law n → E n) ∧
      -- B, from the law at n + 1
      (law (n + 1) → B n) ∧
      -- G, from E and B
      (E n → B n → Gl n) ∧
      -- C: the lines E, B, G with n + 1 in place of n
      (law (n + 1) → E (n + 1)) ∧ (law (n + 2) → B (n + 1)) ∧ (E (n + 1) → B (n + 1) → C) ∧
      -- F, from C and G
      (C → Gl n → F) ∧
      -- A, from F
      (F → b * a = a * b)) ∧
    -- for n = 1 the lines E, B, H make a proof
    (∀ (G : Type*) [Group G] (a b : G),
      (a * b) ^ (1 + 1 : ℤ) = a ^ (1 : ℤ) * b ^ (1 : ℤ) * (a * b) →
      (a * b) ^ (1 + 1 : ℤ) = a ^ (1 : ℤ) * a * b ^ (1 : ℤ) * b → a * b = b * a) ∧
    -- the inference of D holds for n = 1 and n = -1
    (∀ (G : Type*) [Group G] (a b : G), Commute (b ^ (1 : ℤ)) a → Commute b a) ∧
    (∀ (G : Type*) [Group G] (a b : G), Commute (b ^ (-1 : ℤ)) a → Commute b a) ∧
    -- and not in general
    (∃ a b : Equiv.Perm (Fin 3), Commute (b ^ (2 : ℤ)) a ∧ ¬ Commute b a) ∧
    -- what the cancellation in H really gives
    (∀ (G : Type*) [Group G] (a b : G) (n : ℤ),
      a ^ n * b ^ n * a * b = a ^ n * a * b ^ n * b ↔ b ^ n * a * b ^ (1 - n) = a * b) ∧
    (∃ a b : Equiv.Perm (Fin 3),
      a ^ (0 : ℤ) * b ^ (0 : ℤ) * a * b = a ^ (0 : ℤ) * a * b ^ (0 : ℤ) * b ∧ a * b ≠ b * a) ∧
    (∀ (G : Type*) [Group G] (a b : G),
      a ^ (-1 : ℤ) * b ^ (-1 : ℤ) * a * b = a ^ (-1 : ℤ) * a * b ^ (-1 : ℤ) * b ↔
        a * b = b * a) := by
  have nc : ∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a ∧ b ^ 2 = 1 :=
    ⟨finRotate 3, Equiv.swap 0 1, by decide, by decide⟩
  obtain ⟨a0, b0, hne, hb2⟩ := nc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G _ a b n law E B Gl C F h0 h1 h2
    have pE : ∀ k : ℤ, law k → E k := fun k hk => by
      show (a * b) ^ (k + 1) = _
      rw [zpow_add_one, hk]
    have pB : ∀ k : ℤ, law (k + 1) → B k := fun k hk1 => by
      show (a * b) ^ (k + 1) = _
      rw [hk1, zpow_add_one, zpow_add_one]; group
    have pG : ∀ k : ℤ, E k → B k → Gl k := fun k e f => by
      have h := e.symm.trans f
      rw [← mul_assoc] at h
      have h' := mul_right_cancel h
      rw [mul_assoc, mul_assoc] at h'
      exact mul_left_cancel h'
    have h2' : law (n + 1 + 1) := by
      show (a * b) ^ (n + 1 + 1) = a ^ (n + 1 + 1) * b ^ (n + 1 + 1)
      rw [add_assoc]; exact h2
    have F1 : b ^ n * (b * a) = b ^ (n + 1) * a := by rw [zpow_add_one, mul_assoc]
    have F3 : a * b ^ (n + 1) = a * b ^ n * b := by rw [zpow_add_one, mul_assoc]
    have F5 : b ^ n * a * b = b ^ n * (a * b) := mul_assoc _ _ _
    refine ⟨pE n, pB n, pG n, pE (n + 1), fun _ => pB (n + 1) h2', pG (n + 1),
      fun c g => ⟨F1, c, F3, by rw [show b ^ n * a = a * b ^ n from g], F5⟩, fun f => ?_⟩
    obtain ⟨f1, f2, f3, f4, f5⟩ := f
    exact mul_left_cancel (f1.trans (f2.trans (f3.trans (f4.trans f5))))
  · intro G _ a b e f
    have h := e.symm.trans f
    simp only [zpow_one] at h
    rw [← mul_assoc] at h
    have h' := mul_right_cancel h
    rw [mul_assoc, mul_assoc] at h'
    have h'' : b * a = a * b := mul_left_cancel h'
    exact h''.symm
  · intro G _ a b h
    rwa [zpow_one] at h
  · intro G _ a b h
    rw [zpow_neg_one] at h
    exact Commute.inv_left_iff.1 h
  · refine ⟨a0, b0, ?_, fun h => hne h.eq.symm⟩
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hb2]
    exact Commute.one_left _
  · intro G _ a b n
    have e1 : a ^ n * b ^ n * a * b = a ^ n * (b ^ n * a * b ^ (1 - n)) * b ^ n := by
      group
    have e2 : a ^ n * a * b ^ n * b = a ^ n * (a * b) * b ^ n := by
      group
    rw [e1, e2, mul_left_inj, mul_right_inj]
  · exact ⟨a0, b0, by simp, hne⟩
  · intro G _ a b
    simp only [zpow_neg_one]
    constructor
    · intro h
      have := congrArg (fun x => b * (a * x)) h
      have e : b * (a * (a⁻¹ * b⁻¹ * a * b)) = a * b := by group
      have e' : b * (a * (a⁻¹ * a * b⁻¹ * b)) = b * a := by group
      exact e.symm.trans (this.trans e')
    · intro h
      have e : a⁻¹ * b⁻¹ * a * b = (b * a)⁻¹ * (a * b) := by group
      have e' : a⁻¹ * a * b⁻¹ * b = 1 := by group
      rw [e, e', h, inv_mul_cancel]

lemma comm_of_sq {G : Type*} [Group G] (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (hab : (a * b) ^ 2 = 1) : a * b = b * a := by
  have inv : ∀ x : G, x ^ 2 = 1 → x⁻¹ = x := fun x hx =>
    inv_eq_of_mul_eq_one_left (by rw [← pow_two]; exact hx)
  conv_lhs => rw [← inv _ hab, mul_inv_rev, inv a ha, inv b hb]

lemma sq_of_comm {G : Type*} [Group G] (a b : G) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (h : a * b = b * a) : (a * b) ^ 2 = 1 := by
  rw [(show Commute a b from h).mul_pow, ha, hb, one_mul]

/-- Atom `x.grp.foundations.exponents.10.solution`. -/
theorem involutions_true_false :
    (∀ (G : Type*) [Group G] (a b : G), a ^ 2 = 1 → b ^ 2 = 1 → (a * b) ^ 2 = 1 → a * b = b * a) ∧
    ((∀ g : Equiv.Perm (Fin 3), ∃ x y : Equiv.Perm (Fin 3), x ^ 2 = 1 ∧ y ^ 2 = 1 ∧ g = x * y) ∧
      ¬ ∀ g h : Equiv.Perm (Fin 3), g * h = h * g) ∧
    (¬ ∀ (G : Type) [Group G], Subgroup.closure {x : G | x ^ 2 = 1} = ⊤ → ∀ g h : G, g * h = h * g) ∧
    (∀ (G : Type*) [Group G] (a b : G), a ^ 2 = 1 → b ^ 2 = 1 → a * b = b * a → (a * b) ^ 2 = 1) ∧
    (∀ (G : Type*) [Group G] (a b : G), a ^ 2 = 1 → b ^ 2 = 1 →
      (a * b = b * a ↔ (a * b) ^ 2 = 1)) := by
  have B : (∀ g : Equiv.Perm (Fin 3), ∃ x y : Equiv.Perm (Fin 3),
      x ^ 2 = 1 ∧ y ^ 2 = 1 ∧ g = x * y) ∧ ¬ ∀ g h : Equiv.Perm (Fin 3), g * h = h * g :=
    ⟨by decide, by decide⟩
  refine ⟨fun G _ a b => comm_of_sq a b, B, ?_, fun G _ a b => sq_of_comm a b,
    fun G _ a b ha hb => ⟨sq_of_comm a b ha hb, comm_of_sq a b ha hb⟩⟩
  intro h
  refine B.2 (h (Equiv.Perm (Fin 3)) ?_)
  rw [eq_top_iff]
  intro g _
  obtain ⟨x, y, hx, hy, rfl⟩ := B.1 g
  exact mul_mem (Subgroup.subset_closure hx) (Subgroup.subset_closure hy)

end Arche.Lessons.Sol.L1.B16
