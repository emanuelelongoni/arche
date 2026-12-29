import Mathlib

/-! Certificates of witnesses of false claims (foundations), batch 6 of lane 1. -/

namespace Arche.Lessons.Sol.L1.B06

open Subgroup

/-! ### Distributive law in the subgroup lattice -/

/-- The four-group. -/
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)

def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)
def vc : V4 := Multiplicative.ofAdd (1, 1)

private theorem chain_distrib {G : Type*} [Group G]
    (chain : ∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) (H K L : Subgroup G) :
    H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L) := by
  rcases chain K L with h | h
  · rw [sup_eq_right.2 h, sup_eq_right.2 (inf_le_inf_left H h)]
  · rw [sup_eq_left.2 h, sup_eq_left.2 (inf_le_inf_left H h)]

private theorem cyclic_four {G : Type*} [Group G] [IsCyclic G] (h4 : Nat.card G = 4) :
    ∃ g : G, orderOf (g ^ 2) = 2 ∧
      ∀ H : Subgroup G, H = ⊥ ∨ H = zpowers (g ^ 2) ∨ H = ⊤ := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hog : orderOf g = 4 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, h4]
  have hg4 : g ^ (4 : ℤ) = 1 := by
    have := pow_orderOf_eq_one g
    rw [hog] at this
    exact_mod_cast this
  have ho2 : orderOf (g ^ 2) = 2 := by
    rw [orderOf_pow' g two_ne_zero, hog]
    decide
  refine ⟨g, ho2, fun H => ?_⟩
  by_cases hT : H = ⊤
  · exact Or.inr (Or.inr hT)
  have hle : H ≤ zpowers (g ^ 2) := by
    intro x hx
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (hg x)
    rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine mem_zpowers_iff.2 ⟨m, ?_⟩
      rw [← zpow_natCast g 2, ← zpow_mul]
      congr 1
      omega
    · exfalso
      apply hT
      have hgx : g ∈ H := by
        have hsq : (g ^ n) ^ n = g := by
          rw [← zpow_mul]
          have e : n * n = 4 * (m * m + m) + 1 := by rw [hm]; ring
          rw [e, zpow_add, zpow_mul, hg4, one_zpow, one_mul, zpow_one]
        have := H.zpow_mem hx n
        rwa [hsq] at this
      rw [eq_top_iff]
      intro y _
      exact (zpowers_le.2 hgx) (hg y)
  have hp : Nat.card (zpowers (g ^ 2)) = 2 := by rw [Nat.card_zpowers, ho2]
  by_cases hB : H = ⊥
  · exact Or.inl hB
  refine Or.inr (Or.inl (le_antisymm hle ?_))
  obtain ⟨x, hx, hx1⟩ := H.bot_or_exists_ne_one.resolve_left hB
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hx' : (⟨x, hle hx⟩ : zpowers (g ^ 2)) ≠ 1 := fun h => hx1 (by simpa using congrArg Subtype.val h)
  intro y hy
  have := mem_zpowers_of_prime_card hp hx' (g' := ⟨y, hy⟩)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.1 this
  have hk' : x ^ k = y := by simpa using congrArg Subtype.val hk
  rw [← hk']
  exact H.zpow_mem hx k

/-- `grp.foundations.false-lattice-distributive.witness`. -/
theorem lattice_distributive_false :
    (va ≠ 1 ∧ vb ≠ 1 ∧ vc ≠ 1 ∧ va ≠ vb ∧ va ≠ vc ∧ vb ≠ vc ∧ vb * vc = va ∧
      (∀ x : V4, x = 1 ∨ x = va ∨ x = vb ∨ x = vc)) ∧
    zpowers vb ⊔ zpowers vc = ⊤ ∧
    zpowers va ⊓ (zpowers vb ⊔ zpowers vc) = zpowers va ∧
    zpowers va ⊓ zpowers vb = ⊥ ∧ zpowers va ⊓ zpowers vc = ⊥ ∧
    zpowers va ≠ ⊥ ∧
    va ∉ zpowers vb ∧ va ∉ zpowers vc ∧
    ¬ (∀ (G : Type) [Group G] (H K L : Subgroup G), H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L)) ∧
    (∀ (G : Type*) [Group G], (∀ H K : Subgroup G, H ≤ K ∨ K ≤ H) →
      ∀ H K L : Subgroup G, H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 →
      (∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) ∧
      ∀ H K L : Subgroup G, H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → IsCyclic G →
      (∃ g : G, orderOf (g ^ 2) = 2 ∧
        ∀ H : Subgroup G, H = ⊥ ∨ H = zpowers (g ^ 2) ∨ H = ⊤) ∧
      ∀ H K L : Subgroup G, H ⊓ (K ⊔ L) = (H ⊓ K) ⊔ (H ⊓ L)) ∧
    (∀ (G : Type*) [Group G], Nat.card G = 4 → ¬ IsCyclic G →
      (∀ x : G, x ≠ 1 → orderOf x = 2) ∧ (∀ x y : G, x * y = y * x) ∧
      Nonempty (G ≃* V4)) := by
  have helems : ∀ x : V4, x = 1 ∨ x = va ∨ x = vb ∨ x = vc := by decide
  have hav : va ∉ zpowers vb := by
    rw [mem_zpowers_iff]
    rintro ⟨k, hk⟩
    have := congrArg (fun z : V4 => (Multiplicative.toAdd z).1) hk
    simp [va, vb] at this
  have hac : va ∉ zpowers vc := by
    rw [mem_zpowers_iff]
    rintro ⟨k, hk⟩
    have h1 := congrArg (fun z : V4 => (Multiplicative.toAdd z).1) hk
    have h2 := congrArg (fun z : V4 => (Multiplicative.toAdd z).2) hk
    simp [va, vc] at h1 h2
    rw [h2] at h1
    exact zero_ne_one h1
  have htop : zpowers vb ⊔ zpowers vc = ⊤ := by
    have hb : vb ∈ zpowers vb ⊔ zpowers vc := Subgroup.mem_sup_left (mem_zpowers _)
    have hc : vc ∈ zpowers vb ⊔ zpowers vc := Subgroup.mem_sup_right (mem_zpowers _)
    have ha : va ∈ zpowers vb ⊔ zpowers vc := by
      have e : vb * vc = va := by decide
      rw [← e]; exact mul_mem hb hc
    rw [eq_top_iff]
    intro x _
    rcases helems x with rfl | rfl | rfl | rfl
    exacts [one_mem _, ha, hb, hc]
  have hbot : ∀ v : V4, va ∉ zpowers v → zpowers va ⊓ zpowers v = ⊥ := by
    intro v hv
    rw [eq_bot_iff]
    rintro x ⟨hx, hxv⟩
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hx
    have h2 : va ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have : x = 1 := by
        rw [← hk, hm, ← two_mul, zpow_mul, h2, one_zpow]
      simp [this]
    · have : x = va := by
        rw [← hk, hm, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      exact absurd (this ▸ hxv) hv
  have hane : zpowers va ≠ ⊥ := by
    rw [Ne, zpowers_eq_bot]; decide
  have hl : zpowers va ⊓ (zpowers vb ⊔ zpowers vc) = zpowers va := by rw [htop, inf_top_eq]
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, helems⟩,
    htop, hl, hbot _ hav, hbot _ hac, hane, hav, hac, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h V4 (zpowers va) (zpowers vb) (zpowers vc)
    rw [hl, hbot _ hav, hbot _ hac, sup_idem] at this
    exact hane this
  · intro G _ chain H K L
    exact chain_distrib chain H K L
  · intro G _ h3
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have key : ∀ H : Subgroup G, H = ⊥ ∨ H = ⊤ := by
      intro H
      rcases h3 with h | h | h
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 h).1
        exact Or.inl (Subsingleton.elim _ _)
      · exact eq_bot_or_eq_top_of_prime_card (hp := ⟨h ▸ Nat.prime_two⟩) H
      · exact eq_bot_or_eq_top_of_prime_card (hp := ⟨h ▸ Nat.prime_three⟩) H
    refine ⟨key, chain_distrib fun H K => ?_⟩
    rcases key H with rfl | rfl
    · exact Or.inl bot_le
    · exact Or.inr le_top
  · intro G _ h4 _
    obtain ⟨g, ho, hg⟩ := cyclic_four h4
    refine ⟨⟨g, ho, hg⟩, chain_distrib fun H K => ?_⟩
    rcases hg H with rfl | rfl | rfl <;> rcases hg K with rfl | rfl | rfl <;>
      first
      | exact Or.inl bot_le
      | exact Or.inl le_top
      | exact Or.inr bot_le
      | exact Or.inr le_top
      | exact Or.inl le_rfl
  · intro G _ h4 hnc
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    have ho : ∀ x : G, x ≠ 1 → orderOf x = 2 := by
      intro x hx
      have hd : orderOf x ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard x
        rwa [h4] at this
      obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
      interval_cases k
      · exact absurd (orderOf_eq_one_iff.1 he) hx
      · exact he
      · exact absurd (isCyclic_of_orderOf_eq_card x (by rw [he, h4]; norm_num)) hnc
    have hsq : ∀ x : G, x * x = 1 := by
      intro x
      by_cases hx : x = 1
      · simp [hx]
      · have := pow_orderOf_eq_one x
        rwa [ho x hx, pow_two] at this
    have hinv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_left (hsq x)
    have hcomm : ∀ x y : G, x * y = y * x := by
      intro x y
      calc x * y = (x * y)⁻¹ := (hinv _).symm
        _ = y * x := by rw [mul_inv_rev, hinv, hinv]
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    have hexp : Monoid.exponent G = 2 := by
      have hd : Monoid.exponent G ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one fun x => by rw [pow_two, hsq]
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
      · exact absurd (Monoid.exp_eq_one_iff.1 h) (not_subsingleton G)
      · exact h
    have : IsKleinFour G := ⟨h4, hexp⟩
    have : IsKleinFour V4 := by
      refine ⟨by simp [Nat.card_eq_fintype_card], ?_⟩
      have hd : Monoid.exponent V4 ∣ 2 :=
        Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)
      rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
      · exact absurd (Monoid.exp_eq_one_iff.1 h) (not_subsingleton V4)
      · exact h
    exact ⟨ho, hcomm, IsKleinFour.nonempty_mulEquiv⟩

/-! ### Semigroups with `x * y = y` -/

private def IsGrp {S : Type*} (op : S → S → S) : Prop :=
  ∃ f, (∀ x, op f x = x ∧ op x f = x) ∧ ∀ x, ∃ y, op x y = f ∧ op y x = f

private def rz (_ : Bool) (y : Bool) : Bool := y

private theorem rz_not_grp : ¬ IsGrp rz := by
  rintro ⟨f, hf, -⟩
  have h1 : f = false := (hf false).2
  have h2 : f = true := (hf true).2
  rw [h1] at h2
  exact Bool.false_ne_true h2

/-- `grp.foundations.false-left-identity-with-right-inverses.witness`. The group property is
"there is a two-sided identity and every element has a two-sided inverse". -/
theorem left_identity_right_inverses_false :
    let op : Bool → Bool → Bool := fun _ y => y
    (∀ x y z, op (op x y) z = op x (op y z)) ∧
    (∀ e y, op e y = y) ∧
    (∀ a, op a false = false) ∧
    (¬ ∃ f, (∀ x, op f x = x ∧ op x f = x) ∧ ∀ x, ∃ y, op x y = f ∧ op y x = f) ∧
    ¬ (∀ (S : Type) (m : S → S → S), (∀ x y z, m (m x y) z = m x (m y z)) →
        ∀ e, (∀ x, m e x = x) → (∀ a, ∃ b, m a b = e) →
          ∃ f, (∀ x, m f x = x ∧ m x f = x) ∧ ∀ x, ∃ y, m x y = f ∧ m y x = f) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => rfl, rz_not_grp, fun h => ?_⟩
  exact rz_not_grp (h Bool rz (fun _ _ _ => rfl) false (fun _ => rfl) (fun _ => ⟨false, rfl⟩))

/-- `grp.foundations.false-left-neutral-element-is-unique.witness`. -/
theorem left_neutral_unique_false :
    (∀ (A : Type*) [Nontrivial A],
      let op : A → A → A := fun _ b => b
      (∀ a b c, op (op a b) c = op a (op b c)) ∧ (∀ l b, op l b = b) ∧
      (¬ ∃ r, ∀ a, op a r = a)) ∧
    (let s : ℤ → ℤ → ℤ := fun a b => a ^ 2 * b;
      (¬ ∀ a b c, s (s a b) c = s a (s b c)) ∧
      (∀ l, (∀ b, s l b = b) ↔ l = 1 ∨ l = -1) ∧ (1 : ℤ) ≠ -1 ∧
      ¬ ∃ r, ∀ a, s a r = a) ∧
    (∀ (A : Type*) (op : A → A → A) (l l' : A), l ≠ l' → (∀ b, op l b = b) → (∀ b, op l' b = b) →
      op l l' = l' ∧ ¬ ∃ r, ∀ a, op a r = a) ∧
    ¬ (∀ (A : Type) (op : A → A → A) (l l' : A), (∀ b, op l b = b) → (∀ b, op l' b = b) → l = l') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _
    refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, ?_⟩
    rintro ⟨r, hr⟩
    obtain ⟨a, ha⟩ := exists_ne r
    exact ha (hr a).symm
  · refine ⟨?_, ?_, by decide, ?_⟩
    · intro h
      have := h 2 1 1
      norm_num at this
    · intro l
      constructor
      · intro h
        have : l ^ 2 * 1 = 1 := h 1
        rw [mul_one] at this
        exact sq_eq_one_iff.1 this
      · rintro (rfl | rfl) b <;> ring
    · rintro ⟨r, hr⟩
      have h1 := hr 1
      have h2 := hr (-1)
      norm_num at h1 h2
      omega
  · intro A op l l' hne hl hl'
    refine ⟨hl l', ?_⟩
    rintro ⟨r, hr⟩
    apply hne
    have h1 : r = l := by rw [← hl r, hr l]
    have h2 : r = l' := by rw [← hl' r, hr l']
    exact h1.symm.trans h2
  · intro h
    exact Bool.false_ne_true (h Bool (fun _ b => b) false true (fun _ => rfl) (fun _ => rfl))

/-- `grp.foundations.false-one-sided-cancellation-suffices.witness`. -/
theorem one_sided_cancellation_false :
    let op : Bool → Bool → Bool := fun _ y => y
    (∀ x y z, op (op x y) z = op x (op y z)) ∧
    (∀ a x y, op a x = op a y → x = y) ∧
    (op false false = op true false ∧ false ≠ true) ∧
    (¬ ∃ f, (∀ x, op f x = x ∧ op x f = x) ∧ ∀ x, ∃ y, op x y = f ∧ op y x = f) ∧
    (∀ a, Function.Surjective (op a)) ∧ (¬ ∃ e, ∀ x, op e x = x ∧ op x e = x) ∧
    ¬ (∀ (S : Type) (m : S → S → S), Finite S → Nonempty S →
        (∀ x y z, m (m x y) z = m x (m y z)) → (∀ a x y, m a x = m a y → x = y) →
          ∃ f, (∀ x, m f x = x ∧ m x f = x) ∧ ∀ x, ∃ y, m x y = f ∧ m y x = f) ∧
    (∀ (M : Type*) [Monoid M] [Finite M], (∀ a x y : M, a * x = a * y → x = y) →
      ∀ a : M, ∃ b : M, a * b = 1 ∧ b * a = 1) ∧
    (∀ (M : Type*) [Monoid M] [Finite M], (∀ a x y : M, x * a = y * a → x = y) →
      ∀ a : M, ∃ b : M, a * b = 1 ∧ b * a = 1) ∧
    (∀ (S : Type*) [Semigroup S] [Finite S] [Nonempty S], (∀ a x y : S, a * x = a * y → x = y) →
      (∀ a x y : S, x * a = y * a → x = y) →
        ∃ e : S, (∀ x, e * x = x ∧ x * e = x) ∧ ∀ x, ∃ y, x * y = e ∧ y * x = e) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ h => h, ⟨rfl, Bool.false_ne_true⟩, rz_not_grp,
    fun _ y => ⟨y, rfl⟩, ?_, fun h => ?_, ?_, ?_, ?_⟩
  · rintro ⟨e, he⟩
    have h1 : e = false := (he false).2
    have h2 : e = true := (he true).2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · exact rz_not_grp (h Bool rz inferInstance inferInstance (fun _ _ _ => rfl) (fun _ _ _ h => h))
  · intro M _ _ hc a
    have hinj : Function.Injective (a * ·) := fun x y h => hc a x y h
    obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.1 hinj 1
    refine ⟨b, hb, hc a _ _ ?_⟩
    rw [← mul_assoc, show a * b = 1 from hb, one_mul, mul_one]
  · intro M _ _ hc a
    have hinj : Function.Injective (· * a) := fun x y h => hc a x y h
    obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.1 hinj 1
    refine ⟨b, hc a _ _ ?_, hb⟩
    rw [mul_assoc, show b * a = 1 from hb, mul_one, one_mul]
  · intro S _ _ _ hl hr
    have surj : ∀ a b : S, ∃ x, a * x = b := fun a =>
      Finite.injective_iff_surjective.1 (fun x y h => hl a x y h)
    obtain ⟨a⟩ := ‹Nonempty S›
    obtain ⟨e, he⟩ := surj a a
    have left : ∀ x, e * x = x := fun x => hl a _ _ (by rw [← mul_assoc, he])
    have right : ∀ x, x * e = x := fun x => hr x _ _ (by rw [mul_assoc, left])
    refine ⟨e, fun x => ⟨left x, right x⟩, fun x => ?_⟩
    obtain ⟨y, hy⟩ := surj x e
    exact ⟨y, hy, hl x _ _ (by rw [← mul_assoc, hy, left, right])⟩

/-! ### `aS = S` -/

/-- Injective maps of `ℕ` whose image leaves out infinitely many numbers. -/
def Thin : Type := {f : ℕ → ℕ // Function.Injective f ∧ (Set.range f)ᶜ.Infinite}

/-- First `f`, then `g`. -/
def Thin.mul (f g : Thin) : Thin :=
  ⟨g.1 ∘ f.1, g.2.1.comp f.2.1, g.2.2.mono (Set.compl_subset_compl.2 (Set.range_comp_subset_range _ _))⟩

private theorem thin_div (f h : Thin) : ∃ g : Thin, Thin.mul f g = h := by
  classical
  let e := h.2.2.natEmbedding
  let g : ℕ → ℕ := Function.extend f.1 h.1 (fun x => (e (2 * x)).1)
  have gin : ∀ n, g (f.1 n) = h.1 n := fun n => f.2.1.extend_apply _ _ n
  have gout : ∀ x, x ∉ Set.range f.1 → g x = (e (2 * x)).1 := fun x hx =>
    Function.extend_apply' _ _ _ (by simpa using hx)
  have esub : ∀ i j, (e i).1 = (e j).1 → i = j := fun i j hij => e.injective (Subtype.ext hij)
  have hg : Function.Injective g := by
    intro x y hxy
    by_cases hx : x ∈ Set.range f.1
    · by_cases hy : y ∈ Set.range f.1
      · obtain ⟨n, rfl⟩ := hx
        obtain ⟨m, rfl⟩ := hy
        rw [gin, gin] at hxy
        rw [h.2.1 hxy]
      · obtain ⟨n, rfl⟩ := hx
        rw [gin, gout y hy] at hxy
        exact absurd ⟨n, hxy⟩ (e (2 * y)).2
    · by_cases hy : y ∈ Set.range f.1
      · obtain ⟨m, rfl⟩ := hy
        rw [gin, gout x hx] at hxy
        exact absurd ⟨m, hxy.symm⟩ (e (2 * x)).2
      · rw [gout x hx, gout y hy] at hxy
        have := esub _ _ hxy
        omega
  have hodd : ∀ k, (e (2 * k + 1)).1 ∉ Set.range g := by
    rintro k ⟨x, hx⟩
    by_cases hxf : x ∈ Set.range f.1
    · obtain ⟨n, rfl⟩ := hxf
      rw [gin] at hx
      exact (e (2 * k + 1)).2 ⟨n, hx⟩
    · rw [gout x hxf] at hx
      have := esub _ _ hx
      omega
  have hinf : (Set.range g)ᶜ.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k => (e (2 * k + 1)).1)
      (fun i j hij => by have := esub _ _ hij; omega) hodd
  exact ⟨⟨g, hg, hinf⟩, Subtype.ext (funext gin)⟩

private theorem thin_double : (Set.range fun n : ℕ => 2 * n)ᶜ.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k => 2 * k + 1)
    (fun i j h => by simp only at h; omega)
    (fun k => by rintro ⟨n, hn⟩; simp only at hn; omega)

/-- `grp.foundations.false-one-sided-division.witness`. -/
theorem one_sided_division_false :
    (let op : Bool → Bool → Bool := fun _ y => y;
      (∀ x y z, op (op x y) z = op x (op y z)) ∧
      (∀ a, Set.range (op a) = Set.univ) ∧
      (¬ ∃ f, (∀ x, op f x = x ∧ op x f = x) ∧ ∀ x, ∃ y, op x y = f ∧ op y x = f) ∧
      (∀ a, Set.range (fun x => op x a) = {a}) ∧
      op false false = false ∧ (∀ y b, op y b = b) ∧ (∀ b e, b ≠ e → ¬ ∃ y, op y b = e)) ∧
    ((∃ f : Thin, f.1 = fun n => 2 * n) ∧
      (∀ f g h : Thin, Thin.mul (Thin.mul f g) h = Thin.mul f (Thin.mul g h)) ∧
      (∀ f h : Thin, ∃ g : Thin, Thin.mul f g = h) ∧
      (∀ f g : Thin, Thin.mul g f ≠ f)) ∧
    ¬ (∀ (S : Type) (m : S → S → S), Nonempty S → (∀ x y z, m (m x y) z = m x (m y z)) →
        (∀ a b, ∃ x, m a x = b) →
          ∃ f, (∀ x, m f x = x ∧ m x f = x) ∧ ∀ x, ∃ y, m x y = f ∧ m y x = f) := by
  refine ⟨?_, ⟨?_, fun _ _ _ => rfl, thin_div, ?_⟩, fun h => ?_⟩
  · refine ⟨fun _ _ _ => rfl, fun _ => Set.range_id, rz_not_grp, fun a => ?_, rfl,
      fun _ _ => rfl, ?_⟩
    · exact Set.range_const
    · rintro b e hbe ⟨_, h⟩
      exact hbe h
  · exact ⟨⟨fun n => 2 * n, fun a b h => by simp only at h; omega, thin_double⟩, rfl⟩
  · intro f g h
    have hfg : ∀ n, f.1 (g.1 n) = f.1 n := fun n => congrFun (congrArg Subtype.val h) n
    have hid : g.1 = id := funext fun n => f.2.1 (hfg n)
    have := g.2.2
    rw [hid, Set.range_id, Set.compl_univ] at this
    exact this Set.finite_empty
  · exact rz_not_grp (h Bool rz inferInstance (fun _ _ _ => rfl) (fun _ b => ⟨b, rfl⟩))

/-! ### One-sided inverses -/

/-- `grp.foundations.false-one-sided-inverse-is-two-sided.witness`. -/
theorem one_sided_inverse_false :
    (let s : Function.End ℕ := fun n => n + 1
      let t : Function.End ℕ := fun n => n - 1
      let t' : Function.End ℕ := fun n => if n = 0 then 5 else n - 1
      t * s = 1 ∧ s * t ≠ 1 ∧ (¬ ∃ u : Function.End ℕ, s * u = 1) ∧ ¬ IsUnit s ∧
      t' * s = 1 ∧ t' ≠ t) ∧
    ¬ (∀ (M : Type) [Monoid M] (a : M), (∃ b, b * a = 1) → IsUnit a) := by
  let s : Function.End ℕ := fun n => n + 1
  let t : Function.End ℕ := fun n => n - 1
  let t' : Function.End ℕ := fun n => if n = 0 then 5 else n - 1
  have h1 : t * s = 1 := funext fun n => show n + 1 - 1 = n by omega
  have h2 : s * t ≠ 1 := fun h => by
    have : (0 : ℕ) - 1 + 1 = 0 := congrFun h 0
    omega
  have h3 : ¬ ∃ u : Function.End ℕ, s * u = 1 := by
    rintro ⟨u, hu⟩
    have : u 0 + 1 = 0 := congrFun hu 0
    omega
  have h4 : ¬ IsUnit s := fun h => h3 ⟨_, h.mul_val_inv⟩
  have h5 : t' * s = 1 := funext fun n => show (if n + 1 = 0 then 5 else n + 1 - 1) = n by simp
  have h6 : t' ≠ t := fun h => by
    have : (5 : ℕ) = 0 - 1 := congrFun h 0
    omega
  exact ⟨⟨h1, h2, h3, h4, h5, h6⟩, fun h => h4 (h (Function.End ℕ) s ⟨t, h1⟩)⟩

/-! ### Union of three proper subgroups -/

private theorem not_union_two {G : Type*} [Group G] (H K : Subgroup G) (hH : H ≠ ⊤) (hK : K ≠ ⊤)
    (h : ∀ g : G, g ∈ H ∨ g ∈ K) : False := by
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hH)
  obtain ⟨y, -, hy⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hK)
  have hxK : x ∈ K := (h x).resolve_left hx
  have hyH : y ∈ H := (h y).resolve_right hy
  rcases h (x * y) with h' | h'
  · exact hx ((H.mul_mem_cancel_right hyH).1 h')
  · exact hy ((K.mul_mem_cancel_left hxK).1 h')

private theorem index_two_of_three {G : Type*} [Group G] (A B C : Subgroup G) (hA : A ≠ ⊤)
    (hB : B ≠ ⊤) (hC : C ≠ ⊤) (h : ∀ g : G, g ∈ A ∨ g ∈ B ∨ g ∈ C) : A.index = 2 := by
  obtain ⟨a, haA, haB, haC⟩ : ∃ a, a ∈ A ∧ a ∉ B ∧ a ∉ C := by
    by_contra hn
    refine not_union_two B C hB hC fun g => ?_
    by_contra hg
    rw [not_or] at hg
    have gA : g ∈ A := (h g).resolve_right (by tauto)
    obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hA)
    -- every element of `A` lies in `B` or `C`, so `A` is redundant
    apply hn
    exact absurd (show False from by
      have hsub : ∀ z ∈ A, z ∈ B ∨ z ∈ C := fun z hz => by
        by_contra hz'
        rw [not_or] at hz'
        exact hn ⟨z, hz, hz'⟩
      exact (hsub g gA).elim hg.1 hg.2) not_false
  have hBC : ∀ z, z ∈ B → z ∈ C → z ∈ A := by
    intro z zB zC
    have : z * a ∈ A := by
      rcases h (z * a) with h' | h' | h'
      · exact h'
      · exact absurd ((B.mul_mem_cancel_left zB).1 h') haB
      · exact absurd ((C.mul_mem_cancel_left zC).1 h') haC
    exact (A.mul_mem_cancel_right haA).1 this
  have key : ∀ x y, x ∉ A → y ∉ A → x * y ∈ A := by
    have same : ∀ (B C : Subgroup G), (∀ g : G, g ∈ A ∨ g ∈ B ∨ g ∈ C) → a ∉ B →
        (∀ z, z ∈ B → z ∈ C → z ∈ A) → ∀ x y, x ∈ B → x ∉ A → y ∈ B → y ∉ A → x * y ∈ A := by
      intro B C h haB hBC x y xB xA yB yA
      by_contra hxy
      have inC : ∀ b, b ∈ B → b ∉ A → a * b ∈ C := by
        intro b bB bA
        rcases h (a * b) with h' | h' | h'
        · exact absurd ((A.mul_mem_cancel_left haA).1 h') bA
        · exact absurd ((B.mul_mem_cancel_right bB).1 h') haB
        · exact h'
      have h1 := inC x xB xA
      have h2 := inC (x * y) (B.mul_mem xB yB) hxy
      rw [← mul_assoc] at h2
      exact yA (hBC y yB ((C.mul_mem_cancel_left h1).1 h2))
    have mixed : ∀ x y, x ∈ B → x ∉ A → y ∈ C → y ∉ A → x * y ∈ A := by
      intro x y xB xA yC yA
      rcases h (x * y) with h' | h' | h'
      · exact h'
      · exact absurd (hBC y ((B.mul_mem_cancel_left xB).1 h') yC) yA
      · exact absurd (hBC x xB ((C.mul_mem_cancel_right yC).1 h')) xA
    intro x y xA yA
    rcases (h x).resolve_left xA with xB | xC
    · rcases (h y).resolve_left yA with yB | yC
      · exact same B C h haB hBC x y xB xA yB yA
      · exact mixed x y xB xA yC yA
    · rcases (h y).resolve_left yA with yB | yC
      · have := mixed y⁻¹ x⁻¹ (B.inv_mem yB) (mt (A.inv_mem_iff).1 yA) (C.inv_mem xC)
          (mt (A.inv_mem_iff).1 xA)
        rw [← mul_inv_rev] at this
        exact A.inv_mem_iff.1 this
      · exact same C B (fun g => (h g).imp_right Or.symm) haC (fun z zC zB => hBC z zB zC)
          x y xC xA yC yA
  rw [index_eq_two_iff]
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.2 hA)
  refine ⟨w, fun b => ?_⟩
  by_cases hb : b ∈ A
  · exact Or.inr ⟨hb, fun hbw => hw ((A.mul_mem_cancel_left hb).1 hbw)⟩
  · exact Or.inl ⟨key b w hb hw, hb⟩

/-- Rotations of the square. -/
def rot : Subgroup (DihedralGroup 4) where
  carrier := {x | x = .r 0 ∨ x = .r 1 ∨ x = .r 2 ∨ x = .r 3}
  one_mem' := by show (1 : DihedralGroup 4) = _ ∨ _; decide
  mul_mem' := by
    intro a b
    revert a b
    simp only [Set.mem_ofPred_eq]
    decide
  inv_mem' := by
    intro a
    revert a
    simp only [Set.mem_ofPred_eq]
    decide

def klein1 : Subgroup (DihedralGroup 4) where
  carrier := {x | x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2}
  one_mem' := by show (1 : DihedralGroup 4) = _ ∨ _; decide
  mul_mem' := by
    intro a b
    revert a b
    simp only [Set.mem_ofPred_eq]
    decide
  inv_mem' := by
    intro a
    revert a
    simp only [Set.mem_ofPred_eq]
    decide

def klein2 : Subgroup (DihedralGroup 4) where
  carrier := {x | x = .r 0 ∨ x = .r 2 ∨ x = .sr 3 ∨ x = .sr 1}
  one_mem' := by show (1 : DihedralGroup 4) = _ ∨ _; decide
  mul_mem' := by
    intro a b
    revert a b
    simp only [Set.mem_ofPred_eq]
    decide
  inv_mem' := by
    intro a
    revert a
    simp only [Set.mem_ofPred_eq]
    decide

/-- `grp.foundations.false-never-union-of-three.witness`. -/
theorem never_union_of_three_false :
    ((∀ x : V4, x ∈ zpowers va ∨ x ∈ zpowers vb ∨ x ∈ zpowers vc) ∧
      zpowers va ≠ ⊤ ∧ zpowers vb ≠ ⊤ ∧ zpowers vc ≠ ⊤ ∧ va * vb = vc ∧
      (zpowers va : Set V4) = {1, va} ∧ (zpowers vb : Set V4) = {1, vb} ∧
      (zpowers vc : Set V4) = {1, vc}) ∧
    (let i : QuaternionGroup 2 := .a 1
      let j : QuaternionGroup 2 := .xa 0
      let k : QuaternionGroup 2 := .xa 1
      (∀ x, x ∈ zpowers i ∨ x ∈ zpowers j ∨ x ∈ zpowers k) ∧
      Nat.card (zpowers i) = 4 ∧ Nat.card (zpowers j) = 4 ∧ Nat.card (zpowers k) = 4 ∧
      zpowers i ≠ ⊤ ∧ zpowers j ≠ ⊤ ∧ zpowers k ≠ ⊤) ∧
    ((∀ x : DihedralGroup 4, x ∈ rot ∨ x ∈ klein1 ∨ x ∈ klein2) ∧
      rot ≠ ⊤ ∧ klein1 ≠ ⊤ ∧ klein2 ≠ ⊤) ∧
    ¬ (∀ (G : Type) [Group G] (H K L : Subgroup G), H ≠ ⊤ → K ≠ ⊤ → L ≠ ⊤ →
        ¬ ∀ g : G, g ∈ H ∨ g ∈ K ∨ g ∈ L) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G) (h k : G), h ∈ H → h ∉ K → k ∈ K → k ∉ H →
        h * k ∉ H ∧ h * k ∉ K) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G] (F : Set (Subgroup G)), (∀ H ∈ F, H ≠ ⊤) →
        ¬ ∀ g : G, ∃ H ∈ F, g ∈ H) ∧
    (∀ (G : Type*) [Group G] (A B C : Subgroup G), A ≠ ⊤ → B ≠ ⊤ → C ≠ ⊤ →
        (∀ g : G, g ∈ A ∨ g ∈ B ∨ g ∈ C) → A.index = 2 ∧ B.index = 2 ∧ C.index = 2) ∧
    (∀ H : Subgroup (Equiv.Perm (Fin 3)), H.index = 2 ↔ H = alternatingGroup (Fin 3)) ∧
    (∀ A B C : Subgroup (Equiv.Perm (Fin 3)), A ≠ ⊤ → B ≠ ⊤ → C ≠ ⊤ →
        ¬ ∀ g, g ∈ A ∨ g ∈ B ∨ g ∈ C) := by
  have helems : ∀ x : V4, x = 1 ∨ x = va ∨ x = vb ∨ x = vc := by decide
  have hz : ∀ v : V4, v * v = 1 → (zpowers v : Set V4) = {1, v} := by
    intro v hv
    ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 hx
      have h2 : v ^ (2 : ℤ) = 1 := by rw [zpow_two, hv]
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · left; rw [← hk, hm, ← two_mul, zpow_mul, h2, one_zpow]
      · right; rw [← hk, hm, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      exacts [one_mem _, mem_zpowers _]
  have za := hz va (by decide)
  have zb := hz vb (by decide)
  have zc := hz vc (by decide)
  have ne_top : ∀ (v w : V4), (zpowers v : Set V4) = {1, v} → w ≠ 1 → w ≠ v → zpowers v ≠ ⊤ := by
    intro v w hv h1 h2 h
    have : w ∈ (zpowers v : Set V4) := by rw [h]; exact Set.mem_univ _
    rw [hv] at this
    rcases this with h | h
    exacts [h1 h, h2 h]
  have hV : ∀ x : V4, x ∈ zpowers va ∨ x ∈ zpowers vb ∨ x ∈ zpowers vc := by
    intro x
    rcases helems x with rfl | rfl | rfl | rfl
    · exact Or.inl (one_mem _)
    · exact Or.inl (mem_zpowers _)
    · exact Or.inr (Or.inl (mem_zpowers _))
    · exact Or.inr (Or.inr (mem_zpowers _))
  have na := ne_top va vb za (by decide) (by decide)
  have nb := ne_top vb va zb (by decide) (by decide)
  have nc := ne_top vc va zc (by decide) (by decide)
  have gen : ∀ (G : Type) [Group G] (A B C : Subgroup G), A ≠ ⊤ → B ≠ ⊤ → C ≠ ⊤ →
        (∀ g : G, g ∈ A ∨ g ∈ B ∨ g ∈ C) → A.index = 2 := fun G _ A B C => index_two_of_three A B C
  have hS3 : ∀ H : Subgroup (Equiv.Perm (Fin 3)), H.index = 2 ↔ H = alternatingGroup (Fin 3) := by
    intro H
    constructor
    · exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    · rintro rfl
      exact alternatingGroup.index_eq_two
  refine ⟨⟨hV, na, nb, nc, by decide, za, zb, zc⟩, ?_, ?_, ?_, ?_, ?_, ?_, hS3, ?_⟩
  · intro i j k
    have hcov : ∀ x : QuaternionGroup 2, (∃ n : Fin 4, i ^ (n : ℕ) = x) ∨
        (∃ n : Fin 4, j ^ (n : ℕ) = x) ∨ (∃ n : Fin 4, k ^ (n : ℕ) = x) := by
      simp only [i, j, k]
      decide
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have ord : ∀ g : QuaternionGroup 2, g ^ 2 ≠ 1 → g ^ 4 = 1 → Nat.card (zpowers g) = 4 := by
      intro g h2 h4
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)
    have ci : Nat.card (zpowers i) = 4 := ord i (by simp only [i]; decide) (by simp only [i]; decide)
    have cj : Nat.card (zpowers j) = 4 := ord j (by simp only [j]; decide) (by simp only [j]; decide)
    have ck : Nat.card (zpowers k) = 4 := ord k (by simp only [k]; decide) (by simp only [k]; decide)
    have nt : ∀ g : QuaternionGroup 2, Nat.card (zpowers g) = 4 → zpowers g ≠ ⊤ := by
      intro g hg h
      rw [h, card_top, Nat.card_eq_fintype_card, QuaternionGroup.card] at hg
      omega
    refine ⟨fun x => ?_, ci, cj, ck, nt _ ci, nt _ cj, nt _ ck⟩
    rcases hcov x with ⟨n, hn⟩ | ⟨n, hn⟩ | ⟨n, hn⟩
    · exact Or.inl (hn ▸ pow_mem (mem_zpowers _) _)
    · exact Or.inr (Or.inl (hn ▸ pow_mem (mem_zpowers _) _))
    · exact Or.inr (Or.inr (hn ▸ pow_mem (mem_zpowers _) _))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show ∀ x : DihedralGroup 4, (x = .r 0 ∨ x = .r 1 ∨ x = .r 2 ∨ x = .r 3) ∨
        (x = .r 0 ∨ x = .r 2 ∨ x = .sr 0 ∨ x = .sr 2) ∨
        (x = .r 0 ∨ x = .r 2 ∨ x = .sr 3 ∨ x = .sr 1)
      decide
    · intro h
      have : (DihedralGroup.sr 0 : DihedralGroup 4) ∈ rot := h ▸ mem_top _
      revert this
      show ¬ (_ ∨ _ ∨ _ ∨ _)
      decide
    · intro h
      have : (DihedralGroup.r 1 : DihedralGroup 4) ∈ klein1 := h ▸ mem_top _
      revert this
      show ¬ (_ ∨ _ ∨ _ ∨ _)
      decide
    · intro h
      have : (DihedralGroup.r 1 : DihedralGroup 4) ∈ klein2 := h ▸ mem_top _
      revert this
      show ¬ (_ ∨ _ ∨ _ ∨ _)
      decide
  · intro h
    exact h V4 _ _ _ na nb nc hV
  · intro G _ H K h k hH hK kK kH
    exact ⟨fun h' => kH ((H.mul_mem_cancel_left hH).1 h'),
      fun h' => hK ((K.mul_mem_cancel_right kK).1 h')⟩
  · intro G _ _ F hF h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    obtain ⟨H, hH, gH⟩ := h g
    exact hF H hH (eq_top_iff.2 fun x _ => (zpowers_le.2 gH) (hg x))
  · intro G _ A B C hA hB hC h
    exact ⟨index_two_of_three A B C hA hB hC h,
      index_two_of_three B A C hB hA hC fun g => by have := h g; tauto,
      index_two_of_three C A B hC hA hB fun g => by have := h g; tauto⟩
  · intro A B C hA hB hC h
    have a := (hS3 A).1 (index_two_of_three A B C hA hB hC h)
    have b := (hS3 B).1 (index_two_of_three B A C hB hA hC fun g => by have := h g; tauto)
    have c := (hS3 C).1 (index_two_of_three C A B hC hA hB fun g => by have := h g; tauto)
    refine hA (eq_top_iff.2 fun g _ => ?_)
    have := h g
    rw [b, c, ← a] at this
    tauto

/-! ### No proper subgroups -/

/-- `grp.foundations.false-no-proper-subgroups-implies-prime-order.witness`. -/
theorem no_proper_subgroups_false :
    (let T := Multiplicative (ZMod 1);
      (∀ H : Subgroup T, H = ⊤) ∧ (⊥ : Subgroup T) = ⊤ ∧ IsCyclic T ∧ Nat.card T = 1 ∧
        ¬ Nat.Prime (Nat.card T)) ∧
    ¬ (∀ (G : Type) [CommGroup G], (∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) →
        IsCyclic G ∧ Nat.Prime (Nat.card G)) ∧
    (∀ (G : Type*) [Group G], (∀ H : Subgroup G, H = ⊥ ∨ H = ⊤) ↔
        Subsingleton G ∨ (IsCyclic G ∧ Nat.Prime (Nat.card G))) := by
  have hsub : ∀ (G : Type) [Group G] [Subsingleton G] (H : Subgroup G), H = ⊥ ∨ H = ⊤ :=
    fun G _ _ H => Or.inl (Subsingleton.elim _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro T
    have : Subsingleton T := inferInstanceAs (Subsingleton (ZMod 1))
    have hc : Nat.card T = 1 := Nat.card_unique
    exact ⟨fun H => Subsingleton.elim _ _, Subsingleton.elim _ _, inferInstance, hc,
      by rw [hc]; exact Nat.not_prime_one⟩
  · intro h
    have : Subsingleton (Multiplicative (ZMod 1)) := inferInstanceAs (Subsingleton (ZMod 1))
    have := (h (Multiplicative (ZMod 1)) (hsub _)).2
    rw [Nat.card_unique] at this
    exact Nat.not_prime_one this
  · intro G _
    constructor
    · intro h
      rcases subsingleton_or_nontrivial G with hs | hs
      · exact Or.inl hs
      right
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have gen : ∀ x : G, x ≠ 1 → zpowers x = ⊤ := fun x hx =>
        (h _).resolve_left (fun e => hx (zpowers_eq_bot.1 e))
      have hc : IsCyclic G := ⟨⟨g, fun x => by
        show x ∈ zpowers g
        rw [gen g hg]; trivial⟩⟩
      refine ⟨hc, ?_⟩
      let _ := IsCyclic.commGroup (α := G)
      have : IsSimpleGroup G := ⟨fun H _ => h H⟩
      exact IsSimpleGroup.prime_card
    · rintro (hs | ⟨_, hp⟩) H
      · exact Or.inl (Subsingleton.elim _ _)
      · have : Fact (Nat.Prime (Nat.card G)) := ⟨hp⟩
        exact eq_bot_or_eq_top_of_prime_card H

/-! ### Isomorphic to a proper subgroup -/

/-- `grp.foundations.false-not-isomorphic-to-proper-subgroup.witness`. The integers are written
multiplicatively; `ofAdd 2` generates `2ℤ`. -/
theorem isomorphic_to_proper_subgroup :
    (let Z := Multiplicative ℤ
      let E : Subgroup Z := zpowers (Multiplicative.ofAdd 2)
      E ≠ ⊤ ∧ ∃ e : Z ≃* E, ∀ k : ℤ, (e (Multiplicative.ofAdd k) : Z) = Multiplicative.ofAdd (2 * k)) ∧
    (∀ (G : Type*) [Group G] [IsCyclic G] [Infinite G] (H : Subgroup G), H ≠ ⊥ →
      Nonempty (G ≃* H)) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), H ≠ ⊤ → ¬ Nonempty (G ≃* H)) := by
  have main : let Z := Multiplicative ℤ
      let E : Subgroup Z := zpowers (Multiplicative.ofAdd 2)
      E ≠ ⊤ ∧ ∃ e : Z ≃* E, ∀ k : ℤ, (e (Multiplicative.ofAdd k) : Z) = Multiplicative.ofAdd (2 * k) := by
    intro Z E
    refine ⟨?_, ?_⟩
    · intro h
      have : (Multiplicative.ofAdd (1 : ℤ) : Z) ∈ E := h ▸ mem_top _
      obtain ⟨n, hn⟩ := mem_zpowers_iff.1 this
      have := congrArg Multiplicative.toAdd hn
      simp at this
      omega
    · let f : Z →* Z := zpowersHom Z (Multiplicative.ofAdd 2)
      have hf : ∀ k : ℤ, f (Multiplicative.ofAdd k) = Multiplicative.ofAdd (2 * k) := by
        intro k
        show (Multiplicative.ofAdd (2 : ℤ)) ^ k = _
        rw [← ofAdd_zsmul, smul_eq_mul, mul_comm]
      have hinj : Function.Injective f := by
        intro a b hab
        have ha := hf a.toAdd
        have hb := hf b.toAdd
        rw [ofAdd_toAdd] at ha hb
        rw [ha, hb] at hab
        have := congrArg Multiplicative.toAdd hab
        simp at this
        exact this
      have hr : f.range = E := by
        ext x
        constructor
        · rintro ⟨y, rfl⟩
          exact mem_zpowers_iff.2 ⟨y.toAdd, rfl⟩
        · intro hx
          obtain ⟨n, hn⟩ := mem_zpowers_iff.1 hx
          exact ⟨Multiplicative.ofAdd n, hn⟩
      refine ⟨(MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hr), fun k => ?_⟩
      exact hf k
  refine ⟨main, ?_, ?_⟩
  · intro G _ _ _ H hH
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    have hg0 : orderOf g = 0 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_zero_of_infinite]
    obtain ⟨x, hx, hx1⟩ := H.bot_or_exists_ne_one.resolve_left hH
    have hx0 : ¬ IsOfFinOrder x := by
      intro hf
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (hg x)
      obtain ⟨m, hm, hm1⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
      rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hg0, Nat.cast_zero,
        zero_dvd_iff, mul_eq_zero] at hm1
      rcases hm1 with h | h
      · exact hx1 (by rw [h, zpow_zero])
      · omega
    have : Infinite H :=
      Infinite.of_injective (fun n : ℕ => (⟨x ^ n, H.pow_mem hx n⟩ : H))
        (fun a b h => injective_pow_iff_not_isOfFinOrder.2 hx0 (congrArg Subtype.val h))
    exact ⟨mulEquivOfCyclicCardEq (by
      rw [Nat.card_eq_zero_of_infinite, Nat.card_eq_zero_of_infinite])⟩
  · intro h
    obtain ⟨hne, e, -⟩ := main
    exact h _ _ hne ⟨e⟩

/-! ### One exponent law -/

private theorem shifted {G : Type*} [Group G] (a b : G) (n : ℤ) :
    (a * b) ^ n = a ^ n * b ^ n ↔ (b * a) ^ (n - 1) = a ^ (n - 1) * b ^ (n - 1) := by
  have h1 : (a * b) ^ n = a * (b * a) ^ (n - 1) * b := by
    have c : a * (b * a) ^ (n - 1) * a⁻¹ = (a * b) ^ (n - 1) := by
      rw [← conj_zpow]; congr 1; group
    calc (a * b) ^ n = (a * b) ^ (n - 1) * (a * b) := by
          rw [← zpow_add_one, sub_add_cancel]
      _ = a * (b * a) ^ (n - 1) * b := by rw [← c]; group
  have h2 : a ^ n * b ^ n = a * (a ^ (n - 1) * b ^ (n - 1)) * b := by
    rw [← mul_assoc, ← zpow_one_add, mul_assoc, ← zpow_add_one, sub_add_cancel,
      add_sub_cancel]
  rw [h1, h2, mul_left_inj, mul_right_inj]

/-- `grp.foundations.false-one-exponent-law-forces-abelian.witness`. -/
theorem one_exponent_law_false :
    ((∀ a : Equiv.Perm (Fin 3), a ^ (6 : ℤ) = 1) ∧
      (∀ a b : Equiv.Perm (Fin 3), (a * b) ^ (6 : ℤ) = a ^ (6 : ℤ) * b ^ (6 : ℤ)) ∧
      ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a) ∧
    ((∀ g : DihedralGroup 4, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 4) ∧
      (∃ g : DihedralGroup 4, orderOf g = 1) ∧ (∃ g : DihedralGroup 4, orderOf g = 2) ∧
      (∃ g : DihedralGroup 4, orderOf g = 4) ∧
      (∀ g : DihedralGroup 4, g ^ (4 : ℤ) = 1) ∧
      (∀ a b : DihedralGroup 4, (a * b) ^ (4 : ℤ) = a ^ (4 : ℤ) * b ^ (4 : ℤ)) ∧
      ¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
    (∀ (G : Type*) [Group G] (a b : G) (n : ℤ),
      (a * b) ^ n = a ^ n * b ^ n ↔ (b * a) ^ (n - 1) = a ^ (n - 1) * b ^ (n - 1)) ∧
    (∀ (G : Type*) [Group G] (a b : G), (a * b) ^ (2 : ℤ) = a ^ (2 : ℤ) * b ^ (2 : ℤ) ↔ b * a = a * b) ∧
    (∀ a b : Equiv.Perm (Fin 3), (b * a) ^ (5 : ℤ) = a ^ (5 : ℤ) * b ^ (5 : ℤ) ∧
      (b * a) ^ (5 : ℤ) = (b * a)⁻¹ ∧ a ^ (5 : ℤ) = a⁻¹ ∧ b ^ (5 : ℤ) = b⁻¹) ∧
    ¬ (∀ (G : Type) [Group G] (n : ℤ), n ≠ 0 → n ≠ 1 → (∀ a b : G, (a * b) ^ n = a ^ n * b ^ n) →
        ∀ a b : G, a * b = b * a) := by
  have s6 : ∀ a : Equiv.Perm (Fin 3), a ^ (6 : ℕ) = 1 := by decide
  have s6' : ∀ a : Equiv.Perm (Fin 3), a ^ (6 : ℤ) = 1 := fun a => by exact_mod_cast s6 a
  have s5 : ∀ a : Equiv.Perm (Fin 3), a ^ (5 : ℤ) = a⁻¹ := fun a => by
    rw [show (5 : ℤ) = 6 - 1 by norm_num, zpow_sub, s6', one_mul, zpow_one]
  have law : ∀ a b : Equiv.Perm (Fin 3), (a * b) ^ (6 : ℤ) = a ^ (6 : ℤ) * b ^ (6 : ℤ) :=
    fun a b => by rw [s6', s6', s6', one_mul]
  have nc : ¬ ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := by decide
  have d4 : ∀ g : DihedralGroup 4, g ^ (4 : ℕ) = 1 := by decide
  have d4' : ∀ a : DihedralGroup 4, a ^ (4 : ℤ) = 1 := fun a => by exact_mod_cast d4 a
  have ords : ∀ g : DihedralGroup 4, orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 4 := by
    intro g
    have hd : orderOf g ∣ 2 ^ 2 := orderOf_dvd_of_pow_eq_one (d4 g)
    obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    interval_cases k <;> simp [he]
  have o2 : orderOf (DihedralGroup.r 2 : DihedralGroup 4) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  refine ⟨⟨s6', law, nc⟩,
    ⟨ords, ⟨1, orderOf_one⟩, ⟨_, o2⟩, ⟨_, DihedralGroup.orderOf_r_one⟩, d4',
      fun a b => by rw [d4', d4', d4', one_mul], by decide⟩,
    fun G _ a b n => shifted a b n, ?_, ?_, ?_⟩
  · intro G _ a b
    rw [shifted]
    norm_num
  · intro a b
    refine ⟨?_, s5 _, s5 _, s5 _⟩
    have := (shifted a b 6).1 (law a b)
    norm_num at this ⊢
    exact this
  · intro h
    exact nc (h (Equiv.Perm (Fin 3)) 6 (by norm_num) (by norm_num) law)

end Arche.Lessons.Sol.L1.B06
