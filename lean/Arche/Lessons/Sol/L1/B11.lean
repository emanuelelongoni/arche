import Mathlib

/-!
Certificates for worked solutions of exercises on binary operations and on coprime orders.
-/

namespace Arche.Lessons.Sol.L1.B11

open scoped Pointwise

/-- x.grp.foundations.binary-operations.11.solution -/
theorem maps_one_sided_inverses {X : Type*} (f : X → X) :
    ((∃ g : X → X, g ∘ f = id) ↔ Function.Injective f) ∧
    ((∃ h : X → X, f ∘ h = id) ↔ Function.Surjective f) ∧
    (@IsUnit (Function.End X) _ f ↔ Function.Bijective f) ∧
    (∀ g : X → X, g ∘ f = id → f ∘ g = id → ∀ y x : X, g y = x ↔ f x = y) := by
  have hinj : (∃ g : X → X, g ∘ f = id) ↔ Function.Injective f := by
    constructor
    · rintro ⟨g, hg⟩
      exact Function.LeftInverse.injective (g := g) (fun x => congrFun hg x)
    · intro hf
      rcases isEmpty_or_nonempty X with h | h
      · exact ⟨id, funext fun x => (h.false x).elim⟩
      · exact ⟨Function.invFun f, funext (Function.leftInverse_invFun hf)⟩
  have hsurj : (∃ h : X → X, f ∘ h = id) ↔ Function.Surjective f := by
    constructor
    · rintro ⟨h, hh⟩ y
      exact ⟨h y, congrFun hh y⟩
    · intro hf
      exact ⟨Function.surjInv hf, funext (Function.surjInv_eq hf)⟩
  refine ⟨hinj, hsurj, ?_, ?_⟩
  · constructor
    · intro hu
      obtain ⟨u, hu⟩ := hu
      have h1 : (u.inv : X → X) ∘ f = id := by
        rw [← hu]; exact u.inv_val
      have h2 : f ∘ (u.inv : X → X) = id := by
        rw [← hu]; exact u.val_inv
      exact ⟨hinj.1 ⟨_, h1⟩, hsurj.1 ⟨_, h2⟩⟩
    · intro hf
      obtain ⟨g, hg⟩ := hinj.2 hf.1
      obtain ⟨h, hh⟩ := hsurj.2 hf.2
      have hgh : g = h := by
        calc g = g ∘ (f ∘ h) := by rw [hh]; rfl
          _ = (g ∘ f) ∘ h := rfl
          _ = h := by rw [hg]; rfl
      exact ⟨⟨f, g, by rw [hgh]; exact hh, hg⟩, rfl⟩
  · intro g h1 h2 y x
    constructor
    · rintro rfl
      exact congrFun h2 y
    · rintro rfl
      exact congrFun h1 x

/-- x.grp.foundations.binary-operations.12.solution -/
theorem submonoid_other_neutral :
    (let D : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x => !![x, 0; 0, 0];
      (∀ x y, D x * D y = D (x * y)) ∧ (∀ x, D 1 * D x = D x ∧ D x * D 1 = D x) ∧ D 1 ≠ 1 ∧
      ¬ IsUnit (D 1)) ∧
    ((∀ a ∈ ({0} : Set ℤ), ∀ b ∈ ({0} : Set ℤ), a * b ∈ ({0} : Set ℤ)) ∧
      (∀ a ∈ ({0} : Set ℤ), (0 : ℤ) * a = a ∧ a * 0 = a) ∧ (0 : ℤ) ≠ 1 ∧ ¬ IsUnit (0 : ℤ)) ∧
    (∀ (M : Type*) [Monoid M] (N : Set M), (∀ a ∈ N, ∀ b ∈ N, a * b ∈ N) →
      ∀ f ∈ N, (∀ b ∈ N, f * b = b ∧ b * f = b) →
        f * f = f ∧ (((∃ g : M, g * f = 1) ∨ (∃ g : M, f * g = 1)) → f = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro D
    have hm : ∀ x y, D x * D y = D (x * y) := by
      intro x y
      ext i j
      fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨hm, fun x => ⟨by rw [hm, one_mul], by rw [hm, mul_one]⟩, ?_, ?_⟩
    · intro h
      have := congrFun (congrFun h 1) 1
      simp [D] at this
    · intro h
      have := (Matrix.isUnit_iff_isUnit_det _).1 h
      simp [D, Matrix.det_fin_two] at this
  · refine ⟨?_, ?_, by decide, not_isUnit_zero⟩
    · rintro a rfl b rfl; simp
    · rintro a rfl; simp
  · intro M _ N _ f hf hn
    have hff := (hn f hf).1
    refine ⟨hff, ?_⟩
    rintro (⟨g, hg⟩ | ⟨g, hg⟩)
    · calc f = (g * f) * f := by rw [hg, one_mul]
        _ = g * (f * f) := mul_assoc _ _ _
        _ = 1 := by rw [hff, hg]
    · calc f = f * (f * g) := by rw [hg, mul_one]
        _ = (f * f) * g := (mul_assoc _ _ _).symm
        _ = 1 := by rw [hff, hg]

theorem isUnit_set_iff {M : Type*} [Monoid M] (A : Set M) :
  IsUnit A ↔ ∃ u : M, IsUnit u ∧ A = {u} := by
  constructor
  · intro hA
    obtain ⟨U, rfl⟩ := hA
    have hAB : (U : Set M) * (U.inv : Set M) = {1} := U.val_inv
    have hBA : (U.inv : Set M) * (U : Set M) = {1} := U.inv_val
    have h1 : ((U : Set M) * (U.inv : Set M)).Nonempty := by
      rw [hAB]; exact Set.singleton_nonempty _
    obtain ⟨hAne, hBne⟩ := Set.mul_nonempty.1 h1
    have hinv : ∀ a ∈ (U : Set M), ∀ b ∈ U.inv, a * b = 1 ∧ b * a = 1 := by
      intro a ha b hb
      constructor
      · have := Set.mul_mem_mul ha hb
        rwa [hAB] at this
      · have := Set.mul_mem_mul hb ha
        rwa [hBA] at this
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    have hB : ∀ b' ∈ U.inv, b' = b := by
      intro b' hb'
      exact left_inv_eq_right_inv (hinv a ha b' hb').2 (hinv a ha b hb).1
    have hA' : ∀ a' ∈ (U : Set M), a' = a := by
      intro a' ha'
      exact left_inv_eq_right_inv (hinv a' ha' b hb).1 (hinv a ha b hb).2
    refine ⟨a, ⟨⟨a, b, (hinv a ha b hb).1, (hinv a ha b hb).2⟩, rfl⟩, ?_⟩
    exact Set.eq_singleton_iff_unique_mem.2 ⟨ha, hA'⟩
  · rintro ⟨u, ⟨v, rfl⟩, rfl⟩
    refine ⟨⟨{(v : M)}, {((v⁻¹ : Mˣ) : M)}, ?_, ?_⟩, rfl⟩
    · rw [Set.singleton_mul_singleton, v.mul_inv, Set.singleton_one]
    · rw [Set.singleton_mul_singleton, v.inv_mul, Set.singleton_one]

/-- x.grp.foundations.binary-operations.14.solution -/
theorem units_of_powerset :
    (∀ (M : Type*) [Monoid M],
      (∀ A : Set M, IsUnit A ↔ ∃ u : M, IsUnit u ∧ A = {u}) ∧
      (∀ B : Set M, (∅ : Set M) * B = ∅ ∧ (∅ : Set M) * B ≠ {1}) ∧
      ¬ IsUnit (∅ : Set M) ∧ ¬ (∀ A : Set M, IsUnit A)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card {A : Set G // IsUnit A} = Nat.card G) := by
  refine ⟨?_, ?_⟩
  · intro M _
    have he : ¬ IsUnit (∅ : Set M) := by
      rw [isUnit_set_iff]
      rintro ⟨u, _, h⟩
      exact (Set.singleton_nonempty u).ne_empty h.symm
    refine ⟨isUnit_set_iff, fun B => ?_, he, fun h => he (h ∅)⟩
    rw [Set.empty_mul]
    exact ⟨rfl, (Set.singleton_nonempty (1 : M)).ne_empty.symm⟩
  · intro G _ _
    symm
    refine Nat.card_congr (Equiv.ofBijective
      (fun g : G => (⟨{g}, (isUnit_set_iff _).2 ⟨g, Group.isUnit g, rfl⟩⟩ : {A : Set G // IsUnit A})) ⟨?_, ?_⟩)
    · intro a b h
      exact Set.singleton_injective (congrArg Subtype.val h)
    · rintro ⟨A, hA⟩
      obtain ⟨u, _, rfl⟩ := (isUnit_set_iff A).1 hA
      exact ⟨u, rfl⟩

theorem prod_perm_of_commute {S : Type*} [Semigroup S] {n : ℕ} (a : Fin n → S)
    (h : ∀ i k, a i * a k = a k * a i) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn fun i => (a (σ i) : WithOne S)).prod =
      (List.ofFn fun i => (a i : WithOne S)).prod := by
  refine List.Perm.prod_eq' (Equiv.Perm.ofFn_comp_perm σ (fun i => (a i : WithOne S))) ?_
  refine List.pairwise_of_forall_mem_list ?_
  intro x hx y hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
  show (a (σ i) : WithOne S) * (a (σ k) : WithOne S) = (a (σ k) : WithOne S) * (a (σ i) : WithOne S)
  rw [← WithOne.coe_mul, ← WithOne.coe_mul, h]

/-- x.grp.foundations.binary-operations.15.solution -/
theorem product_independent_of_order :
    (∀ (S : Type*) [Semigroup S], (∀ x y : S, x * y = y * x) →
      ∀ (n : ℕ), 1 ≤ n → ∀ (a : Fin n → S) (σ : Equiv.Perm (Fin n)),
        (List.ofFn fun i => (a (σ i) : WithOne S)).prod =
          (List.ofFn fun i => (a i : WithOne S)).prod) ∧
    (∀ (S : Type*) [Semigroup S] (n : ℕ), 1 ≤ n → ∀ (a : Fin n → S),
      (∀ i k, a i * a k = a k * a i) → ∀ (σ : Equiv.Perm (Fin n)),
        (List.ofFn fun i => (a (σ i) : WithOne S)).prod =
          (List.ofFn fun i => (a i : WithOne S)).prod) := by
  exact ⟨fun S _ h n _ a σ => prod_perm_of_commute a (fun i k => h _ _) σ,
    fun S _ n _ a h σ => prod_perm_of_commute a h σ⟩

/-- The operation on two elements with values `a b c d` at `00, 01, 10, 11`. -/
def op2 (a b c d x y : Fin 2) : Fin 2 :=
  if x = 0 then (if y = 0 then a else b) else (if y = 0 then c else d)

theorem assoc_of_neutral_mem {α : Type*} (m : α → α → α) (e : α)
    (h : ∀ x, m e x = x ∧ m x e = x) (x y z : α) (hx : x = e ∨ y = e ∨ z = e) :
    m (m x y) z = m x (m y z) := by
  rcases hx with rfl | rfl | rfl
  · rw [(h y).1, (h (m y z)).1]
  · rw [(h x).2, (h z).1]
  · rw [(h (m x y)).2, (h y).2]

set_option synthInstance.maxSize 2000 in
/-- x.grp.foundations.binary-operations.16.solution -/
theorem two_element_tables :
    (∀ a b c d : Fin 2,
      (∀ x y z, op2 a b c d (op2 a b c d x y) z = op2 a b c d x (op2 a b c d y z)) ↔
        (a, b, c, d) ∈ [(0,0,0,0), (0,0,0,1), (0,0,1,1), (0,1,0,1), (0,1,1,0), (0,1,1,1),
          (1,0,0,1), (1,1,1,1)]) ∧
    (∀ a b c d : Fin 2,
      (∀ x y, op2 a b c d x y = op2 a b c d y x) ↔
        (a, b, c, d) ∈ [(0,0,0,0), (0,0,0,1), (0,1,1,0), (0,1,1,1), (1,0,0,0), (1,0,0,1),
          (1,1,1,0), (1,1,1,1)]) ∧
    (∀ a b c d e : Fin 2,
      (∀ x, op2 a b c d e x = x ∧ op2 a b c d x e = x) ↔
        (a, b, c, d, e) ∈ [(0,0,0,1,1), (0,1,1,0,0), (0,1,1,1,0), (1,0,0,1,1)]) ∧
    (let bad : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Prop :=
        fun a b c d x y z => op2 a b c d (op2 a b c d x y) z ≠ op2 a b c d x (op2 a b c d y z);
      bad 0 0 1 0 1 0 1 ∧ bad 0 1 0 0 1 0 1 ∧ bad 1 0 0 0 0 0 1 ∧ bad 1 0 1 0 0 0 0 ∧
      bad 1 0 1 1 0 1 0 ∧ bad 1 1 0 0 0 0 0 ∧ bad 1 1 0 1 0 1 0 ∧ bad 1 1 1 0 1 1 0) ∧
    (∀ x y : Fin 2,
      op2 0 0 0 0 x y = 0 ∧ op2 0 0 0 1 x y = min x y ∧
      (op2 0 0 1 0 x y = 1 ↔ x = 1 ∧ ¬ y = 1) ∧ op2 0 0 1 1 x y = x ∧
      (op2 0 1 0 0 x y = 1 ↔ ¬ x = 1 ∧ y = 1) ∧ op2 0 1 0 1 x y = y ∧
      op2 0 1 1 0 x y = x + y ∧ op2 0 1 1 1 x y = max x y ∧
      (op2 1 0 0 0 x y = 1 ↔ ¬ x = 1 ∧ ¬ y = 1) ∧ (op2 1 0 0 1 x y = 1 ↔ x = y) ∧
      op2 1 0 0 1 x y = x + y + 1 ∧ (op2 1 0 1 0 x y = 1 ↔ ¬ y = 1) ∧
      (op2 1 0 1 1 x y = 1 ↔ x = 1 ∨ ¬ y = 1) ∧ (op2 1 1 0 0 x y = 1 ↔ ¬ x = 1) ∧
      (op2 1 1 0 1 x y = 1 ↔ ¬ x = 1 ∨ y = 1) ∧ (op2 1 1 1 0 x y = 1 ↔ ¬ (x = 1 ∧ y = 1)) ∧
      op2 1 1 1 1 x y = 1) ∧
    (Fintype.card {t : Fin 2 × Fin 2 × Fin 2 × Fin 2 //
        ∀ x y z, op2 t.1 t.2.1 t.2.2.1 t.2.2.2 (op2 t.1 t.2.1 t.2.2.1 t.2.2.2 x y) z =
          op2 t.1 t.2.1 t.2.2.1 t.2.2.2 x (op2 t.1 t.2.1 t.2.2.1 t.2.2.2 y z)} = 8 ∧
      Fintype.card {t : Fin 2 × Fin 2 × Fin 2 × Fin 2 //
        ∀ x y, op2 t.1 t.2.1 t.2.2.1 t.2.2.2 x y = op2 t.1 t.2.1 t.2.2.1 t.2.2.2 y x} = 8 ∧
      Fintype.card {t : Fin 2 × Fin 2 × Fin 2 × Fin 2 //
        (∀ x y z, op2 t.1 t.2.1 t.2.2.1 t.2.2.2 (op2 t.1 t.2.1 t.2.2.1 t.2.2.2 x y) z =
          op2 t.1 t.2.1 t.2.2.1 t.2.2.2 x (op2 t.1 t.2.1 t.2.2.1 t.2.2.2 y z)) ∧
        ∀ x y, op2 t.1 t.2.1 t.2.2.1 t.2.2.2 x y = op2 t.1 t.2.1 t.2.2.1 t.2.2.2 y x} = 6 ∧
      Fintype.card {t : Fin 2 × Fin 2 × Fin 2 × Fin 2 //
        ∃ e, ∀ x, op2 t.1 t.2.1 t.2.2.1 t.2.2.2 e x = x ∧
          op2 t.1 t.2.1 t.2.2.1 t.2.2.2 x e = x} = 4) ∧
    (∀ (α : Type*) (m : α → α → α) (e : α), (∀ x, m e x = x ∧ m x e = x) →
      ∀ x y z, (x = e ∨ y = e ∨ z = e) → m (m x y) z = m x (m y z)) ∧
    (∀ (α : Type*), Nat.card α = 2 → ∀ (m : α → α → α), (∃ e, ∀ x, m e x = x ∧ m x e = x) →
      ∀ x y z, m (m x y) z = m x (m y z)) ∧
    (∃ m : Fin 3 → Fin 3 → Fin 3, (∀ x, m 0 x = x ∧ m x 0 = x) ∧ m 1 1 = 2 ∧ m 1 2 = 1 ∧
      m 2 1 = 1 ∧ m 2 2 = 1 ∧ m (m 1 1) 2 = 1 ∧ m 1 (m 1 2) = 2 ∧
      ¬ ∀ x y z, m (m x y) z = m x (m y z)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    fun α m e h x y z hx => assoc_of_neutral_mem m e h x y z hx, ?_, ?_⟩
  · intro α hα m ⟨e, he⟩ x y z
    obtain ⟨a, ha, huniq⟩ := (Nat.card_eq_two_iff' e).1 hα
    have cases : ∀ w : α, w = e ∨ w = a := fun w => by
      by_cases h : w = e
      · exact Or.inl h
      · exact Or.inr (huniq w h)
    by_cases h : x = e ∨ y = e ∨ z = e
    · exact assoc_of_neutral_mem m e he x y z h
    · simp only [not_or] at h
      obtain ⟨hx, hy, hz⟩ := h
      rw [huniq x hx, huniq y hy, huniq z hz]
      rcases cases (m a a) with hc | hc
      · rw [hc, (he a).1, (he a).2]
      · rw [hc, hc]
  · refine ⟨fun x y => if x = 0 then y else if y = 0 then x else if x = 1 ∧ y = 1 then 2 else 1,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- x.grp.foundations.binary-operations.17.solution -/
theorem affine_operations (p q r s : ℝ) :
    let m : ℝ → ℝ → ℝ := fun a b => r + p * a + q * b + s * a * b
    let A : Prop := ∀ a b c, m (m a b) c = m a (m b c)
    (A ↔ r * (p - q) = 0 ∧ p ^ 2 - p = r * s ∧ q ^ 2 - q = r * s ∧ s * (p - q) = 0) ∧
    (A ↔ (s ≠ 0 ∧ p = q ∧ r = (q ^ 2 - q) / s) ∨
      (s = 0 ∧ ((p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 0 ∧ r = 0) ∨
        (p = 0 ∧ q = 1 ∧ r = 0)))) ∧
    (s = 0 → p = 0 → q = 0 → (∀ a b, m a b = r) ∧ ¬ ∃ e, ∀ b, m e b = b ∧ m b e = b) ∧
    (s = 0 → p = 1 → q = 0 → r = 0 → (∀ a b, m a b = a) ∧ (∀ e a, m a e = a) ∧
      (¬ ∃ e, ∀ b, m e b = b)) ∧
    (s = 0 → p = 0 → q = 1 → r = 0 → (∀ a b, m a b = b) ∧ (∀ e b, m e b = b) ∧
      (¬ ∃ e, ∀ a, m a e = a)) ∧
    (s = 0 → p = 1 → q = 1 → (∀ a b, m a b = a + b + r) ∧ (∀ b, m (-r) b = b ∧ m b (-r) = b) ∧
      (∀ a, m a (-a - 2 * r) = -r ∧ m (-a - 2 * r) a = -r) ∧
      (∀ a b, m a b + r = (a + r) + (b + r))) ∧
    (A → s ≠ 0 →
      let φ : ℝ → ℝ := fun x => s * x + q
      let e : ℝ := (1 - q) / s
      Function.Bijective φ ∧ (∀ a b, φ (m a b) = φ a * φ b) ∧
      (∀ b, m e b = b ∧ m b e = b) ∧
      (∀ a, (∃ b, m a b = e ∧ m b a = e) ↔ a ≠ -q / s) ∧
      (∀ a, a ≠ -q / s →
        m a ((1 / φ a - q) / s) = e ∧ m ((1 / φ a - q) / s) a = e) ∧
      (∀ b, m (-q / s) b = -q / s ∧ m b (-q / s) = -q / s) ∧
      (∀ a b, a ≠ -q / s → b ≠ -q / s → m a b ≠ -q / s)) ∧
    (∀ e, (∀ b, m e b = b ∧ m b e = b) → A) ∧
    (p = 1 → q = 1 → s = 1 → r = 0 → ∀ a b, m a b + 1 = (a + 1) * (b + 1)) := by
  intro m A
  have hchar : A ↔ r * (p - q) = 0 ∧ p ^ 2 - p = r * s ∧ q ^ 2 - q = r * s ∧ s * (p - q) = 0 := by
    have diff : ∀ a b c, m (m a b) c - m a (m b c) =
        r * (p - q) + (p ^ 2 - p - r * s) * a + (q - q ^ 2 + r * s) * c + s * (p - q) * a * c := by
      intro a b c; simp only [m]; ring
    constructor
    · intro h
      have z : ∀ a c : ℝ, r * (p - q) + (p ^ 2 - p - r * s) * a + (q - q ^ 2 + r * s) * c
          + s * (p - q) * a * c = 0 := by
        intro a c
        rw [← diff a 0 c, h, sub_self]
      have h00 := z 0 0
      have h10 := z 1 0
      have h01 := z 0 1
      have h11 := z 1 1
      refine ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3, h4⟩ a b c
      have := diff a b c
      have e2 : p ^ 2 - p - r * s = 0 := by linarith
      have e3 : q - q ^ 2 + r * s = 0 := by linarith
      rw [h1, e2, e3, h4] at this
      simp only [zero_mul, add_zero] at this
      linarith
  have hclass : A ↔ (s ≠ 0 ∧ p = q ∧ r = (q ^ 2 - q) / s) ∨
      (s = 0 ∧ ((p = 0 ∧ q = 0) ∨ (p = 1 ∧ q = 1) ∨ (p = 1 ∧ q = 0 ∧ r = 0) ∨
        (p = 0 ∧ q = 1 ∧ r = 0))) := by
    rw [hchar]
    by_cases hs : s = 0
    · subst hs
      constructor
      · rintro ⟨h1, h2, h3, -⟩
        refine Or.inr ⟨rfl, ?_⟩
        have hp : p * (p - 1) = 0 := by linear_combination h2
        have hq : q * (q - 1) = 0 := by linear_combination h3
        rcases mul_eq_zero.1 hp with hp | hp <;> rcases mul_eq_zero.1 hq with hq | hq
        · exact Or.inl ⟨hp, hq⟩
        · have hq' : q = 1 := by linarith
          subst hp hq'
          exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by linarith⟩))
        · have hp' : p = 1 := by linarith
          subst hp' hq
          exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))
        · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd rfl h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
    · constructor
      · rintro ⟨-, -, h3, h4⟩
        have hpq : p = q := by
          rcases mul_eq_zero.1 h4 with h | h
          · exact absurd h hs
          · linarith
        refine Or.inl ⟨hs, hpq, ?_⟩
        rw [eq_div_iff hs]; linarith
      · rintro (⟨-, hpq, hr⟩ | ⟨h, -⟩)
        · have h3 : q ^ 2 - q = r * s := by rw [hr]; field_simp
          subst hpq
          exact ⟨by ring, h3, h3, by ring⟩
        · exact absurd h hs
  refine ⟨hchar, hclass, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hs hp hq
    have hm : ∀ a b, m a b = r := by
      intro a b; simp [m, hs, hp, hq]
    refine ⟨hm, ?_⟩
    rintro ⟨e, he⟩
    have h1 := (he (r + 1)).1
    rw [hm] at h1
    linarith
  · intro hs hp hq hr
    have hm : ∀ a b, m a b = a := by
      intro a b; simp [m, hs, hp, hq, hr]
    refine ⟨hm, fun e a => hm a e, ?_⟩
    rintro ⟨e, he⟩
    have h1 := he (e + 1)
    rw [hm] at h1
    linarith
  · intro hs hp hq hr
    have hm : ∀ a b, m a b = b := by
      intro a b; simp [m, hs, hp, hq, hr]
    refine ⟨hm, hm, ?_⟩
    rintro ⟨e, he⟩
    have h1 := he (e + 1)
    rw [hm] at h1
    linarith
  · intro hs hp hq
    have hm : ∀ a b, m a b = a + b + r := by
      intro a b; simp only [m, hs, hp, hq]; ring
    refine ⟨hm, fun b => ?_, fun a => ?_, fun a b => ?_⟩
    · rw [hm, hm]; constructor <;> ring
    · rw [hm, hm]; constructor <;> ring
    · rw [hm]; ring
  · intro hA hs φ e
    obtain ⟨-, hpq, hr⟩ : s ≠ 0 ∧ p = q ∧ r = (q ^ 2 - q) / s := by
      rcases hclass.1 hA with h | ⟨h, -⟩
      · exact h
      · exact absurd h hs
    have hφ : ∀ a b, φ (m a b) = φ a * φ b := by
      intro a b
      simp only [φ, m, hpq, hr]
      field_simp
      ring
    have hinj : Function.Injective φ := by
      intro x y h
      simp only [φ] at h
      exact mul_left_cancel₀ hs (by linarith)
    have hsurj : ∀ y, φ ((y - q) / s) = y := by
      intro y; simp only [φ]; field_simp; ring
    have he1 : φ e = 1 := by
      simp only [φ, e]; field_simp; ring
    have hz : φ (-q / s) = 0 := by
      simp only [φ]; field_simp; ring
    have hz' : ∀ a, φ a = 0 ↔ a = -q / s := by
      intro a
      constructor
      · intro h; exact hinj (h.trans hz.symm)
      · rintro rfl; exact hz
    have hinv : ∀ a, a ≠ -q / s →
        m a ((1 / φ a - q) / s) = e ∧ m ((1 / φ a - q) / s) a = e := by
      intro a ha
      have h0 : φ a ≠ 0 := fun h => ha ((hz' a).1 h)
      constructor
      · apply hinj; rw [hφ, hsurj, he1]; field_simp
      · apply hinj; rw [hφ, hsurj, he1]; field_simp
    refine ⟨⟨hinj, fun y => ⟨_, hsurj y⟩⟩, hφ, ?_, ?_, hinv, ?_, ?_⟩
    · intro b
      constructor
      · apply hinj; rw [hφ, he1, one_mul]
      · apply hinj; rw [hφ, he1, mul_one]
    · intro a
      constructor
      · rintro ⟨b, h, -⟩ ha
        have := congrArg φ h
        rw [hφ, (hz' a).2 ha, he1, zero_mul] at this
        exact zero_ne_one this
      · intro ha
        exact ⟨_, hinv a ha⟩
    · intro b
      constructor
      · apply hinj; rw [hφ, hz, zero_mul]
      · apply hinj; rw [hφ, hz, mul_zero]
    · intro a b ha hb h
      have := (hz' _).2 h
      rw [hφ] at this
      rcases mul_eq_zero.1 this with h | h
      · exact ha ((hz' a).1 h)
      · exact hb ((hz' b).1 h)
  · intro e he
    have key : ∀ b, (r + p * e) + (q + s * e) * b = b ∧ (r + q * e) + (p + s * e) * b = b := by
      intro b
      constructor
      · have := (he b).1; simp only [m] at this; linear_combination this
      · have := (he b).2; simp only [m] at this; linear_combination this
    have h0 := key 0
    have h1 := key 1
    simp only [mul_zero, add_zero, mul_one] at h0 h1
    obtain ⟨a1, a2⟩ := h0
    obtain ⟨b1, b2⟩ := h1
    have hq : q = 1 - s * e := by linarith
    have hp : p = 1 - s * e := by linarith
    have hpq : p = q := by rw [hp, hq]
    rw [hchar]
    have hr : r = -(q * e) := by rw [← hpq]; linarith
    have h3 : q ^ 2 - q = r * s := by
      rw [hr, hq]; ring
    subst hpq
    exact ⟨by ring, h3, h3, by ring⟩
  · intro hp hq hs hr a b
    simp only [m, hp, hq, hs, hr]; ring

/-- x.grp.foundations.coprime-orders.01.solution -/
theorem orders_of_six_pairs :
    (addOrderOf (4 : ZMod 20) = 5 ∧ addOrderOf (5 : ZMod 20) = 4 ∧ (4 : ZMod 20) + 5 = 9 ∧
      addOrderOf (9 : ZMod 20) = 20 ∧ Nat.lcm 5 4 = 20 ∧ Nat.lcm 5 4 / Nat.gcd 5 4 = 20) ∧
    (addOrderOf (2 : ZMod 20) = 10 ∧ addOrderOf (6 : ZMod 20) = 10 ∧ (2 : ZMod 20) + 6 = 8 ∧
      addOrderOf (8 : ZMod 20) = 5 ∧ Nat.lcm 10 10 = 10 ∧ Nat.lcm 10 10 / Nat.gcd 10 10 = 1 ∧
      1 < 5 ∧ 5 < 10) ∧
    (addOrderOf (10 : ZMod 20) = 2 ∧ addOrderOf (5 : ZMod 20) = 4 ∧ (10 : ZMod 20) + 5 = 15 ∧
      addOrderOf (15 : ZMod 20) = 4 ∧ Nat.lcm 2 4 = 4 ∧ Nat.lcm 2 4 / Nat.gcd 2 4 = 2) ∧
    (∀ u3 u4 u5 u10 u12 : (ZMod 13)ˣ, (u3 : ZMod 13) = 3 → (u4 : ZMod 13) = 4 →
      (u5 : ZMod 13) = 5 → (u10 : ZMod 13) = 10 → (u12 : ZMod 13) = 12 →
      (orderOf u5 = 4 ∧ orderOf u3 = 3 ∧ ((u5 * u3 : (ZMod 13)ˣ) : ZMod 13) = 2 ∧
        orderOf (u5 * u3) = 12 ∧ Nat.lcm 4 3 = 12 ∧ Nat.lcm 4 3 / Nat.gcd 4 3 = 12) ∧
      (orderOf u12 = 2 ∧ orderOf u5 = 4 ∧ ((u12 * u5 : (ZMod 13)ˣ) : ZMod 13) = 8 ∧
        orderOf (u12 * u5) = 4 ∧ Nat.lcm 2 4 = 4 ∧ Nat.lcm 2 4 / Nat.gcd 2 4 = 2) ∧
      (orderOf u4 = 6 ∧ orderOf u10 = 6 ∧ u4 * u10 = 1 ∧ u10 = u4⁻¹ ∧
        orderOf (u4 * u10) = 1 ∧ Nat.lcm 6 6 = 6 ∧ Nat.lcm 6 6 / Nat.gcd 6 6 = 1)) := by
  have add20 : ∀ (x : ZMod 20) (n : ℕ), 0 < n → n • x = 0 → (∀ k < n, 0 < k → k • x ≠ 0) →
      addOrderOf x = n := by
    intro x n hn h1 h2
    exact (addOrderOf_eq_iff hn).2 ⟨h1, h2⟩
  have u13 : ∀ (u : (ZMod 13)ˣ) (x : ZMod 13) (n : ℕ), (u : ZMod 13) = x → 0 < n → x ^ n = 1 →
      (∀ k < n, 0 < k → x ^ k ≠ 1) → orderOf u = n := by
    intro u x n hu hn h1 h2
    rw [← orderOf_units, hu]
    exact (orderOf_eq_iff hn).2 ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨add20 _ _ (by norm_num) (by decide) (by decide),
      add20 _ _ (by norm_num) (by decide) (by decide), by decide,
      add20 _ _ (by norm_num) (by decide) (by decide), by decide, by decide⟩
  · refine ⟨add20 _ _ (by norm_num) (by decide) (by decide),
      add20 _ _ (by norm_num) (by decide) (by decide), by decide,
      add20 _ _ (by norm_num) (by decide) (by decide), by decide, by decide, by decide, by decide⟩
  · refine ⟨add20 _ _ (by norm_num) (by decide) (by decide),
      add20 _ _ (by norm_num) (by decide) (by decide), by decide,
      add20 _ _ (by norm_num) (by decide) (by decide), by decide, by decide⟩
  · intro u3 u4 u5 u10 u12 h3 h4 h5 h10 h12
    have p53 : ((u5 * u3 : (ZMod 13)ˣ) : ZMod 13) = 2 := by
      rw [Units.val_mul, h5, h3]; decide
    have p125 : ((u12 * u5 : (ZMod 13)ˣ) : ZMod 13) = 8 := by
      rw [Units.val_mul, h12, h5]; decide
    have p410 : u4 * u10 = 1 := by
      apply Units.ext
      rw [Units.val_mul, h4, h10]; decide
    have o5 : orderOf u5 = 4 := u13 u5 5 4 h5 (by norm_num) (by decide) (by decide)
    refine ⟨⟨o5, u13 u3 3 3 h3 (by norm_num) (by decide) (by decide), p53,
        u13 _ 2 12 p53 (by norm_num) (by decide) (by decide), by decide, by decide⟩,
      ⟨u13 u12 12 2 h12 (by norm_num) (by decide) (by decide), o5, p125,
        u13 _ 8 4 p125 (by norm_num) (by decide) (by decide), by decide, by decide⟩,
      ⟨u13 u4 4 6 h4 (by norm_num) (by decide) (by decide),
        u13 u10 10 6 h10 (by norm_num) (by decide) (by decide), p410,
        eq_inv_of_mul_eq_one_right p410, by rw [p410, orderOf_one], by decide, by decide⟩⟩

/-- x.grp.foundations.coprime-orders.03.solution -/
theorem true_or_false_on_product_orders :
    (¬ ∀ (G : Type) [Group G] (a b : G), IsOfFinOrder a → IsOfFinOrder b → a * b = b * a →
      orderOf (a * b) = orderOf a * orderOf b) ∧
    (∀ (G : Type*) [CommGroup G] (a b : G), IsOfFinOrder a → IsOfFinOrder b →
      orderOf (a * b) ∣ Nat.lcm (orderOf a) (orderOf b)) ∧
    (∀ (G : Type*) [Group G] (a b : G), IsOfFinOrder a → IsOfFinOrder b → a * b = b * a →
      orderOf (a * b) = orderOf a * orderOf b → Nat.Coprime (orderOf a) (orderOf b)) ∧
    (¬ ∀ (G : Type) [Group G] (a b : G), IsOfFinOrder a → IsOfFinOrder b →
      Nat.Coprime (orderOf a) (orderOf b) → orderOf (a * b) = orderOf a * orderOf b) ∧
    -- the counterexample to (a): a = b = 1 in Z/2
    (addOrderOf (1 : ZMod 2) = 2 ∧ (1 : ZMod 2) + 1 = 0 ∧ addOrderOf ((1 : ZMod 2) + 1) = 1 ∧
      addOrderOf ((1 : ZMod 2) + 1) ≠ 4) ∧
    -- the counterexample to (d): (12) and (123) in S3, with product (23)
    (let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
     let b : Equiv.Perm (Fin 3) := finRotate 3
     orderOf a = 2 ∧ orderOf b = 3 ∧ a * b = Equiv.swap 1 2 ∧ orderOf (a * b) = 2) := by
  have w2 : addOrderOf (1 : ZMod 2) = 2 := ZMod.addOrderOf_one 2
  have w0 : (1 : ZMod 2) + 1 = 0 := by decide
  have w1 : addOrderOf ((1 : ZMod 2) + 1) = 1 := by rw [w0, addOrderOf_zero]
  refine ⟨?_, ?_, ?_, ?_, ⟨w2, w0, w1, by rw [w1]; decide⟩,
    orderOf_eq_prime (by decide) (by decide), orderOf_eq_prime (by decide) (by decide),
    by decide, orderOf_eq_prime (by decide) (by decide)⟩
  · intro h
    have o1 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 :=
      orderOf_eq_prime (by decide) (by decide)
    have hf : IsOfFinOrder (Multiplicative.ofAdd (1 : ZMod 2)) := isOfFinOrder_of_finite _
    have := h _ _ _ hf hf rfl
    have e : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
    rw [e, orderOf_one, o1] at this
    omega
  · intro G _ a b _ _
    exact (Commute.all a b).orderOf_mul_dvd_lcm
  · intro G _ a b ha hb hc h
    have hd : orderOf (a * b) ∣ Nat.lcm (orderOf a) (orderOf b) :=
      Commute.orderOf_mul_dvd_lcm hc
    rw [h] at hd
    have ma := ha.orderOf_pos
    have mb := hb.orderOf_pos
    have hl : 0 < Nat.lcm (orderOf a) (orderOf b) := Nat.lcm_pos ma mb
    have hle := Nat.le_of_dvd hl hd
    have hgl := Nat.gcd_mul_lcm (orderOf a) (orderOf b)
    have hg : 0 < Nat.gcd (orderOf a) (orderOf b) := Nat.gcd_pos_of_pos_left _ ma
    have : Nat.gcd (orderOf a) (orderOf b) ≤ 1 := by
      by_contra hcon
      have : 2 ≤ Nat.gcd (orderOf a) (orderOf b) := by omega
      have := Nat.mul_le_mul_right (Nat.lcm (orderOf a) (orderOf b)) this
      omega
    show Nat.gcd (orderOf a) (orderOf b) = 1
    omega
  · intro h
    let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have oa : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
    have ob : orderOf b = 3 := orderOf_eq_prime (by decide) (by decide)
    have oab : orderOf (a * b) = 2 := orderOf_eq_prime (by decide) (by decide)
    have := h _ a b (isOfFinOrder_of_finite _) (isOfFinOrder_of_finite _)
      (by rw [oa, ob]; decide)
    rw [oa, ob, oab] at this
    omega

/-- x.grp.foundations.coprime-orders.04.solution -/
theorem missing_step_of_coprime_orders {G : Type*} [Group G] (a b : G) (m n : ℕ) (k : ℤ)
    (hc : a * b = b * a) (ha : orderOf a = m) (hb : orderOf b = n) (hk : (a * b) ^ k = 1) :
    b ^ (k * n) = 1 ∧ a ^ (k * n) = 1 ∧ (m : ℤ) ∣ k * n ∧
      (Nat.Coprime m n → (m : ℤ) ∣ k) ∧
      (0 < m → ((m / Nat.gcd m n : ℕ) : ℤ) ∣ k) := by
  have h1 : (a * b) ^ (k * n) = 1 := by rw [zpow_mul, hk, one_zpow]
  have h2 : (a * b) ^ (k * n) = a ^ (k * n) * b ^ (k * n) := Commute.mul_zpow hc _
  have h3 : b ^ (k * n) = 1 := by
    rw [mul_comm, zpow_mul, zpow_natCast, ← hb, pow_orderOf_eq_one, one_zpow]
  have h3' : a ^ (k * n) = 1 := by
    rw [h2, h3, mul_one] at h1; exact h1
  have h4 : (m : ℤ) ∣ k * n := by
    rw [← ha]; exact orderOf_dvd_iff_zpow_eq_one.2 h3'
  refine ⟨h3, h3', h4, ?_, ?_⟩
  · intro h
    exact Int.dvd_of_dvd_mul_left_of_gcd_one h4 (by simpa [Int.gcd_natCast_natCast] using h)
  · intro hm
    have hg : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left _ hm
    have hco := Nat.coprime_div_gcd_div_gcd hg
    have key : ((m / Nat.gcd m n : ℕ) : ℤ) ∣ k * ((n / Nat.gcd m n : ℕ) : ℤ) := by
      have hgz : (Nat.gcd m n : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
      refine (mul_dvd_mul_iff_right hgz).1 ?_
      have em : ((m / Nat.gcd m n : ℕ) : ℤ) * (Nat.gcd m n : ℤ) = m := by
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
      have en : ((n / Nat.gcd m n : ℕ) : ℤ) * (Nat.gcd m n : ℤ) = n := by
        exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
      rw [em, mul_assoc, en]
      exact h4
    exact Int.dvd_of_dvd_mul_left_of_gcd_one key
      (by rw [Int.gcd_natCast_natCast]; exact hco)

/-- x.grp.foundations.coprime-orders.06.solution -/
theorem torsion_elements_argument :
    (∀ (G : Type*) [Group G],
      IsOfFinOrder (1 : G) ∧ orderOf (1 : G) = 1 ∧
      (∀ a : G, IsOfFinOrder a → orderOf a⁻¹ = orderOf a ∧ IsOfFinOrder a⁻¹) ∧
      (∀ a b : G, IsOfFinOrder a → IsOfFinOrder b →
        a ^ (orderOf a * orderOf b) = 1 ∧ b ^ (orderOf a * orderOf b) = 1) ∧
      (∀ (x : G) (N : ℕ), 0 < N → x ^ N = 1 → IsOfFinOrder x) ∧
      ((∀ a b : G, IsOfFinOrder a → IsOfFinOrder b → IsOfFinOrder (a * b)) →
        ∃ H : Subgroup G, (H : Set G) = {x | IsOfFinOrder x}) ∧
      ((∀ a b : G, IsOfFinOrder a → IsOfFinOrder b → a * b = b * a) →
        ∃ H : Subgroup G, (H : Set G) = {x | IsOfFinOrder x})) ∧
    (∃ s r : Equiv.Perm ℝ, (∀ x, s x = -x) ∧ (∀ x, r x = 1 - x) ∧ (∀ x, (s * r) x = x - 1) ∧
      orderOf s = 2 ∧ orderOf r = 2 ∧ ¬ IsOfFinOrder (s * r) ∧ (s * r) ^ 4 ≠ 1 ∧
      s ^ 4 * r ^ 4 = 1 ∧ s * r ≠ r * s ∧
      ¬ ∃ H : Subgroup (Equiv.Perm ℝ), (H : Set (Equiv.Perm ℝ)) = {x | IsOfFinOrder x}) := by
  constructor
  · intro G _
    have h6 : (∀ a b : G, IsOfFinOrder a → IsOfFinOrder b → IsOfFinOrder (a * b)) →
        ∃ H : Subgroup G, (H : Set G) = {x | IsOfFinOrder x} := by
      intro h
      exact ⟨{ carrier := {x | IsOfFinOrder x}
               one_mem' := IsOfFinOrder.one
               mul_mem' := fun ha hb => h _ _ ha hb
               inv_mem' := fun ha => IsOfFinOrder.inv ha }, rfl⟩
    refine ⟨IsOfFinOrder.one, orderOf_one, fun a ha => ⟨orderOf_inv a, ha.inv⟩,
      fun a b _ _ => ⟨?_, ?_⟩, fun x N hN h => isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN, h⟩, h6, ?_⟩
    · rw [pow_mul, pow_orderOf_eq_one, one_pow]
    · rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
    · intro hc
      exact h6 fun a b ha hb => Commute.isOfFinOrder_mul (hc a b ha hb) ha hb
  · refine ⟨Equiv.neg ℝ, Equiv.subLeft 1, fun x => rfl, fun x => rfl, ?_⟩
    have hsr : ∀ x : ℝ, (Equiv.neg ℝ * Equiv.subLeft (1 : ℝ) : Equiv.Perm ℝ) x = x - 1 := by
      intro x
      show -(1 - x) = x - 1
      ring
    have os : orderOf (Equiv.neg ℝ : Equiv.Perm ℝ) = 2 := by
      refine orderOf_eq_prime ?_ ?_
      · ext x; simp [pow_two]
      · intro h
        have := congrArg (fun f : Equiv.Perm ℝ => f 1) h
        simp at this
        norm_num at this
    have or_ : orderOf (Equiv.subLeft (1 : ℝ) : Equiv.Perm ℝ) = 2 := by
      refine orderOf_eq_prime ?_ ?_
      · ext x; simp [pow_two]
      · intro h
        have := congrArg (fun f : Equiv.Perm ℝ => f 0) h
        simp at this
    have hpow : ∀ (n : ℕ) (x : ℝ),
        ((Equiv.neg ℝ * Equiv.subLeft (1 : ℝ) : Equiv.Perm ℝ) ^ n) x = x - n := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ, Equiv.Perm.mul_apply, hsr, ih]
        push_cast; ring
    have hne : ∀ n : ℕ, 0 < n → (Equiv.neg ℝ * Equiv.subLeft (1 : ℝ) : Equiv.Perm ℝ) ^ n ≠ 1 := by
      intro n hn h
      have := hpow n 0
      rw [h, Equiv.Perm.one_apply] at this
      have h0 : (n : ℝ) = 0 := by linarith
      have : n = 0 := by exact_mod_cast h0
      omega
    have hinf : ¬ IsOfFinOrder (Equiv.neg ℝ * Equiv.subLeft (1 : ℝ) : Equiv.Perm ℝ) := by
      intro h
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      exact hne n hn h1
    have fs : IsOfFinOrder (Equiv.neg ℝ : Equiv.Perm ℝ) := orderOf_pos_iff.1 (by rw [os]; norm_num)
    have fr : IsOfFinOrder (Equiv.subLeft (1 : ℝ) : Equiv.Perm ℝ) :=
      orderOf_pos_iff.1 (by rw [or_]; norm_num)
    refine ⟨hsr, os, or_, hinf, hne 4 (by norm_num), ?_, ?_, ?_⟩
    · have s2 : (Equiv.neg ℝ : Equiv.Perm ℝ) ^ 2 = 1 := by rw [← os, pow_orderOf_eq_one]
      have r2 : (Equiv.subLeft (1 : ℝ) : Equiv.Perm ℝ) ^ 2 = 1 := by rw [← or_, pow_orderOf_eq_one]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, s2, r2, one_pow, mul_one]
    · intro h
      exact hinf (Commute.isOfFinOrder_mul h fs fr)
    · rintro ⟨H, hH⟩
      have m1 : (Equiv.neg ℝ : Equiv.Perm ℝ) ∈ H := by
        rw [← SetLike.mem_coe, hH]; exact fs
      have m2 : (Equiv.subLeft (1 : ℝ) : Equiv.Perm ℝ) ∈ H := by
        rw [← SetLike.mem_coe, hH]; exact fr
      have m3 := H.mul_mem m1 m2
      rw [← SetLike.mem_coe, hH] at m3
      exact hinf m3

end Arche.Lessons.Sol.L1.B11
