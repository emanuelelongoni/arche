import Mathlib

/-!
Certificates for the worked solutions of exercises 08 to 15 of the lesson on recognising a
product from inside.
-/

namespace Arche.Lessons.Sol.L8.B80

open Subgroup

/-! ### Exercise 08 -/

/-- `x.tech.recognise-a-product-from-inside.08.solution` -/
theorem ex08 {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (h : N ⊓ commutator G = ⊥) :
    (∀ n ∈ N, ∀ g : G, n * g * n⁻¹ * g⁻¹ ∈ N ⊓ commutator G ∧ n * g = g * n) ∧
      N ≤ center G := by
  have key : ∀ n ∈ N, ∀ g : G, n * g * n⁻¹ * g⁻¹ ∈ N ⊓ commutator G ∧ n * g = g * n := by
    intro n hn g
    have h1 : n * g * n⁻¹ * g⁻¹ ∈ N := by
      have : n * (g * n⁻¹ * g⁻¹) ∈ N := N.mul_mem hn ((inferInstance : N.Normal).conj_mem _ (N.inv_mem hn) g)
      simpa only [mul_assoc] using this
    have h2 : n * g * n⁻¹ * g⁻¹ ∈ commutator G := by
      rw [_root_.commutator_def]
      exact commutator_mem_commutator (mem_top n) (mem_top g)
    refine ⟨⟨h1, h2⟩, ?_⟩
    have h3 : n * g * n⁻¹ * g⁻¹ ∈ (⊥ : Subgroup G) := h ▸ ⟨h1, h2⟩
    rw [mem_bot] at h3
    have := mul_inv_eq_one.mp h3
    exact mul_inv_eq_iff_eq_mul.mp this
  exact ⟨key, fun n hn => mem_center_iff.mpr fun g => (key n hn g).2.symm⟩

/-! ### Exercise 10 -/

lemma card_pow_eq_one_le {A : Type*} [CommGroup A] [Finite A]
    (h : ∀ p : ℕ, p.Prime → ∀ H K : Subgroup A, Nat.card H = p → Nat.card K = p → H = K) :
    ∀ n : ℕ, 0 < n → Nat.card {x : A // x ^ n = 1} ≤ n := by
  have hp : ∀ p : ℕ, p.Prime → Nat.card {x : A // x ^ p = 1} ≤ p := by
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    by_cases hex : ∃ y : A, y ^ p = 1 ∧ y ≠ 1
    · obtain ⟨y, hy, hy1⟩ := hex
      have hy' : Nat.card (zpowers y) = p := by
        rw [Nat.card_zpowers, orderOf_eq_prime hy hy1]
      have sub : ∀ x : A, x ^ p = 1 → x ∈ zpowers y := by
        intro x hx
        by_cases hx1 : x = 1
        · rw [hx1]; exact one_mem _
        have : Nat.card (zpowers x) = p := by
          rw [Nat.card_zpowers, orderOf_eq_prime hx hx1]
        rw [← h p hp _ _ this hy']; exact mem_zpowers x
      calc Nat.card {x : A // x ^ p = 1} ≤ Nat.card (zpowers y) :=
            Nat.card_le_card_of_injective (fun x => ⟨x.1, sub x.1 x.2⟩)
              (fun a b hab => Subtype.ext (congrArg (fun t : zpowers y => (t : A)) hab))
        _ = p := hy'
    · have : Subsingleton {x : A // x ^ p = 1} := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have e : ∀ c : A, c ^ p = 1 → c = 1 := fun c hc => by
          by_contra hc1; exact hex ⟨c, hc, hc1⟩
        rw [e _ a.2, e _ b.2]
      exact (Finite.card_le_one_iff_subsingleton.mpr this).trans hp.one_lt.le
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      have : Subsingleton {x : A // x ^ 1 = 1} := by
        refine ⟨fun a b => Subtype.ext ?_⟩
        have ha := a.2; have hb := b.2
        rw [pow_one] at ha hb; rw [ha, hb]
      exact Finite.card_le_one_iff_subsingleton.mpr this
    obtain ⟨p, hpp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    have ihm := ih m (by
      have := hpp.one_lt
      calc m = 1 * m := (one_mul _).symm
        _ < p * m := Nat.mul_lt_mul_of_pos_right this hm) hm
    let f : {x : A // x ^ (p * m) = 1} → {y : A // y ^ p = 1} := fun x =>
      ⟨x.1 ^ m, (pow_mul' x.1 p m).symm.trans x.2⟩
    have fib : ∀ y, Nat.card {x // f x = y} ≤ m := by
      intro y
      rcases isEmpty_or_nonempty {x // f x = y} with he | ⟨⟨x0, hx0⟩⟩
      · simp
      refine le_trans (Nat.card_le_card_of_injective
        (fun x : {x // f x = y} => (⟨x.1.1 * x0.1⁻¹, ?_⟩ : {z : A // z ^ m = 1})) ?_) ihm
      · have e1 : x.1.1 ^ m = y.1 := congrArg Subtype.val x.2
        have e0 : x0.1 ^ m = y.1 := congrArg Subtype.val hx0
        rw [mul_pow, inv_pow, e1, e0, mul_inv_cancel]
      · intro a b hab
        have := mul_right_cancel (Subtype.ext_iff.mp hab)
        exact Subtype.ext (Subtype.ext this)
    haveI := Fintype.ofFinite {y : A // y ^ p = 1}
    calc Nat.card {x : A // x ^ (p * m) = 1}
        = Nat.card (Σ y, {x // f x = y}) := (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
      _ = ∑ y, Nat.card {x // f x = y} := Nat.card_sigma
      _ ≤ ∑ _y : {y : A // y ^ p = 1}, m := Finset.sum_le_sum fun y _ => fib y
      _ = Nat.card {y : A // y ^ p = 1} * m := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
      _ ≤ p * m := Nat.mul_le_mul_right m (hp p hpp)

/-- `x.tech.recognise-a-product-from-inside.10.solution` -/
theorem ex10 {A : Type*} [CommGroup A] [Finite A]
    (h : ∀ p : ℕ, p.Prime → ∀ H K : Subgroup A, Nat.card H = p → Nat.card K = p → H = K) :
    IsCyclic A := by
  classical
  haveI := Fintype.ofFinite A
  refine isCyclic_of_card_pow_eq_one_le fun n hn => ?_
  have := card_pow_eq_one_le h n hn
  rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this

/-! ### Exercise 11 -/

abbrev A4 := alternatingGroup (Fin 4)

def a1 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def a2 : A4 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
def a3 : A4 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
/-- the cycle `(1 2 3)` -/
def c3 : A4 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩

def V : Subgroup A4 where
  carrier := {x | x = 1 ∨ x = a1 ∨ x = a2 ∨ x = a3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have : ∀ x y : A4, (x = 1 ∨ x = a1 ∨ x = a2 ∨ x = a3) → (y = 1 ∨ y = a1 ∨ y = a2 ∨ y = a3) →
        (x * y = 1 ∨ x * y = a1 ∨ x * y = a2 ∨ x * y = a3) := by decide
    exact fun {x y} hx hy => this x y hx hy
  inv_mem' := by
    have : ∀ x : A4, (x = 1 ∨ x = a1 ∨ x = a2 ∨ x = a3) →
        (x⁻¹ = 1 ∨ x⁻¹ = a1 ∨ x⁻¹ = a2 ∨ x⁻¹ = a3) := by decide
    exact fun {x} hx => this x hx

instance : DecidablePred (· ∈ V) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = a1 ∨ x = a2 ∨ x = a3))

/-- `x.tech.recognise-a-product-from-inside.11.solution`: steps 1 to 4 hold, step 5 fails. -/
theorem ex11 :
    V.Normal ∧ (V : Set A4) = {1, a1, a2, a3} ∧ Nat.card V = 4 ∧
    Nat.card (zpowers c3) = 3 ∧ (zpowers c3 : Set A4) = {1, c3, c3 ^ 2} ∧
    V ⊓ zpowers c3 = ⊥ ∧ V ⊔ zpowers c3 = ⊤ ∧ IsComplement' V (zpowers c3) ∧
    ¬ (zpowers c3).Normal ∧ a1 * c3 * a1⁻¹ ∉ zpowers c3 ∧
    a1 * c3 ≠ c3 * a1 ∧
    ¬ Nonempty (A4 ≃* (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)) ∧
    ¬ Nonempty (A4 ≃* V × zpowers c3) := by
  have hN : V.Normal := by
    constructor
    have : ∀ x g : A4, x ∈ V → g * x * g⁻¹ ∈ V := by decide
    exact fun n hn g => this n g hn
  have hc : orderOf c3 = 3 := by
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have hz : ∀ x : A4, x ∈ zpowers c3 ↔ x = 1 ∨ x = c3 ∨ x = c3 ^ 2 := by
    intro x
    constructor
    · intro hx
      rw [← (isOfFinOrder_of_finite c3).mem_powers_iff_mem_zpowers,
        (isOfFinOrder_of_finite c3).mem_powers_iff_mem_range_orderOf, hc] at hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hk
      interval_cases k <;> simp
    · rintro (rfl | rfl | rfl)
      exacts [one_mem _, mem_zpowers _, pow_mem (mem_zpowers _) 2]
  have hV4 : Nat.card V = 4 := by rw [Nat.card_eq_fintype_card]; decide
  have h3 : Nat.card (zpowers c3) = 3 := by rw [Nat.card_zpowers, hc]
  have hA : Nat.card A4 = 12 := by rw [Nat.card_eq_fintype_card]; decide
  have hcomp : IsComplement' V (zpowers c3) :=
    isComplement'_of_coprime (by rw [hV4, h3, hA]) (by rw [hV4, h3]; decide)
  have hmem : a1 * c3 * a1⁻¹ ∉ zpowers c3 := by
    rw [hz]; decide
  have hne : a1 * c3 ≠ c3 * a1 := by decide
  have nab : ∀ (B : Type) [CommGroup B], ¬ Nonempty (A4 ≃* B) := by
    rintro B _ ⟨e⟩
    exact hne (e.injective (by rw [map_mul, map_mul, mul_comm]))
  refine ⟨hN, ?_, hV4, h3, ?_, hcomp.disjoint.eq_bot, hcomp.sup_eq_top, hcomp,
    fun h => hmem (h.conj_mem _ (mem_zpowers _) _), hmem, hne, nab _, ?_⟩
  · ext x; rfl
  · ext x; exact hz x
  · letI : CommGroup V := { (inferInstance : Group V) with
      mul_comm := by
        have : ∀ x y : A4, x ∈ V → y ∈ V → x * y = y * x := by decide
        exact fun x y => Subtype.ext (this _ _ x.2 y.2) }
    letI : CommGroup (zpowers c3) := { (inferInstance : Group (zpowers c3)) with
      mul_comm := fun x y => mul_comm' x y }
    exact nab _

/-! ### Exercise 12 -/

/-- `x.tech.recognise-a-product-from-inside.12.solution`: the missing step. The primes are
indexed from `0` and `M k` is the join of the Sylow subgroups of index below `k`. -/
theorem ex12 {G : Type*} [Group G] [Finite G] {m : ℕ} (p : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (P : ∀ i, Sylow (p i) G) (hP : ∀ i, (P i : Subgroup G).Normal) :
    (∀ X Y : Subgroup G, Y.Normal →
      Nat.card (X ⊔ Y : Subgroup G) ∣ Nat.card X * Nat.card Y) ∧
    ∀ k : Fin m,
      let M : Subgroup G := (Finset.Iio k).sup fun i => (P i : Subgroup G)
      Nat.card M ∣ ∏ i ∈ Finset.Iio k, Nat.card (P i : Subgroup G) ∧
      Nat.Coprime (Nat.card M) (Nat.card (P k : Subgroup G)) ∧
      M ⊓ (P k : Subgroup G) = ⊥ := by
  have div : ∀ X Y : Subgroup G, Y.Normal →
      Nat.card (X ⊔ Y : Subgroup G) ∣ Nat.card X * Nat.card Y := by
    intro X Y hY
    have h1 : Y.relIndex (X ⊔ Y) = Y.relIndex X := relIndex_sup_right X Y
    have h2 : Nat.card Y * Y.relIndex (X ⊔ Y) = Nat.card (X ⊔ Y : Subgroup G) := by
      have := relIndex_mul_relIndex ⊥ Y (X ⊔ Y) bot_le le_sup_right
      simpa only [relIndex_bot_left] using this
    rw [← h2, h1, mul_comm (Nat.card X)]
    exact mul_dvd_mul_left _ (relIndex_dvd_card Y X)
  refine ⟨div, ?_⟩
  intro k M
  have hM : ∀ s : Finset (Fin m), Nat.card (s.sup fun i => (P i : Subgroup G) : Subgroup G) ∣
      ∏ i ∈ s, Nat.card (P i : Subgroup G) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.prod_insert ha, sup_comm, mul_comm]
      exact (div _ _ (hP a)).trans (mul_dvd_mul_right ih _)
  have cop : Nat.Coprime (∏ i ∈ Finset.Iio k, Nat.card (P i : Subgroup G))
      (Nat.card (P k : Subgroup G)) := by
    refine Nat.Coprime.prod_left fun i hi => ?_
    haveI := Fact.mk (hp i)
    haveI := Fact.mk (hp k)
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (P i).isPGroup'
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (P k).isPGroup'
    rw [ha, hb]
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp i) (hp k)).mpr fun h => ?_)
    exact (Finset.mem_Iio.mp hi).ne (hinj h)
  have c2 := cop.coprime_dvd_left (hM (Finset.Iio k))
  exact ⟨hM _, c2, (disjoint_of_coprime_natCard c2).eq_bot⟩

/-! ### Exercise 15 -/

/-- `x.tech.recognise-a-product-from-inside.15.solution`, part (a). -/
theorem ex15a {G : Type*} [Group G] (f : G →* Multiplicative ℤ) (hf : Function.Surjective f) :
    (∃ g : G, f g = Multiplicative.ofAdd 1 ∧ Nonempty (Multiplicative ℤ ≃* zpowers g) ∧
      f.ker ⊓ zpowers g = ⊥ ∧ f.ker ⊔ zpowers g = ⊤ ∧ IsComplement' f.ker (zpowers g)) ∧
    ∃ φ : Multiplicative ℤ →* MulAut f.ker, Nonempty (G ≃* f.ker ⋊[φ] Multiplicative ℤ) := by
  obtain ⟨g, hg⟩ := hf (Multiplicative.ofAdd 1)
  let σ : Multiplicative ℤ →* G := zpowersHom G g
  have hσ : ∀ k, f (σ k) = k := by
    intro k
    simp only [σ, zpowersHom_apply, map_zpow, hg]
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hr : σ.range = zpowers g := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k.toAdd, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨Multiplicative.ofAdd k, rfl⟩
  have inj : Function.Injective σ := Function.LeftInverse.injective (g := f) hσ
  have iso : Nonempty (Multiplicative ℤ ≃* zpowers g) :=
    ⟨(MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr hr)⟩
  have comp : IsComplement' f.ker (zpowers g) := by
    rw [← hr]
    refine isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
    · rw [disjoint_def]
      rintro x hx ⟨k, rfl⟩
      rw [MonoidHom.mem_ker, hσ] at hx
      rw [hx, map_one]
    · rw [Set.eq_univ_iff_forall]
      intro x
      refine ⟨x * (σ (f x))⁻¹, ?_, σ (f x), ⟨_, rfl⟩, inv_mul_cancel_right _ _⟩
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hσ, mul_inv_cancel]
  refine ⟨⟨g, hg, iso, comp.disjoint.eq_bot, comp.sup_eq_top, comp⟩, ?_⟩
  obtain ⟨e⟩ := iso
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup comp).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl f.ker) e.symm)⟩⟩

abbrev C (n : ℕ) := Multiplicative (ZMod n)

/-- reduction mod 2 -/
def red : C 4 →* C 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative

/-- `x.tech.recognise-a-product-from-inside.15.solution`, part (b): the witness `C₄ → C₂`. -/
theorem ex15b :
    Function.Surjective red ∧
    (∀ x : C 4, x ∈ red.ker ↔ x = 1 ∨ x = Multiplicative.ofAdd 2) ∧
    (∀ x : C 4, orderOf x = 2 ↔ x = Multiplicative.ofAdd 2) ∧
    (¬ ∃ H : Subgroup (C 4), IsComplement' red.ker H) ∧
    (∀ x : C 4, red x = Multiplicative.ofAdd 1 → orderOf x = 4) ∧
    Nonempty (red.ker ≃* C 2) ∧ (∀ a : MulAut red.ker, a = 1) ∧
    (∀ φ : C 2 →* MulAut red.ker, (∀ x : red.ker ⋊[φ] C 2, x ^ 2 = 1) ∧
      ¬ IsCyclic (red.ker ⋊[φ] C 2) ∧ ¬ Nonempty (C 4 ≃* red.ker ⋊[φ] C 2)) ∧
    ¬ ∀ (G : Type) [Group G] (f : G →* C 2), Function.Surjective f →
      ∃ φ : C 2 →* MulAut f.ker, Nonempty (G ≃* f.ker ⋊[φ] C 2) := by
  have hs : Function.Surjective red := by
    have : ∀ y : C 2, ∃ x : C 4, red x = y := by decide
    exact this
  have hk : ∀ x : C 4, x ∈ red.ker ↔ x = 1 ∨ x = Multiplicative.ofAdd 2 := by
    intro x; rw [MonoidHom.mem_ker]; revert x; decide
  have h2 : ∀ x : C 4, orderOf x = 2 ↔ x = Multiplicative.ofAdd 2 := by
    intro x
    rw [orderOf_eq_prime_iff]; revert x; decide
  have h4 : ∀ x : C 4, red x = Multiplicative.ofAdd 1 → orderOf x = 4 := by
    intro x hx
    have a : ∀ y : C 4, red y = Multiplicative.ofAdd 1 → ¬ y ^ 2 ^ 1 = 1 ∧ y ^ 2 ^ (1 + 1) = 1 := by
      decide
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (a x hx).1 (a x hx).2
  have hsq : ∀ x : red.ker, x ^ 2 = 1 := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    rcases (hk x).1 hx with rfl | rfl
    · simp
    · show (Multiplicative.ofAdd (2 : ZMod 4)) ^ 2 = 1
      decide
  have hker : ∀ x : red.ker, x = 1 ∨ x = ⟨Multiplicative.ofAdd 2, (hk _).2 (Or.inr rfl)⟩ := by
    rintro ⟨x, hx⟩
    rcases (hk x).1 hx with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hcard : Nat.card red.ker = 2 := by
    rw [Nat.card_eq_two_iff]
    refine ⟨1, ⟨Multiplicative.ofAdd 2, (hk _).2 (Or.inr rfl)⟩, ?_, ?_⟩
    · intro h
      have : (1 : C 4) = Multiplicative.ofAdd 2 := Subtype.ext_iff.mp h
      exact absurd this (by decide)
    · rw [Set.eq_univ_iff_forall]; exact hker
  have haut : ∀ a : MulAut red.ker, a = 1 := by
    intro a
    refine MulEquiv.ext fun x => ?_
    show a x = x
    rcases hker x with h | h
    · rw [h, map_one]
    · rcases hker (a x) with h' | h'
      · have : x = 1 := a.injective (by rw [h', map_one])
        rw [this, map_one]
      · rw [h', ← h]
  have iso : Nonempty (red.ker ≃* C 2) := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ⟨mulEquivOfPrimeCardEq (p := 2) hcard (by simp)⟩
  have semi : ∀ φ : C 2 →* MulAut red.ker, (∀ x : red.ker ⋊[φ] C 2, x ^ 2 = 1) ∧
      ¬ IsCyclic (red.ker ⋊[φ] C 2) ∧ ¬ Nonempty (C 4 ≃* red.ker ⋊[φ] C 2) := by
    intro φ
    have sq : ∀ x : red.ker ⋊[φ] C 2, x ^ 2 = 1 := by
      intro x
      have c2 : ∀ y : C 2, y * y = 1 := by decide
      rw [pow_two]
      refine SemidirectProduct.ext ?_ ?_
      · rw [SemidirectProduct.mul_left, haut (φ x.right), MulAut.one_apply, ← pow_two, hsq]
        rfl
      · rw [SemidirectProduct.mul_right, c2]; rfl
    refine ⟨sq, fun h => ?_, fun ⟨e⟩ => ?_⟩
    · have e1 := IsCyclic.exponent_eq_card (α := red.ker ⋊[φ] C 2)
      rw [SemidirectProduct.card, hcard] at e1
      have e2 := Monoid.exponent_dvd_of_forall_pow_eq_one sq
      rw [e1] at e2
      have : Nat.card (C 2) = 2 := by simp
      rw [this] at e2
      omega
    · have := sq (e (Multiplicative.ofAdd 1))
      rw [← map_pow, map_eq_one_iff e e.injective] at this
      exact absurd this (by decide)
  refine ⟨hs, hk, h2, ?_, h4, iso, haut, semi, fun h => ?_⟩
  · rintro ⟨H, hH⟩
    obtain ⟨⟨⟨k, x⟩, hkx⟩, -⟩ := hH.existsUnique (Multiplicative.ofAdd (1 : ZMod 4))
    have hcardH : Nat.card H = 2 := by
      have := hH.card_mul
      rw [hcard] at this
      have h4' : Nat.card (C 4) = 4 := by simp
      omega
    obtain ⟨y, hy, hy1⟩ : ∃ y : H, y ≠ 1 ∧ True := by
      haveI : Nontrivial H := by
        haveI : Finite H := inferInstance
        exact Finite.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨y, hy⟩ := exists_ne (1 : H)
      exact ⟨y, hy, trivial⟩
    have ysq : (y : C 4) ^ 2 = 1 := by
      have : y ^ 2 = 1 := hcardH ▸ pow_card_eq_one'
      exact_mod_cast congrArg Subtype.val this
    have yk : (y : C 4) ∈ red.ker := by
      have a : ∀ z : C 4, z ^ 2 = 1 → z = 1 ∨ z = Multiplicative.ofAdd 2 := by decide
      exact (hk _).2 (a _ ysq)
    have : (y : C 4) ∈ (⊥ : Subgroup (C 4)) := hH.disjoint.eq_bot ▸ ⟨yk, y.2⟩
    exact hy (Subtype.ext (mem_bot.mp this))
  · obtain ⟨φ, e⟩ := h (C 4) red hs
    exact (semi φ).2.2 e

/-! ### Exercise 09 -/

lemma emb {G : Type*} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal] (h : M ⊓ N = ⊥)
    (eM : G ⧸ M ≃* C 4) (eN : G ⧸ N ≃* C 4) :
    ∃ θ : G →* C 4 × C 4, Function.Injective θ ∧ Function.Surjective (fun g => (θ g).1) ∧
      ∀ g, θ g = (eM g, eN g) := by
  refine ⟨(eM.toMonoidHom.comp (QuotientGroup.mk' M)).prod
    (eN.toMonoidHom.comp (QuotientGroup.mk' N)), ?_, ?_, fun g => rfl⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    have h1 := congrArg Prod.fst hg
    have h2 := congrArg Prod.snd hg
    change eM (QuotientGroup.mk g) = 1 at h1
    change eN (QuotientGroup.mk g) = 1 at h2
    rw [map_eq_one_iff eM eM.injective, QuotientGroup.eq_one_iff] at h1
    rw [map_eq_one_iff eN eN.injective, QuotientGroup.eq_one_iff] at h2
    have : g ∈ M ⊓ N := ⟨h1, h2⟩
    rwa [h, mem_bot] at this
  · exact fun y => by
      obtain ⟨g, hg⟩ := (eM.surjective.comp (QuotientGroup.mk'_surjective M)) y
      exact ⟨g, hg⟩

lemma classify {G : Type*} [Group G] (θ : G →* C 4 × C 4) (inj : Function.Injective θ)
    (surj : Function.Surjective (fun g => (θ g).1)) :
    (Nat.card G = 4 → Nonempty (G ≃* C 4)) ∧
    (Nat.card G = 8 → Nonempty (G ≃* C 4 × C 2)) ∧
    (Nat.card G = 16 → Nonempty (G ≃* C 4 × C 4)) ∧
    (Nat.card G = 4 ∨ Nat.card G = 8 ∨ Nat.card G = 16) := by
  haveI : Finite G := Finite.of_injective θ inj
  have comm : ∀ a b : G, a * b = b * a := fun a b => inj (by rw [map_mul, map_mul, mul_comm])
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := comm }
  have pow4 : ∀ a : G, a ^ 4 = 1 := by
    intro a
    apply inj
    have : ∀ z : C 4 × C 4, z ^ 4 = 1 := by decide
    rw [map_pow, map_one, this]
  obtain ⟨g, hg⟩ := surj (Multiplicative.ofAdd 1)
  have go : orderOf g = 4 := by
    refine orderOf_eq_prime_pow (p := 2) (n := 1) (fun h => ?_) (pow4 g)
    have h' := congrArg (fun a => (θ a).1) h
    change (θ (g ^ 2)).1 = (θ 1).1 at h'
    rw [map_pow, map_one, Prod.pow_fst] at h'
    change (θ g).1 = _ at hg
    rw [hg] at h'
    exact absurd h' (by decide)
  have d16 : Nat.card G ∣ 16 := by
    have := card_dvd_of_injective θ inj
    simpa using this
  have d4 : 4 ∣ Nat.card G := go ▸ orderOf_dvd_natCard g
  have cases : Nat.card G = 4 ∨ Nat.card G = 8 ∨ Nat.card G = 16 := by
    have h1 := Nat.le_of_dvd (by norm_num) d16
    have h2 : 0 < Nat.card G := Nat.card_pos
    obtain ⟨k, hk⟩ := d4
    have : k ≤ 4 := by omega
    interval_cases k <;> simp [hk] at d16 h2 ⊢ <;> omega
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, cases⟩
  · haveI : IsCyclic G := isCyclic_of_orderOf_eq_card g (by rw [go, h])
    exact ⟨mulEquivOfCyclicCardEq (by rw [h]; simp)⟩
  · have hz : Nat.card (zpowers g) = 4 := by rw [Nat.card_zpowers, go]
    have hidx : (zpowers g).index = 2 := by
      have := (zpowers g).card_mul_index
      rw [hz, h] at this
      omega
    obtain ⟨h0, h0n⟩ : ∃ h0 : G, h0 ∉ zpowers g := by
      by_contra hc
      push Not at hc
      have : zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hc x
      rw [this, index_top] at hidx
      omega
    have sqmem : h0 ^ 2 ∈ zpowers g := by
      have := sq_mem_of_index_two hidx h0
      exact this
    obtain ⟨y, yn, ysq⟩ : ∃ y : G, y ∉ zpowers g ∧ y ^ 2 = 1 := by
      rw [← (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers] at sqmem
      obtain ⟨k, hk⟩ := sqmem
      change g ^ k = h0 ^ 2 at hk
      have h4 : g ^ (k * 2) = 1 := by
        rw [pow_mul, hk, ← pow_mul]; exact pow4 h0
      have : 4 ∣ k * 2 := go ▸ orderOf_dvd_of_pow_eq_one h4
      obtain ⟨j, hj⟩ : 2 ∣ k := by omega
      refine ⟨h0 * (g ^ j)⁻¹, fun hm => h0n ?_, ?_⟩
      · have := mul_mem hm (pow_mem (mem_zpowers g) j)
        rwa [inv_mul_cancel_right] at this
      · rw [mul_pow, inv_pow, ← pow_mul, mul_comm j, ← hj, hk, mul_inv_cancel]
    have yne : y ≠ 1 := fun e => yn (e ▸ one_mem _)
    have yo : orderOf y = 2 := by
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact orderOf_eq_prime ysq yne
    let α : C 4 →* G := (AddMonoidHom.toMultiplicativeLeft
      (ZMod.lift 4 ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
        show (4 : ℤ) • Additive.ofMul g = 0
        rw [← ofMul_zpow]; exact congrArg Additive.ofMul (by exact_mod_cast pow4 g)⟩))
    let β : C 2 →* G := (AddMonoidHom.toMultiplicativeLeft
      (ZMod.lift 2 ⟨zmultiplesHom (Additive G) (Additive.ofMul y), by
        show (2 : ℤ) • Additive.ofMul y = 0
        rw [← ofMul_zpow]; exact congrArg Additive.ofMul (by exact_mod_cast ysq)⟩))
    have αk : ∀ k : ℤ, α (Multiplicative.ofAdd (k : ZMod 4)) = g ^ k := by
      intro k
      simp only [α, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, ZMod.lift_coe]
      rfl
    have βk : ∀ k : ℤ, β (Multiplicative.ofAdd (k : ZMod 2)) = y ^ k := by
      intro k
      simp only [β, AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, ZMod.lift_coe]
      rfl
    have inj' : Function.Injective (α.coprod β) := by
      rw [injective_iff_map_eq_one]
      rintro ⟨a, b⟩ hab
      obtain ⟨i, hi⟩ := ZMod.intCast_surjective a.toAdd
      obtain ⟨j, hj⟩ := ZMod.intCast_surjective b.toAdd
      have ea : a = Multiplicative.ofAdd (i : ZMod 4) := by rw [hi, ofAdd_toAdd]
      have eb : b = Multiplicative.ofAdd (j : ZMod 2) := by rw [hj, ofAdd_toAdd]
      rw [MonoidHom.coprod_apply, ea, eb, αk, βk] at hab
      have yj : y ^ j ∈ zpowers g := by
        rw [eq_inv_of_mul_eq_one_right hab]; exact inv_mem (zpow_mem (mem_zpowers g) _)
      have j2 : (2 : ℤ) ∣ j := by
        by_contra hc
        obtain ⟨t, ht⟩ : ∃ t, j = 2 * t + 1 := ⟨j / 2, by omega⟩
        have : y ^ j = y := by
          rw [ht, zpow_add, zpow_mul, zpow_one]
          have : y ^ (2 : ℤ) = 1 := by exact_mod_cast ysq
          rw [this, one_zpow, one_mul]
        rw [this] at yj; exact yn yj
      have y1 : y ^ j = 1 := orderOf_dvd_iff_zpow_eq_one.mp (by rw [yo]; exact_mod_cast j2)
      rw [y1, mul_one] at hab
      have i4 : (4 : ℤ) ∣ i := by
        have := orderOf_dvd_iff_zpow_eq_one.mpr hab
        rwa [go] at this
      have za : (i : ZMod 4) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr i4
      have zb : (j : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr j2
      rw [ea, eb, za, zb]; rfl
    have bij : Function.Bijective (α.coprod β) :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨inj', by rw [h]; simp⟩
    exact ⟨(MulEquiv.ofBijective _ bij).symm⟩
  · have bij : Function.Bijective θ :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, by rw [h]; simp⟩
    exact ⟨MulEquiv.ofBijective θ bij⟩

/-- `b ↦ 2b`, from `C₂` to `C₄` -/
def dbl : C 2 →* C 4 := AddMonoidHom.toMultiplicative
  (ZMod.lift 2 ⟨zmultiplesHom (ZMod 4) 2, by decide⟩)

/-- the second quotient map of `C₄ × C₂` -/
def q2 : C 4 × C 2 →* C 4 := (MonoidHom.id (C 4)).coprod dbl

noncomputable def quot {G H : Type*} [Group G] [Group H] (f : G →* H) (hf : Function.Surjective f) :
    G ⧸ f.ker ≃* H := QuotientGroup.quotientKerEquivOfSurjective f hf

/-- `x.tech.recognise-a-product-from-inside.09.solution`: every such group is one of three. -/
theorem ex09 {G : Type*} [Group G] (M N : Subgroup G) [M.Normal] [N.Normal] (h : M ⊓ N = ⊥)
    (eM : G ⧸ M ≃* C 4) (eN : G ⧸ N ≃* C 4) :
    (∃ θ : G →* C 4 × C 4, Function.Injective θ ∧ ∀ g, θ g = (eM g, eN g)) ∧
    (∀ a b : G, a * b = b * a) ∧ Nat.card G ∣ 16 ∧ (∀ g : G, g ^ 4 = 1) ∧
    Nat.card G = 4 * Nat.card M ∧ Nat.card G = 4 * Nat.card N ∧
    (Nat.card N = 1 → Nonempty (G ≃* C 4)) ∧
    (Nat.card N = 2 → Nonempty (G ≃* C 4 × C 2)) ∧
    (Nat.card N = 4 → Nonempty (G ≃* C 4 × C 4)) ∧
    (Nonempty (G ≃* C 4) ∨ Nonempty (G ≃* C 4 × C 2) ∨ Nonempty (G ≃* C 4 × C 4)) := by
  obtain ⟨θ, inj, surj, hθ⟩ := emb M N h eM eN
  obtain ⟨c4, c8, c16, cs⟩ := classify θ inj surj
  have idx : ∀ (K : Subgroup G) [K.Normal], (G ⧸ K ≃* C 4) → Nat.card G = 4 * Nat.card K := by
    intro K _ e
    rw [card_eq_card_quotient_mul_card_subgroup K, Nat.card_congr e.toEquiv]
    simp
  have hN := idx N eN
  refine ⟨⟨θ, inj, hθ⟩, fun a b => inj (by rw [map_mul, map_mul, mul_comm]), ?_, fun g => inj ?_,
    idx M eM, hN, fun e => c4 (by omega), fun e => c8 (by omega), fun e => c16 (by omega), ?_⟩
  · have := card_dvd_of_injective θ inj
    simpa using this
  · have : ∀ z : C 4 × C 4, z ^ 4 = 1 := by decide
    rw [map_pow, map_one, this]
  · rcases cs with e | e | e
    exacts [Or.inl (c4 e), Or.inr (Or.inl (c8 e)), Or.inr (Or.inr (c16 e))]

/-- `x.tech.recognise-a-product-from-inside.09.solution`: all three groups occur, and the
subgroups used for `C₄ × C₂` do not fill it. -/
theorem ex09_occur :
    (∃ M N : Subgroup (C 4), ∃ _ : M.Normal, ∃ _ : N.Normal, M = ⊥ ∧ N = ⊥ ∧ M ⊓ N = ⊥ ∧
      Nonempty (C 4 ⧸ M ≃* C 4) ∧ Nonempty (C 4 ⧸ N ≃* C 4)) ∧
    (∃ M N : Subgroup (C 4 × C 4), ∃ _ : M.Normal, ∃ _ : N.Normal,
      M = (⊤ : Subgroup (C 4)).prod ⊥ ∧ N = (⊥ : Subgroup (C 4)).prod ⊤ ∧ M ⊓ N = ⊥ ∧
      M ⊔ N = ⊤ ∧
      Nonempty ((C 4 × C 4) ⧸ M ≃* C 4) ∧ Nonempty ((C 4 × C 4) ⧸ N ≃* C 4)) ∧
    (∃ M N : Subgroup (C 4 × C 2), ∃ _ : M.Normal, ∃ _ : N.Normal,
      M = zpowers (1, Multiplicative.ofAdd 1) ∧
      N = zpowers (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) ∧ M ⊓ N = ⊥ ∧
      Nonempty ((C 4 × C 2) ⧸ M ≃* C 4) ∧ Nonempty ((C 4 × C 2) ⧸ N ≃* C 4) ∧
      orderOf (QuotientGroup.mk (Multiplicative.ofAdd 1, 1) : (C 4 × C 2) ⧸ M) = 4 ∧
      orderOf (QuotientGroup.mk (Multiplicative.ofAdd 1, 1) : (C 4 × C 2) ⧸ N) = 4 ∧
      ((M ⊔ N : Subgroup (C 4 × C 2)) : Set (C 4 × C 2)) =
        {(1, 1), (1, Multiplicative.ofAdd 1), (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1),
          (Multiplicative.ofAdd 2, 1)} ∧
      Nat.card (M ⊔ N : Subgroup (C 4 × C 2)) = 4 ∧ M ⊔ N ≠ ⊤) := by
  refine ⟨⟨⊥, ⊥, inferInstance, inferInstance, rfl, rfl, by simp,
    ⟨QuotientGroup.quotientBot⟩, ⟨QuotientGroup.quotientBot⟩⟩, ?_, ?_⟩
  · have s : Function.Surjective (MonoidHom.snd (C 4) (C 4)) := fun y => ⟨(1, y), rfl⟩
    have f : Function.Surjective (MonoidHom.fst (C 4) (C 4)) := fun y => ⟨(y, 1), rfl⟩
    have e1 : (MonoidHom.snd (C 4) (C 4)).ker = (⊤ : Subgroup (C 4)).prod ⊥ := by
      ext x; simp [mem_prod]
    have e2 : (MonoidHom.fst (C 4) (C 4)).ker = (⊥ : Subgroup (C 4)).prod ⊤ := by
      ext x; simp [mem_prod]
    refine ⟨_, _, MonoidHom.normal_ker (MonoidHom.snd (C 4) (C 4)),
      MonoidHom.normal_ker (MonoidHom.fst (C 4) (C 4)), e1, e2, ?_, ?_,
      ⟨quot _ s⟩, ⟨quot _ f⟩⟩
    · rw [eq_bot_iff]
      rintro x ⟨hx, hy⟩
      exact mem_bot.mpr (Prod.ext hy hx)
    · rw [eq_top_iff]
      rintro ⟨a, b⟩ -
      have : ((a, b) : C 4 × C 4) = (a, 1) * (1, b) := by simp
      rw [this]
      exact mul_mem (Subgroup.mem_sup_left (by simp [mem_prod]))
        (Subgroup.mem_sup_right (by simp [mem_prod]))
  · have f : Function.Surjective (MonoidHom.fst (C 4) (C 2)) := fun y => ⟨(y, 1), rfl⟩
    have s : Function.Surjective q2 := fun y => ⟨(y, 1), by simp [q2]⟩
    set u : C 4 × C 2 := (1, Multiplicative.ofAdd 1) with hu
    set v : C 4 × C 2 := (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) with hv
    have e1 : (MonoidHom.fst (C 4) (C 2)).ker = zpowers u := by
      refine le_antisymm (fun x hx => ?_) (zpowers_le.mpr rfl)
      have a : ∀ x : C 4 × C 2, x.1 = 1 → x = 1 ∨ x = u := by decide
      rcases a x hx with rfl | rfl
      exacts [one_mem _, mem_zpowers _]
    have e2 : q2.ker = zpowers v := by
      refine le_antisymm (fun x hx => ?_) (zpowers_le.mpr ?_)
      · have a : ∀ x : C 4 × C 2, q2 x = 1 → x = 1 ∨ x = v := by decide
        rcases a x hx with rfl | rfl
        exacts [one_mem _, mem_zpowers _]
      · rw [MonoidHom.mem_ker]; decide
    have ord : ∀ (φ : C 4 × C 2 →* C 4) (hφ : Function.Surjective φ),
        φ (Multiplicative.ofAdd 1, 1) = Multiplicative.ofAdd 1 →
        orderOf (QuotientGroup.mk (Multiplicative.ofAdd 1, 1) : (C 4 × C 2) ⧸ φ.ker) = 4 := by
      intro φ hφ h1
      rw [← orderOf_injective (quot φ hφ).toMonoidHom (quot φ hφ).injective]
      change orderOf (φ (Multiplicative.ofAdd 1, 1)) = 4
      rw [h1, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    have o1 := ord _ f rfl
    have o2 := ord q2 s (by decide)
    have sup : ((zpowers u ⊔ zpowers v : Subgroup (C 4 × C 2)) : Set (C 4 × C 2)) =
        {(1, 1), u, v, (Multiplicative.ofAdd 2, 1)} := by
      let t : Finset (C 4 × C 2) := {1, u, v, (Multiplicative.ofAdd 2, 1)}
      have tm : ∀ x ∈ t, ∀ y ∈ t, x * y ∈ t := by decide
      have ti : ∀ x ∈ t, x⁻¹ ∈ t := by decide
      let K : Subgroup (C 4 × C 2) :=
        { carrier := t
          one_mem' := by show (1 : C 4 × C 2) ∈ t; decide
          mul_mem' := fun {x y} hx hy => tm x hx y hy
          inv_mem' := fun {x} hx => ti x hx }
      have : zpowers u ⊔ zpowers v = K := by
        refine le_antisymm (sup_le (zpowers_le.mpr (show u ∈ t by decide))
          (zpowers_le.mpr (show v ∈ t by decide))) ?_
        intro x hx
        change x ∈ t at hx
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact one_mem _
        · exact Subgroup.mem_sup_left (mem_zpowers _)
        · exact Subgroup.mem_sup_right (mem_zpowers _)
        · have : ((Multiplicative.ofAdd 2, 1) : C 4 × C 2) = u * v := by decide
          rw [this]
          exact mul_mem (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (mem_zpowers _))
      rw [this]
      simp [K, t, Prod.one_eq_mk]
    have card4 : Nat.card (zpowers u ⊔ zpowers v : Subgroup (C 4 × C 2)) = 4 := by
      change Nat.card ((zpowers u ⊔ zpowers v : Subgroup (C 4 × C 2)) : Set (C 4 × C 2)) = 4
      rw [sup, Nat.card_eq_fintype_card]
      decide
    refine ⟨(MonoidHom.fst (C 4) (C 2)).ker, q2.ker, MonoidHom.normal_ker _,
      MonoidHom.normal_ker _, e1, e2, ?_, ⟨quot _ f⟩, ⟨quot _ s⟩, o1, o2, ?_, ?_, ?_⟩
    · rw [eq_bot_iff]
      rintro x ⟨hx, hy⟩
      have a : ∀ x : C 4 × C 2, x.1 = 1 → q2 x = 1 → x = 1 := by decide
      exact mem_bot.mpr (a x hx hy)
    · rw [e1, e2]; exact sup
    · rw [e1, e2]; exact card4
    · rw [e1, e2]
      intro ht
      rw [ht, card_top] at card4
      simp at card4

/-- `x.tech.recognise-a-product-from-inside.15.solution`: part (a) (`ex15a`) and part (b)
(`ex15b`). -/
theorem solution15 :
    (∀ (G : Type*) [Group G] (f : G →* Multiplicative ℤ), Function.Surjective f →
      (∃ g : G, f g = Multiplicative.ofAdd 1 ∧ Nonempty (Multiplicative ℤ ≃* zpowers g) ∧
        f.ker ⊓ zpowers g = ⊥ ∧ f.ker ⊔ zpowers g = ⊤ ∧ IsComplement' f.ker (zpowers g)) ∧
      ∃ φ : Multiplicative ℤ →* MulAut f.ker, Nonempty (G ≃* f.ker ⋊[φ] Multiplicative ℤ)) ∧
    Function.Surjective red ∧
    (∀ x : C 4, x ∈ red.ker ↔ x = 1 ∨ x = Multiplicative.ofAdd 2) ∧
    (∀ x : C 4, orderOf x = 2 ↔ x = Multiplicative.ofAdd 2) ∧
    (¬ ∃ H : Subgroup (C 4), IsComplement' red.ker H) ∧
    (∀ x : C 4, red x = Multiplicative.ofAdd 1 → orderOf x = 4) ∧
    Nonempty (red.ker ≃* C 2) ∧ (∀ a : MulAut red.ker, a = 1) ∧
    (∀ φ : C 2 →* MulAut red.ker, (∀ x : red.ker ⋊[φ] C 2, x ^ 2 = 1) ∧
      ¬ IsCyclic (red.ker ⋊[φ] C 2) ∧ ¬ Nonempty (C 4 ≃* red.ker ⋊[φ] C 2)) ∧
    ¬ ∀ (G : Type) [Group G] (f : G →* C 2), Function.Surjective f →
      ∃ φ : C 2 →* MulAut f.ker, Nonempty (G ≃* f.ker ⋊[φ] C 2) :=
  ⟨fun _ _ f hf => ex15a f hf, ex15b⟩

/-- `x.tech.recognise-a-product-from-inside.09.solution`: the classification (`ex09`) and the
occurrence of all three groups (`ex09_occur`). -/
theorem solution09 :
    (∀ (G : Type*) [Group G] (M N : Subgroup G) [M.Normal] [N.Normal], M ⊓ N = ⊥ →
      ∀ (eM : G ⧸ M ≃* C 4) (eN : G ⧸ N ≃* C 4),
        (∃ θ : G →* C 4 × C 4, Function.Injective θ ∧ ∀ g, θ g = (eM g, eN g)) ∧
        (∀ a b : G, a * b = b * a) ∧ Nat.card G ∣ 16 ∧ (∀ g : G, g ^ 4 = 1) ∧
        Nat.card G = 4 * Nat.card M ∧ Nat.card G = 4 * Nat.card N ∧
        (Nat.card N = 1 → Nonempty (G ≃* C 4)) ∧
        (Nat.card N = 2 → Nonempty (G ≃* C 4 × C 2)) ∧
        (Nat.card N = 4 → Nonempty (G ≃* C 4 × C 4)) ∧
        (Nonempty (G ≃* C 4) ∨ Nonempty (G ≃* C 4 × C 2) ∨ Nonempty (G ≃* C 4 × C 4))) ∧
    (∃ M N : Subgroup (C 4), ∃ _ : M.Normal, ∃ _ : N.Normal, M = ⊥ ∧ N = ⊥ ∧ M ⊓ N = ⊥ ∧
      Nonempty (C 4 ⧸ M ≃* C 4) ∧ Nonempty (C 4 ⧸ N ≃* C 4)) ∧
    (∃ M N : Subgroup (C 4 × C 4), ∃ _ : M.Normal, ∃ _ : N.Normal,
      M = (⊤ : Subgroup (C 4)).prod ⊥ ∧ N = (⊥ : Subgroup (C 4)).prod ⊤ ∧ M ⊓ N = ⊥ ∧
      M ⊔ N = ⊤ ∧
      Nonempty ((C 4 × C 4) ⧸ M ≃* C 4) ∧ Nonempty ((C 4 × C 4) ⧸ N ≃* C 4)) ∧
    (∃ M N : Subgroup (C 4 × C 2), ∃ _ : M.Normal, ∃ _ : N.Normal,
      M = zpowers (1, Multiplicative.ofAdd 1) ∧
      N = zpowers (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) ∧ M ⊓ N = ⊥ ∧
      Nonempty ((C 4 × C 2) ⧸ M ≃* C 4) ∧ Nonempty ((C 4 × C 2) ⧸ N ≃* C 4) ∧
      orderOf (QuotientGroup.mk (Multiplicative.ofAdd 1, 1) : (C 4 × C 2) ⧸ M) = 4 ∧
      orderOf (QuotientGroup.mk (Multiplicative.ofAdd 1, 1) : (C 4 × C 2) ⧸ N) = 4 ∧
      ((M ⊔ N : Subgroup (C 4 × C 2)) : Set (C 4 × C 2)) =
        {(1, 1), (1, Multiplicative.ofAdd 1), (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1),
          (Multiplicative.ofAdd 2, 1)} ∧
      Nat.card (M ⊔ N : Subgroup (C 4 × C 2)) = 4 ∧ M ⊔ N ≠ ⊤) :=
  ⟨fun _ _ M N _ _ h eM eN => ex09 M N h eM eN, ex09_occur⟩

/-! ### Exercise 13 -/

section Lattice

open Matrix DihedralGroup SemidirectProduct

abbrev E := EuclideanSpace ℝ (Fin 2)

def lat : Set E := {x | ∀ i, ∃ k : ℤ, x i = k}

/-- the isometries of the plane preserving the square lattice -/
def latG : Subgroup (E ≃ᵢ E) where
  carrier := {f | f '' lat = lat}
  one_mem' := by
    show (fun x : E => x) '' lat = lat
    exact Set.image_id' _
  mul_mem' := by
    intro f g hf hg
    show (fun x => f (g x)) '' lat = lat
    rw [← Set.image_image f g, hg, hf]
  inv_mem' := by
    intro f hf
    show f.symm '' lat = lat
    conv_lhs => rw [← hf]
    rw [Set.image_image]
    simp

def R : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
def S : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

def Mt : DihedralGroup 4 → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => R ^ (i.val : ℕ)
  | .sr i => S * R ^ (i.val : ℕ)

lemma Mt_mul : ∀ a b : DihedralGroup 4, Mt (a * b) = Mt a * Mt b := by decide
lemma Mt_one : Mt 1 = 1 := by decide
lemma Mt_inj : ∀ a b : DihedralGroup 4, Mt a = Mt b → a = b := by decide
lemma Mt_orth : ∀ a : DihedralGroup 4, (Mt a)ᵀ * Mt a = 1 := by decide

lemma Mt_surj (a b c d : ℤ) (h1 : a ^ 2 + b ^ 2 = 1) (h2 : c ^ 2 + d ^ 2 = 1)
    (h3 : a * c + b * d = 0) : ∃ g, Mt g = !![a, c; b, d] := by
  have key : ∀ a ∈ Finset.Icc (-1 : ℤ) 1, ∀ b ∈ Finset.Icc (-1 : ℤ) 1,
      ∀ c ∈ Finset.Icc (-1 : ℤ) 1, ∀ d ∈ Finset.Icc (-1 : ℤ) 1,
      a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → a * c + b * d = 0 →
      ∃ g, Mt g = !![a, c; b, d] := by decide
  have bd : ∀ x y : ℤ, x ^ 2 + y ^ 2 = 1 → x ∈ Finset.Icc (-1 : ℤ) 1 := by
    intro x y h
    rw [Finset.mem_Icc]
    constructor <;> nlinarith [sq_nonneg y]
  exact key a (bd a b h1) b (bd b a (by rw [add_comm]; exact h1)) c (bd c d h2)
    d (bd d c (by rw [add_comm]; exact h2)) h1 h2 h3

def act (g : DihedralGroup 4) (x : E) : E :=
  !₂[(Mt g 0 0 : ℝ) * x 0 + (Mt g 0 1 : ℝ) * x 1, (Mt g 1 0 : ℝ) * x 0 + (Mt g 1 1 : ℝ) * x 1]

lemma act_apply (g : DihedralGroup 4) (x : E) (i : Fin 2) :
    act g x i = (Mt g i 0 : ℝ) * x 0 + (Mt g i 1 : ℝ) * x 1 := by
  fin_cases i <;> simp [act]

lemma act_mul (a b : DihedralGroup 4) (x : E) : act a (act b x) = act (a * b) x := by
  ext i
  simp only [act_apply, Mt_mul, Matrix.mul_apply, Fin.sum_univ_two]
  push_cast
  ring

lemma act_one (x : E) : act 1 x = x := by
  ext i
  fin_cases i <;> simp [act_apply, Mt_one]

lemma act_norm (g : DihedralGroup 4) (x y : E) : dist (act g x) (act g y) = dist x y := by
  have o := Mt_orth g
  have e : ∀ i j : Fin 2, (Mt g 0 i : ℝ) * Mt g 0 j + (Mt g 1 i : ℝ) * Mt g 1 j
      = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun o i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this
    simp only [Matrix.transpose_apply] at this
    exact_mod_cast this
  have e00 := e 0 0
  have e01 := e 0 1
  have e11 := e 1 1
  simp at e00 e01 e11
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, act_apply, Real.dist_eq, sq_abs]
  linear_combination (x 0 - y 0) ^ 2 * e00 + 2 * (x 0 - y 0) * (x 1 - y 1) * e01
    + (x 1 - y 1) ^ 2 * e11

noncomputable def Lam : DihedralGroup 4 →* (E ≃ᵢ E) where
  toFun g :=
    { toFun := act g
      invFun := act g⁻¹
      left_inv := fun x => by rw [act_mul, inv_mul_cancel, act_one]
      right_inv := fun x => by rw [act_mul, mul_inv_cancel, act_one]
      isometry_toFun := Isometry.of_dist_eq (act_norm g) }
  map_one' := IsometryEquiv.ext fun x => act_one x
  map_mul' a b := IsometryEquiv.ext fun x => (act_mul a b x).symm

def vec (v : Fin 2 → ℤ) : E := !₂[(v 0 : ℝ), (v 1 : ℝ)]

lemma vec_apply (v : Fin 2 → ℤ) (i : Fin 2) : vec v i = v i := by
  fin_cases i <;> simp [vec]

lemma mem_lat {x : E} : x ∈ lat ↔ ∃ v, x = vec v := by
  constructor
  · intro h
    choose v hv using h
    exact ⟨v, by ext i; rw [hv, vec_apply]⟩
  · rintro ⟨v, rfl⟩ i
    exact ⟨v i, vec_apply v i⟩

noncomputable def Tr : Multiplicative (Fin 2 → ℤ) →* (E ≃ᵢ E) where
  toFun v := IsometryEquiv.addRight (vec v.toAdd)
  map_one' := IsometryEquiv.ext fun x => by
    ext i; simp [vec_apply]
  map_mul' a b := IsometryEquiv.ext fun x => by
    show x + vec (a * b).toAdd = x + vec b.toAdd + vec a.toAdd
    ext i; simp [vec_apply]; ring

def phi : DihedralGroup 4 →* MulAut (Multiplicative (Fin 2 → ℤ)) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd (Mt g *ᵥ v.toAdd)
      invFun := fun v => Multiplicative.ofAdd (Mt g⁻¹ *ᵥ v.toAdd)
      left_inv := fun v => by
        show Multiplicative.ofAdd (Mt g⁻¹ *ᵥ (Mt g *ᵥ v.toAdd)) = v
        rw [Matrix.mulVec_mulVec, ← Mt_mul, inv_mul_cancel, Mt_one, Matrix.one_mulVec, ofAdd_toAdd]
      right_inv := fun v => by
        show Multiplicative.ofAdd (Mt g *ᵥ (Mt g⁻¹ *ᵥ v.toAdd)) = v
        rw [Matrix.mulVec_mulVec, ← Mt_mul, mul_inv_cancel, Mt_one, Matrix.one_mulVec, ofAdd_toAdd]
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (Mt g *ᵥ (a.toAdd + b.toAdd))
          = Multiplicative.ofAdd (Mt g *ᵥ a.toAdd) * Multiplicative.ofAdd (Mt g *ᵥ b.toAdd)
        rw [Matrix.mulVec_add]
        rfl }
  map_one' := by
    ext v : 1
    show Multiplicative.ofAdd (Mt 1 *ᵥ v.toAdd) = v
    rw [Mt_one, Matrix.one_mulVec, ofAdd_toAdd]
  map_mul' a b := by
    ext v : 1
    show Multiplicative.ofAdd (Mt (a * b) *ᵥ v.toAdd)
      = Multiplicative.ofAdd (Mt a *ᵥ (Mt b *ᵥ v.toAdd))
    rw [Mt_mul, Matrix.mulVec_mulVec]

abbrev W := Multiplicative (Fin 2 → ℤ) ⋊[phi] DihedralGroup 4

noncomputable def Phi : W →* (E ≃ᵢ E) := SemidirectProduct.lift Tr Lam (fun g => by
  refine MonoidHom.ext fun v => ?_
  refine IsometryEquiv.ext fun x => ?_
  show x + vec (Mt g *ᵥ v.toAdd) = act g (act g⁻¹ x + vec v.toAdd)
  have h1 : act g (act g⁻¹ x) = x := by rw [act_mul, mul_inv_cancel, act_one]
  have h2 : ∀ y z, act g (y + z) = act g y + act g z := by
    intro y z; ext i; simp [act_apply]; ring
  have h3 : act g (vec v.toAdd) = vec (Mt g *ᵥ v.toAdd) := by
    ext i
    rw [act_apply, vec_apply, vec_apply, vec_apply]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [h2, h1, h3])

lemma Phi_apply (y : W) (x : E) : Phi y x = act y.right x + vec y.left.toAdd := rfl

lemma Phi_maps (y : W) : ∀ x ∈ lat, Phi y x ∈ lat := by
  intro x hx i
  obtain ⟨v, rfl⟩ := mem_lat.1 hx
  refine ⟨Mt y.right i 0 * v 0 + Mt y.right i 1 * v 1 + y.left.toAdd i, ?_⟩
  rw [Phi_apply]
  simp [act_apply, vec_apply]

lemma Phi_mem (y : W) : Phi y ∈ latG := by
  show Phi y '' lat = lat
  refine Set.Subset.antisymm (Set.image_subset_iff.2 (Phi_maps y)) fun x hx => ?_
  refine ⟨Phi y⁻¹ x, Phi_maps _ x hx, ?_⟩
  have : Phi y (Phi y⁻¹ x) = (Phi y * Phi y⁻¹) x := rfl
  rw [this, ← map_mul, mul_inv_cancel, map_one]
  rfl

lemma Phi_surj (f : E ≃ᵢ E) (hf : f ∈ latG) : ∃ y : W, Phi y = f := by
  have maps : ∀ x ∈ lat, f x ∈ lat := fun x hx => by
    have : f x ∈ f '' lat := ⟨x, hx, rfl⟩
    rwa [show f '' lat = lat from hf] at this
  obtain ⟨v, hv⟩ := mem_lat.1 (maps 0 (mem_lat.2 ⟨0, by ext i; simp [vec_apply]⟩))
  let h : E ≃ᵢ E := f.trans (IsometryEquiv.addRight (-vec v))
  have hx : ∀ x, h x = f x - vec v := fun x => (sub_eq_add_neg _ _).symm
  have h0 : h 0 = 0 := by rw [hx, hv, sub_self]
  let l := h.toRealLinearIsometryEquivOfMapZero h0
  have hl : ∀ x, l x = h x := fun x => rfl
  have lm : ∀ u : Fin 2 → ℤ, ∃ a : Fin 2 → ℤ, l (vec u) = vec a := by
    intro u
    obtain ⟨w, hw⟩ := mem_lat.1 (maps (vec u) (mem_lat.2 ⟨u, rfl⟩))
    refine ⟨w - v, ?_⟩
    rw [hl, hx, hw]
    ext i
    simp [vec_apply]
  obtain ⟨a, ha⟩ := lm ![1, 0]
  obtain ⟨c, hc⟩ := lm ![0, 1]
  have inner_vec : ∀ u w : Fin 2 → ℤ,
      inner ℝ (vec u) (vec w) = ((u 0 * w 0 + u 1 * w 1 : ℤ) : ℝ) := by
    intro u w
    simp [PiLp.inner_apply, vec_apply, Fin.sum_univ_two, mul_comm]
  have ip : ∀ u w a' c' : Fin 2 → ℤ, l (vec u) = vec a' → l (vec w) = vec c' →
      a' 0 * c' 0 + a' 1 * c' 1 = u 0 * w 0 + u 1 * w 1 := by
    intro u w a' c' h1 h2
    have := l.inner_map_map (vec u) (vec w)
    rw [h1, h2, inner_vec, inner_vec] at this
    exact_mod_cast this
  have q1 := ip _ _ _ _ ha ha
  have q2' := ip _ _ _ _ hc hc
  have q3 := ip _ _ _ _ ha hc
  simp at q1 q2' q3
  obtain ⟨g, hg⟩ := Mt_surj (a 0) (a 1) (c 0) (c 1) (by rw [pow_two, pow_two]; exact q1)
    (by rw [pow_two, pow_two]; exact q2') q3
  refine ⟨⟨Multiplicative.ofAdd v, g⟩, IsometryEquiv.ext fun x => ?_⟩
  have dec : x = x 0 • vec ![1, 0] + x 1 • vec ![0, 1] := by
    ext i; fin_cases i <;> simp [vec_apply]
  have key : l x = act g x := by
    conv_lhs => rw [dec]
    rw [map_add, map_smul, map_smul, ha, hc]
    ext i
    fin_cases i <;> simp [act_apply, vec_apply, hg, mul_comm]
  rw [hl, hx] at key
  rw [Phi_apply]
  change act g x + vec v = f x
  rw [← key, sub_add_cancel]

lemma Phi_inj : Function.Injective Phi := by
  rw [injective_iff_map_eq_one]
  intro y hy
  have at0 : ∀ x, act y.right x + vec y.left.toAdd = x := fun x => by
    rw [← Phi_apply, hy]; rfl
  have v0 : y.left.toAdd = 0 := by
    funext i
    have := congrArg (fun z : E => z i) (at0 0)
    simp [act_apply, vec_apply] at this
    exact_mod_cast this
  have hA : Mt y.right = 1 := by
    have h1 := at0 (vec ![1, 0])
    have h2 := at0 (vec ![0, 1])
    rw [v0] at h1 h2
    ext i j
    fin_cases j
    · have := congrArg (fun z : E => z i) h1
      fin_cases i <;> simp [act_apply, vec_apply] at this ⊢ <;> exact_mod_cast this
    · have := congrArg (fun z : E => z i) h2
      fin_cases i <;> simp [act_apply, vec_apply] at this ⊢ <;> exact_mod_cast this
  refine SemidirectProduct.ext ?_ (Mt_inj _ _ (hA.trans Mt_one.symm))
  exact congrArg Multiplicative.ofAdd v0

/-- `x.tech.recognise-a-product-from-inside.13.solution`. Here `Mt` is the list of the eight
matrices, indexed by `DihedralGroup 4`, and `latG` the group of lattice isometries. -/
theorem ex13 :
    (∀ f : E ≃ᵢ E, f ∈ latG ↔ ∃ (v : Fin 2 → ℤ) (g : DihedralGroup 4), ∀ x i,
      f x i = (Mt g i 0 : ℝ) * x 0 + (Mt g i 1 : ℝ) * x 1 + v i) ∧
    (Function.Injective Mt ∧ (∀ a b, Mt (a * b) = Mt a * Mt b) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℤ, Aᵀ * A = 1 ↔ ∃ g, Mt g = A) ∧
      (∀ (g : DihedralGroup 4) (w : Fin 2 → ℤ), (∀ i, w i = 1 ∨ w i = -1) →
        ∀ i, (Mt g *ᵥ w) i = 1 ∨ (Mt g *ᵥ w) i = -1)) ∧
    (∃ T D : Subgroup latG, T.Normal ∧ T ⊓ D = ⊥ ∧ T ⊔ D = ⊤ ∧ IsComplement' T D ∧
      (∀ f : latG, f ∈ T ↔ ∃ v : Fin 2 → ℤ, ∀ x i, (f : E ≃ᵢ E) x i = x i + v i) ∧
      (∀ f : latG, f ∈ D ↔ ∃ g : DihedralGroup 4, ∀ x i,
        (f : E ≃ᵢ E) x i = (Mt g i 0 : ℝ) * x 0 + (Mt g i 1 : ℝ) * x 1) ∧
      Nonempty (D ≃* DihedralGroup 4)) ∧
    (∃ φ : DihedralGroup 4 →* MulAut (Multiplicative (Fin 2 → ℤ)),
      (∀ g v, (φ g v).toAdd = Mt g *ᵥ v.toAdd) ∧
      Nonempty (latG ≃* Multiplicative (Fin 2 → ℤ) ⋊[φ] DihedralGroup 4)) ∧
    (∀ (f t : E ≃ᵢ E) (g : DihedralGroup 4) (v a : Fin 2 → ℤ),
      (∀ x i, f x i = (Mt g i 0 : ℝ) * x 0 + (Mt g i 1 : ℝ) * x 1 + v i) →
      (∀ x i, t x i = x i + a i) → ∀ x i, (f * t * f⁻¹) x i = x i + (Mt g *ᵥ a) i) ∧
    center latG = ⊥ ∧
    ((MonoidHom.inl (Multiplicative (Fin 2 → ℤ)) (DihedralGroup 4)).range ≤
        center (Multiplicative (Fin 2 → ℤ) × DihedralGroup 4) ∧
      Infinite (MonoidHom.inl (Multiplicative (Fin 2 → ℤ)) (DihedralGroup 4)).range) ∧
    ¬ Nonempty (latG ≃* Multiplicative (Fin 2 → ℤ) × DihedralGroup 4) := by
  let P : W →* latG := Phi.codRestrict latG Phi_mem
  have Pbij : Function.Bijective P := by
    refine ⟨fun a b h => Phi_inj (congrArg Subtype.val h), fun f => ?_⟩
    obtain ⟨y, hy⟩ := Phi_surj f.1 f.2
    exact ⟨y, Subtype.ext hy⟩
  let e : W ≃* latG := MulEquiv.ofBijective P Pbij
  have coords : ∀ (y : W) x i, Phi y x i =
      (Mt y.right i 0 : ℝ) * x 0 + (Mt y.right i 1 : ℝ) * x 1 + y.left.toAdd i := by
    intro y x i
    rw [Phi_apply]
    simp [act_apply, vec_apply]
  have eq_of : ∀ (f : E ≃ᵢ E) (y : W), (∀ x i, f x i =
      (Mt y.right i 0 : ℝ) * x 0 + (Mt y.right i 1 : ℝ) * x 1 + y.left.toAdd i) → Phi y = f := by
    intro f y h
    refine IsometryEquiv.ext fun x => ?_
    ext i
    rw [coords, h]
  have Zc : center W = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨v, d⟩ hz
    rw [mem_center_iff] at hz
    have fix : ∀ a, phi d a = a := by
      intro a
      have := congrArg SemidirectProduct.left (hz (inl a))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
        SemidirectProduct.right_inl, map_one, MulAut.one_apply] at this
      rw [mul_comm a v] at this
      exact (mul_left_cancel this).symm
    have d1 : d = 1 := by
      have k : ∀ d : DihedralGroup 4, Mt d *ᵥ ![1, 0] = ![1, 0] → Mt d *ᵥ ![0, 1] = ![0, 1] →
          d = 1 := by decide
      exact k d (congrArg Multiplicative.toAdd (fix (Multiplicative.ofAdd ![1, 0])))
        (congrArg Multiplicative.toAdd (fix (Multiplicative.ofAdd ![0, 1])))
    have vfix : Mt (r 1) *ᵥ v.toAdd = v.toAdd := by
      have := congrArg SemidirectProduct.left (hz (inr (r 1)))
      simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
        SemidirectProduct.right_inr, map_one, one_mul, mul_one] at this
      exact congrArg Multiplicative.toAdd this
    have hR : Mt (r 1) = !![0, -1; 1, 0] := by decide
    rw [hR] at vfix
    have h0 := congrFun vfix 0
    have h1 := congrFun vfix 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have v0 : v.toAdd = 0 := by
      funext i
      fin_cases i <;> simp <;> omega
    rw [mem_bot]
    exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd v0) d1
  have Zg : center latG = ⊥ := by
    rw [eq_bot_iff]
    intro g hg
    have : e.symm g ∈ center W := by
      rw [mem_center_iff]
      intro h
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact mem_center_iff.mp hg _
    rw [Zc, mem_bot, map_eq_one_iff e.symm e.symm.injective] at this
    exact mem_bot.mpr this
  have cen : (MonoidHom.inl (Multiplicative (Fin 2 → ℤ)) (DihedralGroup 4)).range ≤
      center (Multiplicative (Fin 2 → ℤ) × DihedralGroup 4) := by
    rintro _ ⟨a, rfl⟩
    rw [mem_center_iff]
    intro g
    exact Prod.ext (mul_comm _ _) (by simp)
  have inf : Infinite (MonoidHom.inl (Multiplicative (Fin 2 → ℤ)) (DihedralGroup 4)).range :=
    Infinite.of_injective _ (MonoidHom.ofInjective (f := MonoidHom.inl
      (Multiplicative (Fin 2 → ℤ)) (DihedralGroup 4)) fun a b h => congrArg Prod.fst h).injective
  have noniso : ¬ Nonempty (latG ≃* Multiplicative (Fin 2 → ℤ) × DihedralGroup 4) := by
    rintro ⟨i⟩
    have : i.symm (Multiplicative.ofAdd ![1, 0], 1) ∈ center latG := by
      rw [mem_center_iff]
      intro g
      apply i.injective
      rw [map_mul, map_mul, i.apply_symm_apply]
      exact mem_center_iff.mp (cen ⟨_, rfl⟩) _
    rw [Zg, mem_bot, map_eq_one_iff i.symm i.symm.injective] at this
    have := congrArg (fun z => z.1.toAdd 0) this
    simp at this
  refine ⟨fun f => ?_, ⟨fun a b h => Mt_inj a b h, Mt_mul, fun A => ?_, ?_⟩, ?_,
    ⟨phi, fun _ _ => rfl, ⟨e.symm⟩⟩, fun f t g v a hf ht x i => ?_, Zg, ⟨cen, inf⟩, noniso⟩
  · constructor
    · intro hf
      obtain ⟨y, rfl⟩ := Phi_surj f hf
      exact ⟨y.left.toAdd, y.right, coords y⟩
    · rintro ⟨v, g, h⟩
      rw [← eq_of f ⟨Multiplicative.ofAdd v, g⟩ h]
      exact Phi_mem _
  · constructor
    · intro h
      have k : ∀ i j : Fin 2, A 0 i * A 0 j + A 1 i * A 1 j = if i = j then 1 else 0 := by
        intro i j
        have := congrFun (congrFun h i) j
        rwa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at this
      obtain ⟨g, hg⟩ := Mt_surj (A 0 0) (A 1 0) (A 0 1) (A 1 1)
        (by rw [pow_two, pow_two]; exact k 0 0) (by rw [pow_two, pow_two]; exact k 1 1) (k 0 1)
      exact ⟨g, by rw [hg]; exact (Matrix.eta_fin_two A).symm⟩
    · rintro ⟨g, rfl⟩
      exact Mt_orth g
  · intro g w hw i
    have k : ∀ g : DihedralGroup 4, ∀ a ∈ ({1, -1} : Finset ℤ), ∀ b ∈ ({1, -1} : Finset ℤ),
        ∀ i : Fin 2, (Mt g *ᵥ ![a, b]) i = 1 ∨ (Mt g *ᵥ ![a, b]) i = -1 := by decide
    have hw2 : w = ![w 0, w 1] := by
      funext j; fin_cases j <;> rfl
    rw [hw2]
    exact k g _ (by simpa using hw 0) _ (by simpa using hw 1) i
  rotate_left
  · have hy : f (f⁻¹ x) = x := f.apply_symm_apply x
    have h1 : (f * t * f⁻¹) x i = f (t (f⁻¹ x)) i := rfl
    have h2 := hf (f⁻¹ x) i
    rw [hy] at h2
    rw [h1, hf, ht, ht, h2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · let T : Subgroup latG := (e.toMonoidHom.comp inl).range
    let D : Subgroup latG := (e.toMonoidHom.comp inr).range
    have memT : ∀ f, f ∈ T ↔ (e.symm f).right = 1 := by
      intro f
      constructor
      · rintro ⟨a, rfl⟩
        simp
      · intro h
        refine ⟨(e.symm f).left, ?_⟩
        show e (inl (e.symm f).left) = f
        have : inl (e.symm f).left = e.symm f := SemidirectProduct.ext rfl h.symm
        rw [this, e.apply_symm_apply]
    have memD : ∀ f, f ∈ D ↔ (e.symm f).left = 1 := by
      intro f
      constructor
      · rintro ⟨a, rfl⟩
        simp
      · intro h
        refine ⟨(e.symm f).right, ?_⟩
        show e (inr (e.symm f).right) = f
        have : inr (e.symm f).right = e.symm f := SemidirectProduct.ext h.symm rfl
        rw [this, e.apply_symm_apply]
    have nT : T.Normal := by
      constructor
      intro n hn g
      rw [memT] at hn ⊢
      simp [hn]
    have dis : Disjoint T D := by
      rw [disjoint_def]
      intro f h1 h2
      have : e.symm f = 1 := SemidirectProduct.ext ((memD f).1 h2) ((memT f).1 h1)
      rwa [map_eq_one_iff e.symm e.symm.injective] at this
    have comp : IsComplement' T D := by
      refine isComplement'_of_disjoint_and_mul_eq_univ dis ?_
      rw [Set.eq_univ_iff_forall]
      intro f
      refine ⟨e (inl (e.symm f).left), ⟨_, rfl⟩, e (inr (e.symm f).right), ⟨_, rfl⟩, ?_⟩
      show e (inl (e.symm f).left) * e (inr (e.symm f).right) = f
      rw [← map_mul, SemidirectProduct.inl_left_mul_inr_right, e.apply_symm_apply]
    have val : ∀ f : latG, (f : E ≃ᵢ E) = Phi (e.symm f) := fun f =>
      (congrArg Subtype.val (e.apply_symm_apply f)).symm
    refine ⟨T, D, nT, comp.disjoint.eq_bot, comp.sup_eq_top, comp, fun f => ?_, fun f => ?_,
      ⟨(MonoidHom.ofInjective (f := e.toMonoidHom.comp inr)
        (e.injective.comp SemidirectProduct.inr_injective)).symm⟩⟩
    · constructor
      · intro h
        refine ⟨(e.symm f).left.toAdd, fun x i => ?_⟩
        rw [val, coords, (memT f).1 h, Mt_one]
        fin_cases i <;> simp [Matrix.one_apply]
      · rintro ⟨v, h⟩
        have : Phi (inl (Multiplicative.ofAdd v)) = (f : E ≃ᵢ E) := by
          refine eq_of _ _ fun x i => ?_
          rw [h, SemidirectProduct.right_inl, Mt_one]
          fin_cases i <;> simp [Matrix.one_apply]
        refine ⟨Multiplicative.ofAdd v, Subtype.ext this⟩
    · constructor
      · intro h
        refine ⟨(e.symm f).right, fun x i => ?_⟩
        rw [val, coords, (memD f).1 h]
        simp
      · rintro ⟨g, h⟩
        have : Phi (inr g) = (f : E ≃ᵢ E) := by
          refine eq_of _ _ fun x i => ?_
          rw [h]
          simp
        exact ⟨g, Subtype.ext this⟩

end Lattice

/-! ### Exercise 14 -/

section Dihedral

open DihedralGroup

variable {n : ℕ}

def rHom (n : ℕ) : Multiplicative (ZMod n) →* DihedralGroup n where
  toFun a := r a.toAdd
  map_one' := rfl
  map_mul' a b := (r_mul_r _ _).symm

lemma r_zsmul (a : ZMod n) (t : ℤ) : (r a) ^ t = r ((t : ZMod n) * a) := by
  have := map_zpow (rHom n) (Multiplicative.ofAdd a) t
  rw [← ofAdd_zsmul, zsmul_eq_mul] at this
  exact this.symm

lemma r_mem_zpowers (a x : ZMod n) :
    r x ∈ zpowers (r a) ↔ ∃ t : ℤ, x = t * a := by
  constructor
  · rintro ⟨t, ht⟩
    change r a ^ t = r x at ht
    rw [r_zsmul] at ht
    exact ⟨t, (r.inj ht).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, r_zsmul a t⟩

lemma mem_rot {x : DihedralGroup n} (hx : x ∈ zpowers (r (1 : ZMod n))) : ∃ a, x = r a := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨_, r_zsmul 1 t⟩

lemma r_mem_rot (a : ZMod n) : r a ∈ zpowers (r (1 : ZMod n)) := by
  obtain ⟨t, rfl⟩ := ZMod.intCast_surjective a
  exact (r_mem_zpowers _ _).2 ⟨t, (mul_one _).symm⟩

lemma normal_of_rot (K : Subgroup (DihedralGroup n)) (hK : K ≤ zpowers (r 1)) : K.Normal := by
  constructor
  intro x hx g
  obtain ⟨a, rfl⟩ := mem_rot (hK hx)
  cases g with
  | r i =>
    have : r i * r a * (r i)⁻¹ = r a := by
      rw [inv_r, r_mul_r, r_mul_r]; congr 1; ring
    rwa [this]
  | sr i =>
    have : sr i * r a * (sr i)⁻¹ = (r a)⁻¹ := by
      rw [inv_sr, sr_mul_r, sr_mul_sr, inv_r]; congr 1; ring
    rw [this]; exact inv_mem hx

lemma rot_subgroups (K : Subgroup (DihedralGroup n)) (hK : K ≤ zpowers (r 1)) :
    ∃ d : ℕ, d ∣ n ∧ K = zpowers (r (d : ZMod n)) := by
  let A : AddSubgroup ℤ :=
    { carrier := {t | r (t : ZMod n) ∈ K}
      zero_mem' := by
        show r ((0 : ℤ) : ZMod n) ∈ K
        rw [Int.cast_zero, r_zero]; exact one_mem K
      add_mem' := by
        intro a b ha hb
        show r ((a + b : ℤ) : ZMod n) ∈ K
        rw [Int.cast_add, ← r_mul_r]; exact mul_mem ha hb
      neg_mem' := by
        intro a ha
        show r ((-a : ℤ) : ZMod n) ∈ K
        rw [Int.cast_neg, ← inv_r]; exact inv_mem ha }
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := A)
  obtain ⟨d, hdg⟩ : ∃ d : ℤ, d = (g : ℤ) := ⟨_, rfl⟩
  have hA : ∀ t : ℤ, r (t : ZMod n) ∈ K ↔ (d.natAbs : ℤ) ∣ t := by
    intro t
    rw [Int.natAbs_dvd]
    constructor
    · intro ht
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨t, ht⟩)
      have := congrArg Subtype.val hk
      rw [AddSubgroupClass.coe_zsmul, smul_eq_mul, ← hdg] at this
      change k * d = t at this
      exact ⟨k, by rw [← this, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      have : d ∈ A := hdg ▸ g.2
      have := A.zsmul_mem this k
      rw [smul_eq_mul, mul_comm] at this
      exact this
  have dn : d.natAbs ∣ n := by
    have : r (((n : ℕ) : ℤ) : ZMod n) ∈ K := by
      rw [Int.cast_natCast, ZMod.natCast_self, r_zero]; exact one_mem K
    exact_mod_cast (hA n).1 this
  refine ⟨d.natAbs, dn, le_antisymm (fun x hx => ?_) (zpowers_le.mpr ?_)⟩
  · obtain ⟨a, rfl⟩ := mem_rot (hK hx)
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨k, hk⟩ := (hA t).1 hx
    exact (r_mem_zpowers _ _).2 ⟨k, by rw [hk, Int.cast_mul, Int.cast_natCast, mul_comm]⟩
  · have := (hA (d.natAbs : ℤ)).2 dvd_rfl
    rwa [Int.cast_natCast] at this

lemma split (d e : ℕ) (hd : 0 < d) (he : 0 < e) (cop : Nat.Coprime d e) (hn : n = d * e) :
    ∃ N H : Subgroup (DihedralGroup n), N = zpowers (r (e : ZMod n)) ∧
      H = Subgroup.closure {r (d : ZMod n), sr 0} ∧ N.Normal ∧
      Nat.card N = d ∧ Nat.card H = 2 * e ∧ Nonempty (H ≃* DihedralGroup e) ∧
      N ⊓ H = ⊥ ∧ IsComplement' N H ∧
      ∃ φ : DihedralGroup e →* MulAut (C d),
        Nonempty (DihedralGroup n ≃* C d ⋊[φ] DihedralGroup e) := by
  haveI : NeZero n := ⟨by rw [hn]; exact (Nat.mul_pos hd he).ne'⟩
  haveI : NeZero e := ⟨he.ne'⟩
  have zero : ∀ t : ℤ, (e : ℤ) ∣ t → ((d : ZMod n) * (t : ZMod n)) = 0 := by
    rintro t ⟨k, rfl⟩
    have : ((d * e : ℕ) : ZMod n) = 0 := by rw [← hn, ZMod.natCast_self]
    push_cast at this ⊢
    linear_combination (k : ZMod n) * this
  let μ : ZMod e →+ ZMod n := ZMod.lift e
    ⟨(AddMonoidHom.mulLeft (d : ZMod n)).comp (Int.castAddHom (ZMod n)), zero e dvd_rfl⟩
  have μk : ∀ t : ℤ, μ (t : ZMod e) = (d : ZMod n) * (t : ZMod n) := by
    intro t
    simp only [μ, ZMod.lift_coe]
    rfl
  have μinj : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective a
    rw [μk] at ha
    have : ((d * t : ℤ) : ZMod n) = 0 := by push_cast; exact ha
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn, Nat.cast_mul] at this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
      (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd.ne') this)
  let ι : DihedralGroup e →* DihedralGroup n :=
    { toFun := fun x => match x with
        | .r i => r (μ i)
        | .sr i => sr (μ i)
      map_one' := by
        show r (μ 0) = 1
        rw [map_zero, r_zero]
      map_mul' := by
        rintro (i | i) (j | j)
        · show r (μ (i + j)) = r (μ i) * r (μ j)
          rw [map_add, r_mul_r]
        · show sr (μ (j - i)) = r (μ i) * sr (μ j)
          rw [map_sub, r_mul_sr]
        · show sr (μ (i + j)) = sr (μ i) * r (μ j)
          rw [map_add, sr_mul_r]
        · show r (μ (j - i)) = sr (μ i) * sr (μ j)
          rw [map_sub, sr_mul_sr] }
  have ιinj : Function.Injective ι := by
    rintro (i | i) (j | j) h
    · exact congrArg r (μinj (r.inj h))
    · change r (μ i) = sr (μ j) at h; simp at h
    · change sr (μ i) = r (μ j) at h; simp at h
    · exact congrArg sr (μinj (sr.inj h))
  have μ1 : μ 1 = d := by
    have := μk 1
    simpa using this
  have range : ι.range = Subgroup.closure {r (d : ZMod n), sr 0} := by
    have g1 : r (d : ZMod n) ∈ Subgroup.closure ({r (d : ZMod n), sr 0} : Set (DihedralGroup n)) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    have g2 : sr 0 ∈ Subgroup.closure ({r (d : ZMod n), sr 0} : Set (DihedralGroup n)) :=
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have rin : ∀ i : ZMod e, r (μ i) ∈
        Subgroup.closure ({r (d : ZMod n), sr 0} : Set (DihedralGroup n)) := by
      intro i
      obtain ⟨t, rfl⟩ := ZMod.intCast_surjective i
      rw [μk, mul_comm, ← r_zsmul]
      exact zpow_mem g1 t
    apply le_antisymm
    · rintro _ ⟨(i | i), rfl⟩
      · exact rin i
      · have : ι (sr i) = sr 0 * r (μ i) := by
          change sr (μ i) = _
          rw [sr_mul_r, zero_add]
        rw [this]; exact mul_mem g2 (rin i)
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨r 1, by change r (μ 1) = _; rw [μ1]⟩
      · exact ⟨sr 0, by change sr (μ 0) = _; rw [map_zero]⟩
  set N : Subgroup (DihedralGroup n) := zpowers (r (e : ZMod n)) with hN
  have Nrot : N ≤ zpowers (r 1) := zpowers_le.mpr (r_mem_rot _)
  have nN : N.Normal := normal_of_rot N Nrot
  have cN : Nat.card N = d := by
    rw [hN, Nat.card_zpowers]
    have : orderOf (r (e : ZMod n)) = addOrderOf (e : ZMod n) := by
      rw [← orderOf_ofAdd_eq_addOrderOf]
      exact orderOf_injective (rHom n) (fun a b h => r.inj h) (Multiplicative.ofAdd (e : ZMod n))
    rw [this, ZMod.addOrderOf_coe e (NeZero.ne n), hn, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ he]
  have cH : Nat.card ι.range = 2 * e := by
    rw [← Nat.card_congr (MonoidHom.ofInjective ιinj).toEquiv, DihedralGroup.nat_card]
  have dis : Disjoint N ι.range := by
    rw [disjoint_def]
    rintro x hx ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := mem_rot (Nrot hx)
    cases y with
    | sr i => change sr (μ i) = r a at ha; simp at ha
    | r i =>
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective i
      change r (μ (j : ZMod e)) ∈ N at hx
      show r (μ (j : ZMod e)) = 1
      rw [hN, r_mem_zpowers, μk] at hx
      obtain ⟨t, ht⟩ := hx
      have : ((d * j - t * e : ℤ) : ZMod n) = 0 := by
        push_cast; rw [ht]; ring
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn, Nat.cast_mul] at this
      have h1 : (e : ℤ) ∣ d * j - t * e := (dvd_mul_left _ _).trans this
      have h2 : (e : ℤ) ∣ d * j := by
        have := dvd_add h1 (dvd_mul_left (e : ℤ) t)
        rwa [sub_add_cancel] at this
      have h3 : (e : ℤ) ∣ j :=
        Int.dvd_of_dvd_mul_right_of_gcd_one h2 (by
          rw [Int.gcd_natCast_natCast]; exact cop.symm)
      rw [μk, zero j h3, r_zero]
  have comp : IsComplement' N ι.range :=
    isComplement'_of_card_mul_and_disjoint (by rw [cN, cH, DihedralGroup.nat_card, hn]; ring) dis
  refine ⟨N, ι.range, rfl, range, nN, cN, cH, ⟨(MonoidHom.ofInjective ιinj).symm⟩,
    dis.eq_bot, comp, ?_⟩
  have eN : N ≃* C d := by
    haveI : IsCyclic N := by rw [hN]; infer_instance
    exact mulEquivOfCyclicCardEq (cN.trans (Nat.card_zmod d).symm)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup comp).symm.trans
    (SemidirectProduct.congr' eN (MonoidHom.ofInjective ιinj).symm)⟩⟩

/-- parity of the exponent, relative to the reflection `sr ε`, for even `n` -/
def chi (h : 2 ∣ n) (ε : ZMod 2) : DihedralGroup n →* C 2 where
  toFun x := match x with
    | .r i => Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) i)
    | .sr i => Multiplicative.ofAdd ((ZMod.castHom h (ZMod 2) i - ε : ZMod 2))
  map_one' := by
    show Multiplicative.ofAdd (ZMod.castHom h (ZMod 2) 0) = 1
    rw [map_zero]; rfl
  map_mul' := by
    have k : ∀ a b c : ZMod 2, (b - a) - c = a + (b - c) ∧ (a + b) - c = (a - c) + b ∧
        b - a = (a - c) + (b - c) := by decide
    rintro (i | i) (j | j)
    all_goals simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, map_add, map_sub]
    all_goals refine congrArg Multiplicative.ofAdd ?_
    exacts [rfl, (k _ _ _).1, (k _ _ _).2.1, (k _ _ _).2.2]

lemma even_or_odd (a : ZMod n) : ∃ t : ℤ, a = 2 * t ∨ a = 2 * t + 1 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  refine ⟨k / 2, ?_⟩
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    have : k = 2 * (k / 2) := by omega
    conv_lhs => rw [this]
    push_cast; ring
  · right
    have : k = 2 * (k / 2) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; ring

abbrev Hr (n : ℕ) (ε : ZMod n) : Subgroup (DihedralGroup n) := Subgroup.closure {r 2, sr ε}

lemma Hr_r (ε : ZMod n) (t : ℤ) : r (2 * (t : ZMod n)) ∈ Hr n ε := by
  rw [mul_comm, ← r_zsmul]
  exact zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) t

lemma Hr_sr (ε : ZMod n) : sr ε ∈ Hr n ε :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

lemma Hr_ker (h : 2 ∣ n) (ε : ZMod n) :
    Hr n ε = (chi h (ZMod.castHom h (ZMod 2) ε)).ker ∧ (Hr n ε).index = 2 := by
  set c := ZMod.castHom h (ZMod 2) with hc
  have c2 : c 2 = 0 := by rw [map_ofNat]; decide
  have ker : Hr n ε = (chi h (c ε)).ker := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · show Multiplicative.ofAdd (c 2) = 1
        rw [c2]; rfl
      · show Multiplicative.ofAdd (c _ - c _) = 1
        rw [sub_self]; rfl
    · intro x hx
      cases x with
      | r i =>
        change Multiplicative.ofAdd (c i) = 1 at hx
        rw [ofAdd_eq_one] at hx
        obtain ⟨t, rfl | rfl⟩ := even_or_odd i
        · exact Hr_r ε t
        · rw [map_add, map_mul, c2, zero_mul, zero_add, map_one] at hx
          exact absurd hx (by decide)
      | sr i =>
        change Multiplicative.ofAdd (c i - c ε) = 1 at hx
        rw [ofAdd_eq_one] at hx
        obtain ⟨t, ht | ht⟩ := even_or_odd (i - ε)
        · have : sr i = sr ε * r (2 * (t : ZMod n)) := by
            rw [sr_mul_r, ← ht, add_sub_cancel]
          rw [this]; exact mul_mem (Hr_sr ε) (Hr_r ε t)
        · rw [← map_sub, ht, map_add, map_mul, c2, zero_mul, zero_add, map_one] at hx
          exact absurd hx (by decide)
  refine ⟨ker, ?_⟩
  have surj : Function.Surjective (chi h (c ε)) := by
    intro y
    have : ∀ y : C 2, y = 1 ∨ y = Multiplicative.ofAdd 1 := by decide
    rcases this y with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨r 1, ?_⟩
      show Multiplicative.ofAdd (c 1) = _
      rw [map_one]
  rw [ker, index_ker, MonoidHom.range_eq_top.2 surj, card_top]
  simp

lemma with_reflection (K : Subgroup (DihedralGroup n)) [K.Normal] (i : ZMod n) (hi : sr i ∈ K) :
    r 2 ∈ K ∧ (Odd n → K = ⊤) ∧ (Even n → K = Hr n 0 ∨ K = Hr n 1 ∨ K = ⊤) := by
  have h2 : r 2 ∈ K := by
    have c : r (1 : ZMod n) * sr i * (r 1)⁻¹ ∈ K := (inferInstance : K.Normal).conj_mem _ hi _
    rw [inv_r, r_mul_sr, sr_mul_r] at c
    have := mul_mem hi c
    rw [sr_mul_sr] at this
    have e : i - 1 + -1 - i = -(2 : ZMod n) := by ring
    rw [e, ← inv_r] at this
    simpa using inv_mem this
  have even : ∀ t : ℤ, r (2 * (t : ZMod n)) ∈ K := by
    intro t
    rw [mul_comm, ← r_zsmul]
    exact zpow_mem h2 t
  have top : r (1 : ZMod n) ∈ K → K = ⊤ := by
    intro h1
    have rot : ∀ a : ZMod n, r a ∈ K := fun a => (zpowers_le.mpr h1) (r_mem_rot a)
    refine eq_top_iff.mpr fun x _ => ?_
    cases x with
    | r a => exact rot a
    | sr a =>
      have : sr a = sr i * r (a - i) := by rw [sr_mul_r, add_sub_cancel]
      rw [this]; exact mul_mem hi (rot _)
  have oddr : ∀ t : ℤ, r (2 * (t : ZMod n) + 1) ∈ K → r (1 : ZMod n) ∈ K := by
    intro t h
    have := mul_mem (inv_mem (even t)) h
    rwa [inv_r, r_mul_r, neg_add_cancel_left] at this
  refine ⟨h2, fun ho => ?_, fun he => ?_⟩
  · obtain ⟨k, hk⟩ := ho
    refine top ?_
    have : (1 : ZMod n) = 2 * (((k : ℤ) + 1 : ℤ) : ZMod n) := by
      have : ((2 * k + 1 : ℕ) : ZMod n) = 0 := by rw [← hk, ZMod.natCast_self]
      push_cast at this ⊢
      linear_combination -this
    rw [this]; exact even _
  · have h : 2 ∣ n := he.two_dvd
    obtain ⟨ε, hε, srε⟩ : ∃ ε : ZMod n, (ε = 0 ∨ ε = 1) ∧ sr ε ∈ K := by
      obtain ⟨t, ht | ht⟩ := even_or_odd i
      · refine ⟨0, Or.inl rfl, ?_⟩
        have : sr 0 = sr i * r (2 * ((-t : ℤ) : ZMod n)) := by
          rw [sr_mul_r, ht]; push_cast; congr 1; ring
        rw [this]; exact mul_mem hi (even _)
      · refine ⟨1, Or.inr rfl, ?_⟩
        have : sr 1 = sr i * r (2 * ((-t : ℤ) : ZMod n)) := by
          rw [sr_mul_r, ht]; push_cast; congr 1; ring
        rw [this]; exact mul_mem hi (even _)
    have le : Hr n ε ≤ K := by
      rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      exacts [h2, srε]
    have : K = Hr n ε ∨ K = ⊤ := by
      by_cases hK : K ≤ Hr n ε
      · exact Or.inl (le_antisymm hK le)
      right
      obtain ⟨x, hx, hxn⟩ := SetLike.not_le_iff_exists.mp hK
      cases x with
      | r a =>
        obtain ⟨t, rfl | rfl⟩ := even_or_odd a
        · exact absurd (Hr_r ε t) hxn
        · exact top (oddr t hx)
      | sr a =>
        obtain ⟨t, ht | ht⟩ := even_or_odd (a - ε)
        · have : sr a = sr ε * r (2 * (t : ZMod n)) := by
            rw [sr_mul_r, ← ht, add_sub_cancel]
          exact absurd (this ▸ mul_mem (Hr_sr ε) (Hr_r ε t)) hxn
        · have := mul_mem srε hx
          rw [sr_mul_sr, ht] at this
          exact top (oddr t this)
    rcases this with h' | h'
    · rcases hε with rfl | rfl
      exacts [Or.inl h', Or.inr (Or.inl h')]
    · exact Or.inr (Or.inr h')

lemma centre (hn : 3 ≤ n) (he : Even n) (x : DihedralGroup n) :
    x ∈ center (DihedralGroup n) ↔ x = 1 ∨ x = r ((n / 2 : ℕ) : ZMod n) := by
  haveI : NeZero n := ⟨by omega⟩
  have half : -((n / 2 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
    refine neg_eq_of_add_eq_zero_left ?_
    rw [← Nat.cast_add]
    have : n / 2 + n / 2 = n := by
      have := Nat.two_mul_div_two_of_even he
      omega
    rw [this, ZMod.natCast_self]
  rw [mem_center_iff]
  constructor
  · intro h
    cases x with
    | sr i =>
      exfalso
      have := h (r 1)
      rw [r_mul_sr, sr_mul_r] at this
      have e := sr.inj this
      have two : ((2 : ℕ) : ZMod n) = 0 := by
        push_cast; linear_combination -e
      rw [ZMod.natCast_eq_zero_iff] at two
      have := Nat.le_of_dvd (by norm_num) two
      omega
    | r k =>
      have := h (sr 0)
      rw [sr_mul_r, r_mul_sr] at this
      have e := sr.inj this
      rw [zero_add, zero_sub] at e
      have two : ((2 * k.val : ℕ) : ZMod n) = 0 := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        linear_combination e
      rw [ZMod.natCast_eq_zero_iff] at two
      obtain ⟨q, hq⟩ := two
      have lt := ZMod.val_lt k
      have q2 : q < 2 := by
        by_contra hc
        have := Nat.mul_le_mul_left n (not_lt.mp hc)
        omega
      interval_cases q
      · left
        have : k = 0 := (ZMod.val_eq_zero k).mp (by omega)
        rw [this, r_zero]
      · right
        have : k.val = n / 2 := by omega
        rw [← this, ZMod.natCast_zmod_val]
  · rintro (rfl | rfl) g
    · simp
    · cases g with
      | r i => rw [r_mul_r, r_mul_r, add_comm]
      | sr i =>
        rw [sr_mul_r, r_mul_sr, sub_eq_add_neg, half]

/-- the two factors of a direct product of two non-trivial subgroups -/
def IsDirect (A B : Subgroup (DihedralGroup n)) : Prop :=
  A.Normal ∧ B.Normal ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤

lemma direct_of_two_mod_four (m : ℕ) (hm : Odd m) (hn : n = 2 * m) :
    ∃ A B : Subgroup (DihedralGroup n), IsDirect A B ∧ A = zpowers (r (m : ZMod n)) ∧
      B = Hr n 0 ∧ A ≤ center (DihedralGroup n) ∧ Nonempty (B ≃* DihedralGroup m) ∧
      Nonempty (DihedralGroup n ≃* C 2 × DihedralGroup m) := by
  have m0 : 0 < m := hm.pos
  obtain ⟨N, H, hN, hH, nN, cN, cH, eH, dis, comp, -⟩ :=
    split (n := n) 2 m (by norm_num) m0 (Nat.coprime_two_left.mpr hm) hn
  have H0 : H = Hr n 0 := by rw [hH, Nat.cast_ofNat]
  have h2 : 2 ∣ n := ⟨m, hn⟩
  have nH : H.Normal := by
    refine normal_of_index_eq_two ?_
    rw [H0]; exact (Hr_ker h2 0).2
  have A1 : N ≠ ⊥ := fun h => by rw [h, card_bot] at cN; omega
  have B1 : H ≠ ⊥ := fun h => by rw [h, card_bot] at cH; omega
  have cen : N ≤ center (DihedralGroup n) := by
    intro x hx
    rw [mem_center_iff]
    intro g
    have : g * x * g⁻¹ = x := by
      by_cases h1 : x = 1
      · simp [h1]
      obtain ⟨y, z, -, hz⟩ := Nat.card_eq_two_iff.mp cN
      have two : ∀ a b : N, a ≠ 1 → b ≠ 1 → a = b := by
        intro a b ha hb
        have mem : ∀ w : N, w = y ∨ w = z := fun w => by
          have : w ∈ ({y, z} : Set N) := by rw [hz]; trivial
          simpa using this
        rcases mem 1 with o | o <;> rcases mem a with p | p <;> rcases mem b with q | q <;>
          first
          | exact p.trans q.symm
          | exact absurd (p.trans o.symm) ha
          | exact absurd (q.trans o.symm) hb
      have := two ⟨g * x * g⁻¹, nN.conj_mem x hx g⟩ ⟨x, hx⟩
        (fun h => h1 (conj_eq_one_iff.mp (Subtype.ext_iff.mp h)))
        (fun h => h1 (Subtype.ext_iff.mp h))
      exact Subtype.ext_iff.mp this
    exact mul_inv_eq_iff_eq_mul.mp this
  refine ⟨N, H, ⟨nN, nH, A1, B1, dis, comp.sup_eq_top⟩, hN, H0, cen, eH, ?_⟩
  have eN : N ≃* C 2 := by
    haveI : IsCyclic N := by rw [hN]; infer_instance
    exact mulEquivOfCyclicCardEq (by rw [cN]; simp)
  obtain ⟨eH⟩ := eH
  have commute : ∀ (a : N) (b : H), Commute (N.subtype a) (H.subtype b) := fun a b =>
    (mem_center_iff.mp (cen a.2) b.1).symm
  let p : N × H →* DihedralGroup n := MonoidHom.noncommCoprod N.subtype H.subtype commute
  have bij : Function.Bijective p := by
    have : ⇑p = fun x : N × H => (x.1 : DihedralGroup n) * x.2 := rfl
    rw [this]; exact comp
  exact ⟨(MulEquiv.ofBijective p bij).symm.trans (MulEquiv.prodCongr eN eH)⟩

lemma direct_iff (hn : 3 ≤ n) :
    (∃ A B : Subgroup (DihedralGroup n), IsDirect A B) ↔ n % 4 = 2 := by
  haveI : NeZero n := ⟨by omega⟩
  constructor
  swap
  · intro h
    obtain ⟨A, B, hd, -⟩ := direct_of_two_mod_four (n := n) (n / 2)
      (Nat.odd_iff.mpr (by omega)) (by omega)
    exact ⟨A, B, hd⟩
  have main : ∀ A B : Subgroup (DihedralGroup n), IsDirect A B → (∃ i, sr i ∈ B) →
      n % 4 = 2 := by
    rintro A B ⟨nA, nB, A1, B1, dis, sup⟩ ⟨i, hi⟩
    have Bt : B ≠ ⊤ := by
      rintro rfl
      rw [inf_top_eq] at dis; exact A1 dis
    obtain ⟨-, hodd, heven⟩ := with_reflection B i hi
    have he : Even n := by
      rcases Nat.even_or_odd n with h | h
      exacts [h, absurd (hodd h) Bt]
    have h2 : 2 ∣ n := he.two_dvd
    obtain ⟨ε, hB⟩ : ∃ ε, B = Hr n ε := by
      rcases heven he with h | h | h
      exacts [⟨_, h⟩, ⟨_, h⟩, absurd h Bt]
    have idx : B.index = 2 := by rw [hB]; exact (Hr_ker h2 ε).2
    have comp : IsComplement' A B := by
      refine isComplement'_of_disjoint_and_mul_eq_univ (disjoint_iff.mpr dis) ?_
      rw [← mul_normal, sup, coe_top]
    have cA : Nat.card A = 2 := by
      have := comp.index_eq_card
      rw [← this, idx]
    obtain ⟨a, ha⟩ : ∃ a : A, a ≠ 1 := by
      haveI : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr A1
      exact exists_ne 1
    have a1 : (a : DihedralGroup n) ≠ 1 := fun h => ha (Subtype.ext h)
    have acen : (a : DihedralGroup n) ∈ center (DihedralGroup n) := by
      rw [mem_center_iff]
      intro g
      have : g * a * g⁻¹ = (a : DihedralGroup n) := by
        obtain ⟨y, z, -, hz⟩ := Nat.card_eq_two_iff.mp cA
        have two : ∀ u w : A, u ≠ 1 → w ≠ 1 → u = w := by
          intro u w hu hw
          have mem : ∀ w : A, w = y ∨ w = z := fun w => by
            have : w ∈ ({y, z} : Set A) := by rw [hz]; trivial
            simpa using this
          rcases mem 1 with o | o <;> rcases mem u with p | p <;> rcases mem w with q | q <;>
            first
            | exact p.trans q.symm
            | exact absurd (p.trans o.symm) hu
            | exact absurd (q.trans o.symm) hw
        have := two ⟨g * a * g⁻¹, nA.conj_mem _ a.2 g⟩ a
          (fun h => a1 (conj_eq_one_iff.mp (Subtype.ext_iff.mp h))) ha
        exact Subtype.ext_iff.mp this
      exact mul_inv_eq_iff_eq_mul.mp this
    have ar : (a : DihedralGroup n) = r ((n / 2 : ℕ) : ZMod n) :=
      ((centre hn he _).mp acen).resolve_left a1
    have notB : (r ((n / 2 : ℕ) : ZMod n)) ∉ B := by
      intro h
      have : (a : DihedralGroup n) ∈ A ⊓ B := ⟨a.2, ar ▸ h⟩
      rw [dis, mem_bot] at this
      exact a1 this
    rw [hB, (Hr_ker h2 ε).1, MonoidHom.mem_ker] at notB
    change ¬ Multiplicative.ofAdd (ZMod.castHom h2 (ZMod 2) ((n / 2 : ℕ) : ZMod n)) = 1 at notB
    rw [ofAdd_eq_one, map_natCast, ZMod.natCast_eq_zero_iff] at notB
    have := Nat.two_mul_div_two_of_even he
    omega
  rintro ⟨A, B, h⟩
  have h' := h
  obtain ⟨nA, nB, A1, B1, dis, sup⟩ := h
  have flip : IsDirect B A := ⟨nB, nA, B1, A1, by rw [inf_comm]; exact dis,
    by rw [sup_comm]; exact sup⟩
  have refl : (∃ i, sr i ∈ A) ∨ (∃ i, sr i ∈ B) := by
    by_contra hc
    push Not at hc
    have le : ∀ K : Subgroup (DihedralGroup n), (∀ i, sr i ∉ K) → K ≤ zpowers (r 1) := by
      intro K hK x hx
      cases x with
      | r a => exact r_mem_rot a
      | sr a => exact absurd hx (hK a)
    have := sup_le (le A hc.1) (le B hc.2)
    rw [sup] at this
    obtain ⟨a, ha⟩ := mem_rot (this (mem_top (sr 0)))
    simp at ha
  rcases refl with h | h
  exacts [main B A flip h, main A B h' h]

/-- reflections and rotations of the triangle as permutations of its corners -/
def d3 : DihedralGroup 3 →* Equiv.Perm (Fin 3) where
  toFun x := match x with
    | .r i => (Equiv.subRight i : Equiv.Perm (ZMod 3))
    | .sr i => (Equiv.subLeft i : Equiv.Perm (ZMod 3))
  map_one' := by
    show (Equiv.subRight (0 : ZMod 3) : Equiv.Perm (ZMod 3)) = 1
    refine Equiv.ext fun x => ?_
    show x - 0 = x
    exact sub_zero x
  map_mul' := by
    have k : ∀ x i j : ZMod 3, x - (i + j) = x - j - i ∧ j - i - x = j - x - i ∧
        i + j - x = i - (x - j) ∧ x - (j - i) = i - (j - x) := by decide
    rintro (i | i) (j | j) <;> refine Equiv.ext fun x => ?_
    exacts [(k x i j).1, (k x i j).2.1, (k x i j).2.2.1, (k x i j).2.2.2]

/-- `x.tech.recognise-a-product-from-inside.14.solution` -/
theorem ex14 :
    (∀ n : ℕ, 3 ≤ n → ∃ A B : Subgroup (DihedralGroup n), A = zpowers (r 1) ∧
      B = zpowers (sr 0) ∧ A.Normal ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤ ∧
      IsComplement' A B) ∧
    (∀ n : ℕ, 3 ≤ n → ((∃ A B : Subgroup (DihedralGroup n), A.Normal ∧ B.Normal ∧ A ≠ ⊥ ∧
      B ≠ ⊥ ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤) ↔ n % 4 = 2)) ∧
    (∀ m : ℕ, Odd m → Nonempty (DihedralGroup (2 * m) ≃* C 2 × DihedralGroup m) ∧
      ∃ A B : Subgroup (DihedralGroup (2 * m)), A = zpowers (r (m : ZMod (2 * m))) ∧
        B = Subgroup.closure {r 2, sr 0} ∧ A ≤ center (DihedralGroup (2 * m)) ∧ A.Normal ∧
        B.Normal ∧ A ⊓ B = ⊥ ∧ A ⊔ B = ⊤ ∧ Nonempty (B ≃* DihedralGroup m)) ∧
    Nonempty (DihedralGroup 6 ≃* C 2 × Equiv.Perm (Fin 3)) ∧
    (∀ (n : ℕ) (K : Subgroup (DihedralGroup n)), K ≤ zpowers (r 1) →
      K.Normal ∧ ∃ d : ℕ, d ∣ n ∧ K = zpowers (r (d : ZMod n))) ∧
    (∀ (n : ℕ) (K : Subgroup (DihedralGroup n)), K.Normal → (∃ i, sr i ∈ K) →
      r 2 ∈ K ∧ (Odd n → K = ⊤) ∧ (Even n →
        K = Subgroup.closure {r 2, sr 0} ∨ K = Subgroup.closure {r 2, sr 1} ∨ K = ⊤)) ∧
    (∀ n : ℕ, Even n → (Subgroup.closure ({r 2, sr 0} : Set (DihedralGroup n))).index = 2 ∧
      (Subgroup.closure ({r 2, sr 1} : Set (DihedralGroup n))).index = 2) ∧
    (∀ n : ℕ, 3 ≤ n → Even n → ∀ x : DihedralGroup n,
      x ∈ center (DihedralGroup n) ↔ x = 1 ∨ x = r ((n / 2 : ℕ) : ZMod n)) ∧
    (∀ n : ℕ, 3 ≤ n → n % 4 = 0 → ∀ K : Subgroup (DihedralGroup n), K.index = 2 →
      r ((n / 2 : ℕ) : ZMod n) ∈ K) ∧
    (∀ d e : ℕ, 2 ≤ d → 3 ≤ e → Nat.Coprime d e →
      ∃ N H : Subgroup (DihedralGroup (d * e)), N = zpowers (r (e : ZMod (d * e))) ∧
        H = Subgroup.closure {r (d : ZMod (d * e)), sr 0} ∧ N.Normal ∧ Nat.card N = d ∧
        Nat.card H = 2 * e ∧ Nonempty (H ≃* DihedralGroup e) ∧ N ⊓ H = ⊥ ∧ IsComplement' N H ∧
        ∃ φ : DihedralGroup e →* MulAut (C d),
          Nonempty (DihedralGroup (d * e) ≃* C d ⋊[φ] DihedralGroup e)) := by
  refine ⟨fun n hn => ?_, fun n hn => direct_iff hn, fun m hm => ?_, ?_,
    fun n K hK => ⟨normal_of_rot K hK, rot_subgroups K hK⟩,
    fun n K nK ⟨i, hi⟩ => with_reflection K i hi,
    fun n he => ⟨(Hr_ker he.two_dvd 0).2, (Hr_ker he.two_dvd 1).2⟩,
    fun n hn he x => centre hn he x, fun n hn h4 K hK => ?_,
    fun d e hd he cop => split d e (by omega) (by omega) cop rfl⟩
  · haveI : NeZero n := ⟨by omega⟩
    set A : Subgroup (DihedralGroup n) := zpowers (r 1) with hA
    set B : Subgroup (DihedralGroup n) := zpowers (sr 0) with hB
    have cA : Nat.card A = n := by rw [hA, Nat.card_zpowers, orderOf_r_one]
    have cB : Nat.card B = 2 := by rw [hB, Nat.card_zpowers, orderOf_sr]
    have dis : Disjoint A B := by
      rw [disjoint_def]
      intro x hx hy
      obtain ⟨a, rfl⟩ := mem_rot hx
      rw [hB, ← (isOfFinOrder_of_finite (sr (0 : ZMod n))).mem_powers_iff_mem_zpowers,
        (isOfFinOrder_of_finite (sr (0 : ZMod n))).mem_powers_iff_mem_range_orderOf,
        orderOf_sr] at hy
      obtain ⟨k, hk, e⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_range] at hk
      interval_cases k
      · rw [← e, pow_zero]
      · rw [pow_one] at e
        simp at e
    have comp : IsComplement' A B :=
      isComplement'_of_card_mul_and_disjoint (by rw [cA, cB, DihedralGroup.nat_card, mul_comm]) dis
    refine ⟨A, B, rfl, rfl, normal_of_rot A le_rfl, fun h => ?_, fun h => ?_, dis.eq_bot,
      comp.sup_eq_top, comp⟩
    · rw [h, card_bot] at cA; omega
    · rw [h, card_bot] at cB; omega
  · obtain ⟨A, B, ⟨nA, nB, -, -, dis, sup⟩, hA, hB, cen, eB, iso⟩ :=
      direct_of_two_mod_four (n := 2 * m) m hm rfl
    exact ⟨iso, A, B, hA, hB, cen, nA, nB, dis, sup, eB⟩
  · obtain ⟨-, -, -, -, -, -, -, iso⟩ :=
      direct_of_two_mod_four (n := 6) 3 (by decide) rfl
    obtain ⟨i⟩ := iso
    have inj : Function.Injective d3 := by
      have : ∀ a b : DihedralGroup 3, d3 a = d3 b → a = b := by decide
      exact this
    have bij : Function.Bijective d3 := by
      refine (Nat.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩
      rw [DihedralGroup.nat_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    exact ⟨i.trans (MulEquiv.prodCongr (MulEquiv.refl _) (MulEquiv.ofBijective d3 bij))⟩
  · haveI : NeZero n := ⟨by omega⟩
    have nK : K.Normal := normal_of_index_eq_two hK
    have he : Even n := Nat.even_iff.mpr (by omega)
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n / 2 = 2 * q := ⟨n / 4, by omega⟩
    have half : r ((n / 2 : ℕ) : ZMod n) = r (2 * ((q : ℤ) : ZMod n)) := by
      rw [hq, Nat.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
    have two : r 2 ∈ K := by
      have := sq_mem_of_index_two hK (r 1)
      rwa [pow_two, r_mul_r, one_add_one_eq_two] at this
    rw [half, mul_comm, ← r_zsmul]
    exact zpow_mem two _

end Dihedral

end Arche.Lessons.Sol.L8.B80
