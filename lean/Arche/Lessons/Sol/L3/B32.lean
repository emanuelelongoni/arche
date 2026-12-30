import Mathlib

/-!
Certificates for worked solutions of the exercises on Cayley's theorem
(`x.grp.permutations.cayley.10, 13-19`). Points `1, 2, ...` of the text are `0, 1, ...` here.
-/

namespace Arche.Lessons.Sol.L3.B32

open Equiv

abbrev C4 := Multiplicative (ZMod 4)
abbrev C6 := Multiplicative (ZMod 6)
abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
abbrev E8 := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

/-! ### Exercise 10 -/

/-- `n` is the minimal degree of `G`. -/
def MinDeg (G : Type) [Group G] (n : ℕ) : Prop :=
  (∃ f : G →* Perm (Fin n), Function.Injective f) ∧
    ∀ m < n, ¬ ∃ f : G →* Perm (Fin m), Function.Injective f

lemma minDeg_of (G : Type) [Group G] (N : ℕ) (f : G →* Perm (Fin (N + 1)))
    (hf : Function.Injective f) (h : ∀ g : G →* Perm (Fin N), ¬ Function.Injective g) :
    MinDeg G (N + 1) := by
  refine ⟨⟨f, hf⟩, ?_⟩
  rintro m hm ⟨g, hg⟩
  have hm' : m ≤ N := by omega
  let e : Perm (Fin m) →* Perm (Fin N) := Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hm')
  exact h (e.comp g) ((Equiv.Perm.viaEmbeddingHom_injective _).comp hg)

lemma card_dvd {G : Type} [Group G] {m : ℕ} (g : G →* Perm (Fin m)) (hg : Function.Injective g) :
    Nat.card G ∣ m.factorial := by
  have h := Subgroup.card_dvd_of_injective g hg
  rwa [Nat.card_perm, Nat.card_fin] at h

def cyc4 : C4 →* Perm (Fin 4) where
  toFun x := finRotate 4 ^ (Multiplicative.toAdd x).val
  map_one' := by decide
  map_mul' := by decide

def klein : V4 →* Perm (Fin 4) where
  toFun x := (swap 0 1 * swap 2 3) ^ (Multiplicative.toAdd x).1.val *
    (swap 0 2 * swap 1 3) ^ (Multiplicative.toAdd x).2.val
  map_one' := by decide
  map_mul' := by decide

def dih : DihedralGroup 4 →* Perm (Fin 4) where
  toFun x := match x with
    | .r i => (Equiv.subRight i : Perm (ZMod 4))
    | .sr i => (Equiv.subLeft i : Perm (ZMod 4))
  map_one' := by
    change (Equiv.subRight (0 : ZMod 4) : Perm (ZMod 4)) = 1
    decide
  map_mul' := by
    rintro (i | i) (j | j)
    all_goals
      revert i j
      decide

def cyc6 : C6 →* Perm (Fin 5) where
  toFun x := (swap 0 1 * (swap 2 3 * swap 3 4)) ^ (Multiplicative.toAdd x).val
  map_one' := by decide
  map_mul' := by decide

def cube : E8 →* Perm (Fin 6) where
  toFun x := swap 0 1 ^ (Multiplicative.toAdd x).1.val *
    swap 2 3 ^ (Multiplicative.toAdd x).2.1.val * swap 4 5 ^ (Multiplicative.toAdd x).2.2.val
  map_one' := by decide
  map_mul' := by decide +kernel

lemma no_cube (g : E8 →* Perm (Fin 5)) : ¬ Function.Injective g := by
  intro hg
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (Nat.card (Perm (Fin 5))).factorization 2 = 3 := by
    rw [Nat.card_perm, Nat.card_fin, show Nat.factorial 5 = 2 ^ 3 * 15 by decide,
      Nat.factorization_mul (by decide) (by decide), add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 15)]
  have hD : Function.Injective
      ((Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (by decide : 4 ≤ 5))).comp dih) := by
    refine (Equiv.Perm.viaEmbeddingHom_injective _).comp ?_
    decide +kernel
  have c8 : Nat.card E8 = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  have d8 : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  let P : Sylow 2 (Perm (Fin 5)) := Sylow.ofCard g.range (by
    rw [hfac, ← c8]; exact Nat.card_congr (MonoidHom.ofInjective hg).toEquiv.symm)
  let Q : Sylow 2 (Perm (Fin 5)) := Sylow.ofCard
    ((Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (by decide : 4 ≤ 5))).comp dih).range (by
      rw [hfac, ← d8]; exact Nat.card_congr (MonoidHom.ofInjective hD).toEquiv.symm)
  let e : DihedralGroup 4 ≃* E8 :=
    (MonoidHom.ofInjective hD).trans ((Sylow.equiv Q P).trans (MonoidHom.ofInjective hg).symm)
  have comm : ∀ a b : DihedralGroup 4, a * b = b * a := fun a b =>
    e.injective (by rw [map_mul, map_mul, mul_comm])
  exact absurd (comm (.r 1) (.sr 0)) (by decide)

set_option maxRecDepth 20000 in
/-- x.grp.permutations.cayley.10.solution -/
theorem minimalDegrees :
    MinDeg C4 4 ∧ MinDeg V4 4 ∧ MinDeg (Perm (Fin 3)) 3 ∧ MinDeg (DihedralGroup 4) 4 ∧
      MinDeg C6 5 ∧ MinDeg E8 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine minDeg_of C4 3 cyc4 (by decide) fun g hg => ?_
    have key : ∀ σ : Perm (Fin 3), σ ^ 4 = 1 → σ ^ 2 = 1 := by decide
    let a : C4 := Multiplicative.ofAdd 1
    have h4 : g a ^ 4 = 1 := by
      rw [← map_pow, show a ^ 4 = 1 by decide, map_one]
    have h2 : a ^ 2 = 1 := hg (by rw [map_pow, map_one]; exact key _ h4)
    exact absurd h2 (by decide)
  · refine minDeg_of V4 3 klein (by decide) fun g hg => ?_
    have h := card_dvd g hg
    rw [Nat.card_eq_fintype_card, show Fintype.card V4 = 4 by decide] at h
    exact absurd h (by decide)
  · refine minDeg_of (Perm (Fin 3)) 2 (MonoidHom.id _) Function.injective_id fun g hg => ?_
    have h := card_dvd g hg
    rw [Nat.card_perm, Nat.card_fin] at h
    exact absurd h (by decide)
  · refine minDeg_of (DihedralGroup 4) 3 dih (by decide +kernel) fun g hg => ?_
    have h := card_dvd g hg
    rw [Nat.card_eq_fintype_card, show Fintype.card (DihedralGroup 4) = 8 by decide] at h
    exact absurd h (by decide)
  · refine minDeg_of C6 4 cyc6 (by decide) fun g hg => ?_
    have key : ∀ σ : Perm (Fin 4), σ ^ 6 = 1 → σ ^ 2 = 1 ∨ σ ^ 3 = 1 := by decide
    let a : C6 := Multiplicative.ofAdd 1
    have h6 : g a ^ 6 = 1 := by
      rw [← map_pow, show a ^ 6 = 1 by decide, map_one]
    rcases key _ h6 with h | h
    · have h2 : a ^ 2 = 1 := hg (by rw [map_pow, map_one]; exact h)
      exact absurd h2 (by decide)
    · have h3 : a ^ 3 = 1 := hg (by rw [map_pow, map_one]; exact h)
      exact absurd h3 (by decide)
  · exact minDeg_of E8 5 cube (by decide +kernel) no_cube

/-! ### Exercise 13 -/

/-- The permutation `x ↦ g x g⁻¹`, as a homomorphism in `g`. -/
def conjPerm (G : Type*) [Group G] : G →* Perm G where
  toFun g := (MulAut.conj g).toEquiv
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]

lemma ker_conjPerm (G : Type*) [Group G] : (conjPerm G).ker = Subgroup.center G := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  constructor
  · intro h x
    have := DFunLike.congr_fun h x
    simp [conjPerm] at this
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  · intro h
    ext x
    simp [conjPerm, ← h x]

/-- x.grp.permutations.cayley.13.solution -/
theorem conjugationCounts :
    (∀ (G : Type) [Group G], (conjPerm G).ker = Subgroup.center G ∧
      Nat.card (conjPerm G).range = Nat.card (G ⧸ Subgroup.center G)) ∧
    Nat.card (Set.range (conjPerm (Perm (Fin 3)))) = 6 ∧
    Nat.card (Set.range (conjPerm (DihedralGroup 4))) = 4 ∧
    Nat.card (Set.range (conjPerm (QuaternionGroup 2))) = 4 ∧
    Nat.card (Set.range (conjPerm V4)) = 1 ∧
    Nat.card (Set.range (conjPerm C6)) = 1 ∧
    (∀ z : Perm (Fin 3), z ∈ Subgroup.center (Perm (Fin 3)) ↔ z = 1) ∧
    (∀ z : DihedralGroup 4, z ∈ Subgroup.center (DihedralGroup 4) ↔
      z = 1 ∨ z = DihedralGroup.r 2) ∧
    (∀ z : QuaternionGroup 2, z ∈ Subgroup.center (QuaternionGroup 2) ↔
      z = 1 ∨ z = QuaternionGroup.a 2) := by
  have count : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (n : ℕ),
      (Finset.univ.image (conjPerm G)).card = n → Nat.card (Set.range (conjPerm G)) = n := by
    intro G _ _ _ n h
    rw [← h, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight (by simp))
  refine ⟨fun G _ => ⟨ker_conjPerm G, ?_⟩, count _ _ (by decide), count _ _ (by decide),
    count _ _ (by decide), count _ _ (by decide), count _ _ (by decide), ?_, ?_, ?_⟩
  · rw [← ker_conjPerm G]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange (conjPerm G)).toEquiv.symm
  all_goals
    simp only [Subgroup.mem_center_iff]
    decide

/-! ### Exercise 14 -/

/-- The transition set of row `i`: the permutations `π_ij` turning row `i` into row `j`. -/
def A {n k : ℕ} (r : Fin n → Perm (Fin k)) (i : Fin n) : Finset (Perm (Fin k)) :=
  Finset.univ.image fun j => r j * (r i)⁻¹

def Coherent {n k : ℕ} (r : Fin n → Perm (Fin k)) : Prop := ∀ i j, A r i = A r j

def table1 : Fin 4 → Perm (Fin 4) := ![1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3,
  swap 0 3 * swap 1 2]

def table2 : Fin 4 → Perm (Fin 4) := ![1, swap 0 1, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2]

def V : Finset (Perm (Fin 4)) :=
  {1, swap 0 1 * swap 2 3, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2}

/-- x.grp.permutations.cayley.14.solution -/
theorem twoTables :
    (∀ i, ⇑(table1 i) = ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] i) ∧
    (∀ i, ⇑(table2 i) = ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 1, 0]] i) ∧
    Coherent table1 ∧ (∀ i, A table1 i = V) ∧
    (V.card = 4 ∧ (1 : Perm (Fin 4)) ∈ V ∧ (∀ a ∈ V, ∀ b ∈ V, a * b ∈ V) ∧ ∀ a ∈ V, a * a = 1) ∧
    A table2 0 = {1, swap 0 1, swap 0 2 * swap 1 3, swap 0 3 * swap 1 2} ∧
    swap 0 1 * (swap 0 2 * swap 1 3) = ([0, 2, 1, 3] : List (Fin 4)).formPerm ∧
    ([0, 2, 1, 3] : List (Fin 4)).formPerm ∉ A table2 0 ∧
    A table2 1 = {1, swap 0 1, ([0, 3, 1, 2] : List (Fin 4)).formPerm,
      ([0, 2, 1, 3] : List (Fin 4)).formPerm} ∧
    A table2 1 ≠ A table2 0 ∧ ¬ Coherent table2 ∧
    table1 2 * (table1 1)⁻¹ = swap 0 3 * swap 1 2 ∧
    table2 0 * (table2 1)⁻¹ = swap 0 1 ∧
    table2 2 * (table2 1)⁻¹ = ([0, 3, 1, 2] : List (Fin 4)).formPerm ∧
    table2 3 * (table2 1)⁻¹ = ([0, 2, 1, 3] : List (Fin 4)).formPerm := by
  have h : A table2 1 ≠ A table2 0 := by decide
  have c : ∀ i, A table1 i = V := by decide
  refine ⟨by decide, by decide, fun i j => (c i).trans (c j).symm, c, by decide, by decide,
    by decide, by decide, by decide, h, fun k => h (k 1 0), by decide, by decide, by decide, by decide⟩

/-! ### Exercise 15 -/

def Latin {n : ℕ} (L : Fin n → Perm (Fin n)) : Prop := ∀ t, Function.Injective fun i => L i t

def D : Finset (Perm (Fin 4)) := Finset.univ.filter fun σ => ∀ t, σ t ≠ t

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma key4 : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, (∀ t, a t ≠ b t) → (∀ t, a t ≠ c t) →
    (∀ t, b t ≠ c t) →
    (∀ x ∈ ({1, a, b, c} : Finset (Perm (Fin 4))), ∀ y ∈ ({1, a, b, c} : Finset (Perm (Fin 4))),
      x * y ∈ ({1, a, b, c} : Finset (Perm (Fin 4)))) ∧
    ((a ^ 2 ≠ 1 → ({1, a, b, c} : Finset (Perm (Fin 4))) = {1, a, a ^ 2, a ^ 3}) ∧
      (a ^ 2 = 1 → b ^ 2 = 1 → c ^ 2 = 1 → ({1, a, b, c} : Finset (Perm (Fin 4))) = V)) := by
  decide +kernel

def latin5 : Fin 5 → Perm (Fin 5) :=
  ![⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], by decide, by decide⟩,
    ⟨![1, 0, 3, 4, 2], ![1, 0, 4, 2, 3], by decide, by decide⟩,
    ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], by decide, by decide⟩,
    ⟨![3, 4, 1, 2, 0], ![4, 2, 3, 0, 1], by decide, by decide⟩,
    ⟨![4, 2, 0, 1, 3], ![2, 3, 1, 4, 0], by decide, by decide⟩]

lemma four (L : Fin 4 → Perm (Fin 4)) (hL : Latin L) :
    (∃ H : Subgroup (Perm (Fin 4)), ∀ i, (H : Set (Perm (Fin 4))) = A L i) ∧ Coherent L := by
  have fp : ∀ i j : Fin 4, i ≠ j → ∀ t, (L i * (L 0)⁻¹) t ≠ (L j * (L 0)⁻¹) t :=
    fun i j h t e => h (hL ((L 0)⁻¹ t) e)
  have h0 : L 0 * (L 0)⁻¹ = 1 := mul_inv_cancel _
  have mem : ∀ i : Fin 4, i ≠ 0 → L i * (L 0)⁻¹ ∈ D := by
    intro i hi
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    intro t
    have := fp i 0 hi t
    rwa [h0] at this
  have S : A L 0 = {1, L 1 * (L 0)⁻¹, L 2 * (L 0)⁻¹, L 3 * (L 0)⁻¹} := by
    rw [A, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
    simp only [Finset.image_insert, Finset.image_singleton, h0]
  have closed : ∀ x ∈ A L 0, ∀ y ∈ A L 0, x * y ∈ A L 0 := by
    rw [S]
    exact (key4 _ (mem 1 (by decide)) _ (mem 2 (by decide)) _ (mem 3 (by decide))
      (fp 1 2 (by decide)) (fp 1 3 (by decide)) (fp 2 3 (by decide))).1
  have one : (1 : Perm (Fin 4)) ∈ A L 0 := by rw [S]; exact Finset.mem_insert_self _ _
  let M : Submonoid (Perm (Fin 4)) :=
    { carrier := A L 0, one_mem' := one, mul_mem' := fun {a b} ha hb => closed a ha b hb }
  have inv : ∀ a ∈ M, a⁻¹ ∈ M := by
    intro a ha
    have h : a⁻¹ = a ^ (orderOf a - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos a),
        pow_orderOf_eq_one]
    rw [h]
    exact M.pow_mem ha _
  have mA : ∀ j, L j * (L 0)⁻¹ ∈ M := fun j =>
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have all : ∀ i, A L i = A L 0 := by
    intro i
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      have h : L j * (L i)⁻¹ ∈ M := by
        have := M.mul_mem (mA j) (inv _ (mA i))
        simpa [mul_assoc] using this
      exact h
    · rw [A, A, Finset.card_image_of_injective, Finset.card_image_of_injective]
      · intro a b e
        exact hL ((L 0)⁻¹ 0) (by simpa using DFunLike.congr_fun (mul_right_cancel e) ((L 0)⁻¹ 0))
      · intro a b e
        exact hL ((L i)⁻¹ 0) (by simpa using DFunLike.congr_fun (mul_right_cancel e) ((L i)⁻¹ 0))
  refine ⟨⟨{ M with inv_mem' := fun {a} ha => inv a ha }, fun i => ?_⟩, fun i j => ?_⟩
  · rw [all i]; rfl
  · rw [all i, all j]

/-- x.grp.permutations.cayley.15.solution -/
theorem latinSquares :
    (∀ (n : ℕ) (L : Fin n → Perm (Fin n)), Latin L →
      (∀ i j, i ≠ j → ∀ x, (L j * (L i)⁻¹) x ≠ x) ∧
      ∀ i t, Function.Injective (fun j => (L j * (L i)⁻¹) (L i t))) ∧
    (∀ L : Fin 4 → Perm (Fin 4), Latin L →
      Coherent L ∧ ∃ H : Subgroup (Perm (Fin 4)), ∀ i, (H : Set (Perm (Fin 4))) = A L i) ∧
    (∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, (∀ t, a t ≠ b t) → (∀ t, a t ≠ c t) → (∀ t, b t ≠ c t) →
      (a ^ 2 ≠ 1 → ({1, a, b, c} : Finset (Perm (Fin 4))) = {1, a, a ^ 2, a ^ 3}) ∧
      (a ^ 2 = 1 → b ^ 2 = 1 → c ^ 2 = 1 → ({1, a, b, c} : Finset (Perm (Fin 4))) = V)) ∧
    ((∀ i, ⇑(latin5 i) = ![![0, 1, 2, 3, 4], ![1, 0, 3, 4, 2], ![2, 3, 4, 0, 1],
        ![3, 4, 1, 2, 0], ![4, 2, 0, 1, 3]] i) ∧
      Latin latin5 ∧ latin5 1 * (latin5 0)⁻¹ = swap 0 1 * (swap 2 3 * swap 3 4) ∧
      orderOf (latin5 1 * (latin5 0)⁻¹) = 6 ∧ ¬ Coherent latin5) ∧
    ¬ (∀ L : Fin 5 → Perm (Fin 5), Latin L → Coherent L) := by
  have latin : Latin latin5 := by unfold Latin Function.Injective; decide
  have nc : ¬ Coherent latin5 := by
    have h : A latin5 0 ≠ A latin5 1 := by decide
    exact fun c => h (c 0 1)
  have ord : orderOf (latin5 1 * (latin5 0)⁻¹) = 6 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  refine ⟨fun n L hL => ⟨fun i j h x e => ?_, fun i t a b e => ?_⟩,
    fun L hL => ⟨(four L hL).2, (four L hL).1⟩,
    fun a ha b hb c hc h1 h2 h3 => (key4 a ha b hb c hc h1 h2 h3).2,
    ⟨by decide, latin, by decide, ord, nc⟩, fun h => nc (h _ latin)⟩
  · apply h
    apply hL ((L i)⁻¹ x)
    simpa using e.symm
  · exact hL t (by simpa using e)

/-! ### Exercise 16 -/

def t7 : Perm (Fin 7) := finRotate 7

def u7 : Perm (Fin 7) :=
  ⟨![0, 2, 4, 6, 1, 3, 5], ![0, 4, 1, 5, 2, 6, 3], by decide, by decide⟩

def S21 : Finset (Perm (Fin 7)) :=
  Finset.univ.image fun p : Fin 7 × Fin 3 => t7 ^ p.1.val * u7 ^ p.2.val

/-- x.grp.permutations.cayley.16.solution -/
theorem order21 :
    u7 = ([1, 2, 4] : List (Fin 7)).formPerm * ([3, 6, 5] : List (Fin 7)).formPerm ∧
    (∀ x : Fin 7, t7 x = x + 1 ∧ u7 x = 2 * x) ∧
    u7 * t7 * u7⁻¹ = t7 ^ 2 ∧
    (∀ i j : ℕ, u7 ^ j * t7 ^ i = t7 ^ (2 ^ j * i) * u7 ^ j) ∧
    orderOf t7 = 7 ∧ orderOf u7 = 3 ∧
    (Subgroup.closure {t7, u7} : Set (Perm (Fin 7))) = S21 ∧
    Nat.card (Subgroup.closure ({t7, u7} : Set (Perm (Fin 7)))) = 21 ∧
    u7 * t7 ≠ t7 * u7 := by
  have conj : u7 * t7 * u7⁻¹ = t7 ^ 2 := by decide
  have rel : ∀ i j : ℕ, u7 ^ j * t7 ^ i = t7 ^ (2 ^ j * i) * u7 ^ j := by
    have one : ∀ i, u7 * t7 ^ i = t7 ^ (2 * i) * u7 := by
      intro i
      have h := congrArg (· ^ i) conj
      simp only [conj_pow, ← pow_mul] at h
      rw [← h, inv_mul_cancel_right]
    intro i j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc, ih, ← mul_assoc, one, mul_assoc, ← pow_succ',
        ← mul_assoc, ← pow_succ']
  have o7 : orderOf t7 = 7 := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have o3 : orderOf u7 = 3 := by
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have f7 : t7 ^ 7 = 1 := by
    have h := pow_orderOf_eq_one t7
    rwa [o7] at h
  have f3 : u7 ^ 3 = 1 := by
    have h := pow_orderOf_eq_one u7
    rwa [o3] at h
  have mem : ∀ i j : ℕ, t7 ^ i * u7 ^ j ∈ S21 := by
    intro i j
    refine Finset.mem_image.mpr ⟨(⟨i % 7, Nat.mod_lt _ (by omega)⟩,
      ⟨j % 3, Nat.mod_lt _ (by omega)⟩), Finset.mem_univ _, ?_⟩
    change t7 ^ (i % 7) * u7 ^ (j % 3) = _
    rw [← pow_eq_pow_mod i f7, ← pow_eq_pow_mod j f3]
  have closed : ∀ a ∈ S21, ∀ b ∈ S21, a * b ∈ S21 := by
    intro a ha b hb
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hb
    have e : t7 ^ p.1.val * u7 ^ p.2.val * (t7 ^ q.1.val * u7 ^ q.2.val) =
        t7 ^ (p.1.val + 2 ^ p.2.val * q.1.val) * u7 ^ (p.2.val + q.2.val) := by
      rw [mul_assoc, ← mul_assoc (u7 ^ p.2.val), rel, pow_add, pow_add]
      simp only [mul_assoc]
    rw [e]; exact mem _ _
  have ht : t7 ∈ S21 := by simpa using mem 1 0
  have hu : u7 ∈ S21 := by simpa using mem 0 1
  let M : Submonoid (Perm (Fin 7)) :=
    { carrier := S21, one_mem' := by simpa using mem 0 0,
      mul_mem' := fun {a b} ha hb => closed a ha b hb }
  have inv : ∀ a ∈ M, a⁻¹ ∈ M := by
    intro a ha
    have h : a⁻¹ = a ^ (orderOf a - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos a),
        pow_orderOf_eq_one]
    rw [h]
    exact M.pow_mem ha _
  let H : Subgroup (Perm (Fin 7)) := { M with inv_mem' := fun {a} ha => inv a ha }
  have eq : Subgroup.closure {t7, u7} = H := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ht
      · exact hu
    · intro x hx
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (show x ∈ S21 from hx)
      exact mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
        (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)) _)
  have le : Nat.card H ≤ 21 := by
    have e : Nat.card H = S21.card := by rw [← Nat.card_eq_finsetCard]; rfl
    rw [e]
    exact Finset.card_image_le.trans (by simp)
  have d7 : 7 ∣ Nat.card H := by
    have h := Subgroup.orderOf_dvd_natCard H ht
    rwa [o7] at h
  have d3 : 3 ∣ Nat.card H := by
    have h := Subgroup.orderOf_dvd_natCard H hu
    rwa [o3] at h
  have card : Nat.card H = 21 := by
    have : 0 < Nat.card H := Nat.card_pos
    omega
  refine ⟨by decide, by decide, conj, rel, o7, o3, ?_, ?_, by decide⟩
  · rw [eq]; rfl
  · rw [eq]; exact card

/-! ### Exercise 17 -/

/-- The labels `1, 2, 3, 4` of `(1,1), (a,1), (1,b), (a,b)`. -/
def lab : Fin 4 ≃ V4 :=
  ⟨fun i => Multiplicative.ofAdd (![(0, 0), (1, 0), (0, 1), (1, 1)] i),
    fun x => if x = Multiplicative.ofAdd (0, 0) then 0 else if x = Multiplicative.ofAdd (1, 0) then 1
      else if x = Multiplicative.ofAdd (0, 1) then 2 else 3, by decide, by decide⟩

/-- Left translation read through a labelling. -/
def lam {G : Type*} [Group G] {n : ℕ} (β : Fin n ≃ G) : G →* Perm (Fin n) where
  toFun g := (β.trans (Equiv.mulLeft g)).trans β.symm
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]

lemma lam_apply {G : Type*} [Group G] {n : ℕ} (β : Fin n ≃ G) (g : G) (i : Fin n) :
    lam β g i = β.symm (g * β i) := rfl

lemma lam_fix {G : Type*} [Group G] {n : ℕ} (β : Fin n ≃ G) (g : G) (i : Fin n)
    (h : lam β g i = i) : g = 1 := by
  rw [lam_apply, β.symm_apply_eq] at h
  exact mul_eq_right.mp h

lemma lam_injective {G : Type*} [Group G] {n : ℕ} [NeZero n] (β : Fin n ≃ G) :
    Function.Injective (lam β) := by
  rw [injective_iff_map_eq_one]
  intro g h
  exact lam_fix β g 0 (by rw [h]; rfl)

def T1 : Finset (Perm (Fin 4)) := {1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3}
def T2 : Finset (Perm (Fin 4)) := {1, swap 0 2, swap 1 3, swap 0 2 * swap 1 3}
def T3 : Finset (Perm (Fin 4)) := {1, swap 0 3, swap 1 2, swap 0 3 * swap 1 2}

def mk (a b : Perm (Fin 4)) (h : a * a = 1 ∧ b * b = 1 ∧ a * b = b * a) : V4 →* Perm (Fin 4) where
  toFun x := a ^ (Multiplicative.toAdd x).1.val * b ^ (Multiplicative.toAdd x).2.val
  map_one' := by simp
  map_mul' x y := by
    have sq : ∀ c : Perm (Fin 4), c * c = 1 → ∀ i j : ZMod 2,
        c ^ (i + j).val = c ^ i.val * c ^ j.val := by
      intro c hc i j
      rw [← pow_add]
      change c ^ ((i.val + j.val) % 2) = _
      conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) 2]
      rw [pow_add, pow_mul, pow_two, hc, one_pow, mul_one]
    change a ^ ((Multiplicative.toAdd x).1 + (Multiplicative.toAdd y).1).val *
      b ^ ((Multiplicative.toAdd x).2 + (Multiplicative.toAdd y).2).val = _
    rw [sq a h.1, sq b h.2.1]
    have c : Commute (a ^ (Multiplicative.toAdd y).1.val) (b ^ (Multiplicative.toAdd x).2.val) :=
      Commute.pow_pow h.2.2 _ _
    simp only [mul_assoc]
    rw [← mul_assoc (a ^ (Multiplicative.toAdd y).1.val), c.eq, mul_assoc]

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma four_groups : ∀ a b : Perm (Fin 4), a * a = 1 → b * b = 1 → a * b = b * a → a ≠ 1 → b ≠ 1 →
    a ≠ b → ({1, a, b, a * b} : Finset (Perm (Fin 4))) = T1 ∨ {1, a, b, a * b} = T2 ∨
      {1, a, b, a * b} = T3 ∨ {1, a, b, a * b} = V := by
  decide +kernel

lemma range_of_embedding (f : V4 →* Perm (Fin 4)) (hf : Function.Injective f) :
    (f.range : Set (Perm (Fin 4))) = T1 ∨ (f.range : Set (Perm (Fin 4))) = T2 ∨
      (f.range : Set (Perm (Fin 4))) = T3 ∨ (f.range : Set (Perm (Fin 4))) = V := by
  let p : V4 := Multiplicative.ofAdd (1, 0)
  let q : V4 := Multiplicative.ofAdd (0, 1)
  have univ : (Finset.univ : Finset V4) = {1, p, q, p * q} := by decide
  have img : (f.range : Set (Perm (Fin 4))) =
      (({1, f p, f q, f p * f q} : Finset (Perm (Fin 4))) : Set (Perm (Fin 4))) := by
    have : ({1, f p, f q, f p * f q} : Finset (Perm (Fin 4))) = Finset.univ.image f := by
      rw [univ]; simp only [Finset.image_insert, Finset.image_singleton, map_one, map_mul]
    rw [this, Finset.coe_image, Finset.coe_univ, Set.image_univ, MonoidHom.coe_range]
  have sq : ∀ x : V4, x * x = 1 := by decide
  have h := four_groups (f p) (f q) (by rw [← map_mul, sq, map_one])
    (by rw [← map_mul, sq, map_one]) ((Commute.all p q).map f).eq
    (fun e => absurd (hf (e.trans (map_one f).symm)) (by decide))
    (fun e => absurd (hf (e.trans (map_one f).symm)) (by decide))
    (fun e => absurd (hf e) (by decide))
  rw [img]
  simpa only [Finset.coe_inj] using h

/-- x.grp.permutations.cayley.17.solution -/
theorem kleinLabelling :
    (lam lab (Multiplicative.ofAdd (0, 0)) = 1 ∧
      lam lab (Multiplicative.ofAdd (1, 0)) = swap 0 1 * swap 2 3 ∧
      lam lab (Multiplicative.ofAdd (0, 1)) = swap 0 2 * swap 1 3 ∧
      lam lab (Multiplicative.ofAdd (1, 1)) = swap 0 3 * swap 1 2) ∧
    (∀ H : Subgroup (Perm (Fin 4)), Nonempty (V4 ≃* H) ↔
      (H : Set (Perm (Fin 4))) = T1 ∨ (H : Set (Perm (Fin 4))) = T2 ∨
        (H : Set (Perm (Fin 4))) = T3 ∨ (H : Set (Perm (Fin 4))) = V) ∧
    [T1, T2, T3, V].Nodup ∧
    (∀ β : Fin 4 ≃ V4, ((lam β).range : Set (Perm (Fin 4))) = V) := by
  have build : ∀ (S : Finset (Perm (Fin 4))) (H : Subgroup (Perm (Fin 4))) (f : V4 →* Perm (Fin 4)),
      Function.Injective f → Finset.univ.image f = S → (H : Set (Perm (Fin 4))) = S →
      Nonempty (V4 ≃* H) := by
    intro S H f hf hS hH
    have : f.range = H := by
      apply SetLike.coe_injective
      rw [hH, ← hS, Finset.coe_image, Finset.coe_univ, Set.image_univ, MonoidHom.coe_range]
    exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr this)⟩
  refine ⟨by decide, fun H => ⟨?_, ?_⟩, by decide, fun β => ?_⟩
  · rintro ⟨e⟩
    have h := range_of_embedding (H.subtype.comp e.toMonoidHom)
      (Subtype.val_injective.comp e.injective)
    have : (H.subtype.comp e.toMonoidHom).range = H := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr
        (show Function.Surjective e.toMonoidHom from e.surjective),
        ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rwa [this] at h
  · rintro (h | h | h | h)
    · exact build T1 H (mk (swap 0 1) (swap 2 3) (by decide)) (by decide) (by decide) h
    · exact build T2 H (mk (swap 0 2) (swap 1 3) (by decide)) (by decide) (by decide) h
    · exact build T3 H (mk (swap 0 3) (swap 1 2) (by decide)) (by decide) (by decide) h
    · exact build V H (mk (swap 0 1 * swap 2 3) (swap 0 2 * swap 1 3) (by decide))
        (by decide) (by decide) h
  · have no : ∀ σ ∈ (lam β).range, ∀ i, σ i = i → σ = 1 := by
      rintro _ ⟨g, rfl⟩ i h
      rw [lam_fix β g i h, map_one]
    have bad : ∀ (σ : Perm (Fin 4)) (i : Fin 4), σ i = i → σ ≠ 1 →
        σ ∉ ((lam β).range : Set (Perm (Fin 4))) := fun σ i h h1 m => h1 (no σ m i h)
    rcases range_of_embedding (lam β) (lam_injective β) with h | h | h | h
    · exact absurd (h ▸ (show swap 0 1 ∈ (T1 : Set (Perm (Fin 4))) by simp [T1]))
        (bad _ 2 (by decide) (by decide))
    · exact absurd (h ▸ (show swap 0 2 ∈ (T2 : Set (Perm (Fin 4))) by simp [T2]))
        (bad _ 1 (by decide) (by decide))
    · exact absurd (h ▸ (show swap 0 3 ∈ (T3 : Set (Perm (Fin 4))) by simp [T3]))
        (bad _ 1 (by decide) (by decide))
    · exact h

/-! ### Exercise 18 -/

/-- x.grp.permutations.cayley.18.solution -/
theorem embedsInTwoGenerated.{u} :
    (∀ (G : Type u) [Group G] [Finite G],
      let m := max 3 (Nat.card G)
      ∃ f : G →* Perm (Fin m), Function.Injective f ∧
        ∃ x y : Perm (Fin m), x ≠ y ∧ x = swap ⟨0, by omega⟩ ⟨1, by omega⟩ ∧ y = finRotate m ∧
          Subgroup.closure {x, y} = ⊤) ∧
    Nat.card E8 = 8 ∧ (∀ g : E8, g⁻¹ = g) ∧ (∀ g h : E8, g * h = h * g) ∧
    (∀ x y : E8, (Subgroup.closure {x, y} : Set E8) ⊆ {1, x, y, x * y} ∧
      Subgroup.closure {x, y} ≠ ⊤) := by
  refine ⟨fun G _ _ => ?_, ?_, by decide, by decide, fun x y => ?_⟩
  · intro m
    have hm : 3 ≤ m := le_max_left _ _
    have : NeZero m := ⟨by omega⟩
    have hn : Nat.card G ≤ m := le_max_right _ _
    let e := Finite.equivFin G
    let c : Perm G →* Perm (Fin (Nat.card G)) := e.permCongrHom.toMonoidHom
    let f : G →* Perm (Fin m) := (Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb hn)).comp
      (c.comp (MulAction.toPermHom G G))
    refine ⟨f, ?_, swap ⟨0, by omega⟩ ⟨1, by omega⟩, finRotate m, ?_, rfl, rfl, ?_⟩
    · exact (Equiv.Perm.viaEmbeddingHom_injective _).comp
        (e.permCongrHom.injective.comp MulAction.toPerm_injective)
    · intro h
      have h2 := DFunLike.congr_fun h ⟨2, by omega⟩
      rw [swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])] at h2
      have h3 : (finRotate m ⟨2, by omega⟩ : Fin m) ≠ ⟨2, by omega⟩ := by
        rw [← Equiv.Perm.mem_supportFinset_iff, supportFinset_finRotate_of_le (by omega)]
        exact Finset.mem_univ _
      exact h3 h2.symm
    · have gen : ∀ (n : ℕ) (h : 1 < n), finRotate n ⟨0, by omega⟩ = ⟨1, h⟩ := by
        intro n h
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        exact finRotate_of_lt (show 0 < k by omega)
      have h1 : finRotate m ⟨0, by omega⟩ = ⟨1, by omega⟩ := gen m (by omega)
      have := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le (n := m) (by omega))
        (supportFinset_finRotate_of_le (by omega)) ⟨0, by omega⟩
      rw [h1] at this
      rwa [Set.pair_comm]
  · rw [Nat.card_eq_fintype_card]; decide
  · have closed : ∀ x y : E8, ∀ a ∈ ({1, x, y, x * y} : Finset E8),
        ∀ b ∈ ({1, x, y, x * y} : Finset E8), a * b ∈ ({1, x, y, x * y} : Finset E8) := by
      decide +kernel
    have inv : ∀ g : E8, g⁻¹ = g := by decide
    let H : Subgroup E8 :=
      { carrier := ({1, x, y, x * y} : Finset E8),
        one_mem' := Finset.mem_insert_self _ _,
        mul_mem' := fun {a b} ha hb => closed x y a ha b hb,
        inv_mem' := fun {a} ha => by rw [inv]; exact ha }
    have le : Subgroup.closure {x, y} ≤ H := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · change z ∈ ({1, z, y, z * y} : Finset E8)
        simp
      · change z ∈ ({1, x, z, x * z} : Finset E8)
        simp
    have sub : (Subgroup.closure {x, y} : Set E8) ⊆ {1, x, y, x * y} := by
      intro z hz
      have : z ∈ ({1, x, y, x * y} : Finset E8) := le hz
      simpa using this
    refine ⟨sub, fun top => ?_⟩
    have all : ∀ x y : E8, ¬ ∀ z : E8, z ∈ ({1, x, y, x * y} : Finset E8) := by decide +kernel
    exact all x y fun z => le (top ▸ Subgroup.mem_top z)

/-! ### Exercise 19 -/

/-- `e, (123), (132), (12), (13), (23)`. -/
def elt : Fin 6 → Perm (Fin 3) := ![1, ([0, 1, 2] : List (Fin 3)).formPerm,
  ([0, 2, 1] : List (Fin 3)).formPerm, swap 0 1, swap 0 2, swap 1 2]

noncomputable def lab3 : Fin 6 ≃ Perm (Fin 3) :=
  Equiv.ofBijective elt ((Fintype.bijective_iff_injective_and_card elt).mpr
    ⟨by decide, by rw [Fintype.card_perm]; rfl⟩)

lemma lab3_apply (i : Fin 6) : lab3 i = elt i := rfl

/-- Right translation `x ↦ x g⁻¹` read through a labelling. -/
def rho {G : Type*} [Group G] {n : ℕ} (β : Fin n ≃ G) : G →* Perm (Fin n) where
  toFun g := (β.trans (Equiv.mulRight g⁻¹)).trans β.symm
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_assoc]

/-- The permutations of six points fixing the last three. -/
def T : Subgroup (Perm (Fin 6)) where
  carrier := {σ | σ 3 = 3 ∧ σ 4 = 4 ∧ σ 5 = 5}
  one_mem' := ⟨rfl, rfl, rfl⟩
  mul_mem' := fun {a b} ha hb => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2]
  inv_mem' := fun {a} ha => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [Perm.inv_eq_iff_eq]
    exacts [ha.1.symm, ha.2.1.symm, ha.2.2.symm]

def Conj (H K : Subgroup (Perm (Fin 6))) : Prop :=
  ∃ u : Perm (Fin 6), H.map (MulAut.conj u).toMonoidHom = K

lemma T_iso : Nonempty (Perm (Fin 3) ≃* T) := by
  let f : Perm (Fin 3) →* Perm (Fin 6) := Equiv.Perm.viaEmbeddingHom (Fin.castLEEmb (by decide))
  have hf : Function.Injective f := Equiv.Perm.viaEmbeddingHom_injective _
  have r : f.range = T := by
    have mem : ∀ σ : Perm (Fin 3), f σ ∈ T := by
      intro σ
      refine ⟨?_, ?_, ?_⟩ <;>
      · apply Equiv.Perm.viaEmbedding_apply_of_notMem
        rintro ⟨y, hy⟩
        have := congrArg Fin.val hy
        simp at this
        omega
    apply le_antisymm
    · rintro _ ⟨σ, rfl⟩; exact mem σ
    · have key : ∀ τ : Perm (Fin 6), τ 3 = 3 → τ 4 = 4 → τ 5 = 5 →
          ∃ σ : Perm (Fin 3), ∀ i : Fin 3, τ (Fin.castLE (by decide) i) = Fin.castLE (by decide) (σ i) := by
        decide +kernel
      intro τ hτ
      obtain ⟨σ, hσ⟩ := key τ hτ.1 hτ.2.1 hτ.2.2
      refine ⟨σ, ?_⟩
      ext x : 1
      by_cases hx : x.val < 3
      · have e : x = Fin.castLEEmb (by decide : 3 ≤ 6) ⟨x.val, hx⟩ := rfl
        rw [e]
        change Equiv.Perm.viaEmbedding σ _ _ = _
        rw [Equiv.Perm.viaEmbedding_apply]
        exact (hσ _).symm
      · have : x = 3 ∨ x = 4 ∨ x = 5 := by omega
        rcases this with rfl | rfl | rfl
        · rw [(mem σ).1, hτ.1]
        · rw [(mem σ).2.1, hτ.2.1]
        · rw [(mem σ).2.2, hτ.2.2]
  exact ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr r)⟩

/-- x.grp.permutations.cayley.19.solution -/
theorem regularCopies :
    (∀ i, lab3 i = elt i) ∧
    Nonempty (Perm (Fin 3) ≃* T) ∧ Nonempty (Perm (Fin 3) ≃* (lam lab3).range) ∧
    (∀ g : Perm (Fin 3), orderOf g = 2 → (lam lab3 g).cycleType = {2, 2, 2}) ∧
    (∀ g : Perm (Fin 3), orderOf g = 3 → (lam lab3 g).cycleType = {3, 3}) ∧
    (∀ u : Perm (Fin 6), (u * swap 0 1 * u⁻¹).cycleType = {2} ∧
      u * swap 0 1 * u⁻¹ ∈ T.map (MulAut.conj u).toMonoidHom ∧
      ∀ t ∈ T, (u * t * u⁻¹) (u 3) = u 3 ∧ (u * t * u⁻¹) (u 4) = u 4 ∧
        (u * t * u⁻¹) (u 5) = u 5) ∧
    (∀ g : Perm (Fin 3), g ≠ 1 → ∀ i, lam lab3 g i ≠ i) ∧
    ¬ Conj T (lam lab3).range ∧
    (∃ ι : Perm (Fin 6), (∀ i, lab3 (ι i) = (lab3 i)⁻¹) ∧ ι = swap 1 2 ∧
      ∀ g, ι * lam lab3 g * ι⁻¹ = rho lab3 g) ∧
    Conj (lam lab3).range (rho lab3).range := by
  have inj : Function.Injective (lam lab3) := lam_injective lab3
  have swapT : swap (0 : Fin 6) 1 ∈ T := ⟨by decide, by decide, by decide⟩
  have free : ∀ g : Perm (Fin 3), g ≠ 1 → ∀ i, lam lab3 g i ≠ i :=
    fun g hg i h => hg (lam_fix lab3 g i h)
  have types : ∀ (p : ℕ), p.Prime → ∀ g : Perm (Fin 3), orderOf g = p →
      ∃ n, (lam lab3 g).cycleType = Multiset.replicate n p ∧ n * p = 6 := by
    intro p hp g hg
    have o : orderOf (lam lab3 g) = p := by rw [orderOf_injective _ inj, hg]
    obtain ⟨n, hn⟩ := Equiv.Perm.cycleType_prime_order (σ := lam lab3 g) (o ▸ hp)
    rw [o] at hn
    refine ⟨n + 1, hn, ?_⟩
    have g1 : g ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hg
      exact hp.one_lt.ne hg
    have s : (lam lab3 g).supportFinset = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i => Equiv.Perm.mem_supportFinset_iff.mpr (free g g1 i)
    have := Equiv.Perm.sum_cycleType (lam lab3 g)
    rw [hn, s] at this
    rw [add_mul, one_mul]
    simp at this
    omega
  have io : ∀ i, lab3 (swap 1 2 i) = (lab3 i)⁻¹ := by
    simp only [lab3_apply]; decide
  have conjρ : ∀ g, swap 1 2 * lam lab3 g * (swap 1 2)⁻¹ = rho lab3 g := by
    intro g
    ext i : 1
    apply lab3.injective
    change lab3 (swap 1 2 (lam lab3 g ((swap 1 2 : Perm (Fin 6))⁻¹ i))) = lab3 (rho lab3 g i)
    rw [swap_inv, io, lam_apply, Equiv.apply_symm_apply]
    change (g * lab3 (swap 1 2 i))⁻¹ = lab3 (lab3.symm (lab3 i * g⁻¹))
    rw [io, Equiv.apply_symm_apply, mul_inv_rev, inv_inv]
  refine ⟨lab3_apply, T_iso, ⟨MonoidHom.ofInjective inj⟩, ?_, ?_, ?_, free, ?_,
    ⟨swap 1 2, io, rfl, conjρ⟩, ⟨swap 1 2, ?_⟩⟩
  · intro g hg
    obtain ⟨n, h, hn⟩ := types 2 Nat.prime_two g hg
    obtain rfl : n = 3 := by omega
    exact h
  · intro g hg
    obtain ⟨n, h, hn⟩ := types 3 Nat.prime_three g hg
    obtain rfl : n = 2 := by omega
    exact h
  · intro u
    refine ⟨?_, ⟨_, swapT, rfl⟩, fun t ht => ?_⟩
    · rw [Equiv.Perm.cycleType_conj]
      have sw : (swap (0 : Fin 6) 1).IsSwap := ⟨0, 1, by decide, rfl⟩
      rw [sw.isCycle.cycleType, Equiv.Perm.card_supportFinset_swap (by decide)]
    · simp [ht.1, ht.2.1, ht.2.2]
  · rintro ⟨u, h⟩
    have m : u * swap 0 1 * u⁻¹ ∈ (lam lab3).range := h ▸ ⟨_, swapT, rfl⟩
    obtain ⟨g, hg⟩ := m
    have fix : lam lab3 g (u 3) = u 3 := by
      have : swap (0 : Fin 6) 1 3 = 3 := by decide
      rw [hg]; simp [this]
    have g1 := lam_fix lab3 g _ fix
    rw [g1, map_one] at hg
    have := congrArg (fun σ => u⁻¹ * σ * u) hg
    simp [mul_assoc] at this
    exact absurd (DFunLike.congr_fun this 0) (by decide)
  · have e : (MulAut.conj (swap (1 : Fin 6) 2)).toMonoidHom.comp (lam lab3) = rho lab3 :=
      MonoidHom.ext fun g => conjρ g
    rw [← e, MonoidHom.range_comp]

end Arche.Lessons.Sol.L3.B32
