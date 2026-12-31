import Mathlib
import TauCeti.GroupTheory.Perm.FinFour.Cube
import Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index
import Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Collect

/-!
Solutions of exercises 09 to 16 on distinguishing by an invariant.
-/

namespace Arche.Lessons.Sol.L8.B70

open Equiv Matrix
open scoped MatrixGroups commutatorElement

/-! ### 09: `ℤ²` and `ℤ³` -/

/-- The subgroup `2G`. -/
def twice (G : Type*) [AddCommGroup G] : AddSubgroup G := (nsmulAddMonoidHom 2 : G →+ G).range

lemma mem_twice {G : Type*} [AddCommGroup G] (x : G) : x ∈ twice G ↔ ∃ y : G, 2 • y = x := Iff.rfl

lemma map_twice {G H : Type*} [AddCommGroup G] [AddCommGroup H] (φ : G ≃+ H) :
    (twice G).map (φ : G →+ H) = twice H := by
  ext x
  simp only [AddSubgroup.mem_map, mem_twice]
  constructor
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨φ z, (map_nsmul φ 2 z).symm⟩
  · rintro ⟨z, rfl⟩
    refine ⟨2 • φ.symm z, ⟨_, rfl⟩, ?_⟩
    rw [AddMonoidHom.coe_ofClass, map_nsmul, φ.apply_symm_apply]

lemma card_mod_two (n : ℕ) : Nat.card ((Fin n → ℤ) ⧸ twice (Fin n → ℤ)) = 2 ^ n := by
  let f : (Fin n → ℤ) →+ (Fin n → ZMod 2) :=
    AddMonoidHom.mk' (fun v i => (v i : ZMod 2)) (fun a b => by ext; simp)
  have hf : Function.Surjective f := fun w =>
    ⟨fun i => ((w i).val : ℤ), by ext i; simp [f]⟩
  have hk : f.ker = twice (Fin n → ℤ) := by
    ext v
    rw [AddMonoidHom.mem_ker, mem_twice]
    constructor
    · intro h
      have : ∀ i, (2 : ℤ) ∣ v i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) 2).mp (congrFun h i)
      choose w hw using this
      exact ⟨w, by ext i; simp [hw i]⟩
    · rintro ⟨w, rfl⟩
      ext i
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [f, h2]
  rw [← hk, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- `x.tech.distinguish-by-an-invariant.09.solution` -/
theorem lines_z2_z3 :
    -- both groups are countably infinite, and non-zero elements have infinite order
    (∀ n, n = 2 ∨ n = 3 → Countable (Fin n → ℤ) ∧ Infinite (Fin n → ℤ) ∧
      ∀ x : Fin n → ℤ, x ≠ 0 → ¬ IsOfFinAddOrder x) ∧
    -- lines B and C, for every isomorphism of abelian groups
    (∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (φ : G ≃+ H),
      (twice G).map (φ : G →+ H) = twice H ∧
      ∃ e : G ⧸ twice G ≃ H ⧸ twice H, ∀ g : G, e (QuotientAddGroup.mk g) = QuotientAddGroup.mk (φ g)) ∧
    -- line D
    (∀ n, Nat.card ((Fin n → ℤ) ⧸ twice (Fin n → ℤ)) = 2 ^ n) ∧
    -- line E
    IsEmpty ((Fin 2 → ℤ) ≃+ (Fin 3 → ℤ)) ∧
    -- line F: a proper subgroup of `ℤ³` isomorphic to `ℤ²`, and one isomorphic to `ℤ³`
    (∃ K : AddSubgroup (Fin 3 → ℤ), K ≠ ⊤ ∧ Nonempty ((Fin 2 → ℤ) ≃+ K)) ∧
    (twice (Fin 3 → ℤ) ≠ ⊤ ∧ Nonempty ((Fin 3 → ℤ) ≃+ twice (Fin 3 → ℤ))) := by
  have BC : ∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (φ : G ≃+ H),
      (twice G).map (φ : G →+ H) = twice H ∧
      ∃ e : G ⧸ twice G ≃ H ⧸ twice H,
        ∀ g : G, e (QuotientAddGroup.mk g) = QuotientAddGroup.mk (φ g) := by
    intro G H _ _ φ
    refine ⟨map_twice φ, (QuotientAddGroup.congr (twice G) (twice H) φ (map_twice φ)).toEquiv,
      fun g => rfl⟩
  refine ⟨?_, BC, card_mod_two, ⟨fun φ => ?_⟩, ?_, ?_⟩
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    refine ⟨inferInstance, inferInstance, fun x hx h => hx ?_⟩
    obtain ⟨k, hk, h0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    funext i
    have := congrFun h0 i
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at this
    exact this.resolve_left (by omega)
  · obtain ⟨e, -⟩ := (BC _ _ φ).2
    have h := Nat.card_congr e
    rw [card_mod_two, card_mod_two] at h
    exact absurd h (by decide)
  · let f : (Fin 2 → ℤ) →+ (Fin 3 → ℤ) :=
      AddMonoidHom.mk' (fun v => ![v 0, v 1, 0]) (fun a b => by
        ext i; fin_cases i <;> simp)
    have hf : Function.Injective f := fun a b h => by
      ext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
    refine ⟨f.range, fun h => ?_, ⟨AddMonoidHom.ofInjective hf⟩⟩
    have : (![0, 0, 1] : Fin 3 → ℤ) ∈ f.range := by rw [h]; trivial
    obtain ⟨v, hv⟩ := this
    have := congrFun hv 2
    simp [f] at this
  · have hinj : Function.Injective (nsmulAddMonoidHom 2 : (Fin 3 → ℤ) →+ (Fin 3 → ℤ)) := by
      intro a b h
      funext i
      have := congrFun h i
      simp only [nsmulAddMonoidHom_apply, Pi.smul_apply, nsmul_eq_mul] at this
      omega
    refine ⟨fun h => ?_, ⟨AddMonoidHom.ofInjective hinj⟩⟩
    have : (fun _ => 1 : Fin 3 → ℤ) ∈ twice (Fin 3 → ℤ) := by rw [h]; trivial
    obtain ⟨y, hy⟩ := this
    have := congrFun hy 0
    simp only [nsmulAddMonoidHom_apply, Pi.smul_apply, nsmul_eq_mul] at this
    omega

/-! ### Counting elements by order -/

lemma card_order_two (G : Type*) [Group G] :
    Nat.card {g : G // orderOf g = 2} = Nat.card {g : G // g ^ 2 = 1 ∧ g ≠ 1} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => orderOf_eq_prime_iff)

lemma card_order_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) (n : ℕ) :
    Nat.card {g : G // orderOf g = n} = Nat.card {h : H // orderOf h = n} :=
  Nat.card_congr (e.toEquiv.subtypeEquiv fun g => by
    change _ ↔ orderOf (e g) = n
    rw [MulEquiv.orderOf_eq])

/-! ### 10: the rotations of the cube -/

open TauCeti in
/-- A real rotation carrying corners of the cube to corners is an element of the group used. -/
lemma real_rotation_mem (M : Matrix (Fin 3) (Fin 3) ℝ) (ho : Mᵀ * M = 1) (hd : M.det = 1)
    (hc : ∀ v : Fin 3 → ℤˣ, ∃ w : Fin 3 → ℤˣ,
      M *ᵥ (fun i => ((v i : ℤ) : ℝ)) = fun i => ((w i : ℤ) : ℝ)) :
    ∃ A : cubeRotationGroup, (A.val.val).map (Int.cast : ℤ → ℝ) = M := by
  have sign : ∀ u : ℤˣ, ((u : ℤ) : ℝ) = 1 ∨ ((u : ℤ) : ℝ) = -1 := fun u => by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  have ent : ∀ i j, ∃ z : ℤ, (z = 0 ∨ z = 1 ∨ z = -1) ∧ M i j = (z : ℝ) := by
    intro i j
    obtain ⟨w, hw⟩ := hc 1
    obtain ⟨w', hw'⟩ := hc (Function.update 1 j (-1))
    have key : (fun k => (((1 : Fin 3 → ℤˣ) k : ℤ) : ℝ))
        - (fun k => (((Function.update (1 : Fin 3 → ℤˣ) j (-1)) k : ℤ) : ℝ))
        = Pi.single j 2 := by
      funext k
      by_cases h : k = j
      · subst h; simp; norm_num
      · simp [h]
    have h2 := congrArg (fun x => (M *ᵥ x) i) key
    simp only [mulVec_sub, hw, hw', Pi.sub_apply, mulVec_single, Pi.smul_apply,
      col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] at h2
    rcases sign (w i) with a | a <;> rcases sign (w' i) with b | b <;> rw [a, b] at h2
    · exact ⟨0, Or.inl rfl, by push_cast; linarith⟩
    · exact ⟨1, Or.inr (Or.inl rfl), by push_cast; linarith⟩
    · exact ⟨-1, Or.inr (Or.inr rfl), by push_cast; linarith⟩
    · exact ⟨0, Or.inl rfl, by push_cast; linarith⟩
  choose N hN hM using ent
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of N
  have hB : B.map (Int.cast : ℤ → ℝ) = M := by
    ext i j; exact (hM i j).symm
  have inj : Function.Injective (fun B : Matrix (Fin 3) (Fin 3) ℤ => B.map (Int.cast : ℤ → ℝ)) :=
    fun a b h => by
      ext i j
      exact Int.cast_injective (α := ℝ) (congrFun (congrFun h i) j)
  have hoB : Bᵀ * B = 1 := by
    apply inj
    change (Bᵀ * B).map (Int.castRingHom ℝ) = (1 : Matrix (Fin 3) (Fin 3) ℤ).map (Int.castRingHom ℝ)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_map]
    change (B.map (Int.cast : ℤ → ℝ))ᵀ * B.map (Int.cast : ℤ → ℝ) = 1
    rw [hB, ho]
  have hdB : B.det = 1 := by
    have h := RingHom.map_det (Int.castRingHom ℝ) B
    have e : (Int.castRingHom ℝ).mapMatrix B = M := hB
    rw [e, hd] at h
    exact Int.cast_injective (α := ℝ) (h.trans Int.cast_one.symm)
  have gram : ∀ j k, N 0 j * N 0 k + N 1 j * N 1 k + N 2 j * N 2 k = if j = k then 1 else 0 := by
    intro j k
    have := congrFun (congrFun hoB j) k
    simpa [Matrix.mul_apply, Fin.sum_univ_three, B, Matrix.one_apply] using this
  have col : ∀ j, ∃ i, (N i j = 1 ∨ N i j = -1) ∧ ∀ i', i' ≠ i → N i' j = 0 := by
    intro j
    have h := gram j j
    rw [ite_eq_left rfl] at h
    rcases hN 0 j with a | a | a <;> rcases hN 1 j with b | b | b <;>
      rcases hN 2 j with c | c | c <;> rw [a, b, c] at h <;> norm_num at h
    all_goals first
      | exact ⟨0, by omega, fun i' hi => by fin_cases i' <;> first | exact absurd rfl hi | assumption⟩
      | exact ⟨1, by omega, fun i' hi => by fin_cases i' <;> first | exact absurd rfl hi | assumption⟩
      | exact ⟨2, by omega, fun i' hi => by fin_cases i' <;> first | exact absurd rfl hi | assumption⟩
  choose s hs h0 using col
  have sinj : Function.Injective s := by
    intro j k hjk
    by_contra hne
    have h := gram j k
    rw [ite_eq_right hne] at h
    have e : ∑ i, N i j * N i k = N (s j) j * N (s j) k := by
      refine Finset.sum_eq_single (s j) (fun i _ hi => ?_) (by simp)
      rw [h0 j i hi, zero_mul]
    rw [Fin.sum_univ_three] at e
    rw [e] at h
    have hk := hs k
    rw [← hjk] at hk
    rcases hs j with a | a <;> rcases hk with b | b <;> rw [a, b] at h <;> norm_num at h
  let σ : Perm (Fin 3) := Equiv.ofBijective s (Finite.injective_iff_bijective.mp sinj)
  let ε : Fin 3 → ℤˣ := fun j => if N (s j) j = 1 then 1 else -1
  have hε : ∀ j, (ε j : ℤ) = N (s j) j := by
    intro j
    rcases hs j with a | a <;> simp [ε, a]
  refine ⟨⟨⟨B, hdB⟩, mem_cubeRotationGroup_iff.mpr ⟨σ, ε, fun i j => ?_⟩⟩, hB⟩
  change N i j = if s j = i then (ε j : ℤ) else 0
  split_ifs with h
  · rw [hε, h]
  · exact h0 j i (Ne.symm h)

open TauCeti in
/-- `x.tech.distinguish-by-an-invariant.10.solution` -/
theorem cube_rotations_s4 :
    (∀ M : Matrix (Fin 3) (Fin 3) ℝ, Mᵀ * M = 1 → M.det = 1 →
      (∀ v : Fin 3 → ℤˣ, ∃ w : Fin 3 → ℤˣ,
        M *ᵥ (fun i => ((v i : ℤ) : ℝ)) = fun i => ((w i : ℤ) : ℝ)) →
      ∃ A : cubeRotationGroup, (A.val.val).map (Int.cast : ℤ → ℝ) = M) ∧
    Nat.card cubeRotationGroup = 24 ∧
    Function.Injective cubeBodyDiagonalHom ∧ Function.Surjective cubeBodyDiagonalHom ∧
    Nonempty (cubeRotationGroup ≃* Perm (Fin 4)) ∧
    Nat.card {g : cubeRotationGroup // orderOf g = 2} = 9 ∧
    Nat.card {g : cubeRotationGroup // orderOf g = 3} = 8 ∧
    Nat.card {g : cubeRotationGroup // orderOf g = 4} = 6 ∧
    Nat.card {g : Perm (Fin 4) // orderOf g = 2} = 9 ∧
    Nat.card {g : Perm (Fin 4) // orderOf g = 3} = 8 ∧
    Nat.card {g : Perm (Fin 4) // orderOf g = 4} = 6 := by
  have h2 : Nat.card {g : Perm (Fin 4) // orderOf g = 2} = 9 := by
    rw [card_order_two, Nat.card_eq_fintype_card]; decide
  have h3 : Nat.card {g : Perm (Fin 4) // orderOf g = 3} = 8 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g : Perm (Fin 4) =>
      (orderOf_eq_prime_iff (x := g) (p := 3))), Nat.card_eq_fintype_card]
    decide
  have h4 : Nat.card {g : Perm (Fin 4) // orderOf g = 4} = 6 := by
    have key : ∀ g : Perm (Fin 4), orderOf g = 4 ↔ g ^ 4 = 1 ∧ g ^ 2 ≠ 1 := by
      intro g
      constructor
      · intro h
        have h1 := pow_orderOf_eq_one g
        rw [h] at h1
        exact ⟨h1,
          pow_ne_one_of_lt_orderOf (by norm_num) (by omega)⟩
      · rintro ⟨a, b⟩
        exact orderOf_eq_prime_pow (p := 2) (n := 1) b a
    rw [Nat.card_congr (Equiv.subtypeEquivRight key), Nat.card_eq_fintype_card]
    decide
  refine ⟨real_rotation_mem, ?_, cubeBodyDiagonalHom_injective, cubeBodyDiagonalHom_surjective,
    ⟨cubeRotationEquiv⟩, ?_, ?_, ?_, h2, h3, h4⟩
  · rw [Nat.card_congr cubeRotationEquiv.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin]
    decide
  · rw [card_order_congr cubeRotationEquiv, h2]
  · rw [card_order_congr cubeRotationEquiv, h3]
  · rw [card_order_congr cubeRotationEquiv, h4]

/-! ### 11: two subgroups of order 2 in `S₆` -/

/-- `x.tech.distinguish-by-an-invariant.11.solution` -/
theorem iso_not_conjugate :
    let x : Perm (Fin 6) := swap 0 1
    let y : Perm (Fin 6) := swap 0 1 * swap 2 3 * swap 4 5
    let H := Subgroup.zpowers x
    let K := Subgroup.zpowers y
    Nonempty (H ≃* K) ∧ (¬ ∃ g : Perm (Fin 6), K.map (MulAut.conj g).toMonoidHom = H) ∧
    (¬ ∃ g : Perm (Fin 6), H.map (MulAut.conj g).toMonoidHom = K) ∧
    ∀ g : Perm (Fin 6), g * y * g⁻¹ =
      swap (g 0) (g 1) * swap (g 2) (g 3) * swap (g 4) (g 5) := by
  intro x y H K
  have ox : orderOf x = 2 := orderOf_eq_prime (by decide) (by decide)
  have oy : orderOf y = 2 := orderOf_eq_prime (by decide) (by decide)
  have cH : Nat.card H = 2 := by rw [Nat.card_zpowers, ox]
  have cK : Nat.card K = 2 := by rw [Nat.card_zpowers, oy]
  have sx : x.supportFinset.card = 2 := by decide
  have sy : y.supportFinset.card = 6 := by decide
  have two : ∀ z : Perm (Fin 6), orderOf z = 2 → ∀ w ∈ Subgroup.zpowers z, w = 1 ∨ w = z := by
    intro z hz w hw
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
    rw [← zpow_mod_orderOf, hz]
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> simp [h]
  have nc : ∀ g : Perm (Fin 6), g * y * g⁻¹ ≠ x := by
    intro g h
    have := congrArg (fun p : Perm (Fin 6) => p.supportFinset.card) h
    simp only [Equiv.Perm.card_supportFinset_conj] at this
    omega
  refine ⟨⟨mulEquivOfPrimeCardEq (p := 2) cH cK⟩, ?_, ?_, ?_⟩
  · rintro ⟨g, h⟩
    have : g * y * g⁻¹ ∈ H := by
      rw [← h]; exact ⟨y, Subgroup.mem_zpowers y, rfl⟩
    rcases two x ox _ this with a | a
    · rw [conj_eq_one_iff] at a
      rw [a, orderOf_one] at oy
      omega
    · exact nc g a
  · rintro ⟨g, h⟩
    have : g * x * g⁻¹ ∈ K := by
      rw [← h]; exact ⟨x, Subgroup.mem_zpowers x, rfl⟩
    rcases two y oy _ this with a | a
    · rw [conj_eq_one_iff] at a
      rw [a, orderOf_one] at ox
      omega
    · apply nc g⁻¹
      rw [← a]; group
  · intro g
    have c : ∀ a b : Fin 6, g * swap a b * g⁻¹ = swap (g a) (g b) := fun a b =>
      (Equiv.swap_apply_apply g a b).symm
    rw [← c, ← c, ← c]
    simp only [y]
    group

/-! ### 12: `Q₈` is no semidirect product `C₄ ⋊ C₂` -/

abbrev C4 := Multiplicative (ZMod 4)
abbrev C2 := Multiplicative (ZMod 2)
abbrev Q8 := QuaternionGroup 2

/-- The action of `C₂` on `C₄` by inversion. -/
def invAct : C2 →* MulAut C4 where
  toFun t := if t = 1 then 1 else MulEquiv.inv C4
  map_one' := rfl
  map_mul' a b := by
    have key : ∀ t : C2, t = 1 ∨ t = Multiplicative.ofAdd 1 := by decide
    have h1 : (Multiplicative.ofAdd 1 : C2) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 : C2) * Multiplicative.ofAdd 1 = 1 := by decide
    rcases key a with rfl | rfl <;> rcases key b with rfl | rfl
    · simp
    · simp [h1]
    · simp [h1]
    · rw [h2]
      simp only [ite_eq_right h1, ↓reduceIte]
      ext x
      simp

lemma aut_c4 (f : MulAut C4) : f = 1 ∨ f = MulEquiv.inv C4 := by
  have gen : ∀ x : C4, x = Multiplicative.ofAdd 1 ^ (Multiplicative.toAdd x).val := by decide
  have hv : ∀ y : C4, y ^ 2 ≠ 1 →
      y = Multiplicative.ofAdd 1 ∨ y = (Multiplicative.ofAdd 1)⁻¹ := by decide
  have o : orderOf (Multiplicative.ofAdd 1 : C4) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
  have same : ∀ g h : MulAut C4, g (Multiplicative.ofAdd 1) = h (Multiplicative.ofAdd 1) → g = h := by
    intro g h e
    refine MulEquiv.ext fun x => ?_
    rw [gen x, map_pow g, map_pow h, e]
  have o2 : orderOf (f (Multiplicative.ofAdd 1)) = 4 := by rw [MulEquiv.orderOf_eq, o]
  rcases hv (f (Multiplicative.ofAdd 1))
    (pow_ne_one_of_lt_orderOf (by norm_num) (by omega)) with h | h
  · exact Or.inl (same _ _ h)
  · exact Or.inr (same _ _ h)

lemma action_cases (φ : C2 →* MulAut C4) : φ = 1 ∨ φ = invAct := by
  have key : ∀ t : C2, t = 1 ∨ t = Multiplicative.ofAdd 1 := by decide
  have h1 : (Multiplicative.ofAdd 1 : C2) ≠ 1 := by decide
  rcases aut_c4 (φ (Multiplicative.ofAdd 1)) with h | h
  · refine Or.inl (MonoidHom.ext fun t => ?_)
    rcases key t with rfl | rfl <;> simp [h]
  · refine Or.inr (MonoidHom.ext fun t => ?_)
    rcases key t with rfl | rfl
    · simp
    · change φ (Multiplicative.ofAdd 1) =
        (if (Multiplicative.ofAdd 1 : C2) = 1 then (1 : MulAut C4) else MulEquiv.inv C4)
      rw [ite_eq_right h1]; exact h

def toSemi : DihedralGroup 4 → C4 ⋊[invAct] C2
  | .r i => ⟨Multiplicative.ofAdd i, 1⟩
  | .sr i => ⟨Multiplicative.ofAdd (-i), Multiplicative.ofAdd 1⟩

lemma d4_semi : Nonempty (DihedralGroup 4 ≃* C4 ⋊[invAct] C2) := by
  have mul : ∀ a b, toSemi (a * b) = toSemi a * toSemi b := by
    unfold toSemi
    intro a b
    rcases a with i | i <;> rcases b with j | j <;>
      refine SemidirectProduct.ext ?_ ?_ <;> revert i j <;> decide
  have inj : Function.Injective toSemi := by
    intro a b h
    have hl := congrArg SemidirectProduct.left h
    have hr := congrArg SemidirectProduct.right h
    have h1 : (Multiplicative.ofAdd 1 : C2) ≠ 1 := by decide
    rcases a with i | i <;> rcases b with j | j <;> simp only [toSemi] at hl hr
    · exact congrArg _ (Multiplicative.ofAdd.injective hl)
    · exact absurd hr.symm h1
    · exact absurd hr h1
    · exact congrArg _ (neg_injective (Multiplicative.ofAdd.injective hl))
  have sur : Function.Surjective toSemi := by
    rintro ⟨n, k⟩
    have key : ∀ t : C2, t = 1 ∨ t = Multiplicative.ofAdd 1 := by decide
    rcases key k with rfl | rfl
    · exact ⟨.r (Multiplicative.toAdd n), rfl⟩
    · refine ⟨.sr (-(Multiplicative.toAdd n)), ?_⟩
      simp [toSemi]
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' toSemi mul) ⟨inj, sur⟩⟩

lemma q8_involution (x : Q8) : x ^ 2 = 1 → x ≠ 1 → x = .a 2 := by
  revert x; decide

/-- `x.tech.distinguish-by-an-invariant.12.solution` -/
theorem q8_not_semidirect :
    (∀ φ : C2 →* MulAut C4, ¬ Nonempty (Q8 ≃* C4 ⋊[φ] C2)) ∧
    Nat.card (MulAut C4) = 2 ∧ Nonempty (MulAut C4 ≃* (ZMod 4)ˣ) ∧
    (∀ u : (ZMod 4)ˣ, (u : ZMod 4) = 1 ∨ (u : ZMod 4) = 3) ∧
    (∀ φ : C2 →* MulAut C4, φ = 1 ∨ φ = invAct) ∧
    (Nonempty (C4 ⋊[(1 : C2 →* MulAut C4)] C2 ≃* C4 × C2) ∧
      Nat.card {g : C4 × C2 // orderOf g = 2} = 3) ∧
    (Nonempty (C4 ⋊[invAct] C2 ≃* DihedralGroup 4) ∧
      Nat.card {g : C4 ⋊[invAct] C2 // orderOf g = 2} = 5) ∧
    Nat.card {g : Q8 // orderOf g = 2} = 1 ∧
    (∀ N : Subgroup Q8, Nat.card N = 4 → QuaternionGroup.a 2 ∈ N ∧
      (N = Subgroup.zpowers (.a 1) ∨ N = Subgroup.zpowers (.xa 0) ∨
        N = Subgroup.zpowers (.xa 1))) ∧
    (∀ N : Subgroup Q8, Nat.card N = 4 → ¬ ∃ K : Subgroup Q8, N.IsComplement' K) := by
  have no : ∀ φ : C2 →* MulAut C4, ¬ Nonempty (Q8 ≃* C4 ⋊[φ] C2) := by
    rintro φ ⟨e⟩
    have a : ∀ z : C4 ⋊[φ] C2, z ^ 2 = 1 → z ≠ 1 → e.symm z = .a 2 := by
      intro z h1 h2
      refine q8_involution _ (by rw [← map_pow, h1, map_one]) (fun h => h2 ?_)
      exact e.symm.injective (h.trans (map_one e.symm).symm)
    have h1 := a (SemidirectProduct.inr (Multiplicative.ofAdd 1))
      (by rw [← map_pow, show (Multiplicative.ofAdd 1 : C2) ^ 2 = 1 by decide, map_one])
      (fun h => by
        have := congrArg SemidirectProduct.right h
        exact absurd this (show (Multiplicative.ofAdd 1 : C2) ≠ 1 by decide))
    have h2 := a (SemidirectProduct.inl (Multiplicative.ofAdd 2))
      (by rw [← map_pow, show (Multiplicative.ofAdd 2 : C4) ^ 2 = 1 by decide, map_one])
      (fun h => by
        have := congrArg SemidirectProduct.left h
        exact absurd this (show (Multiplicative.ofAdd 2 : C4) ≠ 1 by decide))
    have h := congrArg SemidirectProduct.right (e.symm.injective (h1.trans h2.symm))
    exact absurd h (show (Multiplicative.ofAdd 1 : C2) ≠ 1 by decide)
  have cAut : Nat.card (MulAut C4) = 2 := by
    have ne : (1 : MulAut C4) ≠ MulEquiv.inv C4 := fun h =>
      absurd (DFunLike.congr_fun h (Multiplicative.ofAdd 1)) (by
        change (Multiplicative.ofAdd 1 : C4) ≠ (Multiplicative.ofAdd 1)⁻¹
        decide)
    rw [Nat.card_eq_two_iff]
    refine ⟨1, MulEquiv.inv C4, ne, ?_⟩
    ext f
    simpa using aut_c4 f
  have units : Nonempty (MulAut C4 ≃* (ZMod 4)ˣ) := by
    have c : Nat.card (ZMod 4)ˣ = 2 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
    exact ⟨mulEquivOfPrimeCardEq (p := 2) cAut c⟩
  have prod3 : Nat.card {g : C4 × C2 // orderOf g = 2} = 3 := by
    rw [card_order_two, Nat.card_eq_fintype_card]; decide
  have d5 : Nat.card {g : DihedralGroup 4 // orderOf g = 2} = 5 := by
    rw [card_order_two, Nat.card_eq_fintype_card]; decide
  obtain ⟨d⟩ := d4_semi
  have sub : ∀ N : Subgroup Q8, Nat.card N = 4 → QuaternionGroup.a 2 ∈ N ∧
      (N = Subgroup.zpowers (.a 1) ∨ N = Subgroup.zpowers (.xa 0) ∨
        N = Subgroup.zpowers (.xa 1)) := by
    intro N hN
    have gen : ∀ g : Q8, g ^ 2 ≠ 1 → g ∈ N → N = Subgroup.zpowers g := by
      intro g hg hm
      have h4 : ∀ g : Q8, g ^ 4 = 1 := by decide
      have o : orderOf g = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) hg (h4 g)
      refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hm) ?_).symm
      rw [Nat.card_zpowers, o, hN]
    have ex : ∃ g ∈ N, g ^ 2 ≠ 1 := by
      by_contra h
      push Not at h
      have : ∀ g ∈ N, g = 1 ∨ g = .a 2 := fun g hg => by
        by_cases h1 : g = 1
        · exact Or.inl h1
        · exact Or.inr (q8_involution g (h g hg) h1)
      have le : Nat.card N ≤ Nat.card ({1, .a 2} : Set Q8) :=
        Nat.card_mono (Set.toFinite _) (fun g hg => by simpa using this g hg)
      have two : Nat.card ({1, .a 2} : Set Q8) = 2 := by
        rw [Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
      omega
    obtain ⟨g, hg, hg2⟩ := ex
    have sq : ∀ g : Q8, g ^ 2 ≠ 1 → g ^ 2 = .a 2 := by decide
    have mem : QuaternionGroup.a 2 ∈ N := sq g hg2 ▸ pow_mem hg 2
    refine ⟨mem, ?_⟩
    have cl : ∀ g : Q8, g ^ 2 ≠ 1 → g = .a 1 ∨ g = .a 1 * .a 2 ∨ g = .xa 0 ∨
        g = .xa 0 * .a 2 ∨ g = .xa 1 ∨ g = .xa 1 * .a 2 := by decide
    have back : ∀ x : Q8, x * .a 2 ∈ N → x ∈ N := fun x hx =>
      (Subgroup.mul_mem_cancel_right N mem).mp hx
    rcases cl g hg2 with h | h | h | h | h | h <;> subst h
    · exact Or.inl (gen _ (by decide) hg)
    · exact Or.inl (gen _ (by decide) (back _ hg))
    · exact Or.inr (Or.inl (gen _ (by decide) hg))
    · exact Or.inr (Or.inl (gen _ (by decide) (back _ hg)))
    · exact Or.inr (Or.inr (gen _ (by decide) hg))
    · exact Or.inr (Or.inr (gen _ (by decide) (back _ hg)))
  refine ⟨no, cAut, units, by decide, action_cases, ⟨⟨SemidirectProduct.mulEquivProd⟩, prod3⟩,
    ⟨⟨d.symm⟩, by rw [← card_order_congr d, d5]⟩, ?_, sub, ?_⟩
  · rw [card_order_two, Nat.card_eq_fintype_card]; decide
  · rintro N hN ⟨K, hK⟩
    have c := hK.card_mul_card
    have q : Nat.card Q8 = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    rw [hN, q] at c
    have cK : Nat.card K = 2 := by omega
    obtain ⟨k, hk, hk1⟩ : ∃ k ∈ K, k ≠ 1 := by
      have : K ≠ ⊥ := fun h => by
        rw [h, Subgroup.card_bot] at cK; omega
      exact (Subgroup.ne_bot_iff_exists_ne_one.mp this).elim fun x hx =>
        ⟨x.1, x.2, fun h => hx (Subtype.ext h)⟩
    have k2 : k ^ 2 = 1 := by
      have := pow_card_eq_one' (x := (⟨k, hk⟩ : K))
      rw [cK] at this
      exact congrArg Subtype.val this
    have ka := q8_involution k k2 hk1
    have : k = 1 := Subgroup.disjoint_def.mp hK.disjoint (ka ▸ (sub N hN).1) hk
    exact hk1 this

/-! ### 13: `GL₂(F₃)` and `S₄ × C₂` -/

abbrev M3 := Matrix (Fin 2) (Fin 2) (ZMod 3)
abbrev G3 := GL (Fin 2) (ZMod 3)
abbrev P := Perm (Fin 4) × C2

def d : M3 := !![1, 0; 0, -1]

def Du : G3 := ⟨d, d, by decide, by decide⟩

lemma isUnit_m3 (M : M3) : IsUnit M ↔ M.det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

lemma inv_count : Fintype.card {M : M3 // M * M = 1 ∧ M ≠ 1} = 13 := by decide

lemma cent_count : Fintype.card {M : M3 // M * d = d * M ∧ M.det ≠ 0} = 4 := by decide

lemma cent_diag : ∀ M : M3, M * d = d * M → M 0 1 = 0 ∧ M 1 0 = 0 := by decide

lemma conj_d : ∀ M : M3, M * M = 1 → M ≠ 1 → M ≠ -1 →
    ∃ a b c e : ZMod 3, (!![a, b; c, e] : M3).det ≠ 0 ∧ !![a, b; c, e] * d = M * !![a, b; c, e] := by
  decide

lemma other_count : Fintype.card {M : M3 // M * M = 1 ∧ M ≠ 1 ∧ M ≠ -1} = 12 := by decide

lemma scalar_m3 : ∀ M : M3, M * !![1, 1; 0, 1] = !![1, 1; 0, 1] * M →
    M * !![1, 0; 1, 1] = !![1, 0; 1, 1] * M → M.det ≠ 0 → M = 1 ∨ M = -1 := by decide

lemma centre_gl (z : G3) : z ∈ Subgroup.center G3 ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro h
    let E : G3 := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩
    let F : G3 := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by decide, by decide⟩
    have hE := congrArg Units.val (Subgroup.mem_center_iff.mp h E)
    have hF := congrArg Units.val (Subgroup.mem_center_iff.mp h F)
    rcases scalar_m3 z.val hE.symm hF.symm ((isUnit_m3 _).mp z.isUnit) with a | a
    · exact Or.inl (Units.ext a)
    · exact Or.inr (Units.ext (by simpa using a))
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_center_iff.mpr fun g => by rw [mul_neg_one, neg_one_mul]

lemma centre_p : Subgroup.center P = (MonoidHom.fst (Perm (Fin 4)) C2).ker := by
  have h : Subgroup.center (Perm (Fin 4)) = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).mpr fun z hz => ?_
    have key : ∀ z : Perm (Fin 4), (∀ g, g * z = z * g) → z = 1 := by decide
    exact key z (Subgroup.mem_center_iff.mp hz)
  ext ⟨a, c⟩
  rw [MonoidHom.mem_ker]
  constructor
  · intro hz
    have : a ∈ Subgroup.center (Perm (Fin 4)) :=
      Subgroup.mem_center_iff.mpr fun g =>
        congrArg Prod.fst (Subgroup.mem_center_iff.mp hz (g, 1))
    rwa [h, Subgroup.mem_bot] at this
  · intro ha
    change a = 1 at ha
    subst ha
    refine Subgroup.mem_center_iff.mpr fun g => Prod.ext (by simp) (mul_comm _ _)

/-- The involutions of `GL₂(F₃)` as matrices. -/
def glInv : {g : G3 // g ^ 2 = 1 ∧ g ≠ 1} ≃ {M : M3 // M * M = 1 ∧ M ≠ 1} where
  toFun g := ⟨g.1.val, by
    have := congrArg Units.val g.2.1
    rw [pow_two] at this
    exact this, fun h => g.2.2 (Units.ext h)⟩
  invFun M := ⟨⟨M.1, M.1, M.2.1, M.2.1⟩, by
    refine ⟨Units.ext ?_, fun h => M.2.2 (congrArg Units.val h)⟩
    rw [pow_two]; exact M.2.1⟩
  left_inv g := Subtype.ext (Units.ext rfl)
  right_inv M := rfl

def evenPair : P →* ℤˣ × C2 := Perm.sign.prodMap (MonoidHom.id C2)

lemma comm_p : commutator P = evenPair.ker := by
  apply le_antisymm
  · exact Group.Abelianization.commutator_le_ker evenPair
  · rintro ⟨a, c⟩ h
    rw [MonoidHom.mem_ker] at h
    have h1 : Perm.sign a = 1 := congrArg Prod.fst h
    have h2 : c = 1 := congrArg Prod.snd h
    have key : ∀ s : Perm (Fin 4), Perm.sign s = 1 → ∃ x y, x * y * x⁻¹ * y⁻¹ = s := by decide
    obtain ⟨x, y, e⟩ := key a h1
    have : ((a, c) : P) = ⁅((x, 1) : P), ((y, 1) : P)⁆ := by
      rw [commutatorElement_def, h2]
      exact Prod.ext e.symm (by simp)
    rw [this, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma comm_gl : commutator G3 = (Matrix.GeneralLinearGroup.det : G3 →* (ZMod 3)ˣ).ker := by
  apply le_antisymm
  · exact Group.Abelianization.commutator_le_ker _
  · intro g hg
    let E (c : ZMod 3) : G3 := ⟨!![1, c; 0, 1], !![1, -c; 0, 1], by revert c; decide,
      by revert c; decide⟩
    let F (c : ZMod 3) : G3 := ⟨!![1, 0; c, 1], !![1, 0; -c, 1], by revert c; decide,
      by revert c; decide⟩
    let N : G3 := ⟨d, d, by decide, by decide⟩
    have cE : ∀ c, E c ∈ commutator G3 := fun c => by
      have : E c = ⁅N, E c⁆ := by
        refine Units.ext ?_
        change !![1, c; 0, 1] = d * !![1, c; 0, 1] * d * !![1, -c; 0, 1]
        revert c; decide
      rw [this, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have cF : ∀ c, F c ∈ commutator G3 := fun c => by
      have : F c = ⁅N, F c⁆ := by
        refine Units.ext ?_
        change !![1, 0; c, 1] = d * !![1, 0; c, 1] * d * !![1, 0; -c, 1]
        revert c; decide
      rw [this, commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have key : ∀ M : M3, M.det = 1 → ∃ a b c e : ZMod 3,
        M = !![1, a; 0, 1] * !![1, 0; b, 1] * !![1, c; 0, 1] * !![1, 0; e, 1] := by decide
    have h1 : g.val.det = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hg)
    obtain ⟨a, b, c, e, h⟩ := key g.val h1
    have : g = E a * F b * E c * F e := Units.ext h
    rw [this]
    exact mul_mem (mul_mem (mul_mem (cE a) (cF b)) (cE c)) (cF e)

/-- `x.tech.distinguish-by-an-invariant.13.solution` -/
theorem gl2f3_not_s4_c2 :
    ¬ Nonempty (G3 ≃* P) ∧ Nat.card G3 = 48 ∧ Nat.card P = 48 ∧
    (∀ z : G3, z ∈ Subgroup.center G3 ↔ z = 1 ∨ z = -1) ∧
    (∀ z : P, z ∈ Subgroup.center P ↔ z.1 = 1) ∧
    Nonempty (G3 ⧸ Subgroup.center G3 ≃* Perm (Fin 4)) ∧
    Nonempty (P ⧸ Subgroup.center P ≃* Perm (Fin 4)) ∧
    Nat.card {g : P // orderOf g = 2} = 19 ∧
    Nat.card {g : G3 // orderOf g = 2} = 13 ∧
    (∀ g : G3, g ^ 2 = 1 → g ≠ 1 → g ≠ -1 → IsConj Du g) ∧
    (∀ g : G3, g * Du = Du * g → g.val 0 1 = 0 ∧ g.val 1 0 = 0) ∧
    Nat.card {g : G3 // g * Du = Du * g} = 4 ∧
    Nat.card {g : G3 // IsConj Du g} = 12 ∧
    commutator G3 = (Matrix.GeneralLinearGroup.det : G3 →* (ZMod 3)ˣ).ker ∧
    Nat.card (Group.Abelianization G3) = 2 ∧
    Nonempty (Group.Abelianization P ≃* ℤˣ × C2) ∧ Nat.card (Group.Abelianization P) = 4 := by
  have cG : Nat.card G3 = 48 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two, ZMod.card]
  have cP : Nat.card P = 48 := by
    rw [Nat.card_eq_fintype_card]; decide
  have iP : Nat.card {g : P // orderOf g = 2} = 19 := by
    rw [card_order_two, Nat.card_eq_fintype_card]; decide
  have iG : Nat.card {g : G3 // orderOf g = 2} = 13 := by
    rw [card_order_two, Nat.card_congr glInv, Nat.card_eq_fintype_card, inv_count]
  have conj : ∀ g : G3, g ^ 2 = 1 → g ≠ 1 → g ≠ -1 → IsConj Du g := by
    intro g h2 h1 hm
    have hsq : g.val * g.val = 1 := by
      have := congrArg Units.val h2
      rwa [pow_two] at this
    obtain ⟨a, b, c, f, hQ, e⟩ := conj_d g.val hsq (fun h => h1 (Units.ext h))
      (fun h => hm (Units.ext (by simpa using h)))
    set Q : M3 := !![a, b; c, f]
    obtain ⟨u, hu⟩ := (isUnit_m3 Q).mpr hQ
    refine isConj_iff.mpr ⟨u, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    exact Units.ext (by
      change u.val * d = g.val * u.val
      rw [hu]; exact e)
  have cent : Nat.card {g : G3 // g * Du = Du * g} = 4 := by
    let f : {g : G3 // g * Du = Du * g} → {M : M3 // M * d = d * M ∧ M.det ≠ 0} := fun g =>
      ⟨g.1.val, congrArg Units.val g.2, (isUnit_m3 _).mp g.1.isUnit⟩
    have bij : Function.Bijective f := by
      constructor
      · intro a b h
        have h' : a.1.val = b.1.val := congrArg Subtype.val h
        exact Subtype.ext (Units.ext h')
      · rintro ⟨M, h1, h2⟩
        obtain ⟨u, hu⟩ := (isUnit_m3 M).mpr h2
        refine ⟨⟨u, Units.ext ?_⟩, Subtype.ext hu⟩
        change u.val * d = d * u.val
        rw [hu]; exact h1
    rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, cent_count]
  have cls : Nat.card {g : G3 // IsConj Du g} = 12 := by
    have iff : ∀ g : G3, IsConj Du g ↔ g.val * g.val = 1 ∧ g.val ≠ 1 ∧ g.val ≠ -1 := by
      intro g
      constructor
      · intro h
        obtain ⟨c, rfl⟩ := isConj_iff.mp h
        have sq : Du * Du = 1 := Units.ext (show d * d = 1 by decide)
        have n1 : Du ≠ 1 := fun h => absurd (congrArg Units.val h) (show d ≠ 1 by decide)
        have nm : Du ≠ -1 := fun h => absurd (congrArg Units.val h) (show d ≠ -1 by decide)
        have sq' : (c * Du * c⁻¹) * (c * Du * c⁻¹) = 1 := by
          rw [show (c * Du * c⁻¹) * (c * Du * c⁻¹) = c * (Du * Du) * c⁻¹ by group, sq, mul_one,
            mul_inv_cancel]
        refine ⟨congrArg Units.val sq', fun h => n1 ?_, fun h => nm ?_⟩
        · have : c * Du * c⁻¹ = 1 := Units.ext h
          exact conj_eq_one_iff.mp this
        · have : c * Du * c⁻¹ = -1 := Units.ext (by simpa using h)
          rw [mul_inv_eq_iff_eq_mul, neg_one_mul, ← mul_neg_one] at this
          exact mul_left_cancel this
      · rintro ⟨h2, h1, hm⟩
        refine conj g (Units.ext ?_) (fun h => h1 (congrArg Units.val h))
          (fun h => hm (by rw [h]; simp))
        rw [pow_two]; exact h2
    let f : {g : G3 // IsConj Du g} → {M : M3 // M * M = 1 ∧ M ≠ 1 ∧ M ≠ -1} := fun g =>
      ⟨g.1.val, (iff _).mp g.2⟩
    have bij : Function.Bijective f := by
      constructor
      · intro a b h
        have h' : a.1.val = b.1.val := congrArg Subtype.val h
        exact Subtype.ext (Units.ext h')
      · rintro ⟨M, h⟩
        exact ⟨⟨⟨M, M, h.1, h.1⟩, (iff _).mpr h⟩, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card, other_count]
  have q1 : Nonempty (G3 ⧸ Subgroup.center G3 ≃* Perm (Fin 4)) :=
    Arche.Lessons.Astra.LinearExceptionalIsomorphisms1.Collect.certificate.{0, 0}.2.2.2.2.1.2.2
  have q2 : Nonempty (P ⧸ Subgroup.center P ≃* Perm (Fin 4)) :=
    ⟨(QuotientGroup.quotientMulEquivOfEq centre_p).trans
      (QuotientGroup.quotientKerEquivOfSurjective (MonoidHom.fst (Perm (Fin 4)) C2)
        Prod.fst_surjective)⟩
  have abG : Nat.card (Group.Abelianization G3) = 2 := by
    have sur : Function.Surjective (Matrix.GeneralLinearGroup.det : G3 →* (ZMod 3)ˣ) := by
      intro u
      have : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
      rcases this u with rfl | rfl
      · exact ⟨1, map_one _⟩
      · exact ⟨Du, Units.ext (show d.det = -1 by decide)⟩
    change Nat.card (G3 ⧸ commutator G3) = 2
    rw [Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq comm_gl).trans
      (QuotientGroup.quotientKerEquivOfSurjective _ sur)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    decide
  have sur : Function.Surjective evenPair := by
    rintro ⟨u, c⟩
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨(1, c), by simp [evenPair]⟩
    · exact ⟨(swap 0 1, c), Prod.ext (Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)) rfl⟩
  let abP : Group.Abelianization P ≃* ℤˣ × C2 :=
    (QuotientGroup.quotientMulEquivOfEq comm_p).trans
      (QuotientGroup.quotientKerEquivOfSurjective evenPair sur)
  refine ⟨fun ⟨e⟩ => ?_, cG, cP, centre_gl, fun z => by rw [centre_p]; rfl, q1, q2, iP, iG, conj,
    fun g h => cent_diag g.val (congrArg Units.val h), cent, cls, comm_gl, abG, ⟨abP⟩, ?_⟩
  · have := card_order_congr e 2
    rw [iG, iP] at this
    omega
  · rw [Nat.card_congr abP.toEquiv, Nat.card_eq_fintype_card]; decide

/-! ### 14: subgroups of the free group of rank two -/

abbrev F2 := FreeGroup (Fin 2)

lemma card_homs {G : Type*} [Group G] {α : Type*} [Finite α] (b : FreeGroupBasis α G) :
    Nat.card (G →* C2) = 2 ^ Nat.card α := by
  rw [← Nat.card_congr b.lift, Nat.card_fun, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `x.tech.distinguish-by-an-invariant.14.solution` -/
theorem free_index_two :
    (∀ K : Subgroup F2, K.index = 2 →
      (∃ α : Type, Nonempty (FreeGroupBasis α K) ∧ Nat.card α = 3) ∧
      Nat.card (K →* C2) = 8 ∧ ¬ Nonempty (K ≃* F2)) ∧
    Nat.card (F2 →* C2) = 4 ∧
    (∀ L : Subgroup F2, L = Subgroup.closure ({FreeGroup.of 0 ^ 2, FreeGroup.of 1} : Set F2) →
      L ≠ ⊤ ∧ Nonempty (L ≃* F2) ∧ L.index = 0) := by
  have cF : Nat.card (F2 →* C2) = 4 := by
    rw [card_homs (FreeGroupBasis.ofFreeGroup (Fin 2)), Nat.card_fin]; decide
  refine ⟨fun K hK => ?_, cF, ?_⟩
  · have : K.FiniteIndex := ⟨by omega⟩
    obtain ⟨α, ⟨b⟩, h, -⟩ := Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index.byWords K
    obtain ⟨_, h⟩ := h inferInstance
    rw [hK, Nat.card_fin] at h
    have c : Nat.card α = 3 := by omega
    have cK : Nat.card (K →* C2) = 8 := by rw [card_homs b, c]; decide
    refine ⟨⟨α, ⟨b⟩, c⟩, cK, fun ⟨e⟩ => ?_⟩
    have := Nat.card_congr (e.monoidHomCongrLeftEquiv (N := C2))
    omega
  · intro L hL
    subst hL
    set L := Subgroup.closure ({FreeGroup.of 0 ^ 2, FreeGroup.of 1} : Set F2) with hLdef
    have proper : L ≠ ⊤ := by
      let f : F2 →* C2 := FreeGroup.lift ![Multiplicative.ofAdd 1, 1]
      have le : L ≤ f.ker := by
        refine (Subgroup.closure_le _).mpr ?_
        rintro x (rfl | rfl)
        · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
          simp only [f, FreeGroup.lift_apply_of]
          decide
        · simp [f, MonoidHom.mem_ker]
      intro h
      have : (FreeGroup.of 0 : F2) ∈ f.ker := le (h ▸ trivial)
      rw [MonoidHom.mem_ker] at this
      simp only [f, FreeGroup.lift_apply_of] at this
      exact absurd this (by decide)
    have ha : (FreeGroup.of 0 ^ 2 : F2) ∈ L := Subgroup.subset_closure (Or.inl rfl)
    have hb : (FreeGroup.of 1 : F2) ∈ L := Subgroup.subset_closure (Or.inr rfl)
    let p : F2 →* L := FreeGroup.lift ![⟨_, ha⟩, ⟨_, hb⟩]
    have psur : Function.Surjective p := by
      have : p.range.map L.subtype = L := by
        apply le_antisymm
        · exact Subgroup.map_subtype_le _
        · refine (Subgroup.closure_le _).mpr ?_
          rintro x (rfl | rfl)
          · exact ⟨_, ⟨FreeGroup.of 0, rfl⟩, by simp [p]⟩
          · exact ⟨_, ⟨FreeGroup.of 1, rfl⟩, by simp [p]⟩
      intro x
      have hx : (x : F2) ∈ p.range.map L.subtype := by rw [this]; exact x.2
      obtain ⟨y, ⟨z, rfl⟩, h⟩ := hx
      exact ⟨z, Subtype.ext h⟩
    obtain ⟨α, ⟨b⟩⟩ : ∃ α : Type, Nonempty (FreeGroupBasis α L) :=
      ⟨_, ⟨IsFreeGroup.basis L⟩⟩
    have inj : Function.Injective (fun f : L →* C2 => f.comp p) := fun f g h => by
      refine MonoidHom.ext fun x => ?_
      obtain ⟨y, rfl⟩ := psur x
      exact DFunLike.congr_fun h y
    have fin4 : Finite (F2 →* C2) := Nat.finite_of_card_ne_zero (by omega)
    have finH : Finite (L →* C2) := Finite.of_injective _ inj
    have le4 : Nat.card (L →* C2) ≤ 4 := cF ▸ Nat.card_le_card_of_injective _ inj
    have finf : Finite (α → C2) := Finite.of_equiv _ b.lift.symm
    have fina : Finite α := by
      classical
      refine Finite.of_injective (fun a : α => (Pi.mulSingle a (Multiplicative.ofAdd 1) : α → C2))
        fun x y h => ?_
      by_contra ne
      have := congrFun h x
      dsimp only at this
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne ne] at this
      exact absurd this (by decide)
    have le2 : Nat.card α ≤ 2 := by
      rw [card_homs b] at le4
      exact (Nat.pow_le_pow_iff_right (a := 2) (by norm_num)).mp le4
    have nc : (⟨_, ha⟩ : L) * ⟨_, hb⟩ ≠ ⟨_, hb⟩ * ⟨_, ha⟩ := fun h => by
      have := congrArg (fun x : L => (x : F2)) h
      revert this
      change (FreeGroup.of 0 ^ 2 * FreeGroup.of 1 : F2) = FreeGroup.of 1 * FreeGroup.of 0 ^ 2 → False
      decide
    have two : Nat.card α = 2 := by
      by_contra h
      have : Subsingleton α := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have comm : ∀ x y : FreeGroup α, x * y = y * x := by
        intro x y
        have z : ∀ a₀ : α, ∀ w : FreeGroup α, w ∈ Subgroup.zpowers (FreeGroup.of a₀) := by
          intro a₀ w
          induction w using FreeGroup.induction_on with
          | one => exact one_mem _
          | of u => rw [Subsingleton.elim u a₀]; exact Subgroup.mem_zpowers _
          | inv_of u ih => exact inv_mem ih
          | mul a b ha hb => exact mul_mem ha hb
        rcases isEmpty_or_nonempty α with he | ⟨⟨a₀⟩⟩
        · exact Subsingleton.elim _ _
        · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (z a₀ x)
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (z a₀ y)
          rw [← hm, ← hn, ← _root_.zpow_add, ← _root_.zpow_add, add_comm]
      apply nc
      apply b.repr.injective
      rw [map_mul, map_mul, comm]
    let eα : α ≃ Fin 2 := Finite.equivFinOfCardEq two
    have iso : Nonempty (L ≃* F2) := ⟨b.repr.trans (FreeGroup.freeGroupCongr eα)⟩
    refine ⟨proper, iso, ?_⟩
    by_contra h
    have : L.FiniteIndex := ⟨h⟩
    obtain ⟨β, ⟨b'⟩, hβ, -⟩ := Arche.Lessons.Astra.FreeSchreierIndexFormula1.Index.byWords L
    obtain ⟨_, hβ⟩ := hβ inferInstance
    have cb : Nat.card β = 2 := by
      have h1 := card_homs b'
      rw [card_homs b, two] at h1
      exact (Nat.pow_right_injective (le_refl 2) h1).symm
    rw [cb, Nat.card_fin] at hβ
    have : L.index = 1 := by omega
    exact proper (Subgroup.index_eq_one.mp this)

/-! ### 15: commuting pairs -/

/-- The number of ordered commuting pairs. -/
noncomputable def c (G : Type*) [Mul G] : ℕ := Nat.card {p : G × G // p.1 * p.2 = p.2 * p.1}

lemma c_eq (G : Type*) [Group G] [Finite G] : c G = Nat.card G * Nat.card (ConjClasses G) := by
  rw [mul_comm]
  exact card_comm_eq_card_conjClasses_mul_card G

lemma c_comm (G : Type*) [CommGroup G] : c G = Nat.card G ^ 2 := by
  unfold c
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun p : G × G => mul_comm p.1 p.2), Nat.card_prod, sq]

lemma c_fin (G : Type*) [Mul G] [Fintype G] [DecidableEq G] :
    c G = Fintype.card {p : G × G // p.1 * p.2 = p.2 * p.1} :=
  Nat.card_eq_fintype_card

/-- The number of elements lying in a conjugacy class of size `s`. -/
noncomputable def inClass (G : Type*) [Group G] (s : ℕ) : ℕ :=
  Nat.card {x : G // Nat.card {y : G // IsConj x y} = s}

lemma inClass_fin (G : Type*) [Group G] [Fintype G] [DecidableEq G] (s : ℕ) :
    inClass G s = Fintype.card {x : G // Fintype.card {y : G // IsConj x y} = s} := by
  unfold inClass
  simp only [Nat.card_eq_fintype_card]

lemma sum_centralisers (G : Type*) [Group G] [Fintype G] :
    c G = ∑ x : G, Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  unfold c
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y : G => x * y = y * x),
    Nat.card_sigma]
  refine Finset.sum_congr rfl fun x _ => Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact eq_comm

lemma five_eighths (G : Type*) [Group G] [Finite G] (hG : ∃ a b : G, a * b ≠ b * a) :
    8 * c G ≤ 5 * Nat.card G ^ 2 ∧
    (8 * c G = 5 * Nat.card G ^ 2 ↔ (Subgroup.center G).index = 4) := by
  classical
  have := Fintype.ofFinite G
  set Z := Subgroup.center G with hZ
  set n := Nat.card G with hn
  set z := Nat.card Z with hz
  have npos : 0 < n := Nat.card_pos
  have zpos : 0 < z := Nat.card_pos
  have idx : z * Z.index = n := Z.card_mul_index
  have i4 : 4 ≤ Z.index := by
    by_contra h
    have h0 : Z.index ≠ 0 := Z.index_ne_zero_of_finite
    have cyc : IsCyclic (G ⧸ Z) := by
      have hq : Nat.card (G ⧸ Z) = Z.index := rfl
      have : Z.index = 1 ∨ Z.index = 2 ∨ Z.index = 3 := by omega
      rcases this with h | h | h
      · have : Subsingleton (G ⧸ Z) := (Nat.card_eq_one_iff_unique.mp (hq.trans h)).1
        infer_instance
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact isCyclic_of_prime_card (p := 2) (hq.trans h)
      · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        exact isCyclic_of_prime_card (p := 3) (hq.trans h)
    obtain ⟨a, b, hab⟩ := hG
    have := isMulCommutative_of_isCyclic_quotient_center_self G
    exact hab (mul_comm' a b)
  have z4 : 4 * z ≤ n := by
    rw [← idx, mul_comm 4]; exact Nat.mul_le_mul_left z i4
  set C : G → ℕ := fun x => Nat.card (Subgroup.centralizer ({x} : Set G)) with hC
  have central : ∀ x ∈ Z, C x = n := by
    intro x hx
    have : Subgroup.centralizer ({x} : Set G) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      rw [Subgroup.mem_centralizer_singleton_iff]
      exact (Subgroup.mem_center_iff.mp hx y)
    simp only [hC, this, Subgroup.card_top, ← hn]
  have other : ∀ x ∉ Z, 2 * C x ≤ n := by
    intro x hx
    have ne : Subgroup.centralizer ({x} : Set G) ≠ ⊤ := by
      intro h
      apply hx
      refine Subgroup.mem_center_iff.mpr fun y => ?_
      have : y ∈ Subgroup.centralizer ({x} : Set G) := h ▸ trivial
      exact Subgroup.mem_centralizer_singleton_iff.mp this
    have h1 := (Subgroup.centralizer ({x} : Set G)).card_mul_index
    have h2 : 2 ≤ (Subgroup.centralizer ({x} : Set G)).index := by
      have a := (Subgroup.centralizer ({x} : Set G)).index_ne_zero_of_finite
      have b := mt Subgroup.index_eq_one.mp ne
      omega
    calc 2 * C x = C x * 2 := mul_comm _ _
      _ ≤ C x * (Subgroup.centralizer ({x} : Set G)).index := Nat.mul_le_mul_left _ h2
      _ = n := h1
  have half : Z.index = 4 → ∀ x ∉ Z, 2 * C x = n := by
    intro h4 x hx
    refine le_antisymm (other x hx) ?_
    have le : Z ≤ Subgroup.centralizer ({x} : Set G) := Subgroup.center_le_centralizer _
    have d : z ∣ C x := Subgroup.card_dvd_of_le le
    have lt : z < C x := by
      refine lt_of_le_of_ne (Subgroup.card_le_of_le le) fun e => hx ?_
      have : Z = Subgroup.centralizer ({x} : Set G) :=
        Subgroup.eq_of_le_of_card_ge le (le_of_eq e.symm)
      rw [this, Subgroup.mem_centralizer_singleton_iff]
    obtain ⟨k, hk⟩ := d
    have k2 : 2 ≤ k := by
      rcases k with _ | _ | k
      · omega
      · omega
      · omega
    have := Nat.mul_le_mul_left z k2
    rw [← idx, h4]
    omega
  let S := Finset.univ.filter (fun x : G => x ∈ Z)
  let T := Finset.univ.filter (fun x : G => x ∉ Z)
  have cS : S.card = z := by
    rw [hz, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have cT : S.card + T.card = n := by
    rw [hn, Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  have split : c G = z * n + ∑ x ∈ T, C x := by
    rw [sum_centralisers, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ Z)]
    change ∑ x ∈ S, C x + ∑ x ∈ T, C x = _
    rw [Finset.sum_congr rfl (fun x hx => central x (Finset.mem_filter.mp hx).2),
      Finset.sum_const, smul_eq_mul, cS]
  have bound : ∑ x ∈ T, 2 * C x ≤ T.card * n := by
    rw [← smul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => other x (Finset.mem_filter.mp hx).2
  rw [← Finset.mul_sum] at bound
  have hT : T.card = n - z := by omega
  have zn : z ≤ n := by omega
  have two : 2 * c G ≤ n ^ 2 + z * n := by
    have e : T.card * n + z * n = n ^ 2 := by
      rw [← add_mul, show T.card + z = n by omega, sq]
    omega
  have zz : 4 * (z * n) ≤ n ^ 2 := by
    rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_right n z4
  refine ⟨by omega, ⟨fun h => ?_, fun h4 => ?_⟩⟩
  · have e : 4 * (z * n) = n ^ 2 := by omega
    have : 4 * z = n := by
      rw [sq, ← mul_assoc] at e
      exact Nat.eq_of_mul_eq_mul_right npos e
    rw [← idx, mul_comm 4] at this
    exact (Nat.eq_of_mul_eq_mul_left zpos this).symm
  · have eq : ∑ x ∈ T, 2 * C x = T.card * n := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun x hx => half h4 x (Finset.mem_filter.mp hx).2
    rw [← Finset.mul_sum] at eq
    have zz' : 4 * (z * n) = n ^ 2 := by
      rw [sq, ← mul_assoc]
      congr 1
      rw [← idx, h4, mul_comm]
    have e : T.card * n + z * n = n ^ 2 := by
      rw [← add_mul, show T.card + z = n by omega, sq]
    omega

/-- `x.tech.distinguish-by-an-invariant.15.solution` -/
theorem commuting_pairs :
    -- (a)
    (∀ (G H : Type) [Group G] [Group H] (_ : G ≃* H), c G = c H) ∧
    -- (b), the abelian groups
    (∀ (G : Type) [CommGroup G], c G = Nat.card G ^ 2) ∧
    (c (Multiplicative (ZMod 8)) = 64 ∧ c (Multiplicative (ZMod 4 × ZMod 2)) = 64 ∧
      c (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 64 ∧
      c (Multiplicative (ZMod 12)) = 144 ∧ c (Multiplicative (ZMod 2 × ZMod 6)) = 144) ∧
    -- (b), the others
    (c (DihedralGroup 4) = 40 ∧ c (QuaternionGroup 2) = 40 ∧ c (alternatingGroup (Fin 4)) = 48 ∧
      c (DihedralGroup 6) = 72 ∧ c (QuaternionGroup 3) = 72) ∧
    (Nat.card (ConjClasses (DihedralGroup 4)) = 5 ∧ Nat.card (ConjClasses (QuaternionGroup 2)) = 5 ∧
      Nat.card (ConjClasses (alternatingGroup (Fin 4))) = 4 ∧
      Nat.card (ConjClasses (DihedralGroup 6)) = 6 ∧
      Nat.card (ConjClasses (QuaternionGroup 3)) = 6) ∧
    -- class sizes, as the number of elements in classes of each size
    ((inClass (DihedralGroup 4) 1 = 2 * 1 ∧ inClass (DihedralGroup 4) 2 = 3 * 2) ∧
      (inClass (QuaternionGroup 2) 1 = 2 * 1 ∧ inClass (QuaternionGroup 2) 2 = 3 * 2) ∧
      (inClass (alternatingGroup (Fin 4)) 1 = 1 * 1 ∧ inClass (alternatingGroup (Fin 4)) 3 = 1 * 3 ∧
        inClass (alternatingGroup (Fin 4)) 4 = 2 * 4) ∧
      (inClass (DihedralGroup 6) 1 = 2 * 1 ∧ inClass (DihedralGroup 6) 2 = 2 * 2 ∧
        inClass (DihedralGroup 6) 3 = 2 * 3) ∧
      (inClass (QuaternionGroup 3) 1 = 2 * 1 ∧ inClass (QuaternionGroup 3) 2 = 2 * 2 ∧
        inClass (QuaternionGroup 3) 3 = 2 * 3)) ∧
    -- (c)
    (∀ (G : Type) [Group G] [Finite G], c G = Nat.card G * Nat.card (ConjClasses G)) ∧
    (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H], Nat.card G = Nat.card H →
      (c G = c H ↔ Nat.card (ConjClasses G) = Nat.card (ConjClasses H))) ∧
    -- (d), with the case of equality
    (∀ (G : Type) [Group G] [Finite G], (∃ a b : G, a * b ≠ b * a) →
      8 * c G ≤ 5 * Nat.card G ^ 2 ∧
      (8 * c G = 5 * Nat.card G ^ 2 ↔ (Subgroup.center G).index = 4)) ∧
    ((∃ a b : DihedralGroup 4, a * b ≠ b * a) ∧ (∃ a b : QuaternionGroup 2, a * b ≠ b * a) ∧
      8 * c (DihedralGroup 4) = 5 * Nat.card (DihedralGroup 4) ^ 2 ∧
      8 * c (QuaternionGroup 2) = 5 * Nat.card (QuaternionGroup 2) ^ 2) ∧
    -- homomorphisms from `ℤ²`
    (∀ (G : Type) [Group G], Nat.card (Multiplicative (ℤ × ℤ) →* G) = c G) := by
  have d4 : c (DihedralGroup 4) = 40 := by rw [c_fin]; decide
  have q8 : c (QuaternionGroup 2) = 40 := by rw [c_fin]; decide
  have a4 : c (alternatingGroup (Fin 4)) = 48 := by rw [c_fin]; decide
  have d6 : c (DihedralGroup 6) = 72 := by rw [c_fin]; decide
  have q12 : c (QuaternionGroup 3) = 72 := by rw [c_fin]; decide
  have n4 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have n8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have nA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]; decide
  have n6 : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have n12 : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have ab : ∀ (G : Type) [CommGroup G], c G = Nat.card G ^ 2 := fun G _ => c_comm G
  refine ⟨?_, ab, ?_, ⟨d4, q8, a4, d6, q12⟩, ?_, ?_, fun G _ _ => c_eq G, ?_,
    fun G _ _ h => five_eighths G h, ?_, ?_⟩
  · intro G H _ _ e
    unfold c
    refine Nat.card_congr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv fun p => ?_)
    change _ ↔ e p.1 * e p.2 = e p.2 * e p.1
    rw [← map_mul, ← map_mul, e.injective.eq_iff]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [ab, Nat.card_congr Multiplicative.toAdd] <;>
      simp
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have h := c_eq (DihedralGroup 4); rw [d4, n4] at h; omega
    · have h := c_eq (QuaternionGroup 2); rw [q8, n8] at h; omega
    · have h := c_eq (alternatingGroup (Fin 4)); rw [a4, nA] at h; omega
    · have h := c_eq (DihedralGroup 6); rw [d6, n6] at h; omega
    · have h := c_eq (QuaternionGroup 3); rw [q12, n12] at h; omega
  · simp only [inClass_fin, isConj_iff]
    decide
  · intro G H _ _ _ _ h
    rw [c_eq, c_eq, h]
    have : 0 < Nat.card H := Nat.card_pos
    exact ⟨fun e => Nat.eq_of_mul_eq_mul_left this e, fun e => by rw [e]⟩
  · refine ⟨?_, ?_, by rw [d4, n4]; norm_num, by rw [q8, n8]; norm_num⟩
    · exact ⟨.r 1, .sr 0, by decide⟩
    · exact ⟨.a 1, .xa 0, by decide⟩
  · intro G _
    have key : ∀ x y : G, x * y = y * x →
        ∃ f : Multiplicative (ℤ × ℤ) →* G,
          f (Multiplicative.ofAdd (1, 0)) = x ∧ f (Multiplicative.ofAdd (0, 1)) = y := by
      intro x y h
      have h' : Commute x y := h
      refine ⟨MonoidHom.mk' (fun t : Multiplicative (ℤ × ℤ) => x ^ (Multiplicative.toAdd t).1 *
        y ^ (Multiplicative.toAdd t).2) fun a b => ?_, by simp, by simp⟩
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, _root_.zpow_add]
      exact Commute.mul_mul_mul_comm (h'.zpow_zpow _ _) _ _
    have gen : ∀ t : Multiplicative (ℤ × ℤ),
        t = Multiplicative.ofAdd (1, 0) ^ (Multiplicative.toAdd t).1 *
          Multiplicative.ofAdd (0, 1) ^ (Multiplicative.toAdd t).2 := by
      intro t
      apply Multiplicative.toAdd.injective
      ext <;> simp
    let g : (Multiplicative (ℤ × ℤ) →* G) → {p : G × G // p.1 * p.2 = p.2 * p.1} := fun f =>
      ⟨(f (Multiplicative.ofAdd (1, 0)), f (Multiplicative.ofAdd (0, 1))), by
        change f _ * f _ = f _ * f _
        rw [← map_mul f, ← map_mul f,
          mul_comm (G := Multiplicative (ℤ × ℤ))]⟩
    have bij : Function.Bijective g := by
      constructor
      · intro a b h
        have h1 : a (Multiplicative.ofAdd (1, 0)) = b (Multiplicative.ofAdd (1, 0)) :=
          congrArg (fun p => p.1.1) h
        have h2 : a (Multiplicative.ofAdd (0, 1)) = b (Multiplicative.ofAdd (0, 1)) :=
          congrArg (fun p => p.1.2) h
        refine MonoidHom.ext fun t => ?_
        rw [gen t, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow, h1, h2]
      · rintro ⟨⟨x, y⟩, h⟩
        obtain ⟨f, h1, h2⟩ := key x y h
        exact ⟨f, Subtype.ext (Prod.ext h1 h2)⟩
    exact Nat.card_congr (Equiv.ofBijective g bij)

/-! ### 16: the groups `ℤ[1/m]` -/

/-- The subgroup `ℤ[1/m]` of `ℚ`. -/
def A (m : ℕ) (hm : 0 < m) : AddSubgroup ℚ where
  carrier := {q | ∃ (a : ℤ) (k : ℕ), q = a / (m : ℚ) ^ k}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, k, rfl⟩ ⟨b, l, rfl⟩
    have : (m : ℚ) ≠ 0 := by positivity
    refine ⟨a * (m : ℤ) ^ l + b * (m : ℤ) ^ k, k + l, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  neg_mem' := by
    rintro _ ⟨a, k, rfl⟩
    exact ⟨-a, k, by push_cast; ring⟩

/-- The primes by which every element is divisible. -/
def Pset (G : Type*) [AddCommGroup G] : Set ℕ := {p | p.Prime ∧ ∀ g : G, ∃ h : G, p • h = g}

lemma Pset_iso {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) : Pset G = Pset H := by
  ext p
  refine and_congr_right fun _ => ⟨fun h g => ?_, fun h g => ?_⟩
  · obtain ⟨x, hx⟩ := h (e.symm g)
    exact ⟨e x, by rw [← map_nsmul, hx, e.apply_symm_apply]⟩
  · obtain ⟨x, hx⟩ := h (e g)
    exact ⟨e.symm x, by rw [← map_nsmul, hx, e.symm_apply_apply]⟩

lemma Pset_A (m : ℕ) (hm : 0 < m) : Pset (A m hm) = (m.primeFactors : Set ℕ) := by
  have m0 : (m : ℚ) ≠ 0 := by positivity
  ext p
  simp only [Pset, Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_primeFactors]
  refine ⟨fun ⟨hp, h⟩ => ⟨hp, ?_, hm.ne'⟩, fun ⟨hp, hd, _⟩ => ⟨hp, ?_⟩⟩
  · have one : (1 : ℚ) ∈ A m hm := ⟨1, 0, by simp⟩
    obtain ⟨⟨x, a, k, rfl⟩, hx⟩ := h ⟨1, one⟩
    have hx' := congrArg Subtype.val hx
    simp only [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul] at hx'
    rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ m0)] at hx'
    have : (p : ℤ) * a = (m : ℤ) ^ k := by exact_mod_cast hx'
    have d : (p : ℤ) ∣ (m : ℤ) ^ k := ⟨a, this.symm⟩
    exact hp.dvd_of_dvd_pow (n := k) (by exact_mod_cast d)
  · rintro ⟨q, a, k, rfl⟩
    obtain ⟨t, ht⟩ := hd
    have p0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
    have mem : ((a * t : ℤ) : ℚ) / (m : ℚ) ^ (k + 1) ∈ A m hm := ⟨a * t, k + 1, rfl⟩
    refine ⟨⟨_, mem⟩, Subtype.ext ?_⟩
    simp only [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul]
    have e : (m : ℚ) = p * t := by exact_mod_cast ht
    push_cast
    rw [pow_succ]
    field_simp
    rw [e]; ring

lemma A_le (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (h : m.primeFactors ⊆ n.primeFactors) :
    A m hm ≤ A n hn := by
  have dvd : m ∣ n ^ m := by
    rw [← Nat.factorization_le_iff_dvd hm.ne' (pow_ne_zero _ hn.ne')]
    intro p
    rw [Nat.factorization_pow, _root_.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ m.primeFactors
    · have hn' := Nat.mem_primeFactors.mp (h hp)
      have pos : 0 < n.factorization p := hn'.1.factorization_pos_of_dvd hn.ne' hn'.2.1
      have lt := Nat.factorization_lt p hm.ne'
      exact lt.le.trans (Nat.le_mul_of_pos_right m pos)
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      omega
  obtain ⟨t, ht⟩ := dvd
  rintro _ ⟨a, k, rfl⟩
  refine ⟨a * (t : ℤ) ^ k, m * k, ?_⟩
  have m0 : (m : ℚ) ≠ 0 := by positivity
  have t0 : (t : ℚ) ≠ 0 := by
    have : t ≠ 0 := by
      rintro rfl
      rw [mul_zero] at ht
      exact (pow_ne_zero _ hn.ne') ht
    exact_mod_cast this
  have e : (n : ℚ) ^ m = m * t := by exact_mod_cast ht
  push_cast
  rw [pow_mul, e, mul_pow]
  field_simp

/-- `x.tech.distinguish-by-an-invariant.16.solution` -/
theorem localised_integers :
    (∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n),
      (Nonempty (A m hm ≃+ A n hn) ↔ m.primeFactors = n.primeFactors) ∧
      (m.primeFactors = n.primeFactors → A m hm = A n hn)) ∧
    (∀ (m : ℕ) (hm : 0 < m), Pset (A m hm) = (m.primeFactors : Set ℕ)) ∧
    (∀ (G H : Type) [AddCommGroup G] [AddCommGroup H] (_ : G ≃+ H), Pset G = Pset H) ∧
    (A 1 one_pos = (Int.castAddHom ℚ).range) := by
  have same : ∀ (m n : ℕ) (hm : 0 < m) (hn : 0 < n), m.primeFactors = n.primeFactors →
      A m hm = A n hn := fun m n hm hn h =>
    le_antisymm (A_le m n hm hn h.subset) (A_le n m hn hm h.symm.subset)
  refine ⟨fun m n hm hn => ⟨⟨fun ⟨e⟩ => ?_, fun h => ?_⟩, same m n hm hn⟩, Pset_A,
    fun G H _ _ e => Pset_iso e, ?_⟩
  · have := Pset_iso e
    rw [Pset_A, Pset_A] at this
    exact_mod_cast this
  · exact ⟨AddEquiv.addSubgroupCongr (same m n hm hn h)⟩
  · ext q
    constructor
    · rintro ⟨a, k, rfl⟩
      exact ⟨a, by simp⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, 0, by simp⟩

end Arche.Lessons.Sol.L8.B70
