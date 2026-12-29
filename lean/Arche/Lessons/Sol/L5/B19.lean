import Mathlib

/-! Certificates for worked solutions: representations (exercise 19) and Schur's theorem
on groups whose centre has finite index (exercises 1 to 7). -/

namespace Arche.Lessons.Sol.L5.B19

open Subgroup Matrix
open scoped commutatorElement

/-! ### Exercise 19 -/

/-- `x.grp.extensions.representations-and-maschke.19.solution` -/
theorem rational_group_integral (n : ℕ) (G : Subgroup (GL (Fin n) ℚ)) [Finite G] :
    (∃ B : GL (Fin n) ℚ, ∀ g ∈ G, ∃ C : GL (Fin n) ℤ,
      ((B⁻¹ * g * B : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ)
        = (C : Matrix (Fin n) (Fin n) ℤ).map (Int.cast : ℤ → ℚ)) := by
  let S : Set (Fin n → ℚ) :=
    Set.range fun p : G × Fin n => ((p.1 : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) *ᵥ Pi.single p.2 1
  let L : Submodule ℤ (Fin n → ℚ) := Submodule.span ℤ S
  have hfin : Module.Finite ℤ L := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  have hinv : ∀ g ∈ G, ∀ v ∈ L, (g : Matrix (Fin n) (Fin n) ℚ) *ᵥ v ∈ L := by
    intro g hg v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨h, i⟩, rfl⟩ := hx
      refine Submodule.subset_span ⟨(⟨g, hg⟩ * h, i), ?_⟩
      change ((g * (h : GL (Fin n) ℚ) : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) *ᵥ _ = _
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]
    | zero => simp
    | add x y _ _ hx hy => rw [mulVec_add]; exact add_mem hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact L.smul_mem a hx
  have he : ∀ i, (Pi.single i 1 : Fin n → ℚ) ∈ L := fun i =>
    Submodule.subset_span ⟨(1, i), by
      change ((1 : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) *ᵥ _ = _
      rw [Units.val_one, Matrix.one_mulVec]⟩
  have hfree : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ L
  let v : Module.Free.ChooseBasisIndex ℤ L → (Fin n → ℚ) := fun j => (b j : Fin n → ℚ)
  have hliZ : LinearIndependent ℤ v :=
    b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hli : LinearIndependent ℚ v := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hliZ
  have hrepr : ∀ x : L, (x : Fin n → ℚ) = ∑ j, (b.repr x j : ℚ) • v j := by
    intro x
    conv_lhs => rw [← b.sum_repr x]
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    exact Finset.sum_congr rfl fun j _ => (Int.cast_smul_eq_zsmul ℚ _ _).symm
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    rw [← (Pi.basisFun ℚ (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h := hrepr ⟨_, he i⟩
    change Pi.single i 1 = _ at h
    rw [Pi.basisFun_apply, SetLike.mem_coe, h]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  let bq := Module.Basis.mk hli hsp
  let e : Module.Free.ChooseBasisIndex ℤ L ≃ Fin n := bq.indexEquiv (Pi.basisFun ℚ (Fin n))
  let M : Matrix (Fin n) (Fin n) ℚ := Matrix.of fun i j => v (e.symm j) i
  have hMeq : (Pi.basisFun ℚ (Fin n)).toMatrix (bq.reindex e) = M := by
    ext i j
    simp [Module.Basis.toMatrix_apply, M, bq]
  have hMu : IsUnit M := by
    rw [← hMeq]
    have := (Pi.basisFun ℚ (Fin n)).invertibleToMatrix (bq.reindex e)
    exact isUnit_of_invertible _
  let B : GL (Fin n) ℚ := hMu.unit
  have hB : (B : Matrix (Fin n) (Fin n) ℚ) = M := rfl
  have key : ∀ g ∈ G, ∃ C : Matrix (Fin n) (Fin n) ℤ,
      ((B⁻¹ * g * B : GL (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℚ) = C.map (Int.cast : ℤ → ℚ) := by
    intro g hg
    let w : Fin n → L := fun j => ⟨(g : Matrix (Fin n) (Fin n) ℚ) *ᵥ v (e.symm j),
      hinv g hg _ (b (e.symm j)).2⟩
    let C : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => b.repr (w j) (e.symm i)
    refine ⟨C, ?_⟩
    have h1 : (g : Matrix (Fin n) (Fin n) ℚ) * M = M * C.map (Int.cast : ℤ → ℚ) := by
      ext i j
      have h2 := congrFun (hrepr (w j)) i
      rw [← e.symm.sum_comp] at h2
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      have h3 : ((g : Matrix (Fin n) (Fin n) ℚ) * M) i j = (w j : Fin n → ℚ) i := by
        simp [w, M, Matrix.mul_apply, mulVec, dotProduct]
      rw [h3, h2, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [M, C, mul_comm]
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, hB, h1, ← hB, ← Matrix.mul_assoc,
      Units.inv_mul, Matrix.one_mul]
  refine ⟨B, fun g hg => ?_⟩
  obtain ⟨C, hC⟩ := key g hg
  obtain ⟨D, hD⟩ := key g⁻¹ (inv_mem hg)
  have hinj : Function.Injective (fun X : Matrix (Fin n) (Fin n) ℤ => X.map (Int.castRingHom ℚ)) :=
    Matrix.map_injective Int.cast_injective
  have hCD : C * D = 1 := by
    apply hinj
    change (C * D).map (Int.castRingHom ℚ) = (1 : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℚ)
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    change C.map (Int.cast : ℤ → ℚ) * D.map (Int.cast : ℤ → ℚ) = 1
    rw [← hC, ← hD, ← Units.val_mul]
    rw [show (B⁻¹ * g * B) * (B⁻¹ * g⁻¹ * B) = 1 by group, Units.val_one]
  exact ⟨⟨C, D, hCD, mul_eq_one_comm.mp hCD⟩, hC⟩

/-- The small case in `x.grp.extensions.representations-and-maschke.19.solution`. -/
theorem rational_small_case :
    let A : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1/2; 2, 0]
    let B : Matrix (Fin 2) (Fin 2) ℚ := !![1/2, 0; 0, 1]
    A * A = 1 ∧ IsUnit B.det ∧ B⁻¹ * A * B = !![0, 1; 1, 0] := by
  intro A B
  have hB : B⁻¹ = !![2, 0; 0, 1] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · simp [B, Matrix.det_fin_two]
  · rw [hB]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]

/-! ### Exercise 1: `ℤ × Q₈` and `ℤ × A₄` -/

section Product

variable {A K : Type*} [CommGroup A] [Group K]

theorem center_prod_comm : center (A × K) = (⊤ : Subgroup A).prod (center K) := by
  ext ⟨a, k⟩
  simp only [mem_center_iff, mem_prod, mem_top, true_and, Prod.forall, Prod.mk_mul_mk,
    Prod.mk.injEq]
  exact ⟨fun h x => (h 1 x).2, fun h x y => ⟨mul_comm _ _, h y⟩⟩

theorem index_center_prod : (center (A × K)).index = (center K).index := by
  rw [center_prod_comm, index_prod, index_top, one_mul]

theorem commutatorSet_prod :
    commutatorSet (A × K) = {x | x.1 = 1 ∧ x.2 ∈ commutatorSet K} := by
  ext ⟨a, k⟩
  simp only [mem_commutatorSet_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, h, e⟩
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [commutatorElement_def, Prod.fst_mul, Prod.fst_inv, Prod.snd_mul,
      Prod.snd_inv] at e1 e2
    refine ⟨?_, g.2, h.2, e2⟩
    rw [← e1]; simp [mul_comm g.1 h.1]
  · rintro ⟨rfl, g, h, e⟩
    exact ⟨(1, g), (1, h), Prod.ext (by simp [commutatorElement_def]) e⟩

theorem commutator_prod (S : Subgroup K) (hS : (S : Set K) = commutatorSet K) :
    _root_.commutator (A × K) = (⊥ : Subgroup A).prod S := by
  have h : commutatorSet (A × K) = ((⊥ : Subgroup A).prod S : Set (A × K)) := by
    rw [commutatorSet_prod, ← hS]
    ext ⟨a, k⟩
    simp [Subgroup.mem_prod]
  rw [_root_.commutator_eq_closure, h, closure_eq]

end Product

theorem exponent_eq_two {G : Type*} [Group G] (H : Subgroup G) (h2 : ∀ x ∈ H, x ^ 2 = 1)
    (h1 : ∃ x ∈ H, x ≠ 1) : Monoid.exponent H = 2 := by
  have hd : Monoid.exponent H ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x => Subtype.ext (by simpa using h2 x x.2)
  rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
  · obtain ⟨x, hx, hne⟩ := h1
    have := Monoid.pow_exponent_eq_one (⟨x, hx⟩ : H)
    rw [h, pow_one] at this
    exact absurd (congrArg Subtype.val this) hne
  · exact h

open QuaternionGroup in
/-- `x.grp.extensions.schur-centre-finite-index.01.solution`, part (a). -/
theorem product_int_quaternion :
    let G := Multiplicative ℤ × QuaternionGroup 2
    (center G : Set G) = {x | x.2 = 1 ∨ x.2 = a 2} ∧
    (center G).index = 4 ∧
    commutatorSet G = {x | x.1 = 1 ∧ (x.2 = 1 ∨ x.2 = a 2)} ∧
    Nat.card (commutatorSet G) = 2 ∧
    (_root_.commutator G : Set G) = commutatorSet G ∧
    Monoid.exponent (_root_.commutator G) = 2 ∧
    Nat.card (commutatorSet G) ≤ (center G).index ^ 2 ∧
    Monoid.exponent (_root_.commutator G) ∣ (center G).index := by
  intro G
  have hZ : ∀ k : QuaternionGroup 2, k ∈ center (QuaternionGroup 2) ↔ k = 1 ∨ k = a 2 := by
    intro k; rw [mem_center_iff]; revert k; decide
  have hC : commutatorSet (QuaternionGroup 2) = {k | k = 1 ∨ k = a 2} := by
    ext k; rw [mem_commutatorSet_iff, Set.mem_ofPred_eq]; revert k; decide
  have hsq : ∀ k : QuaternionGroup 2, k = 1 ∨ k = a 2 → k ^ 2 = 1 := by decide
  let S : Subgroup (QuaternionGroup 2) :=
    { carrier := {k | k = 1 ∨ k = a 2}
      one_mem' := Or.inl rfl
      mul_mem' := by
        have : ∀ x y : QuaternionGroup 2, (x = 1 ∨ x = a 2) → (y = 1 ∨ y = a 2) →
          x * y = 1 ∨ x * y = a 2 := by decide
        exact fun {x y} hx hy => this x y hx hy
      inv_mem' := by
        have : ∀ x : QuaternionGroup 2, (x = 1 ∨ x = a 2) → x⁻¹ = 1 ∨ x⁻¹ = a 2 := by decide
        exact fun {x} hx => this x hx }
  have hidx : (center G).index = 4 := by
    rw [index_center_prod]
    have h2 : Nat.card (center (QuaternionGroup 2)) = 2 := by
      have : (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = {1, a 2} := by
        ext k; simpa using hZ k
      change Nat.card (center (QuaternionGroup 2) : Set (QuaternionGroup 2)) = 2
      rw [this, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
    have h8 : Nat.card (QuaternionGroup 2) = 8 := by
      rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    have := (center (QuaternionGroup 2)).card_mul_index
    rw [h2, h8] at this
    omega
  have hcs : commutatorSet G = {x | x.1 = 1 ∧ (x.2 = 1 ∨ x.2 = a 2)} := by
    rw [commutatorSet_prod, hC]; rfl
  have hcard : Nat.card (commutatorSet G) = 2 := by
    have : commutatorSet G = {(1, 1), (1, a 2)} := by
      rw [hcs]; ext ⟨x, k⟩
      change x = 1 ∧ (k = 1 ∨ k = a 2) ↔ (x, k) = (1, 1) ∨ (x, k) = (1, a 2)
      rw [Prod.mk.injEq, Prod.mk.injEq, and_or_left]
    rw [this, Nat.card_coe_set_eq, Set.ncard_pair]
    intro h
    exact absurd (congrArg Prod.snd h) (by decide)
  have hder : _root_.commutator G = (⊥ : Subgroup (Multiplicative ℤ)).prod S :=
    commutator_prod S hC.symm
  have hexp : Monoid.exponent (_root_.commutator G) = 2 := by
    rw [hder]
    apply exponent_eq_two
    · rintro ⟨x, k⟩ ⟨hx, hk⟩
      have hx' : x = 1 := mem_bot.1 hx
      exact Prod.ext (by change x ^ 2 = 1; rw [hx', one_pow]) (hsq k hk)
    · refine ⟨(1, a 2), ⟨one_mem _, Or.inr rfl⟩, fun h => ?_⟩
      exact absurd (congrArg Prod.snd h) (by decide)
  refine ⟨?_, hidx, hcs, hcard, ?_, hexp, ?_, ?_⟩
  · ext ⟨x, k⟩
    change (x, k) ∈ center (Multiplicative ℤ × QuaternionGroup 2) ↔ _
    rw [center_prod_comm]
    simp [Subgroup.mem_prod, hZ]
  · rw [hcs, hder]; ext ⟨x, k⟩
    exact Iff.rfl
  · rw [hcard, hidx]; norm_num
  · rw [hexp, hidx]; norm_num

/-- `x.grp.extensions.schur-centre-finite-index.01.solution`, part (b).
The elements of `V₄` are the elements of `A₄` with square `1`. -/
theorem product_int_alternating :
    let G := Multiplicative ℤ × alternatingGroup (Fin 4)
    (center G : Set G) = {x | x.2 = 1} ∧
    (center G).index = 12 ∧
    commutatorSet G = {x | x.1 = 1 ∧ x.2 * x.2 = 1} ∧
    Nat.card (commutatorSet G) = 4 ∧
    (_root_.commutator G : Set G) = commutatorSet G ∧
    Monoid.exponent (_root_.commutator G) = 2 ∧
    Nat.card (commutatorSet G) ≤ (center G).index ^ 2 ∧
    Monoid.exponent (_root_.commutator G) ∣ (center G).index := by
  intro G
  have hZ : ∀ k : alternatingGroup (Fin 4), (∀ g, g * k = k * g) → k = 1 := by decide
  have hZ' : center (alternatingGroup (Fin 4)) = ⊥ := by
    rw [eq_bot_iff]
    intro k hk
    exact mem_bot.2 (hZ k (mem_center_iff.1 hk))
  have hC : commutatorSet (alternatingGroup (Fin 4)) = {k | k * k = 1} := by
    ext k; rw [mem_commutatorSet_iff, Set.mem_ofPred_eq]; revert k; decide
  let S : Subgroup (alternatingGroup (Fin 4)) :=
    { carrier := {k | k * k = 1}
      one_mem' := mul_one 1
      mul_mem' := by
        have : ∀ x y : alternatingGroup (Fin 4), x * x = 1 → y * y = 1 → (x * y) * (x * y) = 1 := by
          decide
        exact fun {x y} hx hy => this x y hx hy
      inv_mem' := by
        intro x (hx : x * x = 1)
        change x⁻¹ * x⁻¹ = 1
        rw [← _root_.mul_inv_rev, hx, inv_one] }
  have hidx : (center G).index = 12 := by
    rw [index_center_prod, hZ', index_bot, Nat.card_eq_fintype_card]
    decide
  have hcs : commutatorSet G = {x | x.1 = 1 ∧ x.2 * x.2 = 1} := by
    rw [commutatorSet_prod, hC]; rfl
  have hfour : Nat.card {k : alternatingGroup (Fin 4) | k * k = 1} = 4 := by
    change Nat.card {k : alternatingGroup (Fin 4) // k * k = 1} = 4
    rw [Nat.card_eq_fintype_card]
    decide
  have hcard : Nat.card (commutatorSet G) = 4 := by
    have : commutatorSet G = Prod.mk (1 : Multiplicative ℤ) '' {k | k * k = 1} := by
      rw [hcs]; ext ⟨x, k⟩
      change x = 1 ∧ k * k = 1 ↔ ∃ k', k' * k' = 1 ∧ ((1 : Multiplicative ℤ), k') = (x, k)
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨k, h, rfl⟩
      · rintro ⟨k', h, e⟩; cases e; exact ⟨rfl, h⟩
    rw [this, Nat.card_image_of_injective (Prod.mk_right_injective _), hfour]
  have hder : _root_.commutator G = (⊥ : Subgroup (Multiplicative ℤ)).prod S :=
    commutator_prod S hC.symm
  have hexp : Monoid.exponent (_root_.commutator G) = 2 := by
    rw [hder]
    apply exponent_eq_two
    · rintro ⟨x, k⟩ ⟨hx, hk⟩
      have hx' : x = 1 := mem_bot.1 hx
      exact Prod.ext (by change x ^ 2 = 1; rw [hx', one_pow]) ((pow_two k).trans hk)
    · have : ∃ k : alternatingGroup (Fin 4), k * k = 1 ∧ k ≠ 1 := by decide
      obtain ⟨k, hk, hne⟩ := this
      exact ⟨(1, k), ⟨one_mem _, hk⟩, fun h => hne (congrArg Prod.snd h)⟩
  refine ⟨?_, hidx, hcs, hcard, ?_, hexp, ?_, ?_⟩
  · ext ⟨x, k⟩
    change (x, k) ∈ center (Multiplicative ℤ × alternatingGroup (Fin 4)) ↔ _
    rw [center_prod_comm, hZ']
    simp [Subgroup.mem_prod]
  · rw [hcs, hder]; ext ⟨x, k⟩
    exact Iff.rfl
  · rw [hcard, hidx]; norm_num
  · rw [hexp, hidx]; norm_num

/-! ### Exercise 2: the Heisenberg group with third coordinate modulo `m` -/

/-- Triples `(a, b, c)` with `a, b` integers and `c` modulo `m`. -/
@[ext]
structure Heis (m : ℕ) where
  a : ℤ
  b : ℤ
  c : ZMod m

instance (m : ℕ) : Group (Heis m) where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + (x.a : ZMod m) * (y.b : ZMod m)⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + (x.a : ZMod m) * (x.b : ZMod m)⟩
  mul_assoc x y z := by
    change (⟨_, _, _⟩ : Heis m) = ⟨_, _, _⟩
    ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change (x.c + y.c + (x.a : ZMod m) * y.b) + z.c + ((x.a + y.a : ℤ) : ZMod m) * z.b
        = x.c + (y.c + z.c + (y.a : ZMod m) * z.b) + (x.a : ZMod m) * ((y.b + z.b : ℤ) : ZMod m)
      push_cast; ring
  one_mul x := by
    change (⟨0 + x.a, 0 + x.b, 0 + x.c + ((0 : ℤ) : ZMod m) * x.b⟩ : Heis m) = x
    ext <;> simp
  mul_one x := by
    change (⟨x.a + 0, x.b + 0, x.c + 0 + (x.a : ZMod m) * ((0 : ℤ) : ZMod m)⟩ : Heis m) = x
    ext <;> simp
  inv_mul_cancel x := by
    change (⟨-x.a + x.a, -x.b + x.b,
      (-x.c + (x.a : ZMod m) * x.b) + x.c + ((-x.a : ℤ) : ZMod m) * x.b⟩ : Heis m) = ⟨0, 0, 0⟩
    ext
    · simp
    · simp
    · push_cast; ring

namespace Heis
variable {m : ℕ}

theorem mul_def (x y : Heis m) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + (x.a : ZMod m) * (y.b : ZMod m)⟩ := rfl

theorem comm_eq (x y : Heis m) :
    ⁅x, y⁆ = ⟨0, 0, (x.a : ZMod m) * y.b - (y.a : ZMod m) * x.b⟩ := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  simp only [mul_def]
  ext
  · simp [add_comm]
  · simp [add_comm]
  · push_cast; ring

theorem mem_center_heis (x : Heis m) :
    x ∈ center (Heis m) ↔ (x.a : ZMod m) = 0 ∧ (x.b : ZMod m) = 0 := by
  rw [mem_center_iff]
  constructor
  · intro h
    have h1 := congrArg Heis.c (h ⟨0, 1, 0⟩)
    have h2 := congrArg Heis.c (h ⟨1, 0, 0⟩)
    simp only [mul_def] at h1 h2
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ g
    simp only [mul_def]
    ext
    · exact add_comm _ _
    · exact add_comm _ _
    · simp only [h1, h2, mul_zero, zero_mul, add_zero]
      exact add_comm _ _

def proj (m : ℕ) : Heis m →* Multiplicative (ZMod m × ZMod m) where
  toFun x := Multiplicative.ofAdd ((x.a : ZMod m), (x.b : ZMod m))
  map_one' := by
    change Multiplicative.ofAdd (((0 : ℤ) : ZMod m), ((0 : ℤ) : ZMod m)) = 1
    rw [Int.cast_zero]; rfl
  map_mul' x y := by
    rw [← ofAdd_add]
    simp [mul_def]

def zed (m : ℕ) : Heis m := ⟨0, 0, 1⟩

theorem zed_pow (k : ℕ) : zed m ^ k = ⟨0, 0, (k : ZMod m)⟩ := by
  induction k with
  | zero => rw [pow_zero, Nat.cast_zero]; rfl
  | succ k ih =>
    rw [pow_succ, ih, mul_def]
    ext <;> simp [zed]

end Heis

open Heis in
/-- `x.grp.extensions.schur-centre-finite-index.02.solution` -/
theorem heisenberg_mod (m : ℕ) (hm : 2 ≤ m) :
    (∀ x : Heis m, x ∈ center (Heis m) ↔ (m : ℤ) ∣ x.a ∧ (m : ℤ) ∣ x.b) ∧
    (center (Heis m)).index = m ^ 2 ∧
    commutatorSet (Heis m) = Set.range (fun d : ZMod m => (⟨0, 0, d⟩ : Heis m)) ∧
    Nat.card (commutatorSet (Heis m)) = m ∧
    _root_.commutator (Heis m) = zpowers (zed m) ∧
    Nat.card (_root_.commutator (Heis m)) = m ∧
    IsCyclic (_root_.commutator (Heis m)) ∧
    Monoid.exponent (_root_.commutator (Heis m)) = m ∧
    Monoid.exponent (_root_.commutator (Heis m)) ∣ (center (Heis m)).index := by
  have : NeZero m := ⟨by omega⟩
  have hidx : (center (Heis m)).index = m ^ 2 := by
    have hker : (proj m).ker = center (Heis m) := by
      ext x
      rw [MonoidHom.mem_ker, mem_center_heis]
      change Multiplicative.ofAdd ((x.a : ZMod m), (x.b : ZMod m)) = 1 ↔ _
      rw [ofAdd_eq_one, Prod.mk_eq_zero]
    have hsur : Function.Surjective (proj m) := by
      intro y
      refine ⟨⟨((Multiplicative.toAdd y).1.val : ℤ), ((Multiplicative.toAdd y).2.val : ℤ), 0⟩, ?_⟩
      apply Multiplicative.toAdd.injective
      change ((((Multiplicative.toAdd y).1.val : ℤ) : ZMod m),
        (((Multiplicative.toAdd y).2.val : ℤ) : ZMod m)) = Multiplicative.toAdd y
      simp
    rw [← hker, index_ker, MonoidHom.range_eq_top.2 hsur, Subgroup.card_top,
      Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, pow_two]
  have hcs : commutatorSet (Heis m) = Set.range (fun d : ZMod m => (⟨0, 0, d⟩ : Heis m)) := by
    ext x
    rw [mem_commutatorSet_iff]
    constructor
    · rintro ⟨g, h, rfl⟩
      exact ⟨_, (comm_eq g h).symm⟩
    · rintro ⟨d, rfl⟩
      refine ⟨⟨(d.val : ℤ), 0, 0⟩, ⟨0, 1, 0⟩, ?_⟩
      rw [comm_eq]
      ext <;> simp
  have hzp : (zpowers (zed m) : Set (Heis m)) = commutatorSet (Heis m) := by
    rw [hcs]
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      have h1 : zed m ^ m = 1 := by
        rw [zed_pow, ZMod.natCast_self]; rfl
      have h2 : zed m ^ k = zed m ^ (k % (m : ℤ)).toNat := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)),
          zpow_eq_zpow_emod' k h1]
      change zed m ^ k ∈ _
      rw [h2, zed_pow]
      exact ⟨_, rfl⟩
    · rintro ⟨d, rfl⟩
      refine ⟨(d.val : ℤ), ?_⟩
      change zed m ^ (d.val : ℤ) = _
      rw [zpow_natCast, zed_pow, ZMod.natCast_zmod_val]
  have hder : _root_.commutator (Heis m) = zpowers (zed m) := by
    rw [_root_.commutator_eq_closure, ← hzp, closure_eq]
  have hord : orderOf (zed m) = m := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨by rw [zed_pow, ZMod.natCast_self]; rfl, fun k hk hk0 h => ?_⟩
    rw [zed_pow] at h
    have : (k : ZMod m) = 0 := congrArg Heis.c h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact absurd (Nat.le_of_dvd hk0 this) (by omega)
  have hcardder : Nat.card (_root_.commutator (Heis m)) = m := by
    rw [hder, Nat.card_zpowers, hord]
  have hcyc : IsCyclic (_root_.commutator (Heis m)) := by rw [hder]; infer_instance
  have hexp : Monoid.exponent (_root_.commutator (Heis m)) = m := by
    rw [IsCyclic.exponent_eq_card, hcardder]
  refine ⟨?_, hidx, hcs, ?_, hder, hcardder, hcyc, hexp, ?_⟩
  · intro x
    rw [mem_center_heis, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  · rw [hcs, Nat.card_range_of_injective, Nat.card_zmod]
    intro x y h
    exact congrArg Heis.c h
  · rw [hexp, hidx]; exact dvd_pow_self m two_ne_zero

/-! ### Exercises 3 and 6 -/

theorem pow_index_eq_one {G : Type*} [Group G] [(center G).FiniteIndex]
    (g : G) (hg : g ∈ _root_.commutator G) : g ^ (center G).index = 1 := by
  have h := Group.Abelianization.commutator_le_ker (MonoidHom.transferCenterPow G) hg
  rw [MonoidHom.mem_ker] at h
  simpa using congrArg Subtype.val h

/-- `x.grp.extensions.schur-centre-finite-index.03.solution` -/
theorem torsion_free_abelian {G : Type*} [Group G] [(center G).FiniteIndex]
    (h : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) : ∀ a b : G, a * b = b * a := by
  intro a b
  have hc : ⁅a, b⁆ ∈ _root_.commutator G := by
    rw [_root_.commutator_eq_closure]
    exact subset_closure (commutator_mem_commutatorSet a b)
  rw [← commutatorElement_eq_one_iff_mul_comm]
  by_contra hne
  exact h _ hne (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, Nat.pos_of_ne_zero FiniteIndex.index_ne_zero, pow_index_eq_one _ hc⟩)

/-- `x.grp.extensions.schur-centre-finite-index.06.solution` -/
theorem pgroup_quotient {G : Type*} [Group G] (p : ℕ) [Fact p.Prime]
    [Finite (G ⧸ center G)] (h : IsPGroup p (G ⧸ center G)) :
    Finite (_root_.commutator G) ∧ IsPGroup p (_root_.commutator G) := by
  have : (center G).FiniteIndex := finiteIndex_of_finite_quotient
  obtain ⟨k, hk⟩ := h.exists_card_eq
  have hidx : (center G).index = p ^ k := by rw [index_eq_card, hk]
  have : Finite (commutatorSet G) := by
    have hsub : commutatorSet G ⊆ Set.range
        (fun q : (G ⧸ center G) × (G ⧸ center G) => ⁅q.1.out, q.2.out⁆) := by
      rintro x ⟨g, h', rfl⟩
      refine ⟨((g : G ⧸ center G), (h' : G ⧸ center G)), ?_⟩
      obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (center G) g
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul (center G) h'
      change ⁅_, _⁆ = ⁅g, h'⁆
      rw [hz, hw]
      have key : ∀ (x y z : G), z ∈ center G → ⁅x * z, y⁆ = ⁅x, y⁆ := by
        intro x y z hz
        have hzy : z * y * z⁻¹ = y := by
          rw [← mem_center_iff.1 hz y, mul_inv_cancel_right]
        calc ⁅x * z, y⁆ = x * (z * y * z⁻¹) * x⁻¹ * y⁻¹ := by
              simp only [commutatorElement_def]; group
          _ = ⁅x, y⁆ := by rw [hzy, commutatorElement_def]
      rw [key _ _ _ z.2, ← commutatorElement_inv, key _ _ _ w.2, commutatorElement_inv]
    exact (Set.Finite.subset (Set.finite_range _) hsub).to_subtype
  refine ⟨inferInstance, fun g => ⟨k, ?_⟩⟩
  apply Subtype.ext
  simpa [hidx] using pow_index_eq_one (g : G) g.2

/-! ### Exercise 4 -/

/-- `x.grp.extensions.schur-centre-finite-index.04.solution`: the statement is true. -/
theorem index_four {G : Type*} [Group G] (h4 : (center G).index = 4) :
    Nat.card (_root_.commutator G) = 2 := by
  have : (center G).FiniteIndex := ⟨by omega⟩
  have hQ : Nat.card (G ⧸ center G) = 4 := by rw [← index_eq_card, h4]
  have : Finite (G ⧸ center G) := Nat.finite_of_card_ne_zero (by omega)
  have hncomm : ¬ ∀ x y : G, x * y = y * x := by
    intro h
    have : center G = ⊤ := by
      rw [eq_top_iff]; intro x _; exact mem_center_iff.2 fun g => h g x
    rw [this, index_top] at h4
    omega
  have hncyc : ¬ IsCyclic (G ⧸ center G) := by
    intro hc
    have := isMulCommutative_of_isCyclic_quotient_center_self G
    exact hncomm fun x y => this.is_comm.comm x y
  have hsq : ∀ q : G ⧸ center G, q ^ 2 = 1 := by
    intro q
    have hd : orderOf q ∣ 2 ^ 2 := by
      have := orderOf_dvd_natCard q
      rwa [hQ] at this
    obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have : i ≠ 2 := by
      rintro rfl
      exact hncyc (isCyclic_of_orderOf_eq_card q (by rw [he, hQ]; norm_num))
    apply orderOf_dvd_iff_pow_eq_one.1
    rw [he]
    have : i ≤ 1 := by omega
    exact (pow_dvd_pow 2 this).trans (by norm_num)
  have hQcomm : ∀ q r : G ⧸ center G, q * r = r * q := by
    intro q r
    have hi : ∀ s : G ⧸ center G, s⁻¹ = s := fun s =>
      inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hsq s)
    rw [← hi (q * r), _root_.mul_inv_rev, hi, hi]
  have hcent : ∀ x y : G, ⁅x, y⁆ ∈ center G := by
    intro x y
    rw [← QuotientGroup.eq_one_iff]
    have : ((⁅x, y⁆ : G) : G ⧸ center G) = ⁅(x : G ⧸ center G), (y : G ⧸ center G)⁆ := rfl
    rw [this, commutatorElement_eq_one_iff_mul_comm]
    exact hQcomm _ _
  have hsqc : ∀ x : G, x * x ∈ center G := by
    intro x
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ← pow_two]
    exact hsq _
  have hml : ∀ x y w : G, ⁅x * y, w⁆ = ⁅x, w⁆ * ⁅y, w⁆ := by
    intro x y w
    have h1 : ⁅x * y, w⁆ = x * ⁅y, w⁆ * x⁻¹ * ⁅x, w⁆ := by
      simp only [commutatorElement_def]; group
    rw [h1, mem_center_iff.1 (hcent y w) x, mul_inv_cancel_right,
      mem_center_iff.1 (hcent x w) ⁅y, w⁆]
  have hmr : ∀ x y w : G, ⁅w, x * y⁆ = ⁅w, x⁆ * ⁅w, y⁆ := by
    intro x y w
    rw [← commutatorElement_inv (x * y) w, hml, _root_.mul_inv_rev, commutatorElement_inv,
      commutatorElement_inv, mem_center_iff.1 (hcent w x) ⁅w, y⁆]
  push Not at hncomm
  obtain ⟨a, b, hab⟩ := hncomm
  set c := ⁅a, b⁆ with hc
  have hc1 : c ≠ 1 := fun h => hab (commutatorElement_eq_one_iff_mul_comm.1 h)
  have hc2 : c * c = 1 := by
    rw [hc, ← hml, commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.1 (hsqc a) b).symm
  have haZ : a ∉ center G := fun h => hab (mem_center_iff.1 h b).symm
  have hbZ : b ∉ center G := fun h => hab (mem_center_iff.1 h a)
  have habZ : a * b ∉ center G := by
    intro h
    have := mem_center_iff.1 h a
    rw [mul_assoc] at this
    exact hab (mul_left_cancel this)
  have hinvq : ∀ s : G ⧸ center G, s⁻¹ = s := fun s =>
    inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact hsq s)
  have hcover : ∀ x : G, ∃ r ∈ ({1, a, b, a * b} : Set G), ∃ z ∈ center G, x = r * z := by
    intro x
    have hA : (a : G ⧸ center G) ≠ 1 := by rwa [Ne, QuotientGroup.eq_one_iff]
    have hB : (b : G ⧸ center G) ≠ 1 := by rwa [Ne, QuotientGroup.eq_one_iff]
    have hAB : (a : G ⧸ center G) * b ≠ 1 := by
      rwa [Ne, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    have hne : (a : G ⧸ center G) ≠ b := by
      intro h
      apply hAB
      rw [← h, ← pow_two]; exact hsq _
    have huniv : ({1, (a : G ⧸ center G), (b : G ⧸ center G), (a : G ⧸ center G) * b} :
        Set (G ⧸ center G)) = Set.univ := by
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, hQ, Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem,
        Set.ncard_pair]
      · intro h
        exact hA (mul_eq_right.1 h.symm)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hne, fun h => hB (mul_eq_left.1 h.symm)⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hA.symm, hB.symm, hAB.symm⟩
    have hx : (x : G ⧸ center G) ∈ ({1, (a : G ⧸ center G), (b : G ⧸ center G),
        (a : G ⧸ center G) * b} : Set (G ⧸ center G)) := by
      rw [huniv]; trivial
    have fin : ∀ r : G, (x : G ⧸ center G) = r → ∃ z ∈ center G, x = r * z := by
      intro r hr
      exact ⟨r⁻¹ * x, QuotientGroup.eq.1 hr.symm, by group⟩
    rcases hx with h | h | h | h
    · exact ⟨1, Or.inl rfl, fin 1 h⟩
    · exact ⟨a, Or.inr (Or.inl rfl), fin a h⟩
    · exact ⟨b, Or.inr (Or.inr (Or.inl rfl)), fin b h⟩
    · exact ⟨a * b, Or.inr (Or.inr (Or.inr rfl)), fin (a * b) h⟩
  have hz1 : ∀ z ∈ center G, ∀ w : G, ⁅z, w⁆ = 1 := fun z hz w =>
    commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hz w).symm
  have hz2 : ∀ z ∈ center G, ∀ w : G, ⁅w, z⁆ = 1 := fun z hz w =>
    commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 hz w)
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc2
  have hba : ⁅b, a⁆ = c := by rw [← commutatorElement_inv a b, ← hc, hcinv]
  have hmem : ∀ x : G, x = 1 ∨ x = c → x ∈ zpowers c := by
    rintro x (rfl | rfl)
    · exact one_mem _
    · exact mem_zpowers _
  have hclos : ∀ x y : G, ⁅x, y⁆ ∈ zpowers c := by
    intro x y
    obtain ⟨r, hr, z, hz, rfl⟩ := hcover x
    obtain ⟨s, hs, w, hw, rfl⟩ := hcover y
    have e : ⁅r * z, s * w⁆ = ⁅r, s⁆ := by
      rw [hml, hz1 z hz, mul_one, hmr, hz2 w hw, mul_one]
    rw [e]
    have haa : ⁅a, a⁆ = 1 := commutatorElement_self a
    have hbb : ⁅b, b⁆ = 1 := commutatorElement_self b
    have h1l : ∀ w : G, ⁅(1 : G), w⁆ = 1 := commutatorElement_one_left
    have h1r : ∀ w : G, ⁅w, (1 : G)⁆ = 1 := commutatorElement_one_right
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr hs
    rcases hr with rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl <;>
      apply hmem <;>
      simp only [hml, hmr, haa, hbb, h1l, h1r, ← hc, hba, one_mul, mul_one, hc2,
        true_or, or_true]
  have hder : _root_.commutator G = zpowers c := by
    apply le_antisymm
    · rw [_root_.commutator_eq_closure, closure_le]
      rintro _ ⟨x, y, rfl⟩
      exact hclos x y
    · rw [zpowers_le, _root_.commutator_eq_closure]
      exact subset_closure (commutator_mem_commutatorSet a b)
  rw [hder, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [pow_two]; exact hc2) hc1

/-! ### Exercise 5 -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- `x.grp.extensions.schur-centre-finite-index.05.solution`: the statement is false,
witnessed by `SL₂(𝔽₃)`. -/
theorem sl2_three :
    let G := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)
    (center G).index = 12 ∧ Nat.card (_root_.commutator G) = 8 ∧
    Monoid.exponent (_root_.commutator G) = 4 ∧
    ¬ Nat.card (_root_.commutator G) ∣ (center G).index := by
  intro G
  have h24 : Fintype.card G = 24 := by decide
  have hZ : Fintype.card {g : G // ∀ h : G, h * g = g * h} = 2 := by decide
  have hidx : (center G).index = 12 := by
    have h2 : Nat.card (center G) = 2 :=
      (Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_center_iff)).trans
        (Nat.card_eq_fintype_card.trans hZ)
    have h3 := (center G).card_mul_index
    have h4 : Nat.card G = 24 := Nat.card_eq_fintype_card.trans h24
    rw [h2, h4] at h3
    omega
  have hC1 : ∀ g h : G, ⁅g, h⁆ ^ 4 = 1 := by decide
  have hC2 : ∀ x : G, x ^ 4 = 1 → ∃ g h : G, ⁅g, h⁆ = x := by decide
  have hC : ∀ x : G, (∃ g h : G, ⁅g, h⁆ = x) ↔ x ^ 4 = 1 := fun x =>
    ⟨by rintro ⟨g, h, rfl⟩; exact hC1 g h, hC2 x⟩
  have hmul : ∀ x y : G, x ^ 4 = 1 → y ^ 4 = 1 → (x * y) ^ 4 = 1 := by decide
  let S : Subgroup G :=
    { carrier := {x | x ^ 4 = 1}
      one_mem' := one_pow 4
      mul_mem' := fun {x y} hx hy => hmul x y hx hy
      inv_mem' := by
        intro x (hx : x ^ 4 = 1)
        change x⁻¹ ^ 4 = 1
        rw [inv_pow, hx, inv_one] }
  have hder : _root_.commutator G = S := by
    have : commutatorSet G = (S : Set G) := by
      ext x
      rw [mem_commutatorSet_iff]
      exact hC x
    rw [_root_.commutator_eq_closure, this, closure_eq]
  have h8 : Fintype.card {x : G // x ^ 4 = 1} = 8 := by decide
  have hcard : Nat.card (_root_.commutator G) = 8 := by
    rw [hder, ← h8, ← Nat.card_eq_fintype_card]
    rfl
  have hexp : Monoid.exponent (_root_.commutator G) = 4 := by
    rw [hder]
    have hd : Monoid.exponent S ∣ 2 ^ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun x => Subtype.ext (by
        have : (x : G) ^ 4 = 1 := x.2
        simpa using this)
    obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have : ∃ x : G, x ^ 4 = 1 ∧ x ^ 2 ≠ 1 := by decide
    obtain ⟨x, hx4, hx2⟩ := this
    have hi2 : i = 2 := by
      by_contra hne
      have h1 : Monoid.exponent S ∣ 2 := by
        rw [he]; exact (pow_dvd_pow 2 (by omega : i ≤ 1)).trans (by norm_num)
      have := Monoid.exponent_dvd_iff_forall_pow_eq_one.1 h1 (⟨x, hx4⟩ : S)
      exact hx2 (congrArg Subtype.val this)
    rw [he, hi2]; norm_num
  refine ⟨hidx, hcard, hexp, ?_⟩
  rw [hcard, hidx]; norm_num

/-! ### Exercise 7 -/

def swapAut : MulAut (Multiplicative (ℤ × ℤ)) :=
  AddEquiv.toMultiplicative (AddEquiv.prodComm : ℤ × ℤ ≃+ ℤ × ℤ)

theorem swapAut_sq : swapAut ^ 2 = 1 := by
  ext x <;> rfl

def act : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ℤ × ℤ)) where
  toFun e := swapAut ^ (Multiplicative.toAdd e).val
  map_one' := pow_zero _
  map_mul' x y := by
    rw [← pow_add, toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ swapAut_sq]

abbrev W := Multiplicative (ℤ × ℤ) ⋊[act] Multiplicative (ZMod 2)

def u (p q : ℤ) : W := SemidirectProduct.inl (Multiplicative.ofAdd (p, q))
def s : W := SemidirectProduct.inr (Multiplicative.ofAdd 1)

theorem act_s (p q : ℤ) :
    act (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (p, q)) = Multiplicative.ofAdd (q, p) := rfl

theorem s_conj (p q : ℤ) : s * u p q * s⁻¹ = u q p := by
  unfold s u
  rw [← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut, act_s]

theorem comm_s (p q : ℤ) : ⁅s, u p q⁆ = u (q - p) (p - q) := by
  rw [commutatorElement_def, s_conj]
  unfold u
  rw [← map_inv SemidirectProduct.inl, ← map_mul, ← ofAdd_neg, ← ofAdd_add]
  congr 2

theorem w_decomp (x : W) :
    x = u (Multiplicative.toAdd x.left).1 (Multiplicative.toAdd x.left).2 *
      s ^ (Multiplicative.toAdd x.right).val := by
  unfold u s
  rw [← map_pow]
  have : Multiplicative.ofAdd (1 : ZMod 2) ^ (Multiplicative.toAdd x.right).val = x.right := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
  rw [this]
  simp [SemidirectProduct.inl_left_mul_inr_right]

theorem center_W (x : W) : x ∈ center W ↔ ∃ t : ℤ, x = u t t := by
  constructor
  · intro h
    have h1 := mem_center_iff.1 h s
    have h2 := mem_center_iff.1 h (u 1 0)
    have hx := w_decomp x
    set p := (Multiplicative.toAdd x.left).1
    set q := (Multiplicative.toAdd x.left).2
    have hr : x.right = 1 := by
      have : ∀ e : Multiplicative (ZMod 2), e = 1 ∨ e = Multiplicative.ofAdd 1 := by decide
      rcases this x.right with h0 | h0
      · exact h0
      · exfalso
        rw [h0] at hx
        have hx' : x = u p q * s := by
          rw [hx]
          exact congrArg _ (pow_one s)
        rw [hx'] at h2
        have e : u p q * s * u 1 0 = u p q * u 0 1 * s := by
          rw [mul_assoc (u p q), mul_assoc (u p q), ← s_conj 1 0, inv_mul_cancel_right]
        rw [e, ← mul_assoc] at h2
        have h3 := congrArg SemidirectProduct.left (mul_right_cancel h2)
        simp only [u, ← map_mul, SemidirectProduct.left_inl, ← ofAdd_add] at h3
        have h4 := congrArg Prod.fst (Multiplicative.ofAdd.injective h3)
        simp at h4
    rw [hr] at hx
    have hx' : x = u p q := by
      conv_lhs => rw [hx]
      exact mul_one _
    rw [hx'] at h1
    have h3 : u q p = u p q := by
      rw [← s_conj p q, h1, mul_inv_cancel_right]
    have h4 := congrArg SemidirectProduct.left h3
    simp only [u, SemidirectProduct.left_inl] at h4
    have h5 : q = p := congrArg Prod.fst (Multiplicative.ofAdd.injective h4)
    exact ⟨p, by rw [hx', h5]⟩
  · rintro ⟨t, rfl⟩
    rw [mem_center_iff]
    intro g
    have hu : ∀ a b : ℤ, u a b * u t t = u t t * u a b := by
      intro a b
      unfold u
      have := congrArg (SemidirectProduct.inl : Multiplicative (ℤ × ℤ) →* W)
        (mul_comm (Multiplicative.ofAdd ((a, b) : ℤ × ℤ)) (Multiplicative.ofAdd ((t, t) : ℤ × ℤ)))
      rw [map_mul, map_mul] at this
      exact this
    have hs : Commute s (u t t) := by
      change s * u t t = u t t * s
      conv_rhs => rw [← s_conj t t]
      rw [inv_mul_cancel_right]
    rw [w_decomp g, mul_assoc, (hs.pow_left _).eq, ← mul_assoc, hu, mul_assoc]

def anti (t : ℤ) : W := u t (-t)

theorem commutator_W : (_root_.commutator W : Set W) = Set.range anti := by
  let T : Subgroup W :=
    { carrier := Set.range anti
      one_mem' := ⟨0, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a + b, ?_⟩
        unfold anti u
        rw [← map_mul, ← ofAdd_add]
        congr 2
        ext <;> simp <;> ring
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        refine ⟨-a, ?_⟩
        unfold anti u
        rw [← map_inv, ← ofAdd_neg]
        rfl }
  have hle : _root_.commutator W ≤ T := by
    have hact : ∀ (e : Multiplicative (ZMod 2)) (v : Multiplicative (ℤ × ℤ)),
        ∃ t : ℤ, Multiplicative.toAdd (act e v) = Multiplicative.toAdd v + (t, -t) := by
      intro e v
      have : ∀ e : Multiplicative (ZMod 2), e = 1 ∨ e = Multiplicative.ofAdd 1 := by decide
      rcases this e with rfl | rfl
      · exact ⟨0, by rw [map_one, MulAut.one_apply]; ext <;> simp⟩
      · refine ⟨(Multiplicative.toAdd v).2 - (Multiplicative.toAdd v).1, ?_⟩
        change (Multiplicative.toAdd v).swap = _
        ext <;> simp
    rw [_root_.commutator_eq_closure, closure_le]
    rintro _ ⟨g, h, rfl⟩
    have hr : (⁅g, h⁆).right = 1 := by
      have : SemidirectProduct.rightHom ⁅g, h⁆ = (1 : Multiplicative (ZMod 2)) := by
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]
      exact this
    have hl : ∃ t : ℤ, Multiplicative.toAdd (⁅g, h⁆).left = (t, -t) := by
      obtain ⟨t1, h1⟩ := hact g.right h.left
      obtain ⟨t2, h2⟩ := hact (g.right * h.right * g.right⁻¹) g.left⁻¹
      obtain ⟨t3, h3⟩ := hact (g.right * h.right * g.right⁻¹ * h.right⁻¹) h.left⁻¹
      have e : (⁅g, h⁆).left = g.left * act g.right h.left *
          act (g.right * h.right) (act g.right⁻¹ g.left⁻¹) *
          act (g.right * h.right * g.right⁻¹) (act h.right⁻¹ h.left⁻¹) := rfl
      rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul] at e
      refine ⟨t1 + t2 + t3, ?_⟩
      rw [e, toAdd_mul, toAdd_mul, toAdd_mul, h1, h2, h3, toAdd_inv, toAdd_inv]
      ext <;> simp <;> ring
    obtain ⟨t, ht⟩ := hl
    refine ⟨t, ?_⟩
    refine SemidirectProduct.ext ?_ hr.symm
    change Multiplicative.ofAdd (t, -t) = _
    rw [← ht, ofAdd_toAdd]
  apply Set.Subset.antisymm hle
  rintro _ ⟨t, rfl⟩
  have : ⁅s, u 0 t⁆ = anti t := by
    rw [comm_s]; simp [anti]
  rw [← this, SetLike.mem_coe, _root_.commutator_eq_closure]
  exact subset_closure (commutator_mem_commutatorSet _ _)

/-- `x.grp.extensions.schur-centre-finite-index.07.solution` -/
theorem swap_semidirect :
    Group.FG W ∧
    closure ({s, u 1 0} : Set W) = ⊤ ∧
    (∃ A : Subgroup W, A.index = 2 ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧
    (_root_.commutator W : Set W) = Set.range (fun t : ℤ => u t (-t)) ∧
    Infinite (_root_.commutator W) ∧
    (∀ x : W, x ∈ center W ↔ ∃ t : ℤ, x = u t t) ∧
    Infinite (center W) ∧
    (center W).index = 0 ∧
    IsEmpty (W ≃* DihedralGroup 0) := by
  have hgen : closure ({s, u 1 0} : Set W) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hs : s ∈ closure ({s, u 1 0} : Set W) := subset_closure (Set.mem_insert _ _)
    have h10 : u 1 0 ∈ closure ({s, u 1 0} : Set W) := subset_closure (Set.mem_insert_of_mem _ rfl)
    have h01 : u 0 1 ∈ closure ({s, u 1 0} : Set W) := by
      rw [← s_conj 1 0]; exact mul_mem (mul_mem hs h10) (inv_mem hs)
    have hu : ∀ p q : ℤ, u p q = u 1 0 ^ p * u 0 1 ^ q := by
      intro p q
      have e : Multiplicative.ofAdd ((p, q) : ℤ × ℤ)
          = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) ^ p * Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) ^ q := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_mul, toAdd_zpow, toAdd_zpow]
        ext <;> simp
      unfold u
      rw [e, map_mul, map_zpow, map_zpow]
    have key : u (Multiplicative.toAdd x.left).1 (Multiplicative.toAdd x.left).2 *
        s ^ (Multiplicative.toAdd x.right).val ∈ closure ({s, u 1 0} : Set W) := by
      refine mul_mem ?_ (pow_mem hs _)
      rw [hu (Multiplicative.toAdd x.left).1]
      exact mul_mem (zpow_mem h10 _) (zpow_mem h01 _)
    rwa [← w_decomp x] at key
  have hfg : Group.FG W := by
    rw [Group.fg_iff]
    exact ⟨_, hgen, by simp⟩
  have huinj : Function.Injective (fun t : ℤ => u t t) := by
    intro a b h
    have := Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
    exact congrArg Prod.fst this
  have hainj : Function.Injective anti := by
    intro a b h
    have := Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h)
    exact congrArg Prod.fst this
  have hA : ∃ A : Subgroup W, A.index = 2 ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    refine ⟨(SemidirectProduct.rightHom : W →* Multiplicative (ZMod 2)).ker, ?_, ?_⟩
    · rw [index_ker, MonoidHom.range_eq_top.2 SemidirectProduct.rightHom_surjective,
        Subgroup.card_top, Nat.card_eq_fintype_card]
      rfl
    · intro x hx y hy
      have hx' : x.right = 1 := hx
      have hy' : y.right = 1 := hy
      refine SemidirectProduct.ext ?_ (mul_comm _ _)
      rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hx', hy', map_one,
        MulAut.one_apply, MulAut.one_apply, mul_comm]
  have hinfZ : Infinite (center W) :=
    Infinite.of_injective (fun t : ℤ => (⟨u t t, (center_W _).2 ⟨t, rfl⟩⟩ : center W))
      fun a b h => huinj (congrArg Subtype.val h)
  have hinfC : Infinite (_root_.commutator W) := by
    have hm : ∀ t, anti t ∈ _root_.commutator W := by
      intro t
      rw [← SetLike.mem_coe, commutator_W]; exact ⟨t, rfl⟩
    exact Infinite.of_injective (fun t : ℤ => (⟨anti t, hm t⟩ : _root_.commutator W))
      fun a b h => hainj (congrArg Subtype.val h)
  have hidx : (center W).index = 0 := by
    rw [index_eq_card]
    have : Infinite (W ⧸ center W) := by
      refine Infinite.of_injective (fun t : ℤ => (u t 0 : W ⧸ center W)) fun a b h => ?_
      obtain ⟨t, ht⟩ := (center_W _).1 (QuotientGroup.eq.1 h)
      unfold u at ht
      rw [← map_inv, ← map_mul, ← ofAdd_neg, ← ofAdd_add] at ht
      have := Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective ht)
      have h1 := congrArg Prod.fst this
      have h2 := congrArg Prod.snd this
      simp at h1 h2
      omega
    exact Nat.card_eq_zero_of_infinite
  refine ⟨hfg, hgen, hA, commutator_W, hinfC, center_W, hinfZ, hidx, ⟨fun f => ?_⟩⟩
  have hD : ∀ d : DihedralGroup 0, (∀ g, g * d = d * g) → d = 1 := by
    intro d h
    have h1 := h (DihedralGroup.r 1)
    have h2 := h (DihedralGroup.sr 0)
    cases d with
    | r i =>
      rw [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr] at h2
      injection h2 with h2
      have h3 : (2 : ZMod 0) * i = 0 := by linear_combination h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (by decide : (2 : ZMod 0) ≠ 0)
      · rw [h4]; rfl
    | sr i =>
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h1
      injection h1 with h1
      have h3 : (2 : ZMod 0) = 0 := by linear_combination -h1
      exact absurd h3 (by decide : (2 : ZMod 0) ≠ 0)
  have hc : u 1 1 ∈ center W := (center_W _).2 ⟨1, rfl⟩
  have h1 : f (u 1 1) = 1 := by
    apply hD
    intro g
    have := congrArg f (mem_center_iff.1 hc (f.symm g))
    simpa using this
  have h2 : u 1 1 = u 0 0 := by
    have : u 1 1 = 1 := f.injective (by rw [h1, map_one])
    rw [this]; rfl
  exact absurd (huinj h2) one_ne_zero

end Arche.Lessons.Sol.L5.B19
