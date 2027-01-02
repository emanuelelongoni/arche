import Arche.Lessons.Next.N9Grid.EgHalf

/-! The number of solutions of `Ax = 0` modulo `N`, and the best modulus for `Ax = b`. -/

open Matrix
open Arche.Lessons.ModulesPid.SmithUnique (Form)
open Arche.Lessons.Next.N9Grid.Equivalent (exists_form)
open Arche.Lessons.Next.N9Grid.Certificate
namespace Arche.Lessons.Next.N9Grid.CountModulo
variable {m n : ℕ}

section Reduce
variable (S : Type*) [CommRing S]

/-- An invertible integer matrix stays invertible in every commutative ring. -/
def image {k : ℕ} (P : (Matrix (Fin k) (Fin k) ℤ)ˣ) : (Matrix (Fin k) (Fin k) S)ˣ :=
  Units.map (Int.castRingHom S).mapMatrix.toMonoidHom P

theorem image_form {A : Matrix (Fin m) (Fin n) ℤ} (P : (Matrix (Fin m) (Fin m) ℤ)ˣ)
    (Q : (Matrix (Fin n) (Fin n) ℤ)ˣ) {a : ℕ → ℤ} (h : Form (P.val * A * Q.val) a) :
    ∀ i j, ((image S P).val * A.map (Int.castRingHom S) * (image S Q).val) i j =
      if i.val = j.val then (fun l => (a l : S)) j.val else 0 := by
  intro i j
  have e : (image S P).val * A.map (Int.castRingHom S) * (image S Q).val =
      (P.val * A * Q.val).map (Int.castRingHom S) := by
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  rw [e, map_apply, h.1]
  split_ifs <;> simp
end Reduce

/-- `a y = 0` has `gcd (N, a)` solutions in `ℤ/N`. -/
theorem card_one (N : ℕ) [NeZero N] (a : ℤ) :
    Nat.card {t : ZMod N // (a : ZMod N) * t = 0} = N.gcd a.natAbs := by
  have sign : ∀ t : ZMod N, (a : ZMod N) * t = 0 ↔ ((a.natAbs : ℕ) : ZMod N) * t = 0 := by
    intro t
    rcases Int.natAbs_eq a with e | e
    · nth_rw 1 [e]; simp only [Int.cast_natCast]
    · nth_rw 1 [e]; simp only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_eq_zero]
  rw [Nat.card_congr (Equiv.subtypeEquivRight sign)]
  generalize a.natAbs = b
  let f : ZMod N →+ ZMod N := AddMonoidHom.mulLeft (b : ZMod N)
  have hr : f.range = AddSubgroup.zmultiples (b : ZMod N) := by
    ext t
    rw [AddMonoidHom.mem_range, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨s, rfl⟩
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective s
      exact ⟨k, by simp [f, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp [f, mul_comm]⟩
  have key := AddSubgroup.card_mul_index f.ker
  rw [AddSubgroup.index_ker, hr, Nat.card_zmultiples, ZMod.addOrderOf_coe b (NeZero.ne N),
    Nat.card_zmod] at key
  have pos : 0 < N / N.gcd b := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))
  exact Nat.eq_of_mul_eq_mul_right pos
    (key.trans (Nat.mul_div_cancel' (Nat.gcd_dvd_left N b)).symm)

/-- Step 1. The change `x = Qy` separates the equations; `n - r` unknowns are free. -/
theorem step1 {A : Matrix (Fin m) (Fin n) ℤ} (P : (Matrix (Fin m) (Fin m) ℤ)ˣ)
    (Q : (Matrix (Fin n) (Fin n) ℤ)ˣ) {a : ℕ → ℤ} (h : Form (P.val * A * Q.val) a) {r : ℕ}
    (hr : NonzeroUpTo m n a r) (N : ℕ) (hN : 1 ≤ N) :
    Nat.card {x : Fin n → ZMod N // A.map (Int.castRingHom (ZMod N)) *ᵥ x = 0} =
      N ^ (n - r) * ∏ i ∈ Finset.range r, N.gcd (a i).natAbs := by
  have : NeZero N := ⟨by omega⟩
  let P' := image (ZMod N) P
  let Q' := image (ZMod N) Q
  let A' := A.map (Int.castRingHom (ZMod N))
  have form := image_form (ZMod N) P Q h
  have hrn : r ≤ n := hr.1.trans (min_le_right _ _)
  -- the equations for `y`
  have equations (y : Fin n → ZMod N) : A' *ᵥ (Q'.val *ᵥ y) = 0 ↔
      ∀ j : Fin n, j.val < r → (a j : ZMod N) * y j = 0 := by
    have cancel : A' *ᵥ (Q'.val *ᵥ y) = 0 ↔ (P'.val * A' * Q'.val) *ᵥ y = 0 := by
      constructor
      · intro e
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero]
      · intro e
        have := congrArg (P'⁻¹.val *ᵥ ·) e
        simpa [mulVec_mulVec, ← Matrix.mul_assoc] using this
    rw [cancel]
    constructor
    · intro e j hj
      have hm : j.val < m := by have := hr.1; omega
      have := congrFun e ⟨j, hm⟩
      rwa [diag_mulVec (a := fun l => (a l : ZMod N)) form, dite_eq_left j.isLt] at this
    · intro e
      ext i
      rw [diag_mulVec (a := fun l => (a l : ZMod N)) form]
      split_ifs with hn
      · by_cases hi : i.val < r
        · exact e ⟨i, hn⟩ hi
        · have z : a i = 0 := by
            by_contra ne
            exact hi ((hr.2 i (lt_min i.isLt hn)).mp ne)
          simp [z]
      · rfl
  -- the bijection `x = Qy`
  let change : (Fin n → ZMod N) ≃ (Fin n → ZMod N) :=
    { toFun := fun y => Q'.val *ᵥ y
      invFun := fun x => Q'⁻¹.val *ᵥ x
      left_inv := fun y => by simp [mulVec_mulVec]
      right_inv := fun x => by simp [mulVec_mulVec] }
  have e1 : {y : Fin n → ZMod N // ∀ j : Fin n, j.val < r → (a j : ZMod N) * y j = 0} ≃
      {x : Fin n → ZMod N // A' *ᵥ x = 0} :=
    change.subtypeEquiv fun y => (equations y).symm
  rw [← Nat.card_congr e1, Nat.card_congr (Equiv.subtypePiEquivPi
    (p := fun (j : Fin n) (t : ZMod N) => j.val < r → (a j : ZMod N) * t = 0)), Nat.card_pi]
  have factor (j : Fin n) : Nat.card {t : ZMod N // j.val < r → (a j : ZMod N) * t = 0} =
      (fun l => if l < r then N.gcd (a l).natAbs else N) j.val := by
    by_cases hj : j.val < r
    · simp only [hj, forall_const, ite_true]
      exact card_one N (a j)
    · simp only [hj, false_imp_iff, ite_false]
      rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_zmod]
  rw [Finset.prod_congr rfl fun j _ => factor j,
    Fin.prod_univ_eq_prod_range (fun l => if l < r then N.gcd (a l).natAbs else N) n]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrn
  rw [Finset.prod_range_add, Nat.add_sub_cancel_left, mul_comm]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

/-- Step 2. For the matrix of the example the entries are `1` and `4`, and `r = 2`, `n = 3`. -/
theorem step2 (N : ℕ) (hN : 1 ≤ N) :
    Nat.card {x : Fin 3 → ZMod N // EgHalf.A.map (Int.castRingHom (ZMod N)) *ᵥ x = 0} =
      N * N.gcd 4 := by
  obtain ⟨P, Q, a, h⟩ := exists_form EgHalf.A
  have ha := EgHalf.diagonal_entries P Q a h
  rw [step1 P Q h (EgHalf.nonzero_two ha) N hN]
  simp [Finset.prod_range_succ, ha.1, ha.2]

/-- Step 3, the second claim. For a proper divisor `d` of the last entry take `b = P⁻¹(d e_r)`. -/
theorem step3 {A : Matrix (Fin m) (Fin n) ℤ} (P : (Matrix (Fin m) (Fin m) ℤ)ˣ)
    (Q : (Matrix (Fin n) (Fin n) ℤ)ˣ) {a : ℕ → ℤ} (h : Form (P.val * A * Q.val) a) {r : ℕ}
    (hr : NonzeroUpTo m n a r) (pos : 0 < r) (d : ℤ) (proper : ¬ a (r - 1) ∣ d) :
    ∃ b : Fin m → ℤ,
      (∃ z : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ z = Int.castRingHom ℚ ∘ b) ∧
      (∃ x, ∀ i, d ∣ (A *ᵥ x - b) i) ∧ ¬ ∃ x, A *ᵥ x = b := by
  have hm : r - 1 < m := by have := hr.1; omega
  have hn : r - 1 < n := by have := hr.1; omega
  let c : Fin m → ℤ := fun i => if i.val = r - 1 then d else 0
  have back : P.val *ᵥ (P⁻¹.val *ᵥ c) = c := by simp [mulVec_mulVec]
  refine ⟨P⁻¹.val *ᵥ c, ?_, ⟨Q.val *ᵥ 0, fun i => ?_⟩, fun s => ?_⟩
  · rw [solvable_iff (image ℚ P) (image ℚ Q)]
    refine ⟨fun j => if j.val = r - 1 then (d : ℚ) / a (r - 1) else 0, ?_⟩
    have rhs : (image ℚ P).val *ᵥ (Int.castRingHom ℚ ∘ (P⁻¹.val *ᵥ c)) =
        Int.castRingHom ℚ ∘ c := by
      ext i
      rw [Function.comp_apply, ← congrFun back i]
      exact (RingHom.map_mulVec (Int.castRingHom ℚ) P.val _ i).symm
    rw [rhs]
    ext i
    rw [diag_mulVec (a := fun l => (a l : ℚ)) (image_form ℚ P Q h)]
    have ne : (a (r - 1) : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr ((hr.2 _ (lt_min hm hn)).mpr (by omega))
    by_cases hi : i.val = r - 1
    · simp only [hi, hn, dite_true, ite_true, c, Function.comp_apply]
      rw [mul_div_cancel₀ _ ne]
      rfl
    · simp [hi, c]
  · rw [mulVec_zero, mulVec_zero, zero_sub, Pi.neg_apply, dvd_neg]
    rw [mulVec, dotProduct]
    refine Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ?_ _
    by_cases hk : k.val = r - 1 <;> simp [c, hk]
  · rw [solvable_iff P Q, back, diag_system h hr] at s
    have := s.1 ⟨r - 1, hm⟩ (show r - 1 < r by omega)
    simp only [c, ite_true] at this
    exact proper this

/-- x.mod.grid.count-modulo.solution. Parts (a), (b), (c). The entries `a 0, …, a (r - 1)` are the
nonzero ones of an arbitrary diagonal form of `A`. -/
theorem count_modulo :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (P : (Matrix (Fin m) (Fin m) ℤ)ˣ)
      (Q : (Matrix (Fin n) (Fin n) ℤ)ˣ) (a : ℕ → ℤ) (r : ℕ),
      Form (P.val * A * Q.val) a → NonzeroUpTo m n a r →
      (∀ N : ℕ, 1 ≤ N →
        Nat.card {x : Fin n → ZMod N // A.map (Int.castRingHom (ZMod N)) *ᵥ x = 0} =
          N ^ (n - r) * ∏ i ∈ Finset.range r, N.gcd (a i).natAbs) ∧
      (A ≠ 0 → 0 < r ∧
        (∀ b : Fin m → ℤ,
          (∃ z : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ z = Int.castRingHom ℚ ∘ b) →
          (∃ x, ∀ i, a (r - 1) ∣ (A *ᵥ x - b) i) → ∃ x, A *ᵥ x = b) ∧
        ∀ d : ℤ, d ∣ a (r - 1) → ¬ a (r - 1) ∣ d → ∃ b : Fin m → ℤ,
          (∃ z : Fin n → ℚ, A.map (Int.castRingHom ℚ) *ᵥ z = Int.castRingHom ℚ ∘ b) ∧
          (∃ x, ∀ i, d ∣ (A *ᵥ x - b) i) ∧ ¬ ∃ x, A *ᵥ x = b)) ∧
    (∀ N : ℕ, 1 ≤ N → Nat.card {x : Fin 3 → ZMod N //
      (!![1, 2, 3; 3, 2, 1] : Matrix (Fin 2) (Fin 3) ℤ).map (Int.castRingHom (ZMod N)) *ᵥ x = 0} =
        N * N.gcd 4) ∧
    [1, 2, 3, 4, 5, 6, 7, 8].map (fun N : ℕ => Nat.card {x : Fin 3 → ZMod N //
      (!![1, 2, 3; 3, 2, 1] : Matrix (Fin 2) (Fin 3) ℤ).map (Int.castRingHom (ZMod N)) *ᵥ x = 0}) =
        [1, 4, 3, 16, 5, 12, 7, 32] := by
  refine ⟨fun m n A P Q a r h hr => ⟨step1 P Q h hr, fun hA => ?_⟩, step2, ?_⟩
  · have pos := pos_of_ne_zero hA P Q h hr
    exact ⟨pos, fun b hz hx => ((certificate ℤ ℚ A b).2.2 hA hz P Q a r h hr).2 hx,
      fun d _ proper => step3 P Q h hr pos d proper⟩
  · refine (List.map_congr_left (g := fun N => N * N.gcd 4) fun N hN => step2 N ?_).trans
      (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
    omega

end Arche.Lessons.Next.N9Grid.CountModulo
