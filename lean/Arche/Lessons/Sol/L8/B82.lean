import Mathlib
import Arche.Lessons.GroupProofs.FreePresentations2.TreeTorsion

/-!
Certificates for worked solutions on splitting with a section and on the smallest prime divisor.
-/

namespace Arche.Lessons.Sol.L8.B82

open Equiv
open scoped commutatorElement

/-- x.tech.split-with-a-section.10.solution -/
theorem free_onto_s3 :
    ∃ φ : FreeGroup (Fin 2) →* Perm (Fin 3),
      φ (FreeGroup.of 0) = swap 0 1 ∧ φ (FreeGroup.of 1) = finRotate 3 ∧
      Function.Surjective φ ∧ φ.ker.Normal ∧
      Nonempty (FreeGroup (Fin 2) ⧸ φ.ker ≃* Perm (Fin 3)) ∧
      ∀ K : Subgroup (FreeGroup (Fin 2)), ¬ Subgroup.IsComplement' φ.ker K := by
  let φ : FreeGroup (Fin 2) →* Perm (Fin 3) := FreeGroup.lift ![swap 0 1, finRotate 3]
  have h0 : φ (FreeGroup.of 0) = swap 0 1 := by simp [φ]
  have h1 : φ (FreeGroup.of 1) = finRotate 3 := by simp [φ]
  have hs : Function.Surjective φ := by
    intro y
    have key : ∀ y : Perm (Fin 3), y = 1 ∨ y = swap 0 1 ∨ y = finRotate 3 ∨
        y = finRotate 3 * finRotate 3 ∨ y = swap 0 1 * finRotate 3 ∨
        y = swap 0 1 * (finRotate 3 * finRotate 3) := by decide
    rcases key y with h | h | h | h | h | h
    · exact ⟨1, by rw [map_one, h]⟩
    · exact ⟨FreeGroup.of 0, by rw [h0, h]⟩
    · exact ⟨FreeGroup.of 1, by rw [h1, h]⟩
    · exact ⟨FreeGroup.of 1 * FreeGroup.of 1, by rw [map_mul, h1, h]⟩
    · exact ⟨FreeGroup.of 0 * FreeGroup.of 1, by rw [map_mul, h0, h1, h]⟩
    · exact ⟨FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 1), by rw [map_mul, map_mul, h0, h1, h]⟩
  refine ⟨φ, h0, h1, hs, inferInstance,
    ⟨QuotientGroup.quotientKerEquivOfSurjective φ hs⟩, ?_⟩
  intro K hK
  obtain ⟨⟨⟨n, hn⟩, ⟨k, hk⟩⟩, hnk⟩ := hK.2 (FreeGroup.of 0)
  simp only at hnk
  have hφk : φ k = swap 0 1 := by
    have := congrArg φ hnk
    rw [map_mul, show φ n = 1 from hn, one_mul, h0] at this
    exact this
  have hk2 : k ^ 2 = 1 := by
    have hmem : k ^ 2 ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_pow, hφk]; decide
    have := hK.disjoint.le_bot ⟨hmem, K.pow_mem hk 2⟩
    simpa using this
  have hk1 : k = 1 :=
    Arche.Lessons.GroupProofs.FreePresentations2.TreeTorsion.free_group_torsion_free k
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, hk2⟩)
  rw [hk1, map_one] at hφk
  exact absurd hφk (by decide)

/-- x.tech.split-with-a-section.11.solution -/
theorem divisible_complement {A : Type*} [AddCommGroup A] (D : AddSubgroup A)
    (hD : ∀ d ∈ D, ∀ n : ℕ, 1 ≤ n → ∃ d' ∈ D, n • d' = d) :
    ∃ K : AddSubgroup A, D ⊓ K = ⊥ ∧ D ⊔ K = ⊤ := by
  classical
  have : IsDivisibleBy D ℕ := ⟨fun d n hn => by
    obtain ⟨d', hd', e⟩ := hD d d.2 n (by omega)
    exact ⟨⟨d', hd'⟩, Subtype.ext e⟩⟩
  obtain ⟨r, hr⟩ := (Module.Baer.of_isDivisibleBy D).extension_property
    D.subtype.toIntLinearMap Subtype.val_injective LinearMap.id
  have hrd : ∀ d : D, r d = d := fun d => LinearMap.congr_fun hr d
  refine ⟨r.toAddMonoidHom.ker, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hx, hk⟩
    have h1 := hrd ⟨x, hx⟩
    have h2 : r x = 0 := hk
    rw [h2] at h1
    exact congrArg Subtype.val h1.symm
  · rw [eq_top_iff]
    intro x _
    refine AddSubgroup.mem_sup.2 ⟨r x, (r x).2, x - r x, ?_, by abel⟩
    show r (x - r x) = 0
    rw [map_sub, hrd, sub_self]

/-! ### Exercise 13: the circle group of the rationals -/

local notation "QZ" => AddCircle (1 : ℚ)

lemma qz_zero_iff (q : ℚ) : ((q : ℚ) : QZ) = 0 ↔ ∃ n : ℤ, (n : ℚ) = q := by
  rw [AddCircle.coe_eq_zero_iff]
  simp

lemma qz_eq_iff (a b : ℚ) : ((a : ℚ) : QZ) = (b : QZ) ↔ ∃ n : ℤ, (n : ℚ) = a - b := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, qz_zero_iff]

lemma qz_double (q : ℚ) : (2 : ℕ) • ((q : ℚ) : QZ) = ((2 * q : ℚ) : QZ) := by
  rw [← AddCircle.coe_nsmul]; simp [nsmul_eq_mul]

lemma qz_half_ne : (((1 / 2 : ℚ)) : QZ) ≠ 0 := by
  rw [Ne, qz_zero_iff]
  rintro ⟨n, hn⟩
  have : (2 * n : ℤ) = 1 := by
    have h : (2 * n : ℚ) = 1 := by linarith
    exact_mod_cast h
  omega

lemma qz_finite (x : QZ) : IsOfFinAddOrder x := by
  induction x using QuotientAddGroup.induction_on with
  | _ q =>
    refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨q.den, q.den_pos, ?_⟩
    rw [← AddCircle.coe_nsmul, qz_zero_iff]
    exact ⟨q.num, by rw [nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]⟩

/-- x.tech.split-with-a-section.13.solution -/
theorem q_mod_z_splitting (P : AddSubgroup QZ) (hP : ∀ x, x ∈ P ↔ ∃ k : ℕ, addOrderOf x = 2 ^ k) :
    -- (a) `d x = 2 x` is onto, its kernel is `{0, 1/2}`, and it has no section
    (Function.Surjective (fun x : QZ => (2 : ℕ) • x) ∧
      (∀ x : QZ, (2 : ℕ) • x = 0 ↔ x = 0 ∨ x = ((1 / 2 : ℚ) : QZ)) ∧
      (∀ q : ℚ, (2 : ℕ) • (q : QZ) = 0 ↔ ∃ n : ℤ, (n : ℚ) = 2 * q) ∧
      (∀ y : QZ, (2 : ℕ) • y = ((1 / 2 : ℚ) : QZ) ↔
        y = ((1 / 4 : ℚ) : QZ) ∨ y = ((3 / 4 : ℚ) : QZ)) ∧
      addOrderOf ((1 / 4 : ℚ) : QZ) = 4 ∧ addOrderOf ((3 / 4 : ℚ) : QZ) = 4 ∧
      ¬ ∃ s : QZ →+ QZ, ∀ x, (2 : ℕ) • s x = x) ∧
    -- (b) the elements of odd order form a complement of `P`, and the quotient map splits
    (∃ R : AddSubgroup QZ, (∀ x, x ∈ R ↔ Odd (addOrderOf x)) ∧ P ⊓ R = ⊥ ∧ P ⊔ R = ⊤ ∧
      ∃ s : QZ ⧸ P →+ QZ, ∀ u, (QuotientAddGroup.mk (s u) : QZ ⧸ P) = u) := by
  constructor
  · have hsurj : Function.Surjective (fun x : QZ => (2 : ℕ) • x) := by
      intro x
      induction x using QuotientAddGroup.induction_on with
      | _ q =>
        refine ⟨((q / 2 : ℚ) : QZ), ?_⟩
        show (2 : ℕ) • ((q / 2 : ℚ) : QZ) = (q : QZ)
        rw [qz_double]; congr 1; ring
    have hker0 : ∀ q : ℚ, (2 : ℕ) • (q : QZ) = 0 ↔ ∃ n : ℤ, (n : ℚ) = 2 * q := by
      intro q; rw [qz_double, qz_zero_iff]
    have hker : ∀ x : QZ, (2 : ℕ) • x = 0 ↔ x = 0 ∨ x = ((1 / 2 : ℚ) : QZ) := by
      intro x
      induction x using QuotientAddGroup.induction_on with
      | _ q =>
        show (2 : ℕ) • (q : QZ) = 0 ↔ (q : QZ) = 0 ∨ (q : QZ) = ((1 / 2 : ℚ) : QZ)
        rw [hker0, qz_zero_iff, qz_eq_iff]
        constructor
        · rintro ⟨n, hn⟩
          rcases Int.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
          · left; refine ⟨m, ?_⟩; rw [hm] at hn; push_cast at hn; linarith
          · right; refine ⟨m, ?_⟩; rw [hm] at hn; push_cast at hn; linarith
        · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
          · exact ⟨2 * m, by push_cast; linarith⟩
          · exact ⟨2 * m + 1, by push_cast; linarith⟩
    have hhalf : ∀ y : QZ, (2 : ℕ) • y = ((1 / 2 : ℚ) : QZ) ↔
        y = ((1 / 4 : ℚ) : QZ) ∨ y = ((3 / 4 : ℚ) : QZ) := by
      intro y
      have h4 : (2 : ℕ) • ((1 / 4 : ℚ) : QZ) = ((1 / 2 : ℚ) : QZ) := by
        rw [qz_double]; congr 1; norm_num
      have h34 : ((3 / 4 : ℚ) : QZ) = ((1 / 4 : ℚ) : QZ) + ((1 / 2 : ℚ) : QZ) := by
        rw [← AddCircle.coe_add]; congr 1; norm_num
      rw [← h4, ← sub_eq_zero, ← nsmul_sub, hker, sub_eq_zero, h34, sub_eq_iff_eq_add']
    have ho : ∀ y : QZ, (2 : ℕ) • y = ((1 / 2 : ℚ) : QZ) → addOrderOf y = 4 := by
      intro y hy
      have : addOrderOf y = 2 ^ (1 + 1) := by
        apply addOrderOf_eq_prime_pow
        · rw [pow_one, hy]; exact qz_half_ne
        · rw [show (2 : ℕ) ^ (1 + 1) = 2 * 2 from rfl, mul_nsmul, hy, hker]
          exact Or.inr rfl
      simpa using this
    refine ⟨hsurj, hker, hker0, hhalf, ho _ ((hhalf _).2 (Or.inl rfl)),
      ho _ ((hhalf _).2 (Or.inr rfl)), ?_⟩
    rintro ⟨s, hs⟩
    have h1 : (2 : ℕ) • s ((1 / 2 : ℚ) : QZ) = 0 := by
      rw [← map_nsmul, (hker _).2 (Or.inr rfl), map_zero]
    rw [hs] at h1
    exact qz_half_ne h1
  · let R : AddSubgroup QZ :=
      { carrier := {x | Odd (addOrderOf x)}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          have h := (AddCommute.all a b).addOrderOf_add_dvd_mul_addOrderOf
          exact Odd.of_dvd_nat (Odd.mul ha hb) h
        neg_mem' := fun {a} ha => by simpa using ha }
    have hR : ∀ x, x ∈ R ↔ Odd (addOrderOf x) := fun x => Iff.rfl
    have hdisj : P ⊓ R = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx, hr⟩
      obtain ⟨k, hk⟩ := (hP x).1 hx
      have hodd : Odd (2 ^ k) := hk ▸ (hR x).1 hr
      have hk0 : k = 0 := by
        by_contra h
        exact (Nat.not_odd_iff_even.2 ((Nat.even_pow).2 ⟨even_two, h⟩)) hodd
      rw [hk0, pow_zero] at hk
      exact AddMonoid.addOrderOf_eq_one_iff.1 hk
    have htop : P ⊔ R = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hn : addOrderOf x ≠ 0 := (qz_finite x).addOrderOf_pos.ne'
      obtain ⟨k, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd hn
      have hcop : Nat.Coprime (2 ^ k) m := Nat.Coprime.pow_left k (Nat.coprime_two_left.2 hm)
      have bez := Nat.gcd_eq_gcd_ab (2 ^ k) m
      rw [hcop.gcd_eq_one] at bez
      set a := Nat.gcdA (2 ^ k) m
      set b := Nat.gcdB (2 ^ k) m
      have hx0 : ((2 ^ k * m : ℕ) : ℤ) • x = 0 := by
        rw [natCast_zsmul, ← e, addOrderOf_nsmul_eq_zero]
      have hsum : x = (b * (m : ℤ)) • x + (a * ((2 ^ k : ℕ) : ℤ)) • x := by
        rw [← add_zsmul]
        conv_lhs => rw [← one_zsmul x]
        congr 1
        rw [Nat.cast_one] at bez
        rw [bez]; ring
      rw [hsum]
      refine AddSubgroup.add_mem_sup ((hP _).2 ?_) ((hR _).2 ?_)
      · have h : (2 ^ k : ℕ) • ((b * (m : ℤ)) • x) = 0 := by
          rw [← natCast_zsmul, ← mul_zsmul,
            show ((2 ^ k : ℕ) : ℤ) * (b * m) = b * ((2 ^ k * m : ℕ) : ℤ) by push_cast; ring,
            mul_zsmul, hx0, zsmul_zero]
        obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (addOrderOf_dvd_of_nsmul_eq_zero h)
        exact ⟨j, hj⟩
      · have h : (m : ℕ) • ((a * ((2 ^ k : ℕ) : ℤ)) • x) = 0 := by
          rw [← natCast_zsmul, ← mul_zsmul,
            show (m : ℤ) * (a * ((2 ^ k : ℕ) : ℤ)) = a * ((2 ^ k * m : ℕ) : ℤ) by push_cast; ring,
            mul_zsmul, hx0, zsmul_zero]
        exact Odd.of_dvd_nat hm (addOrderOf_dvd_of_nsmul_eq_zero h)
    refine ⟨R, hR, hdisj, htop, ?_⟩
    have hbij : Function.Bijective ((QuotientAddGroup.mk' P).comp R.subtype) := by
      constructor
      · rw [injective_iff_map_eq_zero]
        intro r hr
        have : (r : QZ) ∈ P ⊓ R := ⟨(QuotientAddGroup.eq_zero_iff _).1 hr, r.2⟩
        rw [hdisj] at this
        exact Subtype.ext this
      · intro u
        induction u using QuotientAddGroup.induction_on with
        | _ x =>
          have hx : x ∈ P ⊔ R := htop ▸ AddSubgroup.mem_top x
          obtain ⟨p, hp, r, hr, e⟩ := AddSubgroup.mem_sup.1 hx
          refine ⟨⟨r, hr⟩, ?_⟩
          show (QuotientAddGroup.mk r : QZ ⧸ P) = QuotientAddGroup.mk x
          rw [QuotientAddGroup.eq]
          rw [← e]; simpa using hp
    let q := AddEquiv.ofBijective _ hbij
    exact ⟨R.subtype.comp q.symm.toAddMonoidHom, fun u => q.apply_symm_apply u⟩

/-! ### Exercise 14 -/

abbrev G2 := Matrix.GeneralLinearGroup (Fin 2) ℤ
abbrev F2 := Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)

def red : G2 →* F2 := Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 2))

def mA : G2 := ⟨!![0, -1; 1, -1], !![-1, 1; -1, 0], by decide, by decide⟩
def mB : G2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩
def mC : G2 := ⟨!![0, 1; 1, 1], !![-1, 1; 1, 0], by decide, by decide⟩
def mT : G2 := ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by decide, by decide⟩
def bA : F2 := ⟨!![0, 1; 1, 1], !![1, 1; 1, 0], by decide, by decide⟩
def bB : F2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

lemma red_val (g : G2) (i j : Fin 2) : (red g).val i j = ((g.val i j : ℤ) : ZMod 2) := rfl

lemma red_A : red mA = bA := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma red_B : red mB = bB := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma red_C : red mC = bA := by
  apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl

def rels : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 3, FreeGroup.of 1 ^ 2, (FreeGroup.of 1 * FreeGroup.of 0) ^ 2}

lemma T_pow (n : ℕ) : (mT ^ n).val = !![1, (n : ℤ); 0, 1] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, Units.val_mul, ih]
    show !![1, (n : ℤ); 0, 1] * !![1, 1; 0, 1] = _
    rw [Matrix.mul_fin_two]; simp [add_comm]

lemma C_pow (n : ℕ) : 0 ≤ (mC ^ (n + 1)).val 0 0 ∧ 1 ≤ (mC ^ (n + 1)).val 0 1 ∧
    1 ≤ (mC ^ (n + 1)).val 1 0 ∧ 1 ≤ (mC ^ (n + 1)).val 1 1 := by
  induction n with
  | zero => rw [zero_add, pow_one]; decide
  | succ n ih =>
    have e : ∀ i j, (mC ^ (n + 1 + 1)).val i j =
        (mC ^ (n + 1)).val i 0 * mC.val 0 j + (mC ^ (n + 1)).val i 1 * mC.val 1 j := by
      intro i j
      rw [pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have c00 : mC.val 0 0 = 0 := rfl
    have c01 : mC.val 0 1 = 1 := rfl
    have c10 : mC.val 1 0 = 1 := rfl
    have c11 : mC.val 1 1 = 1 := rfl
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [e, c00, c01, c10, c11]
    omega

/-- x.tech.split-with-a-section.14.solution -/
theorem gl2_splits :
    -- the presentation of the quotient
    (bA ^ 3 = 1 ∧ bB ^ 2 = 1 ∧ (bB * bA) ^ 2 = 1 ∧ Subgroup.closure {bA, bB} = ⊤ ∧
      Nat.card F2 = 6 ∧ orderOf bA = 3 ∧ orderOf bB = 2 ∧
      Nat.card (PresentedGroup rels) = 6 ∧
      ∃ e : PresentedGroup rels ≃* F2, e (PresentedGroup.of 0) = bA ∧ e (PresentedGroup.of 1) = bB) ∧
    -- the first lifts fail
    (red mC = bA ∧ mC.val = !![0, 1; 1, 1] ∧ (mC ^ 3).val = !![1, 2; 2, 3] ∧ mC ^ 3 ≠ 1 ∧
      orderOf mC = 0 ∧ mT.val = !![1, 1; 0, 1] ∧ orderOf (red mT) = 2 ∧
      (mT ^ 2).val = !![1, 2; 0, 1] ∧ mT ^ 2 ≠ 1 ∧ orderOf mT = 0) ∧
    -- lifts which satisfy the relations
    (mA.val = !![0, -1; 1, -1] ∧ mB.val = !![0, 1; 1, 0] ∧ red mA = bA ∧ red mB = bB ∧
      (mA ^ 2).val = !![-1, 1; -1, 0] ∧ mA ^ 3 = 1 ∧ mB ^ 2 = 1 ∧
      (mB * mA).val = !![1, -1; 0, -1] ∧ (mB * mA) ^ 2 = 1 ∧
      (∃ s : F2 →* G2, s bA = mA ∧ s bB = mB ∧ (∀ g, red (s g) = g) ∧
        s.range = Subgroup.closure {mA, mB}) ∧
      (Subgroup.closure {mA, mB} : Set G2) =
        {1, mA, mA ^ 2, mB, mA * mB, mA ^ 2 * mB} ∧
      Nat.card (Subgroup.closure {mA, mB}) = 6 ∧
      Function.Bijective (red.comp (Subgroup.closure {mA, mB}).subtype) ∧
      red.ker.Normal ∧ Subgroup.IsComplement' red.ker (Subgroup.closure {mA, mB})) := by
  have hA3 : bA ^ 3 = 1 := by decide
  have hB2 : bB ^ 2 = 1 := by decide
  have hBA : (bB * bA) ^ 2 = 1 := by decide
  have oA : orderOf bA = 3 := orderOf_eq_prime hA3 (by decide)
  have oB : orderOf bB = 2 := orderOf_eq_prime hB2 (by decide)
  have c6 : Nat.card F2 = 6 := by rw [Nat.card_eq_fintype_card]; decide
  have six : ∀ g : F2, g = 1 ∨ g = bA ∨ g = bA ^ 2 ∨ g = bB ∨ g = bA * bB ∨ g = bA ^ 2 * bB := by
    decide
  have cl : Subgroup.closure {bA, bB} = ⊤ := by
    rw [eq_top_iff]; intro g _
    have a : bA ∈ Subgroup.closure {bA, bB} := Subgroup.subset_closure (by simp)
    have b : bB ∈ Subgroup.closure {bA, bB} := Subgroup.subset_closure (by simp)
    rcases six g with h | h | h | h | h | h <;> rw [h]
    exacts [one_mem _, a, pow_mem a 2, b, mul_mem a b, mul_mem (pow_mem a 2) b]
  -- the presented group
  set ρ : PresentedGroup rels := PresentedGroup.of 0 with hρ
  set τ : PresentedGroup rels := PresentedGroup.of 1 with hτ
  have r3 : ρ ^ 3 = 1 := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 0 ^ 3) (by simp [rels])
  have t2 : τ ^ 2 = 1 := PresentedGroup.one_of_mem (rels := rels) (x := FreeGroup.of 1 ^ 2) (by simp [rels])
  have tr2 : (τ * ρ) ^ 2 = 1 :=
    PresentedGroup.one_of_mem (rels := rels) (x := (FreeGroup.of 1 * FreeGroup.of 0) ^ 2) (by simp [rels])
  have rt : τ * ρ = ρ ^ 2 * τ := by
    have h1 : τ * ρ = (τ * ρ)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← sq]; exact tr2)
    have h2 : τ⁻¹ = τ := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact t2)
    have h3 : ρ⁻¹ = ρ ^ 2 := inv_eq_of_mul_eq_one_left (by rw [← pow_succ]; exact r3)
    rw [h1, mul_inv_rev, h2, h3]
  let N : Fin 3 × Fin 2 → PresentedGroup rels := fun p => ρ ^ p.1.val * τ ^ p.2.val
  have pm : ∀ n : ℕ, ρ ^ n = ρ ^ (n % 3) := fun n => pow_eq_pow_mod n r3
  have pt : ∀ n : ℕ, τ ^ n = τ ^ (n % 2) := fun n => pow_eq_pow_mod n t2
  have mk : ∀ a b : ℕ, ρ ^ a * τ ^ b ∈ Set.range N := by
    intro a b
    refine ⟨(⟨a % 3, Nat.mod_lt _ (by norm_num)⟩, ⟨b % 2, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
    simp only [N, ← pm, ← pt]
  have step : ∀ g ∈ Set.range N, g * ρ ∈ Set.range N ∧ g * τ ∈ Set.range N := by
    rintro g ⟨⟨i, j⟩, rfl⟩
    constructor
    · fin_cases j
      · have e : N (i, 0) * ρ = ρ ^ (i.val + 1) * τ ^ 0 := by simp [N, pow_succ]
        exact e ▸ mk _ _
      · have e : N (i, 1) * ρ = ρ ^ (i.val + 2) * τ ^ 1 := by
          simp only [N, Fin.val_one, pow_one]
          rw [mul_assoc, rt, ← mul_assoc, ← pow_add]
        exact e ▸ mk _ _
    · have e : N (i, j) * τ = ρ ^ i.val * τ ^ (j.val + 1) := by simp [N, pow_succ, mul_assoc]
      exact e ▸ mk _ _
  have all : Function.Surjective N := by
    intro g
    change g ∈ Set.range N
    have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of (rels := rels))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hg using Subgroup.closure_induction_right with
    | one => simpa using mk 0 0
    | mul_right x _ y hy ih =>
      obtain ⟨k, rfl⟩ := hy
      fin_cases k
      exacts [(step x ih).1, (step x ih).2]
    | mul_inv_cancel x _ y hy ih =>
      obtain ⟨k, rfl⟩ := hy
      fin_cases k
      · have h : (ρ)⁻¹ = ρ * ρ :=
          inv_eq_of_mul_eq_one_left (by rw [← sq, ← pow_succ]; exact r3)
        change x * ρ⁻¹ ∈ Set.range N
        rw [h, ← mul_assoc]
        exact (step _ (step x ih).1).1
      · have h : (τ)⁻¹ = τ := inv_eq_of_mul_eq_one_left (by rw [← sq]; exact t2)
        change x * τ⁻¹ ∈ Set.range N
        rw [h]
        exact (step x ih).2
  have : Finite (PresentedGroup rels) := Finite.of_surjective N all
  have hrel : ∀ r ∈ rels, FreeGroup.lift ![bA, bB] r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> simp [hA3, hB2, hBA]
  let g : PresentedGroup rels →* F2 := PresentedGroup.toGroup hrel
  have gρ : g ρ = bA := by rw [hρ]; exact PresentedGroup.toGroup.of hrel
  have gτ : g τ = bB := by rw [hτ]; exact PresentedGroup.toGroup.of hrel
  have gs : Function.Surjective g := by
    intro y
    have a : bA ∈ g.range := ⟨ρ, gρ⟩
    have b : bB ∈ g.range := ⟨τ, gτ⟩
    have : Subgroup.closure {bA, bB} ≤ g.range := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      exacts [a, b]
    exact this (cl ▸ Subgroup.mem_top y)
  have le6 : Nat.card (PresentedGroup rels) ≤ 6 :=
    le_trans (Nat.card_le_card_of_surjective N all) (by simp)
  have ge6 : 6 ≤ Nat.card (PresentedGroup rels) := c6 ▸ Nat.card_le_card_of_surjective g gs
  have cP : Nat.card (PresentedGroup rels) = 6 := le_antisymm le6 ge6
  have gb : Function.Bijective g :=
    (Nat.bijective_iff_surjective_and_card g).2 ⟨gs, by rw [cP, c6]⟩
  let e := MulEquiv.ofBijective g gb
  have eρ : e ρ = bA := gρ
  have eτ : e τ = bB := gτ
  -- lifts
  have A3 : mA ^ 3 = 1 := Units.ext (by decide)
  have B2 : mB ^ 2 = 1 := Units.ext (by decide)
  have BA2 : (mB * mA) ^ 2 = 1 := Units.ext (by decide)
  have hrel' : ∀ r ∈ rels, FreeGroup.lift ![mA, mB] r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl <;> simp [A3, B2, BA2]
  let f : PresentedGroup rels →* G2 := PresentedGroup.toGroup hrel'
  have fρ : f ρ = mA := by rw [hρ]; exact PresentedGroup.toGroup.of hrel'
  have fτ : f τ = mB := by rw [hτ]; exact PresentedGroup.toGroup.of hrel'
  let s : F2 →* G2 := f.comp e.symm.toMonoidHom
  have sA : s bA = mA := by
    show f (e.symm bA) = mA
    rw [← eρ, e.symm_apply_apply, fρ]
  have sB : s bB = mB := by
    show f (e.symm bB) = mB
    rw [← eτ, e.symm_apply_apply, fτ]
  have sec : ∀ x, red (s x) = x := by
    have : red.comp s = MonoidHom.id F2 := by
      apply MonoidHom.eq_of_eqOn_dense cl
      rintro z (rfl | rfl)
      · simp [sA, red_A]
      · simp [sB, red_B]
    exact fun x => DFunLike.congr_fun this x
  have rng : s.range = Subgroup.closure {mA, mB} := by
    rw [MonoidHom.range_eq_map, ← cl, MonoidHom.map_closure, Set.image_pair, sA, sB]
  have mem6 : (Subgroup.closure {mA, mB} : Set G2) =
      {1, mA, mA ^ 2, mB, mA * mB, mA ^ 2 * mB} := by
    ext x
    rw [← rng]
    constructor
    · rintro ⟨y, rfl⟩
      rcases six y with h | h | h | h | h | h <;> subst h <;>
        simp only [map_one, map_mul, map_pow, sA, sB, Set.mem_insert_iff, Set.mem_singleton_iff,
          true_or, or_true]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      have a : mA ∈ s.range := ⟨bA, sA⟩
      have b : mB ∈ s.range := ⟨bB, sB⟩
      change x ∈ s.range
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [one_mem _, a, pow_mem a 2, b, mul_mem a b, mul_mem (pow_mem a 2) b]
  have bij : Function.Bijective (red.comp (Subgroup.closure {mA, mB}).subtype) := by
    constructor
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      rw [← rng] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      have h' : red (s a) = red (s b) := h
      rw [sec, sec] at h'
      subst h'; rfl
    · intro y
      exact ⟨⟨s y, rng ▸ ⟨y, rfl⟩⟩, sec y⟩
  have card6 : Nat.card (Subgroup.closure {mA, mB}) = 6 :=
    (Nat.card_eq_of_bijective _ bij).trans c6
  have compl : Subgroup.IsComplement' red.ker (Subgroup.closure {mA, mB}) := by
    apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Subgroup.disjoint_def]
      intro x hk hx
      have : (⟨x, hx⟩ : Subgroup.closure {mA, mB}) = 1 :=
        bij.1 (by rw [map_one]; exact hk)
      exact congrArg Subtype.val this
    · rw [Set.eq_univ_iff_forall]
      intro x
      refine ⟨x * (s (red x))⁻¹, ?_, s (red x), ?_, by simp⟩
      · show red (x * (s (red x))⁻¹) = 1
        rw [map_mul, map_inv, sec, mul_inv_cancel]
      · change s (red x) ∈ Subgroup.closure {mA, mB}
        rw [← rng]; exact ⟨_, rfl⟩
  have C3 : (mC ^ 3).val = !![1, 2; 2, 3] := by decide
  have oT : orderOf (red mT) = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · apply Units.ext
      rw [← map_pow]; ext i j; rw [red_val, T_pow]; fin_cases i <;> fin_cases j <;> rfl
    · intro h
      have := congrArg (fun u : F2 => u.val 0 1) h
      simp only [red_val] at this
      exact absurd this (by decide)
  have T2 : (mT ^ 2).val = !![1, 2; 0, 1] := T_pow 2
  have C0 : orderOf mC = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := (C_pow m).2.1
    rw [h] at this
    simp at this
  have T0 : orderOf mT = 0 := by
    rw [orderOf_eq_zero_iff']
    intro n hn h
    have : (mT ^ n).val 0 1 = 0 := by rw [h]; rfl
    rw [T_pow] at this
    simp at this
    omega
  refine ⟨⟨hA3, hB2, hBA, cl, c6, oA, oB, cP, e, eρ, eτ⟩,
    ⟨red_C, rfl, C3, ?_, C0, rfl, oT, T2, ?_, T0⟩,
    ⟨rfl, rfl, red_A, red_B, by decide, A3, B2, by decide, BA2, ⟨s, sA, sB, sec, rng⟩,
      mem6, card6, bij, inferInstance, compl⟩⟩
  · intro h
    rw [h] at C3
    exact absurd C3 (by decide)
  · intro h
    rw [h] at T2
    exact absurd T2 (by decide)

/-! ### Exercise 01 -/

/-- x.tech.use-the-smallest-prime-divisor.01.solution -/
theorem index_three :
    -- the orders 27, 33 and 75
    (∀ n ∈ ({27, 33, 75} : Finset ℕ), ∀ (G : Type*) [Group G], Nat.card G = n →
      ∀ H : Subgroup G, H.index = 3 → H.Normal) ∧
    -- order 6
    (Nat.card (Perm (Fin 3)) = 6 ∧
      (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) = {1, swap 0 1} ∧
      (Subgroup.zpowers (swap (0 : Fin 3) 1)).index = 3 ∧
      swap (0 : Fin 3) 2 * swap 0 1 * swap 0 2 = swap 1 2 ∧
      swap (1 : Fin 3) 2 ∉ Subgroup.zpowers (swap (0 : Fin 3) 1) ∧
      ¬ (Subgroup.zpowers (swap (0 : Fin 3) 1)).Normal) ∧
    -- order 48
    (∃ D4 : Subgroup (Perm (Fin 4)), D4 = Subgroup.closure {finRotate 4, swap 0 2} ∧
      Nat.card D4 = 8 ∧ swap 1 2 ∉ D4 ∧
      Nat.card (Perm (Fin 4) × Multiplicative (ZMod 2)) = 48 ∧
      Nat.card (D4.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))) = 16 ∧
      (D4.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))).index = 3 ∧
      ((swap 0 2, 1) : Perm (Fin 4) × Multiplicative (ZMod 2)) ∈ D4.prod ⊤ ∧
      ((swap 0 1, 1) : Perm (Fin 4) × Multiplicative (ZMod 2)) * (swap 0 2, 1) * (swap 0 1, 1)⁻¹
        = (swap 1 2, 1) ∧
      ((swap 1 2, 1) : Perm (Fin 4) × Multiplicative (ZMod 2)) ∉ D4.prod ⊤ ∧
      ¬ (D4.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))).Normal) ∧
    -- hence the two failing orders
    (∀ n ∈ ({6, 48} : Finset ℕ), ∃ (G : Type) (_ : Group G), Nat.card G = n ∧
      ∃ H : Subgroup G, H.index = 3 ∧ ¬ H.Normal) := by
  have good : ∀ n ∈ ({27, 33, 75} : Finset ℕ), ∀ (G : Type _) [Group G], Nat.card G = n →
      ∀ H : Subgroup G, H.index = 3 → H.Normal := by
    intro n hn G _ hG H hH
    apply Subgroup.normal_of_index_eq_minFac_card
    rw [hH, hG]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl <;> norm_num
  have c3 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have o2 : orderOf (swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have set2 : (Subgroup.zpowers (swap (0 : Fin 3) 1) : Set (Perm (Fin 3))) = {1, swap 0 1} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show swap (0 : Fin 3) 1 ^ k = 1 ∨ swap (0 : Fin 3) 1 ^ k = swap 0 1
      rw [← zpow_mod_orderOf, o2]
      rcases Int.emod_two_eq_zero_or_one k with h | h
      · left; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h, zpow_zero]
      · right; rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h, zpow_one]
    · rintro (rfl | rfl)
      exacts [one_mem _, Subgroup.mem_zpowers _]
  have i3 : (Subgroup.zpowers (swap (0 : Fin 3) 1)).index = 3 := by
    have h := (Subgroup.zpowers (swap (0 : Fin 3) 1)).card_mul_index
    rw [Nat.card_zpowers, o2, c3] at h
    omega
  have n12 : swap (1 : Fin 3) 2 ∉ Subgroup.zpowers (swap (0 : Fin 3) 1) := by
    rw [← SetLike.mem_coe, set2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have conj3 : swap (0 : Fin 3) 2 * swap 0 1 * swap 0 2 = swap 1 2 := by decide
  have nn3 : ¬ (Subgroup.zpowers (swap (0 : Fin 3) 1)).Normal := by
    intro h
    have := h.conj_mem _ (Subgroup.mem_zpowers (swap (0 : Fin 3) 1)) (swap 0 2)
    rw [swap_inv, conj3] at this
    exact n12 this
  -- the group of the square
  let r : Perm (Fin 4) := finRotate 4
  let f : Perm (Fin 4) := swap 0 2
  let S : Finset (Perm (Fin 4)) := {1, r, r ^ 2, r ^ 3, f, r * f, r ^ 2 * f, r ^ 3 * f}
  have Smul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by decide
  have Sinv : ∀ a ∈ S, a⁻¹ ∈ S := by decide
  have S1 : (1 : Perm (Fin 4)) ∈ S := by decide
  let D0 : Subgroup (Perm (Fin 4)) :=
    { carrier := S
      one_mem' := S1
      mul_mem' := fun ha hb => Smul _ ha _ hb
      inv_mem' := fun ha => Sinv _ ha }
  have D0eq : D0 = Subgroup.closure {finRotate 4, swap 0 2} := by
    apply le_antisymm
    · intro x hx
      have a : r ∈ Subgroup.closure {r, f} := Subgroup.subset_closure (by simp)
      have b : f ∈ Subgroup.closure {r, f} := Subgroup.subset_closure (by simp)
      have hx' : x ∈ S := hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx'
      change x ∈ Subgroup.closure {r, f}
      rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [one_mem _, a, pow_mem a 2, pow_mem a 3, b, mul_mem a b, mul_mem (pow_mem a 2) b,
        mul_mem (pow_mem a 3) b]
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · show finRotate 4 ∈ S
        decide
      · show swap 0 2 ∈ S
        decide
  have cD : Nat.card D0 = 8 := by
    have : Nat.card D0 = S.card := by
      rw [← Nat.card_eq_finsetCard]
      rfl
    rw [this]; decide
  have nD : swap (1 : Fin 4) 2 ∉ D0 := by
    show swap (1 : Fin 4) 2 ∉ S
    decide
  have c48 : Nat.card (Perm (Fin 4) × Multiplicative (ZMod 2)) = 48 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm]; rfl
  have c16 : Nat.card (D0.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))) = 16 := by
    rw [Nat.card_congr (D0.prodEquiv ⊤).toEquiv, Nat.card_prod, cD, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    rfl
  have i48 : (D0.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))).index = 3 := by
    have h := (D0.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))).card_mul_index
    rw [c16, c48] at h
    omega
  have mem : ((swap 0 2, 1) : Perm (Fin 4) × Multiplicative (ZMod 2)) ∈ D0.prod ⊤ := by
    refine ⟨?_, trivial⟩
    show swap (0 : Fin 4) 2 ∈ S
    decide
  have conj4 : ((swap 0 1, 1) : Perm (Fin 4) × Multiplicative (ZMod 2)) * (swap 0 2, 1) *
      (swap 0 1, 1)⁻¹ = (swap 1 2, 1) := by decide
  have nmem : ((swap 1 2, 1) : Perm (Fin 4) × Multiplicative (ZMod 2)) ∉ D0.prod ⊤ :=
    fun h => nD h.1
  have nn4 : ¬ (D0.prod (⊤ : Subgroup (Multiplicative (ZMod 2)))).Normal := by
    intro h
    have := h.conj_mem _ mem (swap 0 1, 1)
    rw [conj4] at this
    exact nmem this
  refine ⟨good, ⟨c3, set2, i3, conj3, n12, nn3⟩,
    ⟨D0, D0eq, cD, nD, c48, c16, i48, mem, conj4, nmem, nn4⟩, ?_⟩
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl
  · exact ⟨Perm (Fin 3), inferInstance, c3, _, i3, nn3⟩
  · exact ⟨Perm (Fin 4) × Multiplicative (ZMod 2), inferInstance, c48, _, i48, nn4⟩

/-! ### Exercise 02 -/

def F20 : Subgroup (Perm (ZMod 5)) where
  carrier := {σ | ∃ u v : ZMod 5, u ≠ 0 ∧ ∀ x, σ x = u * x + v}
  one_mem' := ⟨1, 0, by decide, fun x => by simp⟩
  mul_mem' := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rintro a b ⟨u, v, hu, ha⟩ ⟨u', v', hu', hb⟩
    exact ⟨u * u', u * v' + v, mul_ne_zero hu hu', fun x => by
      rw [Perm.mul_apply, ha, hb]; ring⟩
  inv_mem' := by
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    rintro a ⟨u, v, hu, ha⟩
    refine ⟨u⁻¹, -(u⁻¹ * v), inv_ne_zero hu, fun x => ?_⟩
    apply a.injective
    rw [Perm.coe_inv, a.apply_symm_apply, ha, mul_add, mul_neg, mul_inv_cancel_left₀ hu,
      mul_inv_cancel_left₀ hu]
    ring

def aff (v : ZMod 5) : Perm (ZMod 5) where
  toFun x := 2 * x + v
  invFun x := 3 * (x - v)
  left_inv := by revert v; decide
  right_inv := by revert v; decide

def g20 (v : ZMod 5) : F20 := ⟨aff v, 2, v, by decide, fun _ => rfl⟩

lemma fac20 (G : Type*) [Group G] (hG : Nat.card G = 20) :
    2 ^ (Nat.card G).factorization 2 = 4 := by
  rw [hG, show (20 : ℕ) = 2 ^ 2 * 5 from rfl, Nat.factorization_mul (by norm_num) (by norm_num),
    add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 2 ∣ 5)]
  rfl

lemma gen20 (G : Type*) [Group G] (hG : Nat.card G = 20) :
    (Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow 2 G) = 5) ∧
      ∀ H : Subgroup G, Nat.card H = 4 → H.index = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have idx : ∀ H : Subgroup G, Nat.card H = 4 → H.index = 5 := by
    intro H hH
    have h := H.card_mul_index
    rw [hH, hG] at h
    omega
  refine ⟨?_, idx⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 G) := inferInstance
  have hP : Nat.card (P : Subgroup G) = 4 := by
    rw [P.card_eq_multiplicity, fac20 G hG]
  have hd : Nat.card (Sylow 2 G) ∣ 5 := idx _ hP ▸ P.card_dvd_index
  exact (Nat.dvd_prime (by norm_num : Nat.Prime 5)).1 hd

instance : DecidablePred (· ∈ F20) := fun σ =>
  inferInstanceAs (Decidable (∃ u v : ZMod 5, u ≠ 0 ∧ ∀ x, σ x = u * x + v))

/-- x.tech.use-the-smallest-prime-divisor.02.solution -/
theorem order_twenty :
    -- in every group of order 20 there are one or five Sylow 2-subgroups, of order 4 and index 5
    (∀ (G : Type*) [Group G], Nat.card G = 20 →
      (Nat.card (Sylow 2 G) = 1 ∨ Nat.card (Sylow 2 G) = 5) ∧
      ∀ H : Subgroup G, Nat.card H = 4 → H.index = 5) ∧
    -- the group of affine maps of Z/5
    ((∀ σ : Perm (ZMod 5), σ ∈ F20 ↔ ∃ u v : ZMod 5, u ≠ 0 ∧ ∀ x, σ x = u * x + v) ∧
      Nat.card F20 = 20 ∧ Nat.card (Sylow 2 F20) = 5 ∧ orderOf (2 : ZMod 5) = 4 ∧
      (∀ v x, (g20 v : Perm (ZMod 5)) x = 2 * x + v) ∧
      (∀ v, orderOf (g20 v) = 4) ∧
      (∀ v, ∃ t : F20, t * g20 0 * t⁻¹ = g20 v) ∧
      (∀ v, Nat.card (Subgroup.zpowers (g20 v)) = 4) ∧
      (∀ v x, (g20 v : Perm (ZMod 5)) x = x ↔ x = -v) ∧
      Function.Injective (fun v => Subgroup.zpowers (g20 v)) ∧
      (∀ H : Subgroup F20, Nat.card H = 4 → ¬ H.Normal)) ∧
    -- so the statement is false
    ¬ (∀ (G : Type) [Group G], Nat.card G = 20 → ∀ H : Subgroup G, Nat.card H = 4 → H.Normal) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have fac : ∀ (G : Type) [Group G], Nat.card G = 20 → 2 ^ (Nat.card G).factorization 2 = 4 :=
    fun G _ h => fac20 G h
  have c20 : Nat.card F20 = 20 := by
    rw [Nat.card_eq_fintype_card]
    decide
  have pow4 : ∀ v, g20 v ^ 4 = 1 := by
    intro v
    apply Subtype.ext
    show aff v ^ 4 = 1
    revert v; decide
  have pow2 : ∀ v, g20 v ^ 2 ≠ 1 := by
    intro v h
    have h' : aff v ^ 2 = 1 := congrArg Subtype.val h
    revert h'; revert v; decide
  have o4 : ∀ v, orderOf (g20 v) = 4 := by
    intro v
    have : orderOf (g20 v) = 2 ^ (1 + 1) :=
      orderOf_eq_prime_pow (by simpa using pow2 v) (by simpa using pow4 v)
    simpa using this
  have cz : ∀ v, Nat.card (Subgroup.zpowers (g20 v)) = 4 := fun v => by
    rw [Nat.card_zpowers, o4]
  have fix : ∀ v x, (g20 v : Perm (ZMod 5)) x = x ↔ x = -v := by
    intro v x
    show 2 * x + v = x ↔ x = -v
    constructor
    · intro h; linear_combination h
    · rintro rfl; ring
  have inj : Function.Injective (fun v => Subgroup.zpowers (g20 v)) := by
    intro v w h
    have hm : g20 w ∈ Subgroup.zpowers (g20 v) := by
      have h' : Subgroup.zpowers (g20 v) = Subgroup.zpowers (g20 w) := h
      rw [h']; exact Subgroup.mem_zpowers _
    have le : Subgroup.zpowers (g20 v) ≤
        (MulAction.stabilizer (Perm (ZMod 5)) (-v)).comap F20.subtype := by
      rw [Subgroup.zpowers_le]
      exact (fix v (-v)).2 rfl
    have : (g20 w : Perm (ZMod 5)) (-v) = -v := le hm
    exact neg_injective ((fix w _).1 this)
  have nn : ∀ H : Subgroup F20, Nat.card H = 4 → ¬ H.Normal := by
    intro H hH hn
    have mk : ∀ K : Subgroup F20, Nat.card K = 4 → ∃ P : Sylow 2 F20, (P : Subgroup F20) = K := by
      intro K hK
      exact ⟨Sylow.ofCard K (by rw [hK, fac F20 c20]), rfl⟩
    obtain ⟨P, hP⟩ := mk H hH
    have : (P : Subgroup F20).Normal := hP ▸ hn
    have := Sylow.unique_of_normal P this
    obtain ⟨P0, h0⟩ := mk _ (cz 0)
    obtain ⟨P1, h1⟩ := mk _ (cz 1)
    have e : P0 = P1 := Subsingleton.elim _ _
    have : (0 : ZMod 5) = 1 := inj (show Subgroup.zpowers (g20 0) = Subgroup.zpowers (g20 1) by
      rw [← h0, ← h1, e])
    exact absurd this (by decide)
  have s5 : Nat.card (Sylow 2 F20) = 5 := by
    rcases (gen20 F20 c20).1 with h | h
    · have := (Nat.card_eq_one_iff_unique.1 h).1
      obtain ⟨P⟩ : Nonempty (Sylow 2 F20) := inferInstance
      have hP : Nat.card (P : Subgroup F20) = 4 := by rw [P.card_eq_multiplicity, fac F20 c20]
      exact absurd (Sylow.normal_of_subsingleton P) (nn _ hP)
    · exact h
  have o2 : orderOf (2 : ZMod 5) = 4 := by
    have : orderOf (2 : ZMod 5) = 2 ^ (1 + 1) :=
      orderOf_eq_prime_pow (by decide) (by decide)
    simpa using this
  have conj : ∀ v, ∃ t : F20, t * g20 0 * t⁻¹ = g20 v := by
    intro v
    let t : F20 := ⟨Equiv.addRight (-v), 1, -v, by decide, fun x => by simp⟩
    refine ⟨t, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    apply Subtype.ext
    apply Equiv.ext
    intro x
    show (2 * x + 0) + -v = 2 * (x + -v) + v
    ring
  refine ⟨fun G _ h => gen20 G h, ⟨fun σ => Iff.rfl, c20, s5, o2, fun _ _ => rfl, o4, conj, cz, fix, inj, nn⟩, ?_⟩
  intro h
  exact nn _ (cz 0) (h F20 c20 _ (cz 0))

/-! ### Exercise 12: the Heisenberg group -/

section Heisenberg

variable (p : ℕ)

def hm (x y z : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) := !![1, x, z; 0, 1, y; 0, 0, 1]

lemma hm_mul (x y z x' y' z' : ZMod p) :
    hm p x y z * hm p x' y' z' = hm p (x + x') (y + y') (z + z' + x * y') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma hm_one : hm p 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hm]

def hu (x y z : ZMod p) : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) :=
  ⟨hm p x y z, hm p (-x) (-y) (x * y - z),
    by rw [hm_mul, ← hm_one]; congr 1 <;> ring,
    by rw [hm_mul, ← hm_one]; congr 1 <;> ring⟩

def Heis : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) where
  carrier := {g | ∃ x y z, g.val = hm p x y z}
  one_mem' := ⟨0, 0, 0, (hm_one p).symm⟩
  mul_mem' := by
    rintro a b ⟨x, y, z, ha⟩ ⟨x', y', z', hb⟩
    exact ⟨_, _, _, by rw [Units.val_mul, ha, hb, hm_mul]⟩
  inv_mem' := by
    rintro a ⟨x, y, z, ha⟩
    have : a = hu p x y z := Units.ext ha
    subst this
    exact ⟨_, _, _, rfl⟩

def hh (x y z : ZMod p) : Heis p := ⟨hu p x y z, x, y, z, rfl⟩

lemma hh_surj (g : Heis p) : ∃ x y z, g = hh p x y z := by
  obtain ⟨x, y, z, h⟩ := g.2
  exact ⟨x, y, z, Subtype.ext (Units.ext h)⟩

lemma hh_mul (x y z x' y' z' : ZMod p) :
    hh p x y z * hh p x' y' z' = hh p (x + x') (y + y') (z + z' + x * y') :=
  Subtype.ext (Units.ext (hm_mul p x y z x' y' z'))

lemma hh_one : hh p 0 0 0 = 1 := Subtype.ext (Units.ext (hm_one p))

lemma hh_inj {x y z x' y' z' : ZMod p} (h : hh p x y z = hh p x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  have h' : hm p x y z = hm p x' y' z' := congrArg (fun g : Heis p => g.val.val) h
  exact ⟨congrFun (congrFun h' 0) 1, congrFun (congrFun h' 1) 2, congrFun (congrFun h' 0) 2⟩

def hphi : Heis p →* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun g => (Multiplicative.ofAdd (g.val.val 0 1), Multiplicative.ofAdd (g.val.val 1 2)))
    (by
      intro a b
      obtain ⟨x, y, z, rfl⟩ := hh_surj p a
      obtain ⟨x', y', z', rfl⟩ := hh_surj p b
      rw [hh_mul]
      rfl)

def Zs : Subgroup (Heis p) := (hphi p).ker

lemma hphi_hh (x y z : ZMod p) :
    hphi p (hh p x y z) = (Multiplicative.ofAdd x, Multiplicative.ofAdd y) := rfl

lemma Zs_mem (g : Heis p) : g ∈ Zs p ↔ ∃ z, g = hh p 0 0 z := by
  obtain ⟨x, y, z, rfl⟩ := hh_surj p g
  rw [Zs, MonoidHom.mem_ker, hphi_hh, Prod.mk_eq_one, ofAdd_eq_one, ofAdd_eq_one]
  constructor
  · rintro ⟨rfl, rfl⟩; exact ⟨z, rfl⟩
  · rintro ⟨w, h⟩
    exact ⟨(hh_inj p h).1, (hh_inj p h).2.1⟩

instance : (Zs p).Normal := by unfold Zs; infer_instance

lemma Zs_center : Zs p ≤ Subgroup.center (Heis p) := by
  intro g hg
  obtain ⟨z, rfl⟩ := (Zs_mem p g).1 hg
  rw [Subgroup.mem_center_iff]
  intro a
  obtain ⟨x, y, w, rfl⟩ := hh_surj p a
  rw [hh_mul, hh_mul]
  congr 1 <;> ring

lemma hh_pow (x y z : ZMod p) (n : ℕ) :
    hh p x y z ^ n = hh p (n * x) (n * y) (n * z + (n.choose 2 : ℕ) * (x * y)) := by
  induction n with
  | zero => simp [hh_one]
  | succ n ih =>
    rw [pow_succ, ih, hh_mul]
    have : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
    rw [this]
    congr 1 <;> push_cast <;> ring

/-- For `p = 2` the group is dihedral of order 8 and `Z` is its centre. -/
lemma heisenberg_two :
    Nonempty (DihedralGroup 4 ≃* Heis 2) ∧ Zs 2 = Subgroup.center (Heis 2) := by
  constructor
  · let a : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) := hu 2 1 1 0
    let b : Matrix.GeneralLinearGroup (Fin 3) (ZMod 2) := hu 2 1 0 0
    let f : DihedralGroup 4 → Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)
      | .r i => a ^ i.val
      | .sr i => b * a ^ i.val
    have fm : ∀ x y, f (x * y) = f x * f y := by decide
    have fi : Function.Injective f := by decide
    have fmem : ∀ x, f x ∈ Heis 2 := by
      rintro (i | i)
      · exact pow_mem (hh 2 1 1 0).2 _
      · exact mul_mem (hh 2 1 0 0).2 (pow_mem (hh 2 1 1 0).2 _)
    let F : DihedralGroup 4 →* Heis 2 :=
      MonoidHom.mk' (fun x => ⟨f x, fmem x⟩) (fun x y => Subtype.ext (fm x y))
    have Fi : Function.Injective F := fun x y h => fi (congrArg Subtype.val h)
    have Fs : Function.Surjective F := by
      intro g
      obtain ⟨x, y, z, rfl⟩ := hh_surj 2 g
      have key : ∀ x y z : ZMod 2, ∃ d, f d = hu 2 x y z := by decide
      obtain ⟨d, hd⟩ := key x y z
      exact ⟨d, Subtype.ext hd⟩
    exact ⟨MulEquiv.ofBijective F ⟨Fi, Fs⟩⟩
  · apply le_antisymm (Zs_center 2)
    intro g hg
    obtain ⟨x, y, z, rfl⟩ := hh_surj 2 g
    rw [Subgroup.mem_center_iff] at hg
    have h1 := hg (hh 2 1 0 0)
    have h2 := hg (hh 2 0 1 0)
    rw [hh_mul, hh_mul] at h1 h2
    have e1 := (hh_inj 2 h1).2.2
    have e2 := (hh_inj 2 h2).2.2
    have y0 : y = 0 := by linear_combination e1
    have x0 : x = 0 := by linear_combination -e2
    exact (Zs_mem 2 _).2 ⟨z, by rw [x0, y0]⟩

/-- x.tech.split-with-a-section.12.solution -/
theorem heisenberg (hp : p.Prime) :
    -- product, centre, quotient
    ((∀ g : Matrix.GeneralLinearGroup (Fin 3) (ZMod p),
        g ∈ Heis p ↔ ∃ x y z, g.val = !![1, x, z; 0, 1, y; 0, 0, 1]) ∧
      (∀ x y z, (hh p x y z).val.val = !![1, x, z; 0, 1, y; 0, 0, 1]) ∧
      (∀ x y z x' y' z', hh p x y z * hh p x' y' z' = hh p (x + x') (y + y') (z + z' + x * y')) ∧
      Function.Surjective (hphi p) ∧ (∀ x y z, hphi p (hh p x y z) =
        (Multiplicative.ofAdd x, Multiplicative.ofAdd y)) ∧ (hphi p).ker = Zs p ∧
      (∀ g, g ∈ Zs p ↔ ∃ z, g = hh p 0 0 z) ∧ (Zs p).Normal ∧ Zs p ≤ Subgroup.center (Heis p) ∧
      Nonempty (Heis p ⧸ Zs p ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))) ∧
    -- no complement
    ((∀ K : Subgroup (Heis p), ¬ Subgroup.IsComplement' (Zs p) K) ∧
      (∀ s : Heis p ⧸ Zs p →* Heis p, ¬ ∀ u, (QuotientGroup.mk (s u) : Heis p ⧸ Zs p) = u) ∧
      (∀ s : Heis p ⧸ Zs p → Heis p, (∀ u, (QuotientGroup.mk (s u) : Heis p ⧸ Zs p) = u) →
        (∀ u v, u * v = v * u →
          ⁅s u, s v⁆ = (s u * s v * (s (u * v))⁻¹) * (s v * s u * (s (v * u))⁻¹)⁻¹) ∧
        (∀ u v : Heis p ⧸ Zs p, u * v = v * u) ∧
        ⁅s (QuotientGroup.mk (hh p 1 0 0)), s (QuotientGroup.mk (hh p 0 1 0))⁆ = hh p 0 0 1) ∧
      hh p 1 0 0 * hh p 0 1 0 = hh p 1 1 1 ∧ hh p 0 1 0 * hh p 1 0 0 = hh p 1 1 0 ∧
      (hh p 1 1 0)⁻¹ = hh p (-1) (-1) 1 ∧
      ⁅hh p 1 0 0, hh p 0 1 0⁆ = hh p 0 0 1 ∧ hh p 0 0 1 ≠ 1 ∧
      (∀ c ∈ Zs p, ∀ c' ∈ Zs p,
        ⁅hh p 1 0 0 * c, hh p 0 1 0 * c'⁆ = ⁅hh p 1 0 0, hh p 0 1 0⁆)) ∧
    -- orders
    ((∀ x y z, ∀ n : ℕ, hh p x y z ^ n =
        hh p (n * x) (n * y) (n * z + (n.choose 2 : ℕ) * (x * y))) ∧
      (p ≠ 2 → (∀ g : Heis p, g ^ p = 1 ∧ (orderOf g = 1 ∨ orderOf g = p)) ∧
        (∀ u : Heis p ⧸ Zs p, u ≠ 1 → orderOf u = p ∧
          ∀ g : Heis p, (QuotientGroup.mk g : Heis p ⧸ Zs p) = u → orderOf g = p) ∧
        (∀ u : Heis p ⧸ Zs p, ∃ g : Heis p,
          (QuotientGroup.mk g : Heis p ⧸ Zs p) = u ∧ orderOf g = orderOf u))) ∧
    -- `p = 2`
    (Nonempty (DihedralGroup 4 ≃* Heis 2) ∧ Zs 2 = Subgroup.center (Heis 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  have surj : Function.Surjective (hphi p) := by
    rintro ⟨a, b⟩
    exact ⟨hh p a.toAdd b.toAdd 0, rfl⟩
  let e : Heis p ⧸ Zs p ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) :=
    QuotientGroup.quotientKerEquivOfSurjective (hphi p) surj
  have comm : ∀ u v : Heis p ⧸ Zs p, u * v = v * u := by
    intro u v
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  have XY : hh p 1 0 0 * hh p 0 1 0 = hh p 1 1 1 := by rw [hh_mul]; congr 1 <;> ring
  have YX : hh p 0 1 0 * hh p 1 0 0 = hh p 1 1 0 := by rw [hh_mul]; congr 1 <;> ring
  have inv : (hh p 1 1 0)⁻¹ = hh p (-1) (-1) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [hh_mul, ← hh_one]; congr 1 <;> ring
  have cXY : ⁅hh p 1 0 0, hh p 0 1 0⁆ = hh p 0 0 1 := by
    rw [commutatorElement_def,
      show hh p 1 0 0 * hh p 0 1 0 * (hh p 1 0 0)⁻¹ * (hh p 0 1 0)⁻¹
        = (hh p 1 0 0 * hh p 0 1 0) * (hh p 0 1 0 * hh p 1 0 0)⁻¹ by group,
      XY, YX, inv, hh_mul]
    congr 1 <;> ring
  have ne1 : hh p 0 0 1 ≠ 1 := by
    intro h
    rw [← hh_one] at h
    exact one_ne_zero (hh_inj p h).2.2
  have central : ∀ c ∈ Zs p, ∀ a : Heis p, a * c = c * a := fun c hc a =>
    Subgroup.mem_center_iff.1 (Zs_center p hc) a
  have inv' : ∀ (a b c c' : Heis p), c ∈ Zs p → c' ∈ Zs p → ⁅a * c, b * c'⁆ = ⁅a, b⁆ := by
    intro a b c c' hc hc'
    have h1 : ∀ x y : Heis p, ∀ d ∈ Zs p, ⁅x * d, y⁆ = ⁅x, y⁆ := by
      intro x y d hd
      simp only [commutatorElement_def, mul_inv_rev]
      rw [mul_assoc x d y, ← central d hd y]
      group
    have h2 : ∀ x y : Heis p, ∀ d ∈ Zs p, ⁅x, y * d⁆ = ⁅x, y⁆ := by
      intro x y d hd
      rw [← commutatorElement_inv, h1 y x d hd, commutatorElement_inv]
    rw [h1 _ _ _ hc, h2 _ _ _ hc']
  have lifts : ∀ s : Heis p ⧸ Zs p → Heis p,
      (∀ u, (QuotientGroup.mk (s u) : Heis p ⧸ Zs p) = u) →
      ⁅s (QuotientGroup.mk (hh p 1 0 0)), s (QuotientGroup.mk (hh p 0 1 0))⁆ = hh p 0 0 1 := by
    intro s hs
    have key : ∀ a : Heis p, ∃ c ∈ Zs p, s (QuotientGroup.mk a) = a * c := by
      intro a
      exact ⟨a⁻¹ * s (QuotientGroup.mk a), QuotientGroup.eq.1 (hs _).symm, by group⟩
    obtain ⟨c, hc, h1⟩ := key (hh p 1 0 0)
    obtain ⟨c', hc', h2⟩ := key (hh p 0 1 0)
    rw [h1, h2, inv' _ _ _ _ hc hc', cXY]
  have nosec : ∀ s : Heis p ⧸ Zs p →* Heis p,
      ¬ ∀ u, (QuotientGroup.mk (s u) : Heis p ⧸ Zs p) = u := by
    intro s hs
    have h := lifts s hs
    rw [← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.2 (comm _ _), map_one] at h
    exact ne1 h.symm
  have nocomp : ∀ K : Subgroup (Heis p), ¬ Subgroup.IsComplement' (Zs p) K := by
    intro K hK
    let f : K →* Heis p ⧸ Zs p := (QuotientGroup.mk' (Zs p)).comp K.subtype
    have fb : Function.Bijective f := by
      constructor
      · rw [injective_iff_map_eq_one]
        intro k hk
        have : (k : Heis p) ∈ (⊥ : Subgroup (Heis p)) :=
          hK.disjoint.le_bot ⟨(QuotientGroup.eq_one_iff _).1 hk, k.2⟩
        exact Subtype.ext this
      · intro u
        induction u using QuotientGroup.induction_on with
        | _ g =>
          obtain ⟨⟨⟨z, hz⟩, ⟨k, hk⟩⟩, h⟩ := hK.2 g
          simp only at h
          refine ⟨⟨k, hk⟩, ?_⟩
          show (QuotientGroup.mk k : Heis p ⧸ Zs p) = QuotientGroup.mk g
          rw [QuotientGroup.eq, ← h, ← central z hz k, inv_mul_cancel_left]
          exact hz
    let q := MulEquiv.ofBijective f fb
    exact nosec (K.subtype.comp q.symm.toMonoidHom) (fun u => q.apply_symm_apply u)
  refine ⟨⟨fun g => Iff.rfl, fun _ _ _ => rfl, hh_mul p, surj, hphi_hh p, rfl, Zs_mem p,
      inferInstance, Zs_center p, ⟨e⟩⟩,
    ⟨nocomp, nosec, fun s hs => ⟨fun u v huv => ?_, comm, lifts s hs⟩, XY, YX, inv, cXY, ne1,
      fun c hc c' hc' => inv' _ _ _ _ hc hc'⟩, ⟨hh_pow p, ?_⟩, heisenberg_two⟩
  · rw [← huv, commutatorElement_def]
    group
  intro p2
  have odd : Odd p := hp.odd_of_ne_two p2
  have ch : ((p.choose 2 : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact hp.dvd_choose_self two_ne_zero (lt_of_le_of_ne hp.two_le (Ne.symm p2))
  have gp : ∀ g : Heis p, g ^ p = 1 := by
    intro g
    obtain ⟨x, y, z, rfl⟩ := hh_surj p g
    rw [hh_pow, ch, ZMod.natCast_self, ← hh_one]
    congr 1 <;> ring
  have go : ∀ g : Heis p, orderOf g = 1 ∨ orderOf g = p := fun g =>
    (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one (gp g))
  have qo : ∀ u : Heis p ⧸ Zs p, u ≠ 1 → orderOf u = p := by
    intro u hu1
    refine orderOf_eq_prime ?_ hu1
    induction u using QuotientGroup.induction_on with
    | _ g => rw [← QuotientGroup.mk_pow, gp, QuotientGroup.mk_one]
  have lo : ∀ u : Heis p ⧸ Zs p, u ≠ 1 → ∀ g : Heis p,
      (QuotientGroup.mk g : Heis p ⧸ Zs p) = u → orderOf g = p := by
    intro u hu1 g hg
    rcases go g with h | h
    · rw [orderOf_eq_one_iff] at h
      exact absurd (by rw [← hg, h, QuotientGroup.mk_one]) hu1
    · exact h
  refine ⟨fun g => ⟨gp g, go g⟩, fun u hu1 => ⟨qo u hu1, lo u hu1⟩, fun u => ?_⟩
  by_cases h : u = 1
  · exact ⟨1, by rw [h, QuotientGroup.mk_one], by rw [h, orderOf_one, orderOf_one]⟩
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective u
    exact ⟨g, hg, by rw [lo u h g hg, qo u h]⟩

end Heisenberg

/-! ### Exercise 15: signed permutation matrices -/

section Signed

open Matrix

variable {n : ℕ}

def M (d : Fin n → ℤˣ) (σ : Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if i = σ j then (d i : ℤ) else 0

lemma M_mul (d e : Fin n → ℤˣ) (σ τ : Perm (Fin n)) :
    M d σ * M e τ = M (fun i => d i * e (σ⁻¹ i)) (σ * τ) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ j)]
  · simp only [M, of_apply, if_true, Perm.mul_apply]
    by_cases h : i = σ (τ j)
    · subst h; simp
    · simp [h]
  · intro k _ hk
    simp [M, hk]
  · simp

lemma M_one : M (fun _ => 1) (1 : Perm (Fin n)) = 1 := by
  ext i j
  simp only [M, of_apply, Matrix.one_apply, Perm.one_apply, Units.val_one]
  congr

lemma M_inj {d e : Fin n → ℤˣ} {σ τ : Perm (Fin n)} (h : M d σ = M e τ) : d = e ∧ σ = τ := by
  have key : ∀ j, σ j = τ j ∧ d (σ j) = e (σ j) := by
    intro j
    have := congrFun (congrFun h (σ j)) j
    simp only [M, of_apply, if_true] at this
    by_cases c : σ j = τ j
    · rw [if_pos c] at this
      exact ⟨c, Units.ext this⟩
    · rw [if_neg c] at this
      exact absurd this (Units.ne_zero _)
  refine ⟨funext fun i => ?_, Equiv.ext fun j => (key j).1⟩
  simpa using (key (σ.symm i)).2

def mu (d : Fin n → ℤˣ) (σ : Perm (Fin n)) : (Matrix (Fin n) (Fin n) ℤ)ˣ :=
  ⟨M d σ, M (fun i => d (σ i)) σ⁻¹,
    by rw [M_mul, mul_inv_cancel, ← M_one]; congr 1; funext i; simp [Int.units_mul_self],
    by rw [M_mul, inv_mul_cancel, ← M_one]; congr 1; funext i; simp [Int.units_mul_self]⟩

def Pm (σ : Perm (Fin n)) : Matrix (Fin n) (Fin n) ℤ := M (fun _ => 1) σ

lemma M_diag (d : Fin n → ℤˣ) (σ : Perm (Fin n)) :
    M d σ = diagonal (fun i => (d i : ℤ)) * Pm σ := by
  ext i j
  simp [Pm, M, diagonal_mul]

lemma Pm_single (σ : Perm (Fin n)) (j : Fin n) :
    Pm σ *ᵥ Pi.single j 1 = Pi.single (σ j) 1 := by
  funext i
  simp [Pm, M, Pi.single_apply]

lemma det_Pm (σ : Perm (Fin n)) : (Pm σ).det = (Perm.sign σ : ℤ) := by
  have : Pm σ = (1 : Matrix (Fin n) (Fin n) ℤ).submatrix (σ⁻¹ : Perm (Fin n)) id := by
    ext i j
    simp only [Pm, M, of_apply, submatrix_apply, Matrix.one_apply, id_eq, Units.val_one,
      Perm.inv_eq_iff_eq]
  rw [this, det_permute, det_one, mul_one, Perm.sign_inv]
  simp

lemma det_M (d : Fin n → ℤˣ) (σ : Perm (Fin n)) :
    (M d σ).det = ((Perm.sign σ * ∏ i, d i : ℤˣ) : ℤ) := by
  rw [M_diag, det_mul, det_diagonal, det_Pm, Units.val_mul, Units.coe_prod, mul_comm]

lemma det_M_one (d : Fin n → ℤˣ) (σ : Perm (Fin n)) :
    (M d σ).det = 1 ↔ ∏ i, d i = Perm.sign σ := by
  rw [det_M, Units.val_eq_one, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self, eq_comm]

/-- the signed permutation matrices -/
def Wf (n : ℕ) : Subgroup (Matrix (Fin n) (Fin n) ℤ)ˣ where
  carrier := {g | ∃ d σ, g = mu d σ}
  one_mem' := ⟨fun _ => 1, 1, Units.ext M_one.symm⟩
  mul_mem' := by
    rintro a b ⟨d, σ, rfl⟩ ⟨e, τ, rfl⟩
    exact ⟨_, _, Units.ext (M_mul d e σ τ)⟩
  inv_mem' := by
    rintro a ⟨d, σ, rfl⟩
    exact ⟨_, _, Units.ext rfl⟩

def wf (d : Fin n → ℤˣ) (σ : Perm (Fin n)) : Wf n := ⟨mu d σ, d, σ, rfl⟩

lemma wf_surj (g : Wf n) : ∃ d σ, g = wf d σ := by
  obtain ⟨d, σ, h⟩ := g.2
  exact ⟨d, σ, Subtype.ext h⟩

lemma wf_mul (d e : Fin n → ℤˣ) (σ τ : Perm (Fin n)) :
    wf d σ * wf e τ = wf (fun i => d i * e (σ⁻¹ i)) (σ * τ) :=
  Subtype.ext (Units.ext (M_mul d e σ τ))

lemma wf_inj {d e : Fin n → ℤˣ} {σ τ : Perm (Fin n)} (h : wf d σ = wf e τ) : d = e ∧ σ = τ :=
  M_inj (congrArg (fun g : Wf n => g.val.val) h)

noncomputable def qf (g : Wf n) : Perm (Fin n) := (wf_surj g).choose_spec.choose

lemma qf_wf (d : Fin n → ℤˣ) (σ : Perm (Fin n)) : qf (wf d σ) = σ :=
  (wf_inj (wf_surj (wf d σ)).choose_spec.choose_spec).2.symm

noncomputable def Q (n : ℕ) : Wf n →* Perm (Fin n) :=
  MonoidHom.mk' qf (by
    intro a b
    obtain ⟨d, σ, rfl⟩ := wf_surj a
    obtain ⟨e, τ, rfl⟩ := wf_surj b
    rw [wf_mul, qf_wf, qf_wf, qf_wf])

lemma Q_wf (d : Fin n → ℤˣ) (σ : Perm (Fin n)) : Q n (wf d σ) = σ := qf_wf d σ

/-- the signed permutation matrices of determinant 1 -/
def Wp (n : ℕ) : Subgroup (Wf n) where
  carrier := {g | g.val.val.det = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    show (a.val.val * b.val.val).det = 1
    rw [det_mul, show a.val.val.det = 1 from ha, show b.val.val.det = 1 from hb, one_mul]
  inv_mem' := fun {a} ha => by
    have h : a.val.val * (a⁻¹).val.val = 1 := a.val.mul_inv
    have := congrArg det h
    rw [det_mul, show a.val.val.det = 1 from ha, one_mul, det_one] at this
    exact this

def wp (d : Fin n → ℤˣ) (σ : Perm (Fin n)) (h : ∏ i, d i = Perm.sign σ) : Wp n :=
  ⟨wf d σ, (det_M_one d σ).2 h⟩

lemma wp_surj (g : Wp n) : ∃ d σ, ∃ h : ∏ i, d i = Perm.sign σ, g = wp d σ h := by
  obtain ⟨d, σ, e⟩ := wf_surj g.1
  have h : (wf d σ).val.val.det = 1 := e ▸ g.2
  exact ⟨d, σ, (det_M_one d σ).1 h, Subtype.ext e⟩

noncomputable def P (n : ℕ) : Wp n →* Perm (Fin n) := (Q n).comp (Wp n).subtype

lemma P_wp (d : Fin n → ℤˣ) (σ : Perm (Fin n)) (h) : P n (wp d σ h) = σ := Q_wf d σ

lemma P_surj (hn : 1 ≤ n) : Function.Surjective (P n) := by
  intro σ
  let z : Fin n := ⟨0, hn⟩
  have h : ∏ i, Function.update (fun _ : Fin n => (1 : ℤˣ)) z (Perm.sign σ) i = Perm.sign σ := by
    rw [Finset.prod_update_of_mem (Finset.mem_univ z)]
    simp
  exact ⟨wp _ σ h, P_wp _ _ _⟩

lemma P_ker (g : Wp n) : g ∈ (P n).ker ↔
    ∃ d : Fin n → ℤˣ, ∏ i, d i = 1 ∧ g.val.val.val = diagonal (fun i => (d i : ℤ)) := by
  have diag : ∀ d : Fin n → ℤˣ, M d 1 = diagonal (fun i => (d i : ℤ)) := by
    intro d
    rw [M_diag, show Pm (1 : Perm (Fin n)) = 1 from M_one, mul_one]
  obtain ⟨d, σ, h, rfl⟩ := wp_surj g
  rw [MonoidHom.mem_ker, P_wp]
  constructor
  · rintro rfl
    exact ⟨d, by simpa using h, diag d⟩
  · rintro ⟨e, _, he⟩
    have : M d σ = M e 1 := by rw [diag e]; exact he
    exact (M_inj this).2

lemma card_ker (hn : 1 ≤ n) : Nat.card (P n).ker = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : ∀ t : Fin m → ℤˣ, ∏ i, (Fin.cons (∏ j, t j) t : Fin (m + 1) → ℤˣ) i =
      Perm.sign (1 : Perm (Fin (m + 1))) := by
    intro t
    rw [Fin.prod_cons, map_one, Int.units_mul_self]
  let f : (Fin m → ℤˣ) → (P (m + 1)).ker := fun t =>
    ⟨wp (Fin.cons (∏ j, t j) t) 1 (hp t), by rw [MonoidHom.mem_ker, P_wp]⟩
  have fb : Function.Bijective f := by
    constructor
    · intro a b h
      have h' : wf (Fin.cons (∏ j, a j) a : Fin (m + 1) → ℤˣ) 1 =
          wf (Fin.cons (∏ j, b j) b) 1 := congrArg (fun g => g.val.val) h
      have := (wf_inj h').1
      funext i
      simpa using congrFun this i.succ
    · rintro ⟨g, hg⟩
      obtain ⟨d, σ, h, rfl⟩ := wp_surj g
      rw [MonoidHom.mem_ker, P_wp] at hg
      subst hg
      refine ⟨Fin.tail d, Subtype.ext (Subtype.ext ?_)⟩
      show wf (Fin.cons (∏ j, Fin.tail d j) (Fin.tail d)) 1 = wf d 1
      have h0 : d 0 = ∏ j, Fin.tail d j := by
        rw [map_one, Fin.prod_univ_succ, mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h
        exact h
      rw [← h0, Fin.cons_self_tail]
  rw [← Nat.card_eq_of_bijective f fb, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_units_int, Fintype.card_fin, Nat.add_sub_cancel]

lemma card_Wp (hn : 1 ≤ n) : Nat.card (Wp n) = 2 ^ (n - 1) * n.factorial := by
  rw [← (P n).ker.card_mul_index, Subgroup.index_ker, card_ker hn,
    MonoidHom.range_eq_top.2 (P_surj hn), Subgroup.card_top, Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

/-- a section of `P n`, read as a family of signs -/
lemma section_data (s : Perm (Fin n) →* Wp n) (hs : (P n).comp s = MonoidHom.id _) :
    ∃ D : Perm (Fin n) → Fin n → ℤˣ, (∀ σ, (s σ).val.val.val = M (D σ) σ) ∧
      (∀ σ, ∏ i, D σ i = Perm.sign σ) ∧
      (∀ σ τ i, D (σ * τ) i = D σ i * D τ (σ⁻¹ i)) := by
  have : ∀ σ, ∃ d : Fin n → ℤˣ, ∃ h : ∏ i, d i = Perm.sign σ, s σ = wp d σ h := by
    intro σ
    obtain ⟨d, τ, h, e⟩ := wp_surj (s σ)
    have : τ = σ := by
      have := DFunLike.congr_fun hs σ
      rwa [MonoidHom.comp_apply, e, P_wp] at this
    subst this
    exact ⟨d, h, e⟩
  choose D h e using this
  refine ⟨D, fun σ => by rw [e σ]; rfl, h, fun σ τ i => ?_⟩
  have m := map_mul s σ τ
  rw [e, e σ, e τ] at m
  have m' := congrArg (fun g : Wp n => g.val) m
  have m'' : wf (D (σ * τ)) (σ * τ) = wf (D σ) σ * wf (D τ) τ := m'
  rw [wf_mul] at m''
  exact congrFun (wf_inj m'').1 i

lemma relations (D : Perm (Fin n) → Fin n → ℤˣ) (hp : ∀ σ, ∏ i, D σ i = Perm.sign σ)
    (hc : ∀ σ τ i, D (σ * τ) i = D σ i * D τ (σ⁻¹ i)) (a b : Fin n) (hab : a ≠ b) :
    D (swap a b) a * D (swap a b) b = 1 ∧
    ∏ i ∈ Finset.univ \ {a, b}, D (swap a b) i = -1 ∧
    ∀ k l : Fin n, k ∉ ({a, b} : Finset (Fin n)) → l ∉ ({a, b} : Finset (Fin n)) →
      D (swap a b) k = D (swap a b) l := by
  have one : ∀ i, D 1 i = 1 := by
    intro i
    have := hc 1 1 i
    simpa using this
  have h1 : D (swap a b) a * D (swap a b) b = 1 := by
    have := hc (swap a b) (swap a b) a
    rw [Equiv.swap_mul_self, one, swap_inv, swap_apply_left] at this
    exact this.symm
  refine ⟨h1, ?_, ?_⟩
  · have h := hp (swap a b)
    rw [← Finset.prod_sdiff (Finset.subset_univ {a, b}), Finset.prod_pair hab, h1, mul_one,
      Perm.sign_swap hab] at h
    exact h
  · intro k l hk hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk hl
    by_cases kl : k = l
    · rw [kl]
    have com : swap a b * swap k l = swap k l * swap a b := by
      have := mul_swap_eq_swap_mul (swap a b) k l
      rwa [swap_apply_of_ne_of_ne hk.1 hk.2, swap_apply_of_ne_of_ne hl.1 hl.2] at this
    have e1 := hc (swap k l) (swap a b) k
    have e2 := hc (swap a b) (swap k l) k
    rw [swap_inv, swap_apply_left] at e1
    rw [swap_inv, swap_apply_of_ne_of_ne hk.1 hk.2] at e2
    rw [← com, e2, mul_comm] at e1
    exact mul_left_cancel e1

lemma no_section (hn : 2 ≤ n) (ev : Even n) (s : Perm (Fin n) →* Wp n)
    (hs : (P n).comp s = MonoidHom.id _) : False := by
  obtain ⟨D, _, hp, hc⟩ := section_data s hs
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  obtain ⟨_, h2, h3⟩ := relations D hp hc a b hab
  set S := Finset.univ \ ({a, b} : Finset (Fin n)) with hS
  have cS : S.card = n - 2 := by
    rw [hS, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hab,
      Finset.card_univ, Fintype.card_fin]
  have mem : ∀ k ∈ S, k ∉ ({a, b} : Finset (Fin n)) := fun k hk => (Finset.mem_sdiff.1 hk).2
  rcases S.eq_empty_or_nonempty with h | ⟨k, hk⟩
  · rw [h, Finset.prod_empty] at h2
    exact absurd h2 (by decide)
  · rw [Finset.prod_congr rfl (g := fun _ => D (swap a b) k)
        (fun l hl => h3 l k (mem l hl) (mem k hk)), Finset.prod_const, cS] at h2
    obtain ⟨m, hm⟩ : Even (n - 2) := by
      obtain ⟨m, hm⟩ := ev
      exact ⟨m - 1, by omega⟩
    rw [hm, pow_add, Int.units_mul_self] at h2
    exact absurd h2 (by decide)

lemma sign_pow_odd (ε : ℤˣ) (h : Odd n) : ε ^ n = ε := by
  obtain ⟨m, rfl⟩ := h
  rw [pow_succ, pow_mul, Int.units_sq, one_pow, one_mul]

lemma odd_section (h : Odd n) :
    ∃ s : Perm (Fin n) →* Wp n, (P n).comp s = MonoidHom.id _ ∧
      ∀ σ, (s σ).val.val.val = (Perm.sign σ : ℤ) • Pm σ := by
  have hp : ∀ σ : Perm (Fin n), ∏ _i : Fin n, Perm.sign σ = Perm.sign σ := by
    intro σ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sign_pow_odd _ h]
  refine ⟨MonoidHom.mk' (fun σ => wp (fun _ => Perm.sign σ) σ (hp σ)) (fun σ τ => ?_), ?_, ?_⟩
  · apply Subtype.ext
    show wf _ (σ * τ) = wf _ σ * wf _ τ
    rw [wf_mul]
    congr 1
    funext _
    rw [map_mul]
  · exact MonoidHom.ext fun σ => P_wp (fun _ => Perm.sign σ) σ (hp σ)
  · intro σ
    ext i j
    show M (fun _ => Perm.sign σ) σ i j = _
    simp [Pm, M, mul_ite]

/-- the classification of the sign cocycles with product one, for odd `n` -/
lemma cocycle {n : ℕ} (hn : Odd n) (z a b : Fin n) (haz : a ≠ z) (hbz : b ≠ z) (hab : a ≠ b)
    (e : Perm (Fin n) → Fin n → ℤˣ)
    (hc : ∀ σ τ i, e (σ * τ) i = e σ i * e τ (σ⁻¹ i)) (hp : ∀ σ, ∏ i, e σ i = 1) :
    ∃ m : Fin n → ℤˣ, m z = 1 ∧ ∀ σ i, e σ i = m i * m (σ⁻¹ i) := by
  have one : ∀ i, e 1 i = 1 := by
    intro i
    have := hc 1 1 i
    simpa using this
  set m : Fin n → ℤˣ := fun k => e (swap z k) k with hm
  have mz : m z = 1 := by
    show e (swap z z) z = 1
    rw [swap_self]; exact one z
  have mz' : ∀ j, e (swap z j) z = m j := by
    intro j
    have := hc (swap z j) (swap z j) j
    rw [Equiv.swap_mul_self, one, swap_inv, swap_apply_right, eq_comm, mul_eq_one_iff_eq_inv,
      Int.units_inv_eq_self] at this
    exact this.symm
  have gen : ∀ σ k, e σ k = m k * m (σ⁻¹ k) * e (swap z k * σ * swap z (σ⁻¹ k)) z := by
    intro σ k
    set j := σ⁻¹ k with hj
    set h := swap z k * σ * swap z j with hh
    have hz : h z = z := by
      rw [hh, Perm.mul_apply, Perm.mul_apply, swap_apply_left, hj]
      simp
    have hz' : h⁻¹ z = z := by rw [Perm.inv_eq_iff_eq, hz]
    have dec : σ = swap z k * (h * swap z j) := by
      rw [hh]
      simp only [mul_assoc, Equiv.swap_mul_self, mul_one, swap_mul_self_mul]
    conv_lhs => rw [dec]
    rw [hc, hc, swap_inv, swap_apply_right, hz', mz']
    show m k * (e h z * m j) = m k * m j * e h z
    rw [mul_comm (e h z), mul_assoc]
  have sw : ∀ a b : Fin n, a ≠ z → b ≠ z → a ≠ b → e (swap a b) z = 1 := by
    intro a b haz hbz hab
    have conj : ∀ a b : Fin n, a ≠ z → b ≠ z → a ≠ b →
        swap z a * swap a b * swap z b = swap a b := by
      intro a b haz hbz hab
      have := mul_swap_eq_swap_mul (swap a b) z b
      rw [swap_apply_of_ne_of_ne haz.symm hbz.symm, swap_apply_right] at this
      rw [← this, mul_assoc, Equiv.swap_mul_self, mul_one]
    set c := e (swap a b) z with hc0
    have val : ∀ k, e (swap a b) k = c * (if k = a ∨ k = b then m a * m b else 1) := by
      intro k
      rw [gen (swap a b) k, swap_inv]
      by_cases ka : k = a
      · subst ka
        rw [swap_apply_left, conj k b haz hbz hab, if_pos (Or.inl rfl), mul_comm]
      by_cases kb : k = b
      · subst kb
        rw [swap_apply_right, swap_comm a k, conj k a hbz haz hab.symm, swap_comm k a,
          if_pos (Or.inr rfl), mul_comm (m k), mul_comm]
      rw [swap_apply_of_ne_of_ne ka kb, Int.units_mul_self, one_mul, if_neg (not_or.2 ⟨ka, kb⟩),
        mul_one]
      congr 1
      by_cases kz : k = z
      · rw [kz, swap_self]
        congr 1
      · have := mul_swap_eq_swap_mul (swap z k) a b
        rw [swap_apply_of_ne_of_ne haz (Ne.symm ka), swap_apply_of_ne_of_ne hbz (Ne.symm kb)]
          at this
        rw [this, mul_assoc, Equiv.swap_mul_self, mul_one]
    have h := hp (swap a b)
    rw [Finset.prod_congr rfl (fun k _ => val k), Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, sign_pow_odd _ hn,
      show (∏ k : Fin n, if k = a ∨ k = b then m a * m b else 1) = 1 from ?_, mul_one] at h
    · exact h
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      show Finset.univ.filter (fun k => k = a ∨ k = b) = {a, b} by ext; simp,
      Finset.card_pair hab, Int.units_sq]
  have stab : ∀ f : Perm {x : Fin n // x ≠ z}, e (Perm.ofSubtype f) z = 1 := by
    intro f
    induction f using Perm.swap_induction_on with
    | one => rw [map_one]; exact one z
    | swap_mul f x y hxy ih =>
      rw [map_mul, hc, Perm.ofSubtype_swap_eq, sw _ _ x.2 y.2 (fun h => hxy (Subtype.ext h)),
        swap_inv, swap_apply_of_ne_of_ne x.2.symm y.2.symm, ih, one_mul]
  have fixz : ∀ h : Perm (Fin n), h z = z → e h z = 1 := by
    intro h hz
    have inv : ∀ x, x ≠ z ↔ h x ≠ z := by
      intro x
      constructor
      · intro hx hc; exact hx (h.injective (hc.trans hz.symm))
      · intro hx hc; exact hx (by rw [hc, hz])
    have : Perm.ofSubtype (h.subtypePerm (p := fun x => x ≠ z) (fun x => (inv x).symm)) = h :=
      Perm.ofSubtype_subtypePerm _ (fun x hx hc => hx (by rw [hc, hz]))
    rw [← this]; exact stab _
  refine ⟨m, mz, fun σ i => ?_⟩
  rw [gen σ i, fixz, mul_one]
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_left]
  simp

lemma count_odd (hn : Odd n) (h3 : 3 ≤ n) :
    Nat.card {s : Perm (Fin n) →* Wp n // (P n).comp s = MonoidHom.id _} = 2 ^ (n - 1) := by
  let z : Fin n := ⟨0, by omega⟩
  let a : Fin n := ⟨1, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  have haz : a ≠ z := by simp [a, z]
  have hbz : b ≠ z := by simp [b, z]
  have hab : a ≠ b := by simp [a, b]
  let xt (t : {i : Fin n // i ≠ z} → ℤˣ) : Fin n → ℤˣ :=
    fun i => if h : i = z then 1 else t ⟨i, h⟩
  have xtz : ∀ t, xt t z = 1 := fun t => dif_pos rfl
  have pr : ∀ (m : Fin n → ℤˣ) (σ : Perm (Fin n)),
      ∏ i, Perm.sign σ * m i * m (σ⁻¹ i) = Perm.sign σ := by
    intro m σ
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, sign_pow_odd _ hn, Equiv.prod_comp σ⁻¹ m, mul_assoc,
      Int.units_mul_self, mul_one]
  have alg : ∀ u v x y w : ℤˣ, u * v * x * w = u * x * y * (v * y * w) := by decide
  let S (m : Fin n → ℤˣ) : Perm (Fin n) →* Wp n :=
    MonoidHom.mk' (fun σ => wp (fun i => Perm.sign σ * m i * m (σ⁻¹ i)) σ (pr m σ))
      (fun σ τ => by
        apply Subtype.ext
        show wf _ (σ * τ) = wf _ σ * wf _ τ
        rw [wf_mul]
        congr 1
        funext i
        rw [map_mul, _root_.mul_inv_rev, Perm.mul_apply]
        exact alg _ _ _ _ _)
  have hS : ∀ m, (P n).comp (S m) = MonoidHom.id _ := fun m => MonoidHom.ext fun σ =>
    P_wp (fun i => Perm.sign σ * m i * m (σ⁻¹ i)) σ (pr m σ)
  let F (t : {i : Fin n // i ≠ z} → ℤˣ) :
      {s : Perm (Fin n) →* Wp n // (P n).comp s = MonoidHom.id _} := ⟨S (xt t), hS _⟩
  have Fb : Function.Bijective F := by
    constructor
    · intro t t' h
      funext ⟨i, hi⟩
      have h1 : S (xt t) (swap i z) = S (xt t') (swap i z) :=
        DFunLike.congr_fun (congrArg Subtype.val h) _
      have h2 : wf (fun k => Perm.sign (swap i z) * xt t k * xt t ((swap i z)⁻¹ k)) (swap i z) =
          wf (fun k => Perm.sign (swap i z) * xt t' k * xt t' ((swap i z)⁻¹ k)) (swap i z) :=
        congrArg Subtype.val h1
      have h4 := congrFun (wf_inj h2).1 i
      rw [swap_inv, swap_apply_left, xtz, xtz, mul_one, mul_one] at h4
      have h5 := mul_left_cancel h4
      simpa [xt, hi] using h5
    · rintro ⟨s, hs⟩
      obtain ⟨D, hv, hp, hc⟩ := section_data s hs
      let e : Perm (Fin n) → Fin n → ℤˣ := fun σ i => Perm.sign σ * D σ i
      have ec : ∀ σ τ i, e (σ * τ) i = e σ i * e τ (σ⁻¹ i) := by
        intro σ τ i
        show Perm.sign (σ * τ) * D (σ * τ) i = _
        rw [map_mul, hc]
        exact mul_mul_mul_comm _ _ _ _
      have ep : ∀ σ, ∏ i, e σ i = 1 := by
        intro σ
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          sign_pow_odd _ hn, hp, Int.units_mul_self]
      obtain ⟨m, mz, hm⟩ := cocycle hn z a b haz hbz hab e ec ep
      refine ⟨fun i => m i.1, Subtype.ext (MonoidHom.ext fun σ => ?_)⟩
      have em : xt (fun i => m i.1) = m := by
        funext i
        by_cases h : i = z
        · rw [h, mz]; exact xtz (fun i => m i.1)
        · simp [xt, h]
      show S (xt (fun i => m i.1)) σ = s σ
      rw [em]
      apply Subtype.ext
      apply Subtype.ext
      apply Units.ext
      rw [hv]
      show M _ σ = M _ σ
      congr 1
      funext i
      rw [mul_assoc, ← hm]
      show Perm.sign σ * (Perm.sign σ * D σ i) = D σ i
      rw [← mul_assoc, Int.units_mul_self, one_mul]
  have cz : Fintype.card {i : Fin n // i ≠ z} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [← Nat.card_eq_of_bijective F Fb, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_units_int, cz]

lemma cube (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.transpose * A = 1 ∧ A.det = 1 ∧
      ∀ v : Fin n → ℝ, (∀ i, v i = 1 ∨ v i = -1) → ∀ i, (A *ᵥ v) i = 1 ∨ (A *ᵥ v) i = -1) ↔
    ∃ g : Wp n, A = g.val.val.val.map (Int.castRingHom ℝ) := by
  constructor
  · rintro ⟨orth, det1, vert⟩
    have orth' : A * A.transpose = 1 := mul_eq_one_comm.1 orth
    have row : ∀ i, ∃ j, (A i j = 1 ∨ A i j = -1) ∧ ∀ k, k ≠ j → A i k = 0 := by
      intro i
      have sq : ∑ j, A i j ^ 2 = 1 := by
        have := congrFun (congrFun orth' i) i
        simpa [Matrix.mul_apply, pow_two] using this
      have ab : ∑ j, |A i j| = 1 := by
        have h := vert (fun j => if 0 ≤ A i j then 1 else -1)
          (fun j => by split <;> simp) i
        have e : (A *ᵥ fun j => if 0 ≤ A i j then 1 else -1) i = ∑ j, |A i j| := by
          show ∑ j, A i j * (if 0 ≤ A i j then (1:ℝ) else -1) = ∑ j, |A i j|
          apply Finset.sum_congr rfl
          intro j _
          show A i j * (if 0 ≤ A i j then 1 else -1) = |A i j|
          split
          · rw [mul_one, abs_of_nonneg (by assumption)]
          · rw [mul_neg_one, abs_of_neg (by linarith)]
        rw [e] at h
        rcases h with h | h
        · exact h
        · have : (0 : ℝ) ≤ ∑ j, |A i j| := Finset.sum_nonneg fun j _ => abs_nonneg _
          linarith
      have le1 : ∀ j, |A i j| ≤ 1 := fun j =>
        ab ▸ Finset.single_le_sum (f := fun j => |A i j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ j)
      have nn : ∀ j ∈ Finset.univ, 0 ≤ |A i j| - A i j ^ 2 := by
        intro j _
        rw [← sq_abs]
        nlinarith [abs_nonneg (A i j), le1 j]
      have z0 : ∑ j, (|A i j| - A i j ^ 2) = 0 := by
        rw [Finset.sum_sub_distrib, ab, sq, sub_self]
      have each := (Finset.sum_eq_zero_iff_of_nonneg nn).1 z0
      have vals : ∀ j, A i j ≠ 0 → |A i j| = 1 := by
        intro j hj
        have h := each j (Finset.mem_univ j)
        rw [← sq_abs] at h
        have : |A i j| * (1 - |A i j|) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (abs_eq_zero.1 h) hj
        · linarith
      have ex : ∃ j, A i j ≠ 0 := by
        by_contra h
        push Not at h
        simp [h] at ab
      obtain ⟨j, hj⟩ := ex
      refine ⟨j, (abs_eq zero_le_one).1 (vals j hj), fun k hk => ?_⟩
      by_contra hk0
      have : ({j, k} : Finset (Fin n)).sum (fun l => |A i l|) ≤ ∑ l, |A i l| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => abs_nonneg _)
      rw [Finset.sum_pair (Ne.symm hk), ab, vals j hj, vals k hk0] at this
      linarith
    choose c hc h0 using row
    have cinj : Function.Injective c := by
      intro i i' h
      by_contra ne
      have := congrFun (congrFun orth' i) i'
      rw [Matrix.one_apply_ne ne, Matrix.mul_apply, Finset.sum_eq_single (c i)] at this
      · rw [transpose_apply] at this
        have b := hc i'
        rw [← h] at b
        rcases hc i with x | x <;> rcases b with y | y <;> rw [x, y] at this <;> norm_num at this
      · intro k _ hk
        rw [h0 i k hk, zero_mul]
      · simp
    let c' : Perm (Fin n) := Equiv.ofBijective c (Finite.injective_iff_bijective.1 cinj)
    have sg : ∀ i, ∃ d : ℤˣ, A i (c i) = ((d : ℤ) : ℝ) := by
      intro i
      rcases hc i with x | x
      · exact ⟨1, by simp [x]⟩
      · exact ⟨-1, by simp [x]⟩
    choose d hd using sg
    let σ : Perm (Fin n) := c'.symm
    have eA : A = (M d σ).map (Int.castRingHom ℝ) := by
      ext i j
      have iff : i = σ j ↔ j = c i := by
        show i = c'.symm j ↔ j = c' i
        rw [Equiv.eq_symm_apply, eq_comm]
      by_cases h : j = c i
      · simp [M, iff.2 h]
        rw [← iff.2 h, h, hd]
      · rw [h0 i j h]
        simp [M, mt iff.1 h]
    have dz : (M d σ).det = 1 := by
      have : ((M d σ).det : ℝ) = 1 := by
        rw [← det1]
        conv_rhs => rw [eA]
        exact RingHom.map_det (Int.castRingHom ℝ) (M d σ)
      exact_mod_cast this
    exact ⟨wp d σ ((det_M_one d σ).1 dz), eA⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨d, σ, h, rfl⟩ := wp_surj g
    show ((M d σ).map (Int.castRingHom ℝ)).transpose * (M d σ).map (Int.castRingHom ℝ) = 1 ∧
      ((M d σ).map (Int.castRingHom ℝ)).det = 1 ∧ _
    have tr : (M d σ).transpose = M (fun i => d (σ i)) σ⁻¹ := by
      ext i j
      simp only [M, transpose_apply, of_apply]
      by_cases c : j = σ i
      · rw [if_pos c, if_pos (by rw [c]; simp), c]
      · rw [if_neg c, if_neg]
        intro e
        exact c (by rw [e]; simp)
    refine ⟨?_, ?_, fun v hv i => ?_⟩
    · have : (M d σ).transpose * M d σ = 1 := by rw [tr]; exact (mu d σ).inv_mul
      rw [← transpose_map, ← Matrix.map_mul, this]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    · have := RingHom.map_det (Int.castRingHom ℝ) (M d σ)
      rw [(det_M_one d σ).2 h, map_one] at this
      exact this.symm
    · have e : ((M d σ).map (Int.castRingHom ℝ) *ᵥ v) i = ((d i : ℤ) : ℝ) * v (σ⁻¹ i) := by
        show ∑ j, ((M d σ i j : ℤ) : ℝ) * v j = _
        rw [Finset.sum_eq_single (σ⁻¹ i)]
        · simp [M]
        · intro j _ hj
          have : i ≠ σ j := fun e => hj (by rw [e]; simp)
          simp [M, this]
        · simp
      show ((M d σ).map (Int.castRingHom ℝ) *ᵥ v) i = 1 ∨
        ((M d σ).map (Int.castRingHom ℝ) *ᵥ v) i = -1
      rw [e]
      rcases Int.units_eq_one_or (d i) with x | x <;> rcases hv (σ⁻¹ i) with y | y <;>
        rw [x, y] <;> norm_num

/-- The experiment at `n = 2`. -/
lemma signed_two :
    ∃ R : Wp 2, R.val.val.val = !![0, -1; 1, 0] ∧ P 2 R = swap 0 1 ∧ orderOf R = 4 ∧
      (∀ g : Wp 2, g ∈ Subgroup.zpowers R) ∧
      (∀ g : Wp 2, g.val.val.val = 1 ∨ g.val.val.val = -1 ∨
        g.val.val.val = !![0, -1; 1, 0] ∨ g.val.val.val = -!![0, -1; 1, 0]) ∧
      (∀ g : Wp 2, P 2 g = swap 0 1 →
        (g.val.val.val = !![0, -1; 1, 0] ∨ g.val.val.val = -!![0, -1; 1, 0]) ∧ orderOf g = 4) := by
  have hR : ∏ i, ![(-1 : ℤˣ), 1] i = Perm.sign (swap (0 : Fin 2) 1) := by decide
  let R : Wp 2 := wp ![-1, 1] (swap 0 1) hR
  have Rv : R.val.val.val = !![0, -1; 1, 0] := by
    show M ![-1, 1] (swap 0 1) = _
    decide
  have key : ∀ (d : Fin 2 → ℤˣ) (σ : Perm (Fin 2)), ∏ i, d i = Perm.sign σ →
      (σ = 1 ∧ (M d σ = 1 ∨ M d σ = -1)) ∨
      (σ = swap 0 1 ∧ (M d σ = !![0, -1; 1, 0] ∨ M d σ = -!![0, -1; 1, 0])) := by decide
  have all : ∀ g : Wp 2, (P 2 g = 1 ∧ (g.val.val.val = 1 ∨ g.val.val.val = -1)) ∨
      (P 2 g = swap 0 1 ∧
        (g.val.val.val = !![0, -1; 1, 0] ∨ g.val.val.val = -!![0, -1; 1, 0])) := by
    intro g
    obtain ⟨d, σ, h, rfl⟩ := wp_surj g
    rw [P_wp]
    exact key d σ h
  have val : ∀ (g : Wp 2) (k : ℕ), (g ^ k).val.val.val = g.val.val.val ^ k := fun g k => by simp
  have ext : ∀ g h : Wp 2, g.val.val.val = h.val.val.val → g = h := fun g h e =>
    Subtype.ext (Subtype.ext (Units.ext e))
  have o4 : ∀ g : Wp 2, g.val.val.val = !![0, -1; 1, 0] ∨ g.val.val.val = -!![0, -1; 1, 0] →
      orderOf g = 4 := by
    intro g hg
    have : orderOf g = 2 ^ (1 + 1) := by
      apply orderOf_eq_prime_pow
      · intro h
        have h' := congrArg (fun x : Wp 2 => x.val.val.val) h
        simp only [val] at h'
        rcases hg with e | e <;> rw [e] at h' <;>
          exact absurd h' (show ¬ _ = (1 : Matrix (Fin 2) (Fin 2) ℤ) by decide)
      · apply ext
        rw [val]
        show _ = (1 : Matrix (Fin 2) (Fin 2) ℤ)
        rcases hg with e | e <;> rw [e] <;> decide
    simpa using this
  refine ⟨R, Rv, P_wp _ _ _, o4 R (Or.inl Rv), ?_, ?_, ?_⟩
  · intro g
    have mem : ∀ k : ℕ, g.val.val.val = !![0, -1; 1, 0] ^ k → g ∈ Subgroup.zpowers R := by
      intro k h
      have : g = R ^ k := ext _ _ (by rw [val, Rv]; exact h)
      rw [this]; exact Subgroup.npow_mem_zpowers _ _
    rcases all g with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · exact mem 0 (by rw [h]; decide)
    · exact mem 2 (by rw [h]; decide)
    · exact mem 1 (by rw [h]; decide)
    · exact mem 3 (by rw [h]; decide)
  · intro g
    rcases all g with ⟨_, h | h⟩ | ⟨_, h | h⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]
  · intro g hg
    rcases all g with ⟨h1, _⟩ | ⟨_, h⟩
    · rw [h1] at hg
      exact absurd hg (by decide)
    · exact ⟨h, o4 g h⟩

/-- x.tech.split-with-a-section.15.solution -/
theorem signed_permutations (n : ℕ) (hn : 2 ≤ n) :
    ∃ (W Wfull : Subgroup (Matrix (Fin n) (Fin n) ℤ)ˣ) (π : W →* Perm (Fin n))
      (q : Wfull →* Perm (Fin n)),
    -- the matrices `P σ` and the groups
    (∀ (σ : Perm (Fin n)) (j : Fin n), Pm σ *ᵥ Pi.single j 1 = Pi.single (σ j) 1) ∧
    (∀ g, g ∈ Wfull ↔ ∃ (d : Fin n → ℤˣ) (σ : Perm (Fin n)),
      (g : Matrix (Fin n) (Fin n) ℤ) = diagonal (fun i => (d i : ℤ)) * Pm σ) ∧
    (∀ g, g ∈ W ↔ g ∈ Wfull ∧ (g : Matrix (Fin n) (Fin n) ℤ).det = 1) ∧
    (∀ (d : Fin n → ℤˣ) (σ : Perm (Fin n)),
      (diagonal (fun i => (d i : ℤ)) * Pm σ).det = 1 ↔ ∏ i, d i = Perm.sign σ) ∧
    (∀ (g : W) (d : Fin n → ℤˣ) (σ : Perm (Fin n)),
      g.val.val = diagonal (fun i => (d i : ℤ)) * Pm σ → π g = σ) ∧
    (∀ (g : Wfull) (d : Fin n → ℤˣ) (σ : Perm (Fin n)),
      g.val.val = diagonal (fun i => (d i : ℤ)) * Pm σ → q g = σ) ∧
    -- set-up
    (∀ (e : Fin n → ℤ) (σ : Perm (Fin n)), Pm σ * diagonal e * Pm σ⁻¹ = diagonal (fun i => e (σ⁻¹ i))) ∧
    Function.Surjective π ∧
    (∀ g, g ∈ π.ker ↔ ∃ d : Fin n → ℤˣ, ∏ i, d i = 1 ∧
      g.val.val = diagonal (fun i => (d i : ℤ))) ∧
    Nat.card π.ker = 2 ^ (n - 1) ∧
    -- the answer
    ((∃ s : Perm (Fin n) →* W, π.comp s = MonoidHom.id _) ↔ Odd n) ∧
    (Odd n → ∃ s : Perm (Fin n) →* W, π.comp s = MonoidHom.id _ ∧
      ∀ σ, (s σ).val.val = (Perm.sign σ : ℤ) • Pm σ) ∧
    -- the number of homomorphic sections
    (Odd n → 3 ≤ n → Nat.card {s : Perm (Fin n) →* W // π.comp s = MonoidHom.id _}
      = 2 ^ (n - 1)) ∧
    (Even n → Nat.card {s : Perm (Fin n) →* W // π.comp s = MonoidHom.id _} = 0) ∧
    -- the steps for a section `σ ↦ D σ * P σ`
    (∀ s : Perm (Fin n) →* W, π.comp s = MonoidHom.id _ → ∀ D : Perm (Fin n) → Fin n → ℤˣ,
      (∀ σ, (s σ).val.val = diagonal (fun i => (D σ i : ℤ)) * Pm σ) →
      (∀ σ, ∏ i, D σ i = Perm.sign σ) ∧
      ∀ a b : Fin n, a ≠ b → D (swap a b) a * D (swap a b) b = 1 ∧
        ∏ i ∈ Finset.univ \ {a, b}, D (swap a b) i = -1 ∧
        ∀ k l : Fin n, k ∉ ({a, b} : Finset (Fin n)) → l ∉ ({a, b} : Finset (Fin n)) →
          D (swap a b) k = D (swap a b) l) ∧
    -- the full group and the subgroup with `det D = 1`
    ((∀ g, g ∈ q.ker ↔ ∃ d : Fin n → ℤˣ, g.val.val = diagonal (fun i => (d i : ℤ))) ∧
      (∃ s : Perm (Fin n) →* Wfull, q.comp s = MonoidHom.id _ ∧ ∀ σ, (s σ).val.val = Pm σ) ∧
      (∃ H : Subgroup (Matrix (Fin n) (Fin n) ℤ)ˣ,
        (∀ g, g ∈ H ↔ ∃ (d : Fin n → ℤˣ) (σ : Perm (Fin n)), ∏ i, d i = 1 ∧
          (g : Matrix (Fin n) (Fin n) ℤ) = diagonal (fun i => (d i : ℤ)) * Pm σ) ∧
        ∃ s : Perm (Fin n) →* H, ∀ σ, (s σ).val.val = Pm σ)) ∧
    (∀ σ : Perm (Fin n), (Pm σ).det = (Perm.sign σ : ℤ) ∧
      (-Pm σ).det = (-1) ^ n * (Perm.sign σ : ℤ)) ∧
    (Odd n → (∃ g : Wfull, g.val.val = -1) ∧ (-1 : Matrix (Fin n) (Fin n) ℤ).det = -1 ∧
      ∃ e : W × ℤˣ ≃* Wfull, ∀ x, (e x).val.val = (x.2 : ℤ) • x.1.val.val) ∧
    Nat.card W = 2 ^ (n - 1) * n.factorial ∧
    -- `W` is the rotation group of the cube
    (∀ A : Matrix (Fin n) (Fin n) ℝ,
      (A.transpose * A = 1 ∧ A.det = 1 ∧
        ∀ v : Fin n → ℝ, (∀ i, v i = 1 ∨ v i = -1) → ∀ i, (A *ᵥ v) i = 1 ∨ (A *ᵥ v) i = -1) ↔
      ∃ g : W, A = g.val.val.map (Int.castRingHom ℝ)) ∧
    -- the experiment at `n = 2`; `Wp 2` is this group `W` for `n = 2`, and `P 2` is `π`
    (∃ R : Wp 2, R.val.val.val = !![0, -1; 1, 0] ∧ P 2 R = swap 0 1 ∧ orderOf R = 4 ∧
      (∀ g : Wp 2, g ∈ Subgroup.zpowers R) ∧
      (∀ g : Wp 2, g.val.val.val = 1 ∨ g.val.val.val = -1 ∨
        g.val.val.val = !![0, -1; 1, 0] ∨ g.val.val.val = -!![0, -1; 1, 0]) ∧
      (∀ g : Wp 2, P 2 g = swap 0 1 →
        (g.val.val.val = !![0, -1; 1, 0] ∨ g.val.val.val = -!![0, -1; 1, 0]) ∧ orderOf g = 4)) := by
  have n1 : 1 ≤ n := by omega
  -- `W` as a subgroup of the matrices themselves
  let W := (Wp n).map (Wf n).subtype
  let ψ : Wp n ≃* W := (Wp n).equivMapOfInjective (Wf n).subtype (Wf n).subtype_injective
  have ψv : ∀ g : Wp n, (ψ g).val = g.val.val := fun g => rfl
  have ψv' : ∀ g : W, (ψ.symm g).val.val = g.val := by
    intro g
    rw [← ψv, ψ.apply_symm_apply]
  let π : W →* Perm (Fin n) := (P n).comp ψ.symm.toMonoidHom
  have πψ : ∀ g, π (ψ g) = P n g := fun g => by
    show P n (ψ.symm (ψ g)) = _
    rw [ψ.symm_apply_apply]
  -- sections of `π` and of `P n` correspond
  let tr : {s : Perm (Fin n) →* W // π.comp s = MonoidHom.id _} ≃
      {s : Perm (Fin n) →* Wp n // (P n).comp s = MonoidHom.id _} :=
    { toFun := fun s => ⟨ψ.symm.toMonoidHom.comp s.1, s.2⟩
      invFun := fun s => ⟨ψ.toMonoidHom.comp s.1, by
        refine MonoidHom.ext fun σ => ?_
        show π (ψ (s.1 σ)) = σ
        rw [πψ]; exact DFunLike.congr_fun s.2 σ⟩
      left_inv := fun s => Subtype.ext (MonoidHom.ext fun σ => ψ.apply_symm_apply _)
      right_inv := fun s => Subtype.ext (MonoidHom.ext fun σ => ψ.symm_apply_apply _) }
  have md : ∀ (d : Fin n → ℤˣ) σ, diagonal (fun i => (d i : ℤ)) * Pm σ = M d σ :=
    fun d σ => (M_diag d σ).symm
  have noS : Even n → ∀ s : Perm (Fin n) →* W, π.comp s ≠ MonoidHom.id _ := by
    intro ev s hs
    let t := tr ⟨s, hs⟩
    exact no_section hn ev t.1 t.2
  have oddS : Odd n → ∃ s : Perm (Fin n) →* W, π.comp s = MonoidHom.id _ ∧
      ∀ σ, (s σ).val.val = (Perm.sign σ : ℤ) • Pm σ := by
    intro h
    obtain ⟨s, hs, hv⟩ := odd_section h
    exact ⟨_, (tr.symm ⟨s, hs⟩).2, fun σ => hv σ⟩
  refine ⟨W, Wf n, π, Q n, Pm_single, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, oddS, ?_, ?_, ?_,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, signed_two⟩
  · intro g
    simp only [md]
    constructor
    · rintro ⟨d, σ, rfl⟩; exact ⟨d, σ, rfl⟩
    · rintro ⟨d, σ, h⟩; exact ⟨d, σ, Units.ext h⟩
  · intro g
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨g, h1⟩, h2, rfl⟩
  · intro d σ
    rw [md]; exact det_M_one d σ
  · intro g d σ h
    rw [md] at h
    have hp : ∏ i, d i = Perm.sign σ := by
      apply (det_M_one d σ).1
      rw [← h, ← ψv']
      exact (ψ.symm g).2
    have : g = ψ (wp d σ hp) := Subtype.ext (Units.ext h)
    rw [this, πψ, P_wp]
  · intro g d σ h
    rw [md] at h
    have : g = wf d σ := Subtype.ext (Units.ext h)
    rw [this, Q_wf]
  · intro e σ
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ⁻¹ j)]
    · rw [mul_diagonal]
      by_cases h : i = j
      · subst h; simp [Pm, M]
      · have : i ≠ σ (σ⁻¹ j) := by simpa using h
        simp only [Pm, M, of_apply, if_neg this, zero_mul, diagonal_apply_ne _ h]
    · intro k _ hk
      have : k ≠ σ⁻¹ j := hk
      simp only [Pm, M, of_apply, if_neg this, mul_zero]
    · simp
  · intro σ
    obtain ⟨g, hg⟩ := P_surj n1 σ
    exact ⟨ψ g, by rw [πψ, hg]⟩
  · intro g
    have : g ∈ π.ker ↔ ψ.symm g ∈ (P n).ker := Iff.rfl
    rw [this, P_ker]
    simp only [ψv']
  · have e : π.ker = (P n).ker.map ψ.toMonoidHom := by
      ext g
      constructor
      · intro h
        exact ⟨ψ.symm g, h, ψ.apply_symm_apply g⟩
      · rintro ⟨x, hx, rfl⟩
        show π (ψ x) = 1
        rw [πψ]; exact hx
    rw [e, Subgroup.card_map_of_injective ψ.injective, card_ker n1]
  · constructor
    · rintro ⟨s, hs⟩
      rcases Nat.even_or_odd n with h | h
      · exact absurd hs (noS h s)
      · exact h
    · intro h
      obtain ⟨s, hs, _⟩ := oddS h
      exact ⟨s, hs⟩
  · intro h h3
    rw [Nat.card_congr tr, count_odd h h3]
  · intro ev
    have : IsEmpty {s : Perm (Fin n) →* W // π.comp s = MonoidHom.id _} :=
      ⟨fun s => noS ev s.1 s.2⟩
    exact Nat.card_of_isEmpty
  · intro s hs D hD
    obtain ⟨D', hv, hp, hc⟩ := section_data (tr ⟨s, hs⟩).1 (tr ⟨s, hs⟩).2
    have : D = D' := by
      funext σ
      have h1 := hD σ
      rw [md] at h1
      have h2 := hv σ
      rw [show ((tr ⟨s, hs⟩).1 σ).val.val.val = (s σ).val.val from
        congrArg Units.val (ψv' (s σ))] at h2
      exact (M_inj (h1.symm.trans h2)).1
    subst this
    exact ⟨hp, fun a b hab => relations D hp hc a b hab⟩
  · intro g
    obtain ⟨d, σ, rfl⟩ := wf_surj g
    rw [MonoidHom.mem_ker, Q_wf]
    have d1 : ∀ d : Fin n → ℤˣ, M d 1 = diagonal (fun i => (d i : ℤ)) := by
      intro d
      rw [M_diag, show Pm (1 : Perm (Fin n)) = 1 from M_one, mul_one]
    constructor
    · rintro rfl; exact ⟨d, d1 d⟩
    · rintro ⟨e, he⟩
      have : M d σ = M e 1 := by rw [d1]; exact he
      exact (M_inj this).2
  · refine ⟨MonoidHom.mk' (fun σ => wf (fun _ => 1) σ) (fun σ τ => ?_),
      MonoidHom.ext fun σ => Q_wf _ _, fun σ => rfl⟩
    rw [wf_mul]
    simp
  · let H : Subgroup (Matrix (Fin n) (Fin n) ℤ)ˣ :=
      { carrier := {g | ∃ d σ, ∏ i, d i = 1 ∧ g = mu d σ}
        one_mem' := ⟨fun _ => 1, 1, by simp, Units.ext M_one.symm⟩
        mul_mem' := by
          rintro a b ⟨d, σ, hd, rfl⟩ ⟨e, τ, he, rfl⟩
          refine ⟨_, _, ?_, Units.ext (M_mul d e σ τ)⟩
          rw [Finset.prod_mul_distrib, Equiv.prod_comp σ⁻¹ e, hd, he, one_mul]
        inv_mem' := by
          rintro a ⟨d, σ, hd, rfl⟩
          refine ⟨fun i => d (σ i), σ⁻¹, ?_, Units.ext rfl⟩
          rw [Equiv.prod_comp σ d, hd] }
    refine ⟨H, fun g => ?_, ?_⟩
    · simp only [md]
      constructor
      · rintro ⟨d, σ, hd, rfl⟩; exact ⟨d, σ, hd, rfl⟩
      · rintro ⟨d, σ, hd, h⟩; exact ⟨d, σ, hd, Units.ext h⟩
    · refine ⟨MonoidHom.mk' (fun σ => ⟨mu (fun _ => 1) σ, _, σ, by simp, rfl⟩) (fun σ τ => ?_),
        fun σ => rfl⟩
      apply Subtype.ext
      apply Units.ext
      show M _ (σ * τ) = M _ σ * M _ τ
      rw [M_mul]
      simp
  · intro σ
    refine ⟨det_Pm σ, ?_⟩
    rw [det_neg, det_Pm, Fintype.card_fin]
  · intro odd
    have dneg : (-1 : Matrix (Fin n) (Fin n) ℤ).det = -1 := by
      rw [det_neg, det_one, mul_one, Fintype.card_fin, odd.neg_one_pow]
    have sm : ∀ (ε : ℤˣ) (d : Fin n → ℤˣ) σ,
        (ε : ℤ) • M d σ = M (fun i => ε * d i) σ := by
      intro ε d σ
      ext i j
      simp [M, mul_ite]
    have neg : ∀ (ε : ℤˣ), (fun _ : Fin n => ε) = fun _ => ε := fun _ => rfl
    refine ⟨⟨wf (fun _ => -1) 1, ?_⟩, dneg, ?_⟩
    · show M (fun _ => -1) 1 = -1
      have := sm (-1) (fun _ : Fin n => 1) 1
      rw [M_one] at this
      simpa using this.symm
    have mem : ∀ (x : W × ℤˣ), ∃ h : Wf n, h.val.val = (x.2 : ℤ) • x.1.val.val := by
      intro x
      obtain ⟨d, σ, hp, e⟩ := wp_surj (ψ.symm x.1)
      refine ⟨wf (fun i => x.2 * d i) σ, ?_⟩
      have : x.1.val.val = M d σ := by rw [← ψv', e]; rfl
      rw [this, sm]; rfl
    choose f hf using mem
    have fm : ∀ x y, f (x * y) = f x * f y := by
      intro x y
      apply Subtype.ext
      apply Units.ext
      show (f (x * y)).val.val = (f x).val.val * (f y).val.val
      rw [hf, hf, hf, smul_mul_smul_comm]
      rfl
    let F : W × ℤˣ →* Wf n := MonoidHom.mk' f fm
    have Fb : Function.Bijective F := by
      constructor
      · rw [injective_iff_map_eq_one]
        rintro ⟨g, ε⟩ h
        have h' : (ε : ℤ) • g.val.val = 1 := by
          rw [← hf (g, ε), show f (g, ε) = 1 from h]; rfl
        have dg : g.val.val.det = 1 := by rw [← ψv']; exact (ψ.symm g).2
        have he : ε = 1 := by
          have := congrArg det h'
          rw [det_smul, dg, mul_one, det_one, Fintype.card_fin, ← Units.val_pow_eq_pow_val,
            sign_pow_odd _ odd, Units.val_eq_one] at this
          exact this
        subst he
        rw [Units.val_one, one_smul] at h'
        rw [Prod.mk_eq_one]
        exact ⟨Subtype.ext (Units.ext h'), rfl⟩
      · intro h
        obtain ⟨d, σ, rfl⟩ := wf_surj h
        set ε : ℤˣ := Perm.sign σ * ∏ i, d i with hε
        have hp : ∏ i, ε * d i = Perm.sign σ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            sign_pow_odd _ odd, hε, mul_assoc, Int.units_mul_self, mul_one]
        refine ⟨(ψ (wp (fun i => ε * d i) σ hp), ε), ?_⟩
        apply Subtype.ext
        apply Units.ext
        show (f _).val.val = M d σ
        rw [hf]
        show (ε : ℤ) • M (fun i => ε * d i) σ = M d σ
        rw [sm]
        congr 1
        funext i
        rw [← mul_assoc, Int.units_mul_self, one_mul]
    exact ⟨MulEquiv.ofBijective F Fb, fun x => hf x⟩
  · rw [← Nat.card_congr ψ.toEquiv, card_Wp n1]
  · intro A
    rw [cube]
    constructor
    · rintro ⟨g, rfl⟩; exact ⟨ψ g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨ψ.symm g, by rw [ψv']⟩

end Signed

end Arche.Lessons.Sol.L8.B82
