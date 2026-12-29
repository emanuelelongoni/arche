import Mathlib
import Arche.Lessons.LowDegree.BaerSum
import Arche.Lessons.Permutations.FinitaryAlternating
import Arche.Lessons.Permutations.FinitaryInSymmetric

/-! Certificates for worked solutions of exercises and witnesses of false claims (batch B05). -/

namespace Arche.Lessons.Sol.First.B05

open Matrix

/-! ### `x.grp.order.lattice.09.solution` -/

/-- `x.grp.order.lattice.09.solution`: the missing step 3, and the whole argument around it. -/
theorem latticeMissingStep {L : Type*} [CompleteLattice L] (f : L → L) (hf : Monotone f) :
    f (f (sInf {x | f x ≤ x})) ≤ f (sInf {x | f x ≤ x}) ∧
    f (sInf {x | f x ≤ x}) ∈ {x | f x ≤ x} ∧
    sInf {x | f x ≤ x} ≤ f (sInf {x | f x ≤ x}) ∧
    f (sInf {x | f x ≤ x}) = sInf {x | f x ≤ x} := by
  set m := sInf {x | f x ≤ x} with hm
  have step2 : f m ≤ m := le_sInf fun x hx => le_trans (hf (sInf_le hx)) hx
  have step3 : f (f m) ≤ f m := hf step2
  have step4 : m ≤ f m := sInf_le step3
  exact ⟨step3, step3, step4, le_antisymm step2 step4⟩

/-! ### `grp.actions.false-number-of-classes-divides-order.witness` -/

lemma classes_of_comm {G : Type*} [Group G] (h : ∀ a b : G, a * b = b * a) :
    Nat.card (ConjClasses G) = Nat.card G := by
  have inj : Function.Injective (ConjClasses.mk : G → ConjClasses G) := by
    intro a b hab
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab)
    rw [h c a, mul_inv_cancel_right] at hc
    exact hc
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj, ConjClasses.mk_surjective⟩)).symm

lemma small_nonabelian (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 7)
    (hc : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card G = 6 ∧ Nonempty (G ≃* Equiv.Perm (Fin 3)) ∧ Nat.card (ConjClasses G) = 3 := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have prime_case : ∀ p, p.Prime → Nat.card G = p → False := by
    intro p hp hG
    have : Fact p.Prime := ⟨hp⟩
    have : IsCyclic G := isCyclic_of_prime_card hG
    exact hc fun a b => (IsCyclic.commGroup (α := G)).mul_comm a b
  have six : Nat.card G = 6 := by
    have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
        Nat.card G = 5 ∨ Nat.card G = 6 ∨ Nat.card G = 7 := by omega
    rcases this with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
      exact (hc fun a b => Subsingleton.elim _ _).elim
    · exact (prime_case 2 Nat.prime_two h2).elim
    · exact (prime_case 3 Nat.prime_three h3).elim
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h4' : Nat.card G = 2 ^ 2 := by rw [h4]; rfl
      exact (hc fun a b => (IsPGroup.commGroupOfCardEqPrimeSq (p := 2) h4').mul_comm a b).elim
    · exact (prime_case 5 Nat.prime_five h5).elim
    · exact h6
    · exact (prime_case 7 (by norm_num) h7).elim
  have : Fintype G := Fintype.ofFinite G
  have index4 : 4 ≤ (Subgroup.center G).index := by
    have hz : Subgroup.center G ≠ ⊤ := by
      intro top
      apply hc
      intro a b
      have : b ∈ Subgroup.center G := top ▸ Subgroup.mem_top b
      exact Subgroup.mem_center_iff.mp this a
    have ne1 : (Subgroup.center G).index ≠ 1 := mt Subgroup.index_eq_one.mp hz
    have ne0 : (Subgroup.center G).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have noncyc : ¬ IsCyclic (G ⧸ Subgroup.center G) := by
      intro cyc
      have : IsMulCommutative G := isMulCommutative_of_isCyclic_quotient_center_self G
      exact hc fun a b => this.is_comm.comm a b
    have ne2 : (Subgroup.center G).index ≠ 2 := by
      intro h2
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact noncyc (isCyclic_of_prime_card (p := 2) h2)
    have ne3 : (Subgroup.center G).index ≠ 3 := by
      intro h3
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact noncyc (isCyclic_of_prime_card (p := 3) h3)
    omega
  have zdiv := Subgroup.card_mul_index (Subgroup.center G)
  have z1 : Nat.card (Subgroup.center G) = 1 := by
    have zpos : 0 < Nat.card (Subgroup.center G) := Nat.card_pos
    have : Nat.card (Subgroup.center G) * 4 ≤ 6 := by
      rw [← six, ← zdiv]; exact Nat.mul_le_mul_left _ index4
    omega
  have bot : Subgroup.center G = ⊥ := Subgroup.card_eq_one.mp z1
  have three : Nat.card (ConjClasses G) ≤ 3 := by
    classical
    have two : 2 * (ConjClasses.noncenter G).ncard + Nat.card (Subgroup.center G)
        ≤ Nat.card G := by
      have c := Group.nat_card_center_add_sum_card_noncenter_eq_card G
      rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)] at c
      have : ∑ x ∈ (Set.toFinite (ConjClasses.noncenter G)).toFinset, 2 ≤
          ∑ x ∈ (Set.toFinite (ConjClasses.noncenter G)).toFinset, Nat.card x.carrier := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        rw [Nat.card_coe_set_eq]
        exact Set.one_lt_ncard_iff_nontrivial.mpr hx
      rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_eq_toFinset_card] at this
      omega
    have center : (ConjClasses.noncenter G)ᶜ.ncard = Nat.card (Subgroup.center G) := by
      rw [← (ConjClasses.mk_bijOn G).image_eq,
        (ConjClasses.mk_bijOn G).injOn.ncard_image, ← Nat.card_coe_set_eq]
      rfl
    have split := Set.ncard_add_ncard_compl (ConjClasses.noncenter G)
    omega
  have ge : 3 ≤ Nat.card (ConjClasses G) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [six]; norm_num)
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [six]; norm_num)
    have ord : ∀ x y : G, ConjClasses.mk x = ConjClasses.mk y → orderOf x = orderOf y := by
      intro x y hxy
      obtain ⟨c, hcx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
      rw [← hcx]
      exact (orderOf_injective (MulAut.conj c).toMonoidHom (MulAut.conj c).injective x).symm
    let f : Fin 3 → ConjClasses G := fun i => ConjClasses.mk (![1, a, b] i)
    have finj : Function.Injective f := by
      intro i j hij
      have o := ord _ _ hij
      fin_cases i <;> fin_cases j <;> simp [ha, hb] at o ⊢
    simpa using Nat.card_le_card_of_injective f finj
  refine ⟨six, ?_, by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [six]; norm_num)
  set H := Subgroup.zpowers a with hH
  have cH : Nat.card H = 2 := by rw [hH, Nat.card_zpowers, ha]
  have iH : H.index = 3 := by
    have := Subgroup.card_mul_index H
    rw [cH, six] at this
    omega
  have core : H.normalCore = ⊥ := by
    by_contra ne
    have le := H.normalCore_le
    have c1 : Nat.card H.normalCore ≠ 1 := mt Subgroup.card_eq_one.mp ne
    have cdvd := Subgroup.card_dvd_of_le le
    rw [cH] at cdvd
    have c2 : Nat.card H.normalCore = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp cdvd with h | h
      · exact (c1 h).elim
      · exact h
    have eq : H.normalCore = H := Subgroup.eq_of_le_of_card_ge le (by omega)
    have nH : H.Normal := eq ▸ inferInstance
    have aH : a ∈ H := Subgroup.mem_zpowers a
    have a1 : a ≠ 1 := by
      intro e; rw [e, orderOf_one] at ha; norm_num at ha
    have central : a ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have mem := nH.conj_mem a aH g
      have : g * a * g⁻¹ = a := by
        obtain ⟨x, y, _, all⟩ := Nat.card_eq_two_iff.mp cH
        have two : ∀ u : H, u = 1 ∨ u = ⟨a, aH⟩ := by
          intro u
          have m : ∀ v : H, v = x ∨ v = y := fun v => by
            have : v ∈ ({x, y} : Set H) := all ▸ Set.mem_univ v
            simpa using this
          have ne1 : (⟨a, aH⟩ : H) ≠ 1 := fun e => a1 (congrArg Subtype.val e)
          rcases m u with h1 | h1 <;> rcases m 1 with h2 | h2 <;> rcases m ⟨a, aH⟩ with h3 | h3 <;>
            first
              | exact Or.inl (h1.trans h2.symm)
              | exact Or.inr (h1.trans h3.symm)
              | exact (ne1 (h3.trans h2.symm)).elim
        rcases two ⟨_, mem⟩ with e | e
        · exact (a1 (conj_eq_one_iff.mp (congrArg Subtype.val e))).elim
        · exact congrArg Subtype.val e
      exact mul_inv_eq_iff_eq_mul.mp this
    rw [bot] at central
    exact a1 (Subgroup.mem_bot.mp central)
  have inj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
    rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, core]
  have cQ : Nat.card (G ⧸ H) = 3 := iH
  have bij : Function.Bijective (MulAction.toPermHom G (G ⧸ H)) := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨inj, ?_⟩
    rw [Nat.card_perm, cQ, six]
    rfl
  exact ⟨(MulEquiv.ofBijective _ bij).trans
    (Finite.equivFinOfCardEq cQ).permCongrHom⟩

lemma classes_dvd_small (G : Type*) [Group G] [Finite G] (h : Nat.card G ≤ 7) :
    Nat.card (ConjClasses G) ∣ Nat.card G := by
  by_cases hc : ∀ a b : G, a * b = b * a
  · rw [classes_of_comm hc]
  obtain ⟨six, _, three⟩ := small_nonabelian G h hc
  rw [three, six]
  norm_num

/-- `grp.actions.false-number-of-classes-divides-order.witness`: `D₄` and `Q₈` have order `8` and
five classes, no group of order at most `7` is a counterexample, and the claim is false. -/
theorem fiveClasses :
    (Nat.card (DihedralGroup 4) = 8 ∧ Nat.card (ConjClasses (DihedralGroup 4)) = 5) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧ Nat.card (ConjClasses (QuaternionGroup 2)) = 5) ∧
    ¬ (5 ∣ 8) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 7 →
      (∀ a b : G, a * b = b * a) ∧ Nat.card (ConjClasses G) = Nat.card G ∨
      Nonempty (G ≃* Equiv.Perm (Fin 3)) ∧ Nat.card (ConjClasses G) = 3) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G ≤ 7 →
      Nat.card (ConjClasses G) ∣ Nat.card G) ∧
    ¬ ∀ (G : Type) [Group G] [Finite G], Nat.card (ConjClasses G) ∣ Nat.card G := by
  have d1 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have d2 : Nat.card (ConjClasses (DihedralGroup 4)) = 5 := by
    rw [Nat.card_eq_fintype_card]; decide
  refine ⟨⟨d1, d2⟩, ⟨?_, ?_⟩, by norm_num, fun G _ _ h => ?_,
    fun G _ _ h => classes_dvd_small G h, fun h => ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · by_cases hc : ∀ a b : G, a * b = b * a
    · exact Or.inl ⟨hc, classes_of_comm hc⟩
    · exact Or.inr (small_nonabelian G h hc).2
  · have := h (DihedralGroup 4)
    rw [d1, d2] at this
    norm_num at this

/-! ### `x.grp.linear.borel-and-bruhat.08.solution` -/

section Bruhat
variable {K : Type*} [Field K] {n : ℕ}

/-- Invertible upper triangular matrices. -/
def Upper (b : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ i j, j < i → b i j = 0) ∧ ∀ i, b i i ≠ 0

/-- The permutation matrix whose column `j` is `e_{w j}`. -/
def permM (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i = w j then 1 else 0

/-- Row `r` holds the lowest non-zero entry of column `j`. -/
def Lowest (M : Matrix (Fin n) (Fin n) K) (j r : Fin n) : Prop :=
  M r j ≠ 0 ∧ ∀ i, r < i → M i j = 0

lemma column (w : Equiv.Perm (Fin n)) (b' : Matrix (Fin n) (Fin n) K) (hb : Upper b') (j : Fin n) :
    (fun i => (permM w * b' : Matrix (Fin n) (Fin n) K) i j) =
      b' j j • (Pi.single (w j) 1 : Fin n → K) +
        ∑ k ∈ Finset.Iio j, b' k j • (Pi.single (w k) 1 : Fin n → K) := by
  funext i
  have expand : (permM w * b' : Matrix (Fin n) (Fin n) K) i j = ∑ k, b' k j * (Pi.single (w k) 1 : Fin n → K) i := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [permM, Pi.single_apply]
  rw [expand, Pi.add_apply, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iic j)), ← Finset.Iio_insert,
    Finset.sum_insert (by simp)]
  intro k _ hk
  rw [hb.1 k j (by simpa using hk), zero_mul]

lemma left_keeps (b M : Matrix (Fin n) (Fin n) K) (hb : Upper b) (j r : Fin n)
    (h : Lowest M j r) : Lowest (b * M) j r := by
  have entry : ∀ i, r ≤ i → (b * M) i j = b i i * M i j := by
    intro i hi
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
    rcases lt_or_gt_of_ne hk with lt | gt
    · rw [hb.1 i k lt, zero_mul]
    · rw [h.2 k (lt_of_le_of_lt hi gt), mul_zero]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [entry r le_rfl]
    exact mul_ne_zero (hb.2 r) h.1
  · rw [entry i hi.le, h.2 i hi, mul_zero]

lemma lowest_unique {M : Matrix (Fin n) (Fin n) K} {j r s : Fin n}
    (h : Lowest M j r) (k : Lowest M j s) : r = s := by
  rcases lt_trichotomy r s with lt | eq | gt
  · exact (k.1 (h.2 s lt)).elim
  · exact eq
  · exact (h.1 (k.2 r gt)).elim

/-- Column `j` of `P_w b'` has its lowest non-zero entry in row `w j` exactly when no earlier
column `k` with `b' k j ≠ 0` has `w k > w j`. -/
lemma lowest_column_iff (w : Equiv.Perm (Fin n)) (b' : Matrix (Fin n) (Fin n) K) (hb : Upper b')
    (j : Fin n) :
    Lowest (permM w * b') j (w j) ↔ ∀ k < j, b' k j ≠ 0 → ¬ w j < w k := by
  have entry : ∀ i, (permM w * b' : Matrix (Fin n) (Fin n) K) i j = b' (w.symm i) j := by
    intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single (w.symm i)]
    · simp [permM]
    · intro k _ hk
      have : i ≠ w k := fun h => hk (by simp [h])
      simp [permM, this]
    · simp
  constructor
  · intro h k _ hne hlt
    exact hne (by simpa [entry] using h.2 (w k) hlt)
  · intro h
    refine ⟨by simpa [entry] using hb.2 j, fun i hi => ?_⟩
    rw [entry]
    rcases lt_trichotomy (w.symm i) j with lt | eq | gt
    · by_contra hne
      exact h _ lt hne (by simpa using hi)
    · rw [← eq, Equiv.apply_symm_apply] at hi
      exact (lt_irrefl _ hi).elim
    · exact hb.1 _ _ gt

/-- `x.grp.linear.borel-and-bruhat.08.solution`: steps (2), (3) and (4) are correct, step (5) is
false (witness `n = 2`, `w = 21`), and (6) would follow from (5). -/
theorem bruhatWrongStep (K : Type*) [Field K] :
    -- step (2)
    (∀ (n : ℕ) (w : Equiv.Perm (Fin n)) (b' : Matrix (Fin n) (Fin n) K), Upper b' → ∀ j,
      b' j j ≠ 0 ∧ (fun i => (permM w * b' : Matrix (Fin n) (Fin n) K) i j) =
        b' j j • (Pi.single (w j) 1 : Fin n → K) +
          ∑ k ∈ Finset.Iio j, b' k j • (Pi.single (w k) 1 : Fin n → K)) ∧
    -- step (3)
    (∀ (n : ℕ) (b M : Matrix (Fin n) (Fin n) K), Upper b → ∀ j r,
      Lowest M j r → Lowest (b * M) j r) ∧
    -- step (4)
    (∀ (n : ℕ) (w : Equiv.Perm (Fin (n + 1))) (b b' : Matrix (Fin (n + 1)) (Fin (n + 1)) K),
      Upper b → Upper b' →
      Lowest (permM w * b') 0 (w 0) ∧ Lowest (b * permM w * b') 0 (w 0)) ∧
    -- step (5) is false
    (∃ b b' : Matrix (Fin 2) (Fin 2) K, Upper b ∧ Upper b' ∧
      b * permM (Equiv.swap 0 1) * b' = !![1, 0; 1, 1] ∧
      Lowest (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) 1 1 ∧
      Equiv.swap (0 : Fin 2) 1 1 = 0 ∧
      ¬ Lowest (b * permM (Equiv.swap 0 1) * b') 1 (Equiv.swap (0 : Fin 2) 1 1) ∧
      ¬ Lowest (permM (Equiv.swap 0 1) * b') 1 (Equiv.swap (0 : Fin 2) 1 1)) ∧
    -- the general criterion for the lowest entry of column `j` of `P_w b'`
    (∀ (n : ℕ) (w : Equiv.Perm (Fin n)) (b' : Matrix (Fin n) (Fin n) K), Upper b' → ∀ j,
      (Lowest (permM w * b') j (w j) ↔ ∀ k < j, b' k j ≠ 0 → ¬ w j < w k)) ∧
    -- (6) follows from (5)
    (∀ (n : ℕ) (g : Matrix (Fin n) (Fin n) K) (w w' : Equiv.Perm (Fin n)),
      (∀ j, Lowest g j (w j)) → (∀ j, Lowest g j (w' j)) → w = w') := by
  refine ⟨fun n w b' hb j => ⟨hb.2 j, column w b' hb j⟩,
    fun n b M hb j r h => left_keeps b M hb j r h, ?_, ?_,
    fun n w b' hb j => lowest_column_iff w b' hb j,
    fun n g w w' h h' => Equiv.ext fun j => lowest_unique (h j) (h' j)⟩
  · intro n w b b' hb hb'
    have first : Lowest (permM w * b') 0 (w 0) := by
      have col := column w b' hb' 0
      have empty : Finset.Iio (0 : Fin (n + 1)) = ∅ := by
        ext x; simp
      rw [empty, Finset.sum_empty, add_zero] at col
      refine ⟨?_, fun i hi => ?_⟩
      · rw [congrFun col (w 0)]
        simpa using hb'.2 0
      · rw [congrFun col i]
        simp [hi.ne']
    exact ⟨first, by rw [Matrix.mul_assoc]; exact left_keeps b _ hb 0 _ first⟩
  · refine ⟨!![-1, 1; 0, 1], !![1, 1; 0, 1], ?_⟩
    have hP : (permM (Equiv.swap 0 1) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [permM]
    have hPb : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![1, 1; 0, 1] = !![0, 1; 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hg : (!![-1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K) * permM (Equiv.swap 0 1) *
        !![1, 1; 0, 1] = !![1, 0; 1, 1] := by
      rw [hP, Matrix.mul_assoc, hPb]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have sw : Equiv.swap (0 : Fin 2) 1 1 = 0 := Equiv.swap_apply_right _ _
    refine ⟨⟨fun i j h => ?_, fun i => ?_⟩, ⟨fun i j h => ?_, fun i => ?_⟩, hg, ?_, sw, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at h ⊢
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp at h ⊢
    · fin_cases i <;> simp
    · refine ⟨by simp, fun i hi => ?_⟩
      fin_cases i <;> simp at hi
    · rw [hg, sw]
      intro h
      have := h.2 1 (by decide)
      simp at this
    · rw [hP, hPb, sw]
      intro h
      have := h.2 1 (by decide)
      simp at this

end Bruhat

/-! ### `grp.extensions.false-h2-ignores-the-action.witness` -/

section Cohomology
open Arche.Lessons.LowDegree.BaerSum

/-- The group of order two. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- The non-identity element. -/
abbrev t : C2 := Multiplicative.ofAdd 1

lemma c2_cases (x : C2) : x = 1 ∨ x = t := by
  revert x; decide

lemma t_sq : t * t = 1 := by decide
lemma t_ne : t ≠ 1 := by decide

variable {A : Type*} [AddCommGroup A] [DistribMulAction C2 A]

/-- The cocycle with value `v` at `(t, t)`. -/
def coc (v : A) (hv : t • v = v) : Z2 C2 A :=
  ⟨fun x y => if x = t ∧ y = t then v else 0, by
    refine ⟨fun x => by simp [t_ne.symm], fun x y z => ?_⟩
    rcases c2_cases x with rfl | rfl <;> rcases c2_cases y with rfl | rfl <;>
      rcases c2_cases z with rfl | rfl <;> simp [t_sq, t_ne, t_ne.symm, hv]⟩

lemma coc_self (v : A) (hv : t • v = v) : (coc v hv).1 t t = v := by
  change (if t = t ∧ t = t then v else 0) = v
  simp

lemma value_fixed (f : Z2 C2 A) : t • f.1 t t = f.1 t t := by
  have h := f.2.2 t t t
  rw [t_sq, (f.2.1 t).1, (f.2.1 t).2, add_zero, add_zero] at h
  exact h

lemma z2_ext (f g : Z2 C2 A) (h : f.1 t t = g.1 t t) : f = g := by
  apply Subtype.ext
  funext x y
  rcases c2_cases x with rfl | rfl
  · rw [(f.2.1 y).1, (g.2.1 y).1]
  rcases c2_cases y with rfl | rfl
  · rw [(f.2.1 t).2, (g.2.1 t).2]
  exact h

lemma mem_b2 (f : Z2 C2 A) : f ∈ B2 C2 A ↔ ∃ a : A, f.1 t t = a + t • a := by
  constructor
  · rintro ⟨c, c1, hc⟩
    refine ⟨c t, ?_⟩
    rw [hc, t_sq, c1, sub_zero]
  · rintro ⟨a, ha⟩
    refine ⟨fun x => if x = t then a else 0, by simp [t_ne.symm], fun x y => ?_⟩
    rcases c2_cases x with rfl | rfl
    · rw [(f.2.1 y).1]
      simp [t_ne.symm]
    rcases c2_cases y with rfl | rfl
    · rw [(f.2.1 t).2]
      simp [t_ne.symm]
    simp [ha, t_sq, t_ne.symm]

/-- If every fixed element is a norm, `H²` vanishes. -/
lemma h2_zero (h : ∀ v : A, t • v = v → ∃ a : A, v = a + t • a) : Subsingleton (H2 C2 A) := by
  refine ⟨fun x y => ?_⟩
  have zero : ∀ z : H2 C2 A, z = 0 := by
    intro z
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact (QuotientAddGroup.eq_zero_iff _).mpr ((mem_b2 f).mpr (h _ (value_fixed f)))
  rw [zero x, zero y]

/-- With the trivial action and `2 A = 0`, `H² ≅ A`. -/
noncomputable def h2Trivial (triv : ∀ a : A, t • a = a) (two : ∀ a : A, a + a = 0) :
    H2 C2 A ≃+ A := by
  let e : Z2 C2 A →+ A :=
    { toFun := fun f => f.1 t t, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have inj : Function.Injective e := fun f g h => z2_ext f g h
  have sur : Function.Surjective e := fun v => ⟨coc v (triv v), coc_self v (triv v)⟩
  have bot : B2 C2 A = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    obtain ⟨a, ha⟩ := (mem_b2 f).mp hf
    rw [triv, two] at ha
    exact (AddSubgroup.mem_bot).mpr (inj ha)
  exact (QuotientAddGroup.quotientAddEquivOfEq bot).trans
    (QuotientAddGroup.quotientBot.trans (AddEquiv.ofBijective e ⟨inj, sur⟩))

/-- The trivial action. -/
@[reducible] def trivialAction (M : Type*) [AddCommGroup M] : DistribMulAction C2 M where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- The four-group `(ℤ/2)²`. It is a new type name, so that `t • a` can only mean the action
chosen here (on the product type itself, `Multiplicative (ZMod 2)` would act by translation). -/
def V : Type := ZMod 2 × ZMod 2

instance : AddCommGroup V := inferInstanceAs (AddCommGroup (ZMod 2 × ZMod 2))
instance : DecidableEq V := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))
instance : Fintype V := inferInstanceAs (Fintype (ZMod 2 × ZMod 2))

/-- The element of `V` with coordinates `p`, `q`. -/
def V.mk (p q : ZMod 2) : V := (p, q)

def V.swap (a : V) : V := Prod.swap (α := ZMod 2) (β := ZMod 2) a

/-- `t` swaps the two coordinates. -/
@[reducible] def swapAction : DistribMulAction C2 V where
  smul x a := if x = 1 then a else V.swap a
  one_smul := by decide
  mul_smul := by decide
  smul_zero := by decide
  smul_add := by decide

/-- `a ↦ -a` on the integers. -/
@[reducible] def negAction : DistribMulAction C2 ℤ where
  smul x a := if x = 1 then a else -a
  one_smul _ := rfl
  mul_smul x y a := by
    change (if x * y = 1 then a else -a) =
      if x = 1 then (if y = 1 then a else -a) else -(if y = 1 then a else -a)
    rcases c2_cases x with rfl | rfl <;> rcases c2_cases y with rfl | rfl <;>
      simp [t_sq, t_ne]
  smul_zero x := by
    change (if x = 1 then (0 : ℤ) else -0) = 0
    simp
  smul_add x a b := by
    change (if x = 1 then a + b else -(a + b)) =
      (if x = 1 then a else -a) + (if x = 1 then b else -b)
    split_ifs
    · rfl
    · exact neg_add a b

lemma trivial_V :
    letI := trivialAction V
    Nonempty (H2 C2 V ≃+ V) := by
  letI := trivialAction V
  exact ⟨h2Trivial (fun _ => rfl) (by decide)⟩

lemma swap_V :
    letI := swapAction
    Subsingleton (H2 C2 V) := by
  letI := swapAction
  apply h2_zero
  decide

lemma trivial_Z :
    letI := trivialAction ℤ
    Nat.card (H2 C2 ℤ) = 2 := by
  letI := trivialAction ℤ
  let e : Z2 C2 ℤ →+ ZMod 2 :=
    { toFun := fun f => (f.1 t t : ZMod 2), map_zero' := Int.cast_zero,
      map_add' := fun _ _ => Int.cast_add _ _ }
  have ker : B2 C2 ℤ = e.ker := by
    ext f
    rw [mem_b2, AddMonoidHom.mem_ker]
    change (∃ a : ℤ, f.1 t t = a + a) ↔ (f.1 t t : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨a, ha⟩; rw [ha]; omega
    · intro h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, by push_cast at hc; omega⟩
  have sur : Function.Surjective e := by
    intro v
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective v
    exact ⟨coc z rfl, by
      change (((coc z rfl).1 t t : ℤ) : ZMod 2) = _
      rw [coc_self]⟩
  rw [Nat.card_congr ((QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective e sur)).toEquiv, Nat.card_zmod]

lemma neg_Z :
    letI := negAction
    Subsingleton (H2 C2 ℤ) := by
  letI := negAction
  apply h2_zero
  intro v hv
  have : -v = v := hv
  have : v = 0 := by omega
  exact ⟨0, by rw [this, smul_zero, add_zero]⟩

/-- With the swap action, every middle group is `D₄`, and every extension splits. -/
lemma swap_middle :
    letI := swapAction
    ∀ (G : Type) [Group G] (S : GroupExtension (Multiplicative V) G C2) [Acts S],
      Nonempty (G ≃* DihedralGroup 4) ∧ Nonempty S.Splitting := by
  letI := swapAction
  intro G _ S _
  have : Subsingleton (H2 C2 V) := swap_V
  let T := Twist.ext' (0 : Z2 C2 V)
  obtain ⟨E⟩ := (classes S T).2.1.mpr (Subsingleton.elim _ _)
  -- The group of the zero cocycle is the dihedral group of order eight.
  let r : Twist (0 : Z2 C2 V) := ⟨V.mk 1 0, t⟩
  let s : Twist (0 : Z2 C2 V) := ⟨0, t⟩
  let φ : DihedralGroup 4 → Twist (0 : Z2 C2 V) := fun d =>
    match d with
    | .r i => r ^ i.val
    | .sr i => s * r ^ i.val
  let toPair : Twist (0 : Z2 C2 V) → V × C2 := fun u => (u.fst, u.snd)
  have pinj : Function.Injective toPair := fun u v h =>
    Twist.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have mulφ : ∀ x y, φ (x * y) = φ x * φ y := by
    have : ∀ x y, toPair (φ (x * y)) = toPair (φ x * φ y) := by decide
    exact fun x y => pinj (this x y)
  have injφ : Function.Injective φ := by
    have : Function.Injective (toPair ∘ φ) := by decide
    exact this.of_comp
  have surφ : Function.Surjective φ := by
    have : Function.Surjective (toPair ∘ φ) := by decide
    intro u
    obtain ⟨d, hd⟩ := this (toPair u)
    exact ⟨d, pinj hd⟩
  let Φ : DihedralGroup 4 ≃* Twist (0 : Z2 C2 V) :=
    MulEquiv.mk' (Equiv.ofBijective φ ⟨injφ, surφ⟩) mulφ
  refine ⟨⟨E.toMulEquiv.trans Φ.symm⟩, ?_⟩
  let σ : C2 →* Twist (0 : Z2 C2 V) :=
    { toFun := fun x => ⟨0, x⟩
      map_one' := rfl
      map_mul' := fun x y => by
        refine Twist.ext ?_ rfl
        rw [Twist.mul_def]
        simp }
  refine ⟨⟨E.toMulEquiv.symm.toMonoidHom.comp σ, fun x => ?_⟩⟩
  change S.rightHom (E.toMulEquiv.symm (σ x)) = x
  refine (congrFun E.rightHom_comm _).symm.trans ?_
  change T.rightHom (E.toMulEquiv (E.toMulEquiv.symm (σ x))) = x
  rw [MulEquiv.apply_symm_apply]
  rfl

/-- `grp.extensions.false-h2-ignores-the-action.witness`. -/
theorem h2DependsOnAction :
    (letI := trivialAction V;
      (∀ a : V, t • a = a) ∧ Nonempty (H2 C2 V ≃+ V) ∧ Nat.card (H2 C2 V) = 4) ∧
    (letI := swapAction;
      (∀ p q : ZMod 2, t • V.mk p q = V.mk q p) ∧
      (∀ a : V, t • a = a ↔ a = 0 ∨ a = V.mk 1 1) ∧
      (∀ p q : ZMod 2, V.mk p q + t • V.mk p q = V.mk (p + q) (p + q)) ∧
      (∀ a : V, t • a = a → ∃ b : V, a = b + t • b) ∧
      Subsingleton (H2 C2 V) ∧
      ∀ (G : Type) [Group G] (S : GroupExtension (Multiplicative V) G C2) [Acts S],
        Nonempty (G ≃* DihedralGroup 4) ∧ Nonempty S.Splitting) ∧
    (letI := trivialAction ℤ; Nat.card (H2 C2 ℤ) = 2) ∧
    (letI := negAction; (∀ a : ℤ, t • a = -a) ∧ Nat.card (H2 C2 ℤ) = 1) ∧
    ¬ ∀ α β : DistribMulAction C2 V,
      Nonempty ((letI := α; H2 C2 V) ≃+ (letI := β; H2 C2 V)) := by
  have card4 : letI := trivialAction V; Nat.card (H2 C2 V) = 4 := by
    letI := trivialAction V
    obtain ⟨e⟩ := trivial_V
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    rfl
  refine ⟨⟨fun _ => rfl, trivial_V, card4⟩, ⟨?_, ?_, ?_, ?_, swap_V, swap_middle⟩, trivial_Z,
    ⟨fun _ => rfl, ?_⟩, fun h => ?_⟩
  · decide
  · decide
  · decide
  · decide
  · letI := negAction
    have := neg_Z
    exact Nat.card_of_subsingleton 0
  · obtain ⟨e⟩ := h (trivialAction V) swapAction
    have one : (letI := swapAction; Nat.card (H2 C2 V)) = 1 := by
      letI := swapAction
      have := swap_V
      exact Nat.card_of_subsingleton 0
    have := Nat.card_congr e.toEquiv
    rw [card4, one] at this
    norm_num at this

end Cohomology

/-! ### `x.grp.nilpotent.stability-groups.15.solution` -/

lemma prime_order_trivial {n m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : M ^ p = 1) (hc : ∀ i j, (m : ℤ) ∣ (M - 1) i j) :
    M = 1 := by
  by_contra ne
  set N := M - 1 with hN
  have N0 : N ≠ 0 := sub_ne_zero.mpr ne
  obtain ⟨i0, j0, h0⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! h
    exact N0 (Matrix.ext h)
  have ne' : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(i0, j0), Finset.mem_univ _⟩
  obtain ⟨g, hg, g1⟩ := Finset.extract_gcd (fun x : Fin n × Fin n => N x.1 x.2) ne'
  set d := Finset.univ.gcd (fun x : Fin n × Fin n => N x.1 x.2) with hd
  set B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => g (i, j) with hB
  have NB : N = (d : ℤ) • B := by
    ext i j
    simpa [hB] using hg (i, j) (Finset.mem_univ _)
  have d0 : d ≠ 0 := by
    intro h
    exact h0 (by rw [NB, h]; simp)
  have dnonneg : 0 ≤ d := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have md : (m : ℤ) ∣ d := Finset.dvd_gcd fun x _ => hc x.1 x.2
  have d3 : 3 ≤ d := by
    have : (m : ℤ) ≤ d := Int.le_of_dvd (lt_of_le_of_ne dnonneg d0.symm) md
    omega
  have expand : (p : ℤ) • N + ∑ k ∈ Finset.Ico 2 (p + 1), (p.choose k : ℤ) • N ^ k = 0 := by
    have h := (Commute.one_right N).add_pow p
    have : N + 1 = M := by rw [hN, sub_add_cancel]
    rw [this, hM] at h
    have two : 2 ≤ p + 1 := by have := hp.two_le; omega
    rw [← Finset.sum_range_add_sum_Ico _ two, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [pow_zero, one_pow, mul_one, one_mul, Nat.choose_zero_right, Nat.cast_one,
      pow_one, Nat.choose_one_right] at h
    have t : ∀ k, N ^ k * (p.choose k : Matrix (Fin n) (Fin n) ℤ) = (p.choose k : ℤ) • N ^ k := by
      intro k
      rw [← (Nat.cast_commute _ _).eq, natCast_zsmul, nsmul_eq_mul]
    have s : N * (p : Matrix (Fin n) (Fin n) ℤ) = (p : ℤ) • N := by
      rw [← (Nat.cast_commute _ _).eq, natCast_zsmul, nsmul_eq_mul]
    simp only [t, s] at h
    rw [add_assoc] at h
    exact (left_eq_add.mp h)
  have entry : ∀ i j, (p : ℤ) * B i j +
      ∑ k ∈ Finset.Ico 2 (p + 1), (p.choose k : ℤ) * d ^ (k - 1) * (B ^ k) i j = 0 := by
    intro i j
    have h := congrFun (congrFun expand i) j
    rw [Matrix.add_apply, Matrix.sum_apply, Matrix.zero_apply] at h
    apply mul_left_cancel₀ d0
    rw [mul_zero, ← h, mul_add, Finset.mul_sum]
    congr 1
    · rw [NB]
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    · refine Finset.sum_congr rfl fun k hk => ?_
      have k2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
      have : d ^ k = d * d ^ (k - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [NB, smul_pow]
      simp only [Matrix.smul_apply, smul_eq_mul]
      rw [this]
      ring
  have unit_of : ∀ q : ℤ, (∀ i j, q ∣ B i j) → q ∣ 1 := by
    intro q h
    rw [← g1]
    exact Finset.dvd_gcd fun x _ => h x.1 x.2
  have dp : d ∣ (p : ℤ) := by
    have each : ∀ x ∈ (Finset.univ : Finset (Fin n × Fin n)), d ∣ (p : ℤ) * g x := by
      intro x _
      have h := entry x.1 x.2
      have s : d ∣ ∑ k ∈ Finset.Ico 2 (p + 1), (p.choose k : ℤ) * d ^ (k - 1) * (B ^ k) x.1 x.2 := by
        refine Finset.dvd_sum fun k hk => ?_
        have k2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self d (by omega)) _) _
      have : (p : ℤ) * B x.1 x.2 = (p : ℤ) * g x := rfl
      rw [this] at h
      rw [eq_neg_of_add_eq_zero_left h]
      exact dvd_neg.mpr s
    have := Finset.dvd_gcd each
    rw [Finset.gcd_mul_left, g1, mul_one] at this
    exact this.trans (normalize_associated _).dvd
  have dp' : d = p := by
    have : d.natAbs ∣ p := Int.natAbs_dvd_natAbs.mpr dp |>.trans (by simp)
    rcases (Nat.dvd_prime hp).mp this with h | h
    · omega
    · omega
  have p3 : 3 ≤ p := by omega
  have pdvd : ∀ i j, (p : ℤ) ∣ B i j := by
    intro i j
    have h := entry i j
    have s : (p : ℤ) * p ∣
        ∑ k ∈ Finset.Ico 2 (p + 1), (p.choose k : ℤ) * d ^ (k - 1) * (B ^ k) i j := by
      refine Finset.dvd_sum fun k hk => ?_
      obtain ⟨k2, kp⟩ := Finset.mem_Ico.mp hk
      apply Dvd.dvd.mul_right
      rw [dp']
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp kp) with e | lt
      · subst e
        rw [Nat.choose_self, Nat.cast_one, one_mul, ← pow_two]
        exact pow_dvd_pow _ (by omega)
      · apply mul_dvd_mul
        · exact_mod_cast hp.dvd_choose_self (by omega) lt
        · exact dvd_pow_self _ (by omega)
    have : (p : ℤ) * p ∣ (p : ℤ) * B i j := by
      rw [eq_neg_of_add_eq_zero_left h]
      exact dvd_neg.mpr s
    exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero)).mp this
  have := Int.le_of_dvd one_pos (unit_of _ pdvd)
  omega

/-- A finite group of integer matrices congruent to `I` modulo `m ≥ 3` is trivial. -/
lemma congruence_trivial {n m : ℕ} (hm : 3 ≤ m) (A : Subgroup (GL (Fin n) ℤ)) [Finite A]
    (hc : ∀ a ∈ A, ∀ i j, (m : ℤ) ∣ ((a : Matrix (Fin n) (Fin n) ℤ) - 1) i j) : A = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro a ha
  by_contra ne
  have fin : IsOfFinOrder a := by
    have h : IsOfFinOrder (⟨a, ha⟩ : A) := isOfFinOrder_of_finite _
    exact Submonoid.isOfFinOrder_coe.mpr h
  have k1 : orderOf a ≠ 1 := mt orderOf_eq_one_iff.mp ne
  have k0 : orderOf a ≠ 0 := fin.orderOf_pos.ne'
  set p := (orderOf a).minFac with hp
  have pp : p.Prime := Nat.minFac_prime k1
  have pd : p ∣ orderOf a := Nat.minFac_dvd _
  set b := a ^ (orderOf a / p) with hb
  have ob : orderOf b = p := orderOf_pow_orderOf_div k0 pd
  have bA : b ∈ A := pow_mem ha _
  have : (b : Matrix (Fin n) (Fin n) ℤ) = 1 := by
    apply prime_order_trivial hm pp
    · rw [← Units.val_pow_eq_pow_val, ← ob, pow_orderOf_eq_one, Units.val_one]
    · exact hc b bA
  have : b = 1 := Units.ext this
  rw [this, orderOf_one] at ob
  exact pp.one_lt.ne ob

/-- `x.grp.nilpotent.stability-groups.15.solution`: parts (a), (b) and (c). -/
theorem minkowski :
    -- (a), (b)
    (∀ (n : ℕ) (A : Subgroup (GL (Fin n) ℤ)) [Finite A],
      (∀ a ∈ A, ∀ i j, (3 : ℤ) ∣ ((a : Matrix (Fin n) (Fin n) ℤ) - 1) i j) →
      (∀ a ∈ A, ∃ k, orderOf a = 3 ^ k) ∧ (∀ a ∈ A, orderOf a ≠ 3) ∧ A = ⊥) ∧
    -- (c): modulus 2 fails
    (∃ A : Subgroup (GL (Fin 1) ℤ), Finite A ∧ A ≠ ⊥ ∧
      (-1 : GL (Fin 1) ℤ) ∈ A ∧ orderOf (-1 : GL (Fin 1) ℤ) = 2 ∧
      ∀ a ∈ A, ∀ i j, (2 : ℤ) ∣ ((a : Matrix (Fin 1) (Fin 1) ℤ) - 1) i j) ∧
    (∃ a : GL (Fin 2) ℤ, (a : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 0, -1] ∧ orderOf a = 2 ∧
      ∀ i j, (2 : ℤ) ∣ ((a : Matrix (Fin 2) (Fin 2) ℤ) - 1) i j) ∧
    -- (c): for m ≥ 3 the reduction map is injective on finite groups
    (∀ (m : ℕ), 3 ≤ m → ∀ (n : ℕ) (A : Subgroup (GL (Fin n) ℤ)) [Finite A],
      Function.Injective (fun a : A =>
        (Units.val a.1).map (Int.castRingHom (ZMod m)))) ∧
    -- the order divides that of GL_n(F_3)
    (∀ (n : ℕ) (A : Subgroup (GL (Fin n) ℤ)) [Finite A],
      Nat.card A ∣ Nat.card (GL (Fin n) (ZMod 3))) ∧
    Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
  have inj : ∀ (m : ℕ), 3 ≤ m → ∀ (n : ℕ) (A : Subgroup (GL (Fin n) ℤ)) [Finite A],
      Function.Injective ((GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod m))).comp
        A.subtype) := by
    intro m hm n A _
    rw [← MonoidHom.ker_eq_bot_iff]
    set f := (GeneralLinearGroup.map (n := Fin n) (Int.castRingHom (ZMod m))).comp A.subtype
      with hf
    have : (f.ker.map A.subtype) = ⊥ := by
      have : Finite (f.ker.map A.subtype) :=
        Finite.of_equiv _ (Subgroup.equivMapOfInjective f.ker A.subtype
          A.subtype_injective).toEquiv
      apply congruence_trivial hm
      rintro a ⟨b, hb, rfl⟩ i j
      have h : f b = 1 := hb
      have := congrArg (fun u : GL (Fin n) (ZMod m) => (u : Matrix _ _ (ZMod m)) i j) h
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [hf] at this
      simp [Matrix.sub_apply, this, Matrix.one_apply]
    exact (Subgroup.map_eq_bot_iff_of_injective _ A.subtype_injective).mp this
  have two : ∀ (k : ℕ) (a : Matrix (Fin k) (Fin k) ℤ), (∀ i j, (2 : ℤ) ∣ (a - 1) i j) →
      ∀ i j, (2 : ℤ) ∣ (a - 1) i j := fun _ _ h => h
  have card48 : Nat.card (GL (Fin 2) (ZMod 3)) = 48 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [Matrix.card_GL_field, ZMod.card]
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, card48⟩
  · intro n A _ hc
    have bot : A = ⊥ := congruence_trivial (m := 3) le_rfl A (by exact_mod_cast hc)
    have one : ∀ a ∈ A, a = 1 := fun a ha => by
      rw [bot] at ha; exact Subgroup.mem_bot.mp ha
    refine ⟨fun a ha => ⟨0, by rw [one a ha, orderOf_one, pow_zero]⟩, fun a ha => ?_, bot⟩
    rw [one a ha, orderOf_one]
    norm_num
  · have ord : orderOf (-1 : GL (Fin 1) ℤ) = 2 := by
      apply orderOf_eq_prime
      · simp
      · intro h
        have := congrArg (fun u : GL (Fin 1) ℤ => (u : Matrix (Fin 1) (Fin 1) ℤ) 0 0) h
        simp at this
    have fin : Finite (Subgroup.zpowers (-1 : GL (Fin 1) ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, ord]; norm_num)
    refine ⟨Subgroup.zpowers (-1), fin, ?_, Subgroup.mem_zpowers _, ord, ?_⟩
    · intro h
      have : (-1 : GL (Fin 1) ℤ) = 1 := by
        have m := Subgroup.mem_zpowers (-1 : GL (Fin 1) ℤ)
        rw [h] at m
        exact Subgroup.mem_bot.mp m
      rw [this, orderOf_one] at ord
      norm_num at ord
    · intro a ha i j
      obtain ⟨k, rfl⟩ := ha
      rcases Int.even_or_odd k with e | o
      · change (2 : ℤ) ∣ ((((-1 : GL (Fin 1) ℤ) ^ k : GL (Fin 1) ℤ) : Matrix _ _ ℤ) - 1) i j
        rw [e.neg_one_zpow]
        simp
      · change (2 : ℤ) ∣ ((((-1 : GL (Fin 1) ℤ) ^ k : GL (Fin 1) ℤ) : Matrix _ _ ℤ) - 1) i j
        rw [o.neg_one_zpow]
        have : i = 0 := Subsingleton.elim _ _
        have : j = 0 := Subsingleton.elim _ _
        subst i j
        simp
  · have sq : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ) * !![1, 0; 0, -1] = 1 := by decide
    let a : GL (Fin 2) ℤ := ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], sq, sq⟩
    refine ⟨a, rfl, ?_, ?_⟩
    · apply orderOf_eq_prime
      · rw [pow_two]; exact Units.ext sq
      · intro h
        have := congrArg (fun u : GL (Fin 2) ℤ => (u : Matrix (Fin 2) (Fin 2) ℤ) 1 1) h
        simp [a] at this
    · change ∀ i j : Fin 2, (2 : ℤ) ∣ (!![1, 0; 0, -1] - 1 : Matrix (Fin 2) (Fin 2) ℤ) i j
      intro i j
      fin_cases i <;> fin_cases j <;> simp
  · intro m hm n A _ a b h
    exact inj m hm n A (Units.ext h)
  · intro n A _
    exact Subgroup.card_dvd_of_injective _ (inj 3 le_rfl n A)

/-! ### `grp.series.false-both-conditions-on-normal-subgroups-imply-finite.witness` -/

lemma subnormal_simple {G : Type*} [Group G] [IsSimpleGroup G] (H : Subgroup G)
    (h : H.IsSubnormal) : H = ⊥ ∨ H = ⊤ := by
  induction h with
  | top => exact Or.inr rfl
  | step H K le _ normal ih =>
    rcases ih with rfl | rfl
    · exact Or.inl (le_bot_iff.mp le)
    · have : H.Normal := by
        constructor
        intro x hx g
        have := normal.conj_mem ⟨x, Subgroup.mem_top x⟩ (Subgroup.mem_subgroupOf.mpr hx)
          ⟨g, Subgroup.mem_top g⟩
        exact Subgroup.mem_subgroupOf.mp this
      exact this.eq_bot_or_eq_top

/-- In a simple group the poset of subgroups with a property that forces `1` or `G` is finite. -/
lemma finite_two {G : Type*} [Group G] (P : Subgroup G → Prop) (h : ∀ H, P H → H = ⊥ ∨ H = ⊤) :
    Finite {H : Subgroup G // P H} := by
  have : {H : Subgroup G | P H}.Finite :=
    (Set.toFinite ({⊥, ⊤} : Set (Subgroup G))).subset fun H hH => by
      simpa using h H hH
  exact this.to_subtype

open Arche.Lessons.Permutations.FinitaryAlternating in
/-- `grp.series.false-both-conditions-on-normal-subgroups-imply-finite.witness`: the finitary
alternating group on `ℕ`. -/
theorem maxMinInfinite :
    -- the group is that of the even finitary permutations
    (∀ σ : Equiv.Perm ℕ, σ ∈ finitaryAlternating ℕ ↔
      ∃ l : List (Equiv.Perm ℕ), (∀ τ ∈ l, τ.IsSwap) ∧ Even l.length ∧ l.prod = σ) ∧
    -- every infinite simple group is a witness
    (∀ (G : Type) [Group G] [IsSimpleGroup G] [Infinite G],
      WellFoundedGT {N : Subgroup G // N.Normal} ∧ WellFoundedLT {N : Subgroup G // N.Normal} ∧
      WellFoundedGT {H : Subgroup G // H.IsSubnormal} ∧
      WellFoundedLT {H : Subgroup G // H.IsSubnormal} ∧
      (⊥ : Subgroup G) < ⊤ ∧ IsSimpleGroup (G ⧸ (⊥ : Subgroup G))) ∧
    (Infinite (finitaryAlternating ℕ) ∧ IsSimpleGroup (finitaryAlternating ℕ) ∧
      (∀ N : Subgroup (finitaryAlternating ℕ), N.Normal → N = ⊥ ∨ N = ⊤) ∧
      WellFoundedGT {N : Subgroup (finitaryAlternating ℕ) // N.Normal} ∧
      WellFoundedLT {N : Subgroup (finitaryAlternating ℕ) // N.Normal} ∧
      WellFoundedGT {H : Subgroup (finitaryAlternating ℕ) // H.IsSubnormal} ∧
      WellFoundedLT {H : Subgroup (finitaryAlternating ℕ) // H.IsSubnormal} ∧
      (⊥ : Subgroup (finitaryAlternating ℕ)) < ⊤ ∧
      IsSimpleGroup (finitaryAlternating ℕ ⧸ (⊥ : Subgroup (finitaryAlternating ℕ)))) ∧
    (∀ (A : Type) [CommGroup A] [IsSimpleGroup A], Finite A ∧ (Nat.card A).Prime) ∧
    ¬ ∀ (G : Type) [Group G], WellFoundedGT {N : Subgroup G // N.Normal} →
      WellFoundedLT {N : Subgroup G // N.Normal} → Finite G := by
  obtain ⟨inf, simple⟩ := infinite_and_simple ℕ
  have normal : ∀ N : Subgroup (finitaryAlternating ℕ), N.Normal → N = ⊥ ∨ N = ⊤ :=
    fun N h => h.eq_bot_or_eq_top
  have f1 := finite_two (G := finitaryAlternating ℕ) _ normal
  have f2 := finite_two (G := finitaryAlternating ℕ) _ fun H h => subnormal_simple H h
  have q : IsSimpleGroup (finitaryAlternating ℕ ⧸ (⊥ : Subgroup (finitaryAlternating ℕ))) :=
    (QuotientGroup.quotientBot (G := finitaryAlternating ℕ)).isSimpleGroup
  have mem : ∀ σ : Equiv.Perm ℕ, σ ∈ finitaryAlternating ℕ ↔
      ∃ l : List (Equiv.Perm ℕ), (∀ τ ∈ l, τ.IsSwap) ∧ Even l.length ∧ l.prod = σ := by
    intro σ
    rw [← Arche.Lessons.Permutations.FinitaryInSymmetric.mem_evenFinitary,
      Arche.Lessons.Permutations.FinitaryInSymmetric.evenFinitary_eq_finitaryAlt]
    unfold finitaryAlternating
    congr!
  have general : ∀ (G : Type) [Group G] [IsSimpleGroup G] [Infinite G],
      WellFoundedGT {N : Subgroup G // N.Normal} ∧ WellFoundedLT {N : Subgroup G // N.Normal} ∧
      WellFoundedGT {H : Subgroup G // H.IsSubnormal} ∧
      WellFoundedLT {H : Subgroup G // H.IsSubnormal} ∧
      (⊥ : Subgroup G) < ⊤ ∧ IsSimpleGroup (G ⧸ (⊥ : Subgroup G)) := by
    intro G _ _ _
    have g1 := finite_two (G := G) (fun N => N.Normal) fun N h => h.eq_bot_or_eq_top
    have g2 := finite_two (G := G) (fun H => H.IsSubnormal) fun H h => subnormal_simple H h
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, bot_lt_top,
      (QuotientGroup.quotientBot (G := G)).isSimpleGroup⟩
  refine ⟨mem, general, ⟨inf, simple, normal, inferInstance, inferInstance, inferInstance, inferInstance,
    bot_lt_top, q⟩, ?_, fun h => ?_⟩
  · intro A _ _
    have : Finite A := IsSimpleGroup.finite
    exact ⟨this, IsSimpleGroup.prime_card⟩
  · have := h (finitaryAlternating ℕ) inferInstance inferInstance
    exact not_finite (finitaryAlternating ℕ)

/-! ### `x.grp.zoo.small-nonabelian-semidirect-products.01.solution` -/

/-- `x.grp.zoo.small-nonabelian-semidirect-products.01.solution`, in every group where the
relations hold; the last part shows that such a group has `a` of order `7` and `b` of order `3`. -/
theorem sevenThree :
    (∀ (G : Type*) [Group G] (a b : G), a ^ 7 = 1 → b ^ 3 = 1 → b * a = a ^ 2 * b →
      a ^ 3 * b * a ^ 5 * b ^ 2 = a ^ 6 ∧ (a * b) ^ 3 = 1 ∧ b ^ 2 * a * b = a ^ 4) ∧
    ∃ a b : Equiv.Perm (ZMod 7), orderOf a = 7 ∧ orderOf b = 3 ∧ b * a = a ^ 2 * b := by
  constructor
  · intro G _ a b ha hb rel
    have conj : SemiconjBy b a (a ^ 2) := rel
    have push : ∀ k : ℕ, b * a ^ k = a ^ (2 * k) * b := by
      intro k
      have := (conj.pow_right k).eq
      rwa [← pow_mul] at this
    have push2 : ∀ k : ℕ, b ^ 2 * a ^ k = a ^ (4 * k) * b ^ 2 := by
      intro k
      rw [pow_two, mul_assoc, push, ← mul_assoc, push, mul_assoc]
      congr 2
      omega
    have red : ∀ k, a ^ (7 + k) = a ^ k := fun k => by rw [pow_add, ha, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · calc a ^ 3 * b * a ^ 5 * b ^ 2 = a ^ 3 * (b * a ^ 5) * b ^ 2 := by group
        _ = a ^ (7 + 6) * b ^ 3 := by rw [push]; group
        _ = a ^ 6 := by rw [red, hb, mul_one]
    · have s1 : (a * b) * (a * b) = a ^ 3 * b ^ 2 := by
        calc (a * b) * (a * b) = a * (b * a ^ 1) * b := by rw [pow_one]; group
          _ = a ^ 3 * b ^ 2 := by rw [push, pow_two b]; group
      calc (a * b) ^ 3 = ((a * b) * (a * b)) * (a * b) := by rw [pow_succ, pow_two]
        _ = a ^ 3 * (b ^ 2 * a ^ 1) * b := by rw [s1, pow_one]; group
        _ = a ^ (7 + 0) * b ^ 3 := by rw [push2]; group
        _ = 1 := by rw [red, hb, pow_zero, one_mul]
    · calc b ^ 2 * a * b = (b ^ 2 * a ^ 1) * b := by rw [pow_one]
        _ = a ^ 4 * b ^ 3 := by rw [push2]; group
        _ = a ^ 4 := by rw [hb, mul_one]
  · let a : Equiv.Perm (ZMod 7) := Equiv.addRight 1
    let b : Equiv.Perm (ZMod 7) :=
      ⟨fun x => 2 * x, fun x => 4 * x, by decide, by decide⟩
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine ⟨a, b, orderOf_eq_prime (by decide) (by decide),
      orderOf_eq_prime (by decide) (by decide), by decide⟩

/-! ### `x.grp.permutations.sign.07.solution` -/

section Sign
open MvPolynomial

/-- `Δ = ∏_{i<j} (x_j - x_i)`. -/
noncomputable def Δ (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (X j - X i)

lemma rename_delta {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    rename σ (Δ n) = (σ.sign : ℤ) • Δ n := by
  have v : ∀ f : Fin n → MvPolynomial (Fin n) ℤ,
      (vandermonde f).det = ∏ i, ∏ j ∈ Finset.Ioi i, (f j - f i) := det_vandermonde
  have h1 : rename σ (Δ n) = (vandermonde (fun i => X (σ i))).det := by
    rw [v]
    simp [Δ, map_prod, map_sub]
  have h2 : Δ n = (vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).det := by
    rw [v]; rfl
  have h3 : (vandermonde (fun i => (X (σ i) : MvPolynomial (Fin n) ℤ))) =
      (vandermonde (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ))).submatrix σ id := rfl
  rw [h1, h3, det_permute, ← h2, zsmul_eq_mul]

/-- A factor is sent to the negative of a factor exactly when its pair is inverted. -/
lemma negated_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) (i j : Fin n) (h : i < j) :
    (∃ k l : Fin n, k < l ∧
      rename τ (X j - X i : MvPolynomial (Fin n) ℤ) = -(X l - X k)) ↔ τ j < τ i := by
  rw [map_sub, rename_X, rename_X]
  constructor
  · rintro ⟨k, l, kl, e⟩
    have ev := congrArg (eval (fun x : Fin n => ((x : ℕ) : ℤ))) e
    simp only [map_sub, map_neg, eval_X] at ev
    have : (k : ℕ) < l := kl
    exact Fin.lt_def.mpr (by omega)
  · intro lt
    exact ⟨τ j, τ i, lt, by ring⟩

lemma inversions {n : ℕ} (a b : Fin n) (hab : a < b) :
    (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ Equiv.swap a b p.2 < Equiv.swap a b p.1).card = 2 * (b.val - a.val) - 1 := by
  have split : (Finset.univ.filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ Equiv.swap a b p.2 < Equiv.swap a b p.1) =
      {(a, b)} ∪ (Finset.Ioo a b).image (fun j => (a, j)) ∪
        (Finset.Ioo a b).image (fun i => (i, b)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨ij, inv⟩
      rw [Equiv.swap_apply_def, Equiv.swap_apply_def] at inv
      by_cases ia : i = a
      · subst ia
        by_cases jb : j = b
        · exact Or.inl (Or.inl ⟨rfl, jb⟩)
        · refine Or.inl (Or.inr ⟨j, ⟨ij, ?_⟩, rfl, rfl⟩)
          rw [if_neg ij.ne', if_neg jb, if_pos rfl] at inv
          exact inv
      · by_cases jb : j = b
        · subst jb
          refine Or.inr ⟨i, ⟨?_, ij⟩, rfl, rfl⟩
          rw [if_neg hab.ne', if_pos rfl, if_neg ia, if_neg ij.ne] at inv
          exact inv
        · exfalso
          rw [if_neg ia] at inv
          split_ifs at inv <;> omega
    · rintro ((⟨rfl, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl, rfl⟩) | ⟨k, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨hab, by simpa using hab⟩
      · refine ⟨h1, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne]
        exact h2
      · refine ⟨h2, ?_⟩
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1.ne' h2.ne]
        exact h1
  rw [split, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_singleton, Finset.card_image_of_injective, Finset.card_image_of_injective,
    Fin.card_Ioo]
  · have : a.val < b.val := hab
    omega
  · intro x y h; exact (Prod.mk.inj h).1
  · intro x y h; exact (Prod.mk.inj h).2
  · rw [Finset.disjoint_singleton_left, Finset.mem_image]
    rintro ⟨j, hj, e⟩
    exact (Finset.mem_Ioo.mp hj).2.ne (Prod.mk.inj e).2
  · rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    rcases Finset.mem_union.mp hp with h | h
    · rw [Finset.mem_singleton, Prod.mk.injEq] at h
      exact (Finset.mem_Ioo.mp hi).1.ne' h.1
    · obtain ⟨j, _, e⟩ := Finset.mem_image.mp h
      exact (Finset.mem_Ioo.mp hi).1.ne (Prod.mk.inj e).1

/-- `x.grp.permutations.sign.07.solution`: parts (a), (b), (c). Variables are indexed from `0`. -/
theorem transpositionOnDelta :
    -- (a)
    (let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
     let x : Fin 4 → MvPolynomial (Fin 4) ℤ := X
     rename τ (x 1 - x 0) = -(x 1 - x 0) ∧ rename τ (x 2 - x 0) = x 2 - x 1 ∧
     rename τ (x 3 - x 0) = x 3 - x 1 ∧ rename τ (x 2 - x 1) = x 2 - x 0 ∧
     rename τ (x 3 - x 1) = x 3 - x 0 ∧ rename τ (x 3 - x 2) = x 3 - x 2 ∧
     Δ 4 = (x 1 - x 0) * (x 2 - x 0) * (x 3 - x 0) * (x 2 - x 1) * (x 3 - x 1) * (x 3 - x 2) ∧
     rename τ (Δ 4) = -Δ 4) ∧
    -- (b), (c)
    (∀ (n : ℕ) (a b : Fin n), a < b →
      (∀ i j : Fin n, i < j →
        ((∃ k l : Fin n, k < l ∧
          rename (Equiv.swap a b) (X j - X i : MvPolynomial (Fin n) ℤ) = -(X l - X k)) ↔
          Equiv.swap a b j < Equiv.swap a b i)) ∧
      (Finset.univ.filter fun p : Fin n × Fin n =>
        p.1 < p.2 ∧ Equiv.swap a b p.2 < Equiv.swap a b p.1).card = 2 * (b.val - a.val) - 1 ∧
      rename (Equiv.swap a b) (Δ n) = -Δ n) := by
  have neg : ∀ (n : ℕ) (a b : Fin n), a ≠ b → rename (Equiv.swap a b) (Δ n) = -Δ n := by
    intro n a b h
    rw [rename_delta, Equiv.Perm.sign_swap h]
    simp
  refine ⟨?_, fun n a b h => ⟨fun i j ij => negated_iff _ i j ij, inversions a b h,
    neg n a b h.ne⟩⟩
  intro τ x
  have t0 : τ 0 = 1 := by decide
  have t1 : τ 1 = 0 := by decide
  have t2 : τ 2 = 2 := by decide
  have t3 : τ 3 = 3 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, neg 4 0 1 (by decide)⟩
  any_goals (simp only [x, map_sub, rename_X, t0, t1, t2, t3, neg_sub])
  have I0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have I1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have I2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have I3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  simp only [Δ, Fin.prod_univ_four, I0, I1, I2, I3]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
    Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton, Finset.prod_empty]
  ring

end Sign

end Arche.Lessons.Sol.First.B05
