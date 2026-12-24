import Mathlib

namespace Arche.Rings.IdealProducts

section Ordered
variable {R : Type*} [Ring R]

/-- Words take one factor from each ideal in the given order. -/
def word : List (Ideal R) → R → Prop
  | [], x => x = 1
  | I :: t, x => ∃ a ∈ I, ∃ b, word t b ∧ x = a * b

def ordered : List (Ideal R) → Ideal R
  | [] => ⊤
  | I :: t => I * ordered t

def sums (t : List (Ideal R)) (x : R) : Prop :=
  ∃ l : List R, (∀ a ∈ l, word t a) ∧ l.sum = x

theorem wordLeft {t : List (Ideal R)} (ht : t ≠ []) (r : R) {x : R}
    (hx : word t x) : word t (r * x) := by
  cases t with
  | nil => contradiction
  | cons I t =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    exact ⟨_, I.mul_mem_left r ha, b, hb, (mul_assoc _ _ _).symm⟩

theorem wordRight {t : List (Ideal R)} (ht : t ≠ []) (hs : ∀ I ∈ t, I.IsTwoSided)
    (r : R) {x : R} (hx : word t x) : word t (x * r) := by
  induction t generalizing x with
  | nil => contradiction
  | cons I t ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    cases t with
    | nil =>
      have : I.IsTwoSided := hs I (by simp)
      change b = 1 at hb
      exact ⟨_, I.mul_mem_right r ha, 1, rfl, by simp [hb]⟩
    | cons J t =>
      exact ⟨_, ha, _, ih (by simp) (fun K hK => hs K (by simp [hK])) hb, mul_assoc _ _ _⟩

def sumIdeal (t : List (Ideal R)) (ht : t ≠ []) : Ideal R where
  carrier := {x | sums t x}
  zero_mem' := ⟨[], by simp, rfl⟩
  add_mem' := by
    rintro a b ⟨l, hl, rfl⟩ ⟨k, hk, rfl⟩
    refine ⟨l ++ k, ?_, List.sum_append⟩
    intro z hz
    exact (List.mem_append.mp hz).elim (hl z) (hk z)
  smul_mem' := by
    rintro r a ⟨l, hl, rfl⟩
    refine ⟨l.map (r * ·), ?_, ?_⟩
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
      exact wordLeft ht r (hl v hv)
    · simpa using List.sum_map_mul_left l id r

theorem sumTwoSided (t : List (Ideal R)) (ht : t ≠ []) (hs : ∀ I ∈ t, I.IsTwoSided) :
    (sumIdeal t ht).IsTwoSided := by
  constructor
  rintro a r ⟨l, hl, rfl⟩
  refine ⟨l.map (· * r), ?_, ?_⟩
  · intro z hz
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    exact wordRight ht hs r (hl v hv)
  · simpa using List.sum_map_mul_right l id r

theorem leastSums (t : List (Ideal R)) (ht : t ≠ []) (J : Ideal R) :
    sumIdeal t ht ≤ J ↔ ∀ x, word t x → x ∈ J := by
  constructor
  · intro h x hx
    exact h (show sums t x from ⟨[x], by simpa using hx, by simp⟩)
  · rintro h x ⟨l, hl, rfl⟩
    exact J.toAddSubmonoid.list_sum_mem fun a ha => h a (hl a ha)

theorem wordsMem (t : List (Ideal R)) {x : R} (h : word t x) : x ∈ ordered t := by
  induction t generalizing x with
  | nil => simp [ordered]
  | cons I t ih =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    exact Ideal.mul_mem_mul ha (ih hb)

theorem sumsMem (t : List (Ideal R)) {x : R} (h : sums t x) : x ∈ ordered t := by
  obtain ⟨l, hl, rfl⟩ := h
  exact (ordered t).toAddSubmonoid.list_sum_mem fun a ha => wordsMem t (hl a ha)

theorem orderedSums (t : List (Ideal R)) (ht : t ≠ [])
    (hs : ∀ I ∈ t, I.IsTwoSided) (x : R) : x ∈ ordered t ↔ sums t x := by
  refine ⟨?_, sumsMem t⟩
  induction t generalizing x with
  | nil => contradiction
  | cons I t ih =>
    cases t with
    | nil =>
      have : I.IsTwoSided := hs I (by simp)
      rw [ordered, ordered, Ideal.mul_top]
      intro hx
      refine ⟨[x], ?_, by simp⟩
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact ⟨_, hx, 1, rfl, (mul_one _).symm⟩
    | cons J t =>
      intro hx
      rw [ordered] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        obtain ⟨l, hl, rfl⟩ := ih (by simp) (fun K hK => hs K (by simp [hK])) b hb
        refine ⟨l.map (a * ·), ?_, ?_⟩
        · intro z hz
          obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
          exact ⟨a, ha, v, hl v hv, rfl⟩
        · simpa using List.sum_map_mul_left l id a
      · rintro a b ⟨l, hl, rfl⟩ ⟨k, hk, rfl⟩
        refine ⟨l ++ k, ?_, List.sum_append⟩
        intro z hz
        exact (List.mem_append.mp hz).elim (hl z) (hk z)

theorem generated (t : List (Ideal R)) (ht : t ≠ [])
    (hs : ∀ I ∈ t, I.IsTwoSided) :
    (ordered t).IsTwoSided ∧ ∀ J : Ideal R, ordered t ≤ J ↔ ∀ x, word t x → x ∈ J := by
  have eq : ordered t = sumIdeal t ht := Ideal.ext (fun x => orderedSums t ht hs x)
  rw [eq]
  exact ⟨sumTwoSided t ht hs, leastSums t ht⟩

theorem wordCut (u v : List (Ideal R)) (x : R) :
    word (u ++ v) x ↔ ∃ a, word u a ∧ ∃ b, word v b ∧ x = a * b := by
  induction u generalizing x with
  | nil => simp [word]
  | cons I u ih =>
    constructor
    · rintro ⟨i, hi, y, hy, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := (ih y).mp hy
      exact ⟨i * a, ⟨i, hi, a, ha, rfl⟩, b, hb, (mul_assoc _ _ _).symm⟩
    · rintro ⟨a, ⟨i, hi, y, hy, rfl⟩, b, hb, rfl⟩
      exact ⟨i, hi, y * b, (ih _).mpr ⟨y, hy, b, hb, rfl⟩, mul_assoc _ _ _⟩

/-- Split generators at any cut. In the reverse direction distribute over both lists of summands. -/
theorem orderedAppend (u v : List (Ideal R)) (hu : u ≠ []) (hv : v ≠ [])
    (hs : ∀ I ∈ u ++ v, I.IsTwoSided) :
    ordered (u ++ v) = ordered u * ordered v := by
  apply le_antisymm
  · apply ((generated _ (by simp [hu]) hs).2 _).mpr
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := (wordCut u v x).mp hx
    exact Ideal.mul_mem_mul (wordsMem u ha) (wordsMem v hb)
  · apply Ideal.mul_le.mpr
    intro x hx y hy
    obtain ⟨l, hl, rfl⟩ := (orderedSums u hu (fun I h => hs I (by simp [h])) x).mp hx
    obtain ⟨k, hk, rfl⟩ := (orderedSums v hv (fun I h => hs I (by simp [h])) y).mp hy
    have left : (l.map (· * k.sum)).sum = l.sum * k.sum := by
      simpa using List.sum_map_mul_right l id k.sum
    rw [← left]
    apply (ordered (u ++ v)).toAddSubmonoid.list_sum_mem
    intro z hz
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    have right : (k.map (a * ·)).sum = a * k.sum := by
      simpa using List.sum_map_mul_left k id a
    rw [← right]
    apply (ordered (u ++ v)).toAddSubmonoid.list_sum_mem
    intro w hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    exact wordsMem _ ((wordCut u v _).mpr ⟨a, hl a ha, b, hk b hb, rfl⟩)

theorem repeatPower (I : Ideal R) [I.IsTwoSided] (n : ℕ) :
    ordered (List.replicate n I) = I ^ n := by
  induction n with
  | zero => simp [ordered, Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [List.replicate_succ, ordered, ih, Ideal.IsTwoSided.pow_succ]

theorem nilpotence (I : Ideal R) [I.IsTwoSided] (m : ℕ) (hm : 0 < m) :
    I ^ m = ⊥ ↔ ∀ x, word (List.replicate m I) x → x = 0 := by
  rw [← repeatPower]
  have hg := (generated (List.replicate m I) (by simp [hm.ne'])
    (by intro J h; have := (List.mem_replicate.mp h).2; subst J; infer_instance)).2 ⊥
  simpa only [le_bot_iff, Ideal.mem_bot] using hg

theorem distribute (I J K : Ideal R) :
    I * (J ⊔ K) = I * J ⊔ I * K ∧ (J ⊔ K) * I = J * I ⊔ K * I := by
  constructor
  · refine le_antisymm (Ideal.mul_le.mpr ?_) (sup_le (Ideal.mul_mono_right le_sup_left)
      (Ideal.mul_mono_right le_sup_right))
    intro i hi x hx
    obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mul_mem_mul hi hj, _, Ideal.mul_mem_mul hi hk, rfl⟩
  · refine le_antisymm (Ideal.mul_le.mpr ?_) (sup_le (Ideal.mul_mono_left le_sup_left)
      (Ideal.mul_mono_left le_sup_right))
    intro x hx i hi
    obtain ⟨j, hj, k, hk, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    exact Submodule.mem_sup.mpr ⟨_, Ideal.mul_mem_mul hj hi, _, Ideal.mul_mem_mul hk hi, rfl⟩

end Ordered

section Commutative
variable {R : Type*} [CommRing R]

theorem principal (a b : R) :
    Ideal.span {a} * Ideal.span {b} = Ideal.span {a * b} := by
  apply le_antisymm
  · intro z hz
    apply Ideal.mem_span_singleton'.mpr
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨r * s, by ring⟩
    · rintro x y ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c + d, add_mul _ _ _⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact
      Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mem_span_singleton_self _)

theorem principalPower (a : R) (n : ℕ) : Ideal.span {a} ^ n = Ideal.span {a ^ n} := by
  induction n with
  | zero => simp [Ideal.one_eq_top]
  | succ n ih => rw [pow_succ, ih, principal, pow_succ]

theorem splitting (I J : Ideal R) :
    I ⊔ J = ⊤ ↔ ∃ a ∈ I, ∃ b ∈ J, a + b = 1 := by
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup]

theorem bezout (a b : R) :
    Ideal.span {a} ⊔ Ideal.span {b} = ⊤ ↔ ∃ x y : R, x*a + y*b = 1 := by
  rw [splitting]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hu
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hv
    exact ⟨x, y, h⟩
  · rintro ⟨x, y, h⟩
    exact ⟨_, Ideal.mem_span_singleton'.mpr ⟨x, rfl⟩, _, Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩, h⟩

theorem combine (I J K : Ideal R) (h : I ⊔ K = ⊤) (g : J ⊔ K = ⊤) :
    I * J ⊔ K = ⊤ := by
  apply top_unique
  calc
    (⊤ : Ideal R) = (I ⊔ K) * (J ⊔ K) := by rw [h, g, Ideal.top_mul]
    _ = (I * J ⊔ I * K) ⊔ (K * J ⊔ K * K) := by
      rw [(distribute _ _ _).2, (distribute _ _ _).1, (distribute _ _ _).1]
    _ ≤ I * J ⊔ K := sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))

theorem bezoutPowers (a b : R) (h : ∃ x y, x * a + y * b = 1) (m n : ℕ) :
    ∃ x y, x * a ^ m + y * b ^ n = 1 := by
  rw [← bezout, ← principalPower, ← principalPower]
  have aux (I J : Ideal R) (e : I ⊔ J = ⊤) (k : ℕ) : I ^ k ⊔ J = ⊤ := by
    induction k with
    | zero => simp [Ideal.one_eq_top]
    | succ k ih => rw [pow_succ]; exact combine _ _ _ ih e
  rw [sup_comm]
  exact aux _ _ (by rw [sup_comm]; exact aux _ _ ((bezout a b).mpr h) m) n

variable {ι : Type*} [DecidableEq ι] (F : ι → Ideal R)

theorem productSum (s : Finset ι) (K : Ideal R) (h : ∀ i ∈ s, F i ⊔ K = ⊤) :
    s.prod F ⊔ K = ⊤ := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi]
    exact combine _ _ _ (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem splitProduct (s : Finset ι) (K : Ideal R) (h : ∀ i ∈ s, F i ⊔ K = ⊤) :
    ∃ a ∈ s.prod F, ∃ b ∈ K, a + b = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp [Ideal.one_eq_top], 0, K.zero_mem, add_zero _⟩
  | @insert i t hi ih =>
    obtain ⟨x, hx, y, hy, he⟩ := (splitting _ _).mp (h i (by simp))
    obtain ⟨a, ha, b, hb, hab⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi]
    refine ⟨x * a, Ideal.mul_mem_mul hx ha, x * b + y * (a + b),
      K.add_mem (K.mul_mem_left _ hb) (K.mul_mem_right _ hy), ?_⟩
    rw [← add_assoc, ← mul_add, ← add_mul, he, hab, one_mul]

def pairs (s : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → F i ⊔ F j = ⊤

def others (s : Finset ι) : Prop :=
  ∀ i ∈ s, (s.erase i).prod F ⊔ F i = ⊤

theorem recover (s : Finset ι) (h : others F s) : pairs F s := by
  intro i hi j hj hij
  apply top_unique
  exact (h j hj).ge.trans (sup_le_sup_left_or_right F s i j hi hij)
  where
    sup_le_sup_left_or_right (G : ι → Ideal R) (t : Finset ι) (i j : ι)
        (hi : i ∈ t) (hij : i ≠ j) :
        (t.erase j).prod G ⊔ G j ≤ G i ⊔ G j :=
      sup_le_sup (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_erase.mpr ⟨hij, hi⟩))) le_rfl

theorem byIdeals (s : Finset ι) : pairs F s ↔ others F s := by
  refine ⟨?_, recover F s⟩
  intro h i hi
  apply productSum
  intro j hj
  obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
  exact h j hj' i hi hne

theorem byElements (s : Finset ι) : pairs F s ↔ others F s := by
  refine ⟨?_, recover F s⟩
  intro h i hi
  apply (splitting _ _).mpr
  apply splitProduct
  intro j hj
  obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
  exact h j hj' i hi hne

theorem meetTwo (I J : Ideal R) (h : I ⊔ J = ⊤) : I * J = I ⊓ J := by
  obtain ⟨a, ha, b, hb, e⟩ := (splitting I J).mp h
  refine le_antisymm (le_inf Ideal.mul_le_left Ideal.mul_le_right) ?_
  intro x hx
  have eq : x = a * x + x * b := by rw [mul_comm a, ← mul_add, e, mul_one]
  rw [eq]
  exact (I * J).add_mem (Ideal.mul_mem_mul ha hx.2) (Ideal.mul_mem_mul hx.1 hb)

theorem meetMany (s : Finset ι) (h : pairs F s) : s.prod F = s.inf F := by
  induction s using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | @insert i t hi ih =>
    have ht : pairs F t := fun j hj k hk => h j (Finset.mem_insert_of_mem hj)
      k (Finset.mem_insert_of_mem hk)
    have he := (byIdeals F _).mp h i (by simp)
    rw [Finset.erase_insert hi, sup_comm] at he
    rw [Finset.prod_insert hi, Finset.inf_insert, meetTwo _ _ he, ih ht]

end Commutative

open Polynomial in
theorem mixed :
    (2 * X : ℤ[X]) ∈ Ideal.span ({2, X} : Set ℤ[X]) ^ 2 ∧
    (2 * X : ℤ[X]) ∉ Ideal.span ({2^2, X^2} : Set ℤ[X]) := by
  constructor
  · rw [pow_two]
    exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · intro h
    obtain ⟨p, q, e⟩ := Ideal.mem_span_pair.mp h
    have hc := congrArg (fun f : ℤ[X] => f.coeff 1) e
    simp [coeff_mul_X_pow', show (2 : ℤ[X]) ^ 2 = C 4 by norm_num] at hc
    omega

open Matrix
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def corner (i j : Fin 2) : Mat := Matrix.single i j 1

open TwoSidedIdeal in
theorem matrixFailure :
    let a := corner 0 1
    let J := asIdeal (span ({a} : Set Mat))
    a ^ 2 = 0 ∧ J = ⊤ ∧ (∀ m : ℕ, J ^ m = ⊤) ∧
    J ^ 2 ≠ asIdeal (span ({a ^ 2} : Set Mat)) := by
  let a := corner 0 1
  let b := corner 1 0
  let K := span ({a} : Set Mat)
  let J := asIdeal K
  have ha : a ∈ K := subset_span (by simp)
  have hn : a ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, corner, Matrix.mul_apply, Fin.sum_univ_two]
  have sum : a * b + b * a = 1 := by
    simp only [a, b, corner, single_mul_single_same, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h1 : (1 : Mat) ∈ K := sum ▸ K.add_mem (K.mul_mem_right _ _ ha) (K.mul_mem_left _ _ ha)
  have ht : J = ⊤ := by rw [Ideal.eq_top_iff_one]; exact mem_asIdeal.mpr h1
  have hpow (m : ℕ) : J ^ m = ⊤ := by rw [ht, Ideal.top_pow]
  refine ⟨hn, ht, hpow, ?_⟩
  change J ^ 2 ≠ asIdeal (span ({a ^ 2} : Set Mat))
  rw [hpow, hn]
  have hbot : span ({0} : Set Mat) ≤ ⊥ := span_le.mpr (by simp)
  intro he
  have h : (1 : Mat) ∈ (⊥ : TwoSidedIdeal Mat) := hbot (mem_asIdeal.mp
    (show (1 : Mat) ∈ asIdeal (span ({0} : Set Mat)) from he ▸ Submodule.mem_top))
  exact one_ne_zero ((mem_bot _).mp h)

open TwoSidedIdeal in
theorem matrixPair :
    let a := corner 0 1
    let b := corner 1 0
    let J := asIdeal (span ({a, b} : Set Mat))
    (a + b) ^ 2 = 1 ∧ J ^ 2 = ⊤ ∧ asIdeal (span ({a ^ 2, b ^ 2} : Set Mat)) = ⊥ := by
  let a := corner 0 1
  let b := corner 1 0
  let J := asIdeal (span ({a, b} : Set Mat))
  have square : (a + b) ^ 2 = 1 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, corner, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : b ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b, corner, Matrix.mul_apply, Fin.sum_univ_two]
  have sum : a + b ∈ J := J.add_mem (mem_asIdeal.mpr (subset_span (by simp)))
    (mem_asIdeal.mpr (subset_span (by simp)))
  refine ⟨square, (Ideal.eq_top_iff_one _).mpr (square ▸ Ideal.pow_mem_pow sum 2), ?_⟩
  change asIdeal (span ({a ^ 2, b ^ 2} : Set Mat)) = ⊥
  have ha : a ^ 2 = 0 := matrixFailure.1
  rw [ha, hb, Set.insert_eq_of_mem (Set.mem_singleton _)]
  have hbot : span ({0} : Set Mat) ≤ ⊥ := span_le.mpr (by simp)
  exact bot_unique fun x hx => (mem_bot _).mp (hbot (mem_asIdeal.mp hx))

theorem nilpotentCriterion {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided] :
    (∃ m : ℕ, 0 < m ∧ I ^ m = ⊥) ↔
      ∃ m : ℕ, 0 < m ∧ ∀ x, word (List.replicate m I) x → x = 0 := by
  constructor
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, (nilpotence I m hm).mp h⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨m, hm, (nilpotence I m hm).mpr h⟩

open Polynomial TwoSidedIdeal in
theorem powersExercise {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    let a := corner 0 1
    let b := corner 1 0
    Ideal.span {r} ^ n = Ideal.span {r ^ n} ∧
    (asIdeal (span ({a} : Set Mat))) ^ 2 ≠ asIdeal (span ({a ^ 2} : Set Mat)) ∧
    (asIdeal (span ({a, b} : Set Mat))) ^ 2 ≠ asIdeal (span ({a ^ 2, b ^ 2} : Set Mat)) ∧
    Ideal.span ({2, X} : Set ℤ[X]) ^ 2 ≠ Ideal.span ({2^2, X^2} : Set ℤ[X]) := by
  refine ⟨principalPower r n, matrixFailure.2.2.2, ?_, ?_⟩
  · rw [matrixPair.2.1, matrixPair.2.2]
    exact top_ne_bot
  · intro e
    exact mixed.2 (e ▸ mixed.1)

end Arche.Rings.IdealProducts
