import Mathlib
import Arche.Lessons.Partitions.Substitution

namespace Arche.Lessons.Partitions.Lagrange
open PowerSeries Finset
noncomputable section
variable {R : Type*} [CommRing R]
local notation "δ" => PowerSeries.derivative

def Sol (φ f : R⟦X⟧) : Prop := constantCoeff f = 0 ∧ f = X * φ.subst f

-- Step 1. g = X / φ, written with the inverse of a unit.
lemma solution (φ : R⟦X⟧) (h : IsUnit (constantCoeff φ)) :
    ∃ g : R⟦X⟧, g * φ = X ∧ constantCoeff g = 0 ∧
      (∃! f, Sol φ f) ∧ ∀ f, Sol φ f → f.subst g = X := by
  obtain ⟨U, rfl⟩ := isUnit_iff_constantCoeff.mpr h
  let g : R⟦X⟧ := X * (↑U⁻¹ : R⟦X⟧)
  have gp : g * (↑U : R⟦X⟧) = X := by simp [g, mul_assoc]
  have hg : constantCoeff g = 0 := by simp [g]
  have lin : IsUnit (coeff 1 g) := by
    rw [show g = X * (↑U⁻¹ : R⟦X⟧) from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
    exact (U⁻¹).isUnit.map _
  have equiv (f : R⟦X⟧) : Sol ↑U f ↔ constantCoeff f = 0 ∧ g.subst f = X := by
    unfold Sol
    apply and_congr_right
    intro hf
    have hs := HasSubst.of_constantCoeff_zero' hf
    have t := congrArg (PowerSeries.subst f) gp
    rw [subst_mul hs, subst_X hs] at t
    have u : IsUnit (PowerSeries.subst f (↑U : R⟦X⟧)) := by
      rw [← coe_substAlgHom hs]
      exact U.isUnit.map _
    exact ⟨fun e => u.mul_right_cancel (t.trans e), fun e => by rw [e] at t; exact t.symm⟩
  refine ⟨g,gp,hg,?_,fun f hf => ?_⟩
  · simp_rw [equiv]
    exact Substitution.rightInverse hg lin
  · obtain ⟨hz,he⟩ := (equiv f).mp hf
    exact ((Substitution.inverse hg).2 f hz he).1

lemma euler (a : R⟦X⟧) (m : ℕ) : a * δ (a^m) = m * a^m * δ a := by
  cases m with
  | zero => simp
  | succ m => rw [derivative_pow, Nat.add_sub_cancel, pow_succ]; ring

lemma extract (a : R⟦X⟧) (n : ℕ) : coeff n (X * δ a) = n * coeff n a := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

-- Step 2. Substitute the inverse, discarding terms above degree n before
-- applying X d/dX, which preserves the discarded ideal.
lemma expansion (g F : R⟦X⟧) (hg : constantCoeff g = 0) (n : ℕ) :
    X^(n+1) ∣ F.subst g - ∑ m ∈ range (n+1), C (coeff m F) * g^m := by
  rw [X_pow_dvd_iff]
  intro j hj
  rw [map_sub, sub_eq_zero, coeff_subst' (.of_constantCoeff_zero' hg), map_sum]
  rw [finsum_eq_sum_of_support_subset (s := range (n+1))]
  · simp [coeff_C_mul]
  intro i hi
  by_contra hn
  simp only [mem_coe, mem_range] at hn
  have d := pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) i
  exact hi (by simp [X_pow_dvd_iff.mp d j (by omega)])

-- Residue of g^(m-n-1) g' after multiplication by X^(n+1).
def res (g φ : R⟦X⟧) (m n : ℕ) := coeff n (g^m * φ^n * (φ * δ g))

variable [Algebra ℚ R]

lemma residue (g φ : R⟦X⟧) (gp : g * φ = X) (hg : constantCoeff g = 0) (m n : ℕ) :
    res g φ m n = if m = n then 1 else 0 := by
  have dg := congrArg δ gp
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X] at dg
  by_cases eq : m = n
  · subst m
    unfold res
    rw [ite_eq_left rfl, ← mul_pow, gp, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, eq_sub_of_add_eq' dg, map_sub, map_one, map_mul]
    simp [hg]
  rw [ite_eq_right eq]
  let P := g^m * φ^n
  have identity : X * δ P = (m:R⟦X⟧) * (P * (φ * δ g)) +
      (n:R⟦X⟧) * (P - P * (φ * δ g)) := by
    unfold P
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ← gp]
    linear_combination φ^(n+1) * (euler g m) + g^(m+1) * (euler φ n) +
      (n:R⟦X⟧) * g^m * φ^n * dg
  have t := congrArg (coeff n) identity
  rw [extract, map_add, ← map_natCast (C (R := R)) m, coeff_C_mul,
    ← map_natCast (C (R := R)) n, coeff_C_mul, map_sub] at t
  have u : IsUnit ((m:R)-n) := by
    have hq : (m:ℚ) ≠ n := by exact_mod_cast eq
    simpa using (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hq)).map (algebraMap ℚ R)
  apply u.mul_left_cancel
  unfold res
  change _ * coeff n (P * (φ * δ g)) = _
  linear_combination -t

lemma formula (φ g F : R⟦X⟧) (hg : constantCoeff g = 0) (gp : g * φ = X)
    (n k : ℕ) (hk : k ≤ n) (eq : F.subst g = X^k) :
    (n:R) * coeff n F = k * coeff (n-k) (φ^n) := by
  let S := ∑ m ∈ range (n+1), C (coeff m F) * g^m
  have d : X^(n+1) ∣ X^k - S := eq ▸ expansion g F hg n
  have dd : X^(n+1) ∣ X * δ (X^k - S) := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [extract, X_pow_dvd_iff.mp d i hi, mul_zero]
  have t := X_pow_dvd_iff.mp (dvd_mul_of_dvd_left dd (φ^n)) n (by omega)
  rw [map_sub, mul_sub, sub_mul, map_sub, sub_eq_zero, euler, derivative_X, mul_one, mul_assoc,
    ← map_natCast (C (R := R)) k, coeff_C_mul, coeff_X_pow_mul', ite_eq_left hk] at t
  rw [t]
  unfold S
  rw [map_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
  have one (m : ℕ) : coeff n (X * δ (C (coeff m F) * g^m) * φ^n) =
      coeff m F * ((m:R) * res g φ m n) := by
    unfold res
    rw [← coeff_C_mul, ← coeff_C_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero, ← gp]
    congr 1
    rw [map_natCast]
    linear_combination C (coeff m F) * φ^(n+1) * (euler g m)
  simp_rw [one, residue g φ gp hg _ _]
  simp [mul_ite, mul_comm]

/-- comb.partitions.lagrange.proof-by-residues. Clear the Laurent denominator
before extracting the residue, then divide by the positive integer n. -/
theorem byResidues (φ : R⟦X⟧) (h : IsUnit (constantCoeff φ)) :
    (∃! f, Sol φ f) ∧ ∀ f, Sol φ f → ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      coeff n (f^k) = algebraMap ℚ R ((k:ℚ)/n) * coeff (n-k) (φ^n) := by
  obtain ⟨g,gp,hg,ex,inv⟩ := solution φ h
  refine ⟨ex, ?_⟩
  intro f hf n k hp hk
  have e : PowerSeries.subst g (f^k) = X^k := by
    rw [subst_pow (.of_constantCoeff_zero' hg), inv f hf]
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have u : IsUnit (n:R) := by simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℚ R)
  apply u.mul_left_cancel
  rw [formula φ g _ hg gp n k hk e, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n,
    ← map_mul, mul_div_cancel₀ _ hn, map_natCast]


namespace Rotation
open Classical
variable {S : Type*} [CommRing S]

-- Remaining height drops by one and then increases by the chosen index.
def climb : ℕ → List ℕ → Prop
  | k, [] => k = 0
  | 0, _::_ => False
  | k+1, j::l => climb (k+j) l

lemma height {k : ℕ} {l : List ℕ} (h : climb k l) : l.sum + k = l.length := by
  induction l generalizing k with
  | nil => simp [climb] at *; exact h
  | cons j l ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      have := ih (k := k+j) h
      simp only [List.sum_cons,List.length_cons]
      omega

lemma join {i j : ℕ} {x y : List ℕ} (hx : climb i x) (hy : climb j y) :
    climb (i+j) (x++y) := by
  induction x generalizing i with
  | nil => simp [climb] at hx; simpa [hx]
  | cons a x ih =>
    cases i with
    | zero => contradiction
    | succ i =>
      rw [Nat.succ_add,List.cons_append,climb,Nat.add_right_comm]
      exact ih hx

lemma splitAtHeight (i j : ℕ) (l : List ℕ) (h : climb (i+j) l) :
    ∃ x y, l = x++y ∧ climb i x ∧ climb j y := by
  induction l generalizing i with
  | nil =>
    simp [climb] at h
    exact ⟨[],[],rfl,h.1,h.2⟩
  | cons a l ih =>
    cases i with
    | zero => exact ⟨[],_,rfl,rfl,by simpa using h⟩
    | succ i =>
      rw [Nat.succ_add,climb,Nat.add_right_comm] at h
      obtain ⟨x,y,rfl,hx,hy⟩ := ih _ h
      exact ⟨a::x,y,rfl,hx,hy⟩

lemma first {i : ℕ} {x y : List ℕ} (hx : climb i x) (hy : climb i (x++y)) : y = [] := by
  induction x generalizing i with
  | nil =>
    simp [climb] at hx
    subst i
    cases y <;> simp [climb] at *
  | cons a x ih =>
    cases i with
    | zero => contradiction
    | succ i => exact ih (i := i+a) hx hy

def words : ℕ → ℕ → Finset (List ℕ)
  | 0,s => if s = 0 then {[]} else ∅
  | n+1,s => (range (s+1)).biUnion fun i => (words n (s-i)).image (i :: ·)

@[simp] lemma memWords {n s : ℕ} {x : List ℕ} :
    x ∈ words n s ↔ x.length = n ∧ x.sum = s := by
  induction n generalizing s x with
  | zero => cases x <;> by_cases q : s = 0 <;> simp [words,q,eq_comm]
  | succ n ih =>
    cases x with
    | nil => simp [words]
    | cons a x =>
      simp [words,ih]
      omega

def walks (n k : ℕ) := (words n (n-k)).filter (climb k)
@[simp] lemma memWalks {n k : ℕ} {x : List ℕ} :
    x ∈ walks n k ↔ x.length = n ∧ climb k x := by
  rw [walks,mem_filter,memWords]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by have := height h.2; omega⟩,h.2⟩⟩

def wt (φ : S⟦X⟧) (l : List ℕ) := (l.map (fun i => coeff i φ)).prod
def F (φ : S⟦X⟧) (k : ℕ) : S⟦X⟧ := mk fun n => ∑ l ∈ walks n k, wt φ l

lemma pieces (φ : S⟦X⟧) (i j : ℕ) : F φ i * F φ j = F φ (i+j) := by
  ext n
  rw [coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [F,coeff_mk,Finset.sum_mul]
  simp only [Finset.mul_sum]
  simp_rw [← sum_product']
  rw [sum_sigma']
  apply sum_bij (fun p _ => p.2.1 ++ p.2.2)
  · rintro ⟨d,x,y⟩ h
    simp only [mem_sigma,mem_range,mem_product,memWalks] at h
    exact memWalks.mpr ⟨by rw [List.length_append,h.2.1.1,h.2.2.1];omega,
      join h.2.1.2 h.2.2.2⟩
  · rintro ⟨d,x,y⟩ h ⟨e,z,w⟩ t eq
    simp only [mem_sigma,mem_range,mem_product,memWalks] at h t
    have ex : x = z := by
      rcases List.append_eq_append_iff.mp eq with ⟨u,rfl,_⟩|⟨u,rfl,_⟩
      · rw [first h.2.1.2 t.2.1.2,List.append_nil]
      · rw [first t.2.1.2 h.2.1.2,List.append_nil]
    obtain ⟨_,rfl⟩ := List.append_inj eq (by rw [ex])
    subst z
    rw [← h.2.1.1,← t.2.1.1]
  · intro l hl
    obtain ⟨len,cl⟩ := memWalks.mp hl
    obtain ⟨x,y,rfl,hx,hy⟩ := splitAtHeight i j l cl
    rw [List.length_append] at len
    refine ⟨⟨x.length,x,y⟩,?_,rfl⟩
    simp [hx,hy,← len]
  · intro p _
    simp [wt]

lemma powers (φ : S⟦X⟧) (k : ℕ) : F φ 1 ^ k = F φ k := by
  induction k with
  | zero =>
    have w (n) : walks n 0 = if n = 0 then {[]} else ∅ := by
      ext l
      cases l <;> by_cases q : n = 0 <;> simp [climb,q,eq_comm]
    ext n
    by_cases h : n = 0 <;> simp [F,w,h,wt,coeff_one]
  | succ k ih => rw [pow_succ,ih,pieces]

lemma noConst (φ : S⟦X⟧) : constantCoeff (F φ 1) = 0 := by
  have e : walks 0 1 = ∅ := by ext x; cases x <;> simp [climb]
  simp [F,e]

lemma equation (φ : S⟦X⟧) : Sol φ (F φ 1) := by
  refine ⟨noConst φ, ?_⟩
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,noConst]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_subst' (.of_constantCoeff_zero' (noConst φ)),
      finsum_eq_sum_of_support_subset (s := range (n+1))]
    · simp_rw [powers]
      simp only [F,coeff_mk,smul_eq_mul,Finset.mul_sum]
      rw [sum_sigma']
      symm
      apply sum_bij (fun p _ => p.1 :: p.2)
      · rintro ⟨a,l⟩ h
        simp [climb] at *
        exact h.2
      · rintro ⟨a,l⟩ _ ⟨b,t⟩ _ e
        simpa using e
      · rintro (_|⟨a,l⟩) h
        · simp at h
        simp [climb] at h
        refine ⟨⟨a,l⟩,?_,rfl⟩
        have := height h.2
        simp [h]; omega
      · intro p _
        simp [wt]
    intro i hi
    by_contra hn
    simp only [mem_coe,mem_range] at hn
    exact hi (by simp [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd
      (X_dvd_iff.mpr (noConst φ)) i) n (by omega)])

lemma forced {φ f : S⟦X⟧} (h : Sol φ f) : f = F φ 1 := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply,h.1,noConst]
    | succ n =>
      have d : X^(n+1) ∣ f - F φ 1 := by
        rw [X_pow_dvd_iff]
        intro i hi
        rw [map_sub,ih i hi,sub_self]
      rw [h.2, (equation φ).2,coeff_succ_X_mul,coeff_succ_X_mul,
        coeff_subst' (.of_constantCoeff_zero' h.1),
        coeff_subst' (.of_constantCoeff_zero' (noConst φ))]
      apply finsum_congr
      intro i
      have q := X_pow_dvd_iff.mp (d.trans (sub_dvd_pow_sub_pow _ _ i)) n (by omega)
      rw [map_sub,sub_eq_zero] at q
      rw [q]

def high : List ℕ → ℤ
  | [] => 0
  | a::l => max 0 (1 - (a:ℤ) + high l)

lemma high_ge (l : List ℕ) : (l.length:ℤ) - l.sum ≤ high l := by
  induction l with
  | nil => simp [high]
  | cons a l ih => simp only [high,List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one]; omega

lemma extend (l : List ℕ) (a : ℕ) :
    high (l++[a]) = max (high l) ((l.length:ℤ)+1-l.sum-a) := by
  induction l with
  | nil => simp [high]
  | cons b l ih =>
    rw [List.cons_append,high,ih,high,List.length_cons,List.sum_cons]
    push_cast
    omega

lemma record (l : List ℕ) (a k : ℕ) (e : l.sum + a + k = l.length+1) :
    climb k (l++[a]) ↔ high l < k := by
  induction l generalizing k with
  | nil =>
    cases k <;> simp [climb,high] at *; omega
  | cons b l ih =>
    cases k with
    | zero => simp [climb,high]
    | succ k =>
      simp only [List.sum_cons,List.length_cons] at e
      rw [List.cons_append,climb,ih _ (by omega),high]
      push_cast
      omega

-- Step 3. Track the maximum over a moving period. Moving the first
-- step to the end raises this maximum by one precisely at a record.
lemma moving (l : List ℕ) (k d : ℕ) (pos : 0 < k)
    (e : l.sum + k = l.length) (hd : d ≤ l.length) :
    (∑ i ∈ range d, if climb k (l.rotate (i+1)) then (1:ℤ) else 0) =
      high (l.rotate d) - high l + d - (l.take d).sum := by
  induction d generalizing l with
  | zero => simp
  | succ d ih =>
    cases l with
    | nil => simp at hd
    | cons a l =>
      simp only [List.length_cons,List.sum_cons] at e hd
      rw [sum_range_succ']
      simp only [List.rotate_cons_succ,List.rotate_zero]
      rw [ih (l++[a]) (by simp; omega) (by simp;omega),List.take_succ_cons,
        List.take_append_of_le_length (by omega),List.sum_cons,extend,high,record l a k (by omega)]
      have := high_ge l
      simp only [Nat.cast_add,Nat.cast_one]
      split <;> omega

lemma rotations (l : List ℕ) (k : ℕ) (pos : 0 < k) (e : l.sum+k = l.length) :
    (∑ i ∈ range l.length, if climb k (l.rotate (i+1)) then (1:ℕ) else 0) = k := by
  have t := moving l k l.length pos e le_rfl
  rw [List.rotate_length,List.take_length,sub_self,zero_add] at t
  have h : (l.length:ℤ) - l.sum = k := by omega
  rw [h] at t
  exact_mod_cast t

-- Step 4. All words correspond to unconstrained choices of terms.
lemma allWords (φ : S⟦X⟧) (n s : ℕ) :
    coeff s (φ^n) = ∑ l ∈ words n s, wt φ l := by
  induction n generalizing s with
  | zero => by_cases h : s = 0 <;> simp [words,wt,h,coeff_one]
  | succ n ih =>
    rw [pow_succ',coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [ih, Finset.mul_sum]
    rw [sum_sigma']
    apply sum_bij (fun p _ => p.1 :: p.2)
    · rintro ⟨a,l⟩ h
      simp at *
      omega
    · rintro ⟨a,l⟩ _ ⟨b,t⟩ _ e
      simpa using e
    · rintro (_|⟨a,l⟩) h
      · simp at h
      simp at h
      refine ⟨⟨a,l⟩,?_,rfl⟩
      simp;omega
    · intro p _
      simp [wt]

lemma invariantSum (φ : S⟦X⟧) (n k i : ℕ) :
    (∑ l ∈ words n (n-k), if climb k (l.rotate i) then wt φ l else 0) =
      coeff n (F φ k) := by
  rw [F,coeff_mk,walks,sum_filter]
  apply sum_nbij' (fun l => l.rotate i) (fun l => l.rotate (n - i%n))
  · simp
  · simp
  · intro l hl
    have h := (memWords.mp hl).1
    by_cases hn : n = 0
    · simp [hn] at h; simp [h]
    rw [← List.rotate_mod l i,h,List.rotate_rotate,Nat.add_sub_of_le (Nat.mod_lt i (Nat.pos_of_ne_zero hn)).le,← h,List.rotate_length]
  · intro l hl
    have h := (memWords.mp hl).1
    by_cases hn : n = 0
    · simp [hn] at h; simp [h]
    rw [← List.rotate_mod _ i,List.length_rotate,h,List.rotate_rotate,
      Nat.sub_add_cancel (Nat.mod_lt i (Nat.pos_of_ne_zero hn)).le,← h,List.rotate_length]
  · intro l _
    have w : wt φ (l.rotate i) = wt φ l := ((List.rotate_perm l i).map _).prod_eq
    rw [w]

/-- comb.partitions.lagrange.proof-by-rotations. Double count weighted
words with a marked rotation, before division, over any commutative ring. -/
theorem counted (φ : S⟦X⟧) (n k : ℕ) (hp : 1 ≤ k) (hk : k ≤ n) :
    (n:S) * coeff n (F φ 1 ^ k) = k * coeff (n-k) (φ^n) := by
  rw [powers, allWords]
  calc
    _ = ∑ i ∈ range n, ∑ l ∈ words n (n-k),
        if climb k (l.rotate (i+1)) then wt φ l else 0 := by simp_rw [invariantSum];simp
    _ = _ := by
      rw [sum_comm,Finset.mul_sum]
      apply sum_congr rfl
      intro l hl
      obtain ⟨len,tot⟩ := memWords.mp hl
      have t := rotations l k hp (by omega)
      rw [len] at t
      conv_rhs => rw [← t]
      simp only [Nat.cast_sum,Finset.sum_mul,ite_mul,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,one_mul,zero_mul]

/-- comb.partitions.lagrange.proof-by-rotations. First-passage decomposition,
coefficient recursion, periodic records and the k/n factor. -/
theorem byRotations (φ : R⟦X⟧) :
    (∃! f, Sol φ f) ∧ ∀ f, Sol φ f → ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      coeff n (f^k) = algebraMap ℚ R ((k:ℚ)/n) * coeff (n-k) (φ^n) := by
  refine ⟨⟨F φ 1,equation φ,fun _ => forced⟩,?_⟩
  intro f hf n k hp hk
  rw [forced hf]
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have u : IsUnit (n:R) := by simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℚ R)
  apply u.mul_left_cancel
  rw [counted φ n k hp hk, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n,
    ← map_mul, mul_div_cancel₀ _ hn, map_natCast]
end Rotation

end
end Arche.Lessons.Partitions.Lagrange
