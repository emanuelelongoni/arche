import Mathlib
import Arche.Lessons.Partitions.Basic
import Arche.Lessons.Partitions.TripleProduct

namespace Arche.Lessons.Partitions.Pentagonal
open TripleProduct PowerSeries Finset
noncomputable section

abbrev S := PowerSeries ℤ

def pent (n : ℤ) := (3*n^2+n).toNat / 2

lemma twice (n : ℤ) : 2 * pent n = (3*n^2+n).toNat := by
  have p := lower 3 1 (by decide) n
  norm_num at p
  have h : Even (3*n^2+n) := by
    rcases Int.even_or_odd n with ⟨k,h⟩|⟨k,h⟩
    · exact ⟨6*k^2+k, by rw [h]; ring⟩
    · exact ⟨6*k^2+7*k+2, by rw [h]; ring⟩
  obtain ⟨k,h⟩ := h
  unfold pent
  omega

def series (M : ℕ) : S :=
  ∑ k ∈ range (M+M+1), (-1:S)^(k-M:ℤ).natAbs * X^pent (k-M:ℤ)

lemma regroup (M : ℕ) : productSide (-1:S) (-1) 3 1 M = euler (X^2) (3*M) := by
  induction M with
  | zero => simp [productSide,euler]
  | succ M ih =>
    unfold productSide euler at *
    rw [prod_range_succ, prod_range_succ, Nat.mul_succ 3 M, prod_range_succ,
      prod_range_succ, prod_range_succ, ← ih]
    unfold oddPair
    simp only [← pow_mul, show 3*(2*M+1)-1 = 6*M+2 by omega,
      show 3*(2*M+1)+1 = 6*M+4 by omega, show 2*(3*M+1) = 6*M+2 by omega,
      show 2*(3*M+1+1) = 6*M+4 by omega, show 2*(3*M+1+1+1) = 6*(M+1) by omega]
    ring

lemma doubled (M : ℕ) : sumSide (-1:S) (-1) 3 1 M = expand 2 (by decide) (series M) := by
  unfold sumSide series
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  have h (n : ℤ) : n.toNat + (-n).toNat = n.natAbs := by omega
  simp only [theta, ← pow_add, h, map_mul, map_pow, map_neg, map_one, expand_X,
    ← pow_mul, twice, Nat.cast_ofNat, Nat.cast_one, one_mul]

def cutoff (j : ℕ) := 2*(2*j+1)

def lhs : S := mk fun j => coeff j (euler X (3*cutoff j))
def rhs : S := mk fun j => coeff j (series (cutoff j))

/-- comb.partitions.pentagonal.proof-from-the-triple-product.
Specialize the scaled Jacobi identity at q=X³, z=-X, then extract even degrees. -/
theorem byJacobi : lhs = rhs := by
  ext j
  have h := congrArg (coeff (2*j)) (identity (-1:S) (-1) (by simp) 3 1 (by decide))
  simp only [diagonal, coeff_mk, regroup, doubled, coeff_expand_mul] at h
  have e (m : ℕ) : euler (X^2 : S) m = expand 2 (by decide) (euler X m) := by
    simp [euler, expand_X]
  rw [e, coeff_expand_mul] at h
  simpa only [lhs, rhs, coeff_mk, cutoff] using h


abbrev Parts := Finset ℕ
def size (s : Parts) := ∑ x ∈ s, x
def sign (s : Parts) := (-1:ℤ)^s.card
def distinct (m j : ℕ) := (Icc 1 m).powerset.filter (fun s => size s = j)

/-- comb.partitions.pentagonal.proof-by-an-involution, step 1. -/
theorem signed (m j : ℕ) : coeff j (euler (X:S) m) =
    ∑ s ∈ distinct m j, sign s := by
  have E : euler (X:S) m = ∏ i ∈ Icc 1 m, (1-X^i) := by
    rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range]
    simp [euler,add_comm]
  rw [E]
  simp only [sub_eq_add_neg, prod_one_add, map_sum, distinct, sum_filter]
  apply sum_congr rfl
  intro s _
  rw [prod_neg, prod_pow_eq_pow_sum]
  have h : (-1:S)^s.card = C ((-1:ℤ)^s.card) := by simp
  rw [h, coeff_C_mul, coeff_X_pow]
  simp [size,sign,eq_comm]

-- A consecutive slope b,...,b+a-1 moves to b+1,...,b+a.
def Down (s : Parts) (a b : ℕ) : Prop :=
  0 < a ∧ a < b ∧ a ∈ s ∧ (∀ i ∈ s, a ≤ i ∧ i < b+a) ∧
  ∀ i, b ≤ i → i < b+a → i ∈ s

def Up (s : Parts) (a b : ℕ) : Prop :=
  0 < a ∧ a < b ∧ b ∉ s ∧ (∀ i ∈ s, a < i ∧ i ≤ b+a) ∧
  ∀ i, b < i → i ≤ b+a → i ∈ s

def liftRow (s : Parts) (a b : ℕ) := insert (b+a) ((s.erase a).erase b)
def lowerRow (s : Parts) (a b : ℕ) := insert a (insert b (s.erase (b+a)))

variable {s : Parts} {a b c d : ℕ}

lemma lift_spec (h : Down s a b) :
    Up (liftRow s a b) a b ∧ lowerRow (liftRow s a b) a b = s ∧
      size (liftRow s a b) = size s ∧ sign (liftRow s a b) = -sign s := by
  obtain ⟨ha,hb,hs,B,T⟩ := h
  have bs := T b le_rfl (by omega)
  have no : b+a ∉ s := fun h => (B _ h).2.false
  have n : b+a ∉ (s.erase a).erase b := by simp [no]
  have m : b ∈ s.erase a := by simp [bs,hb.ne']
  refine ⟨⟨ha,hb,by simp [liftRow,ha.ne'],?_,?_⟩,?_,?_,?_⟩
  · intro i hi
    simp only [liftRow, mem_insert, mem_erase] at hi
    rcases hi with rfl | ⟨_,_,hi⟩
    · omega
    · have := B _ hi; omega
  · intro i hi h'
    simp only [liftRow, mem_insert, mem_erase]
    exact or_iff_not_imp_left.mpr fun ne => ⟨by omega,by omega,T i (by omega) (by omega)⟩
  · unfold lowerRow liftRow
    rw [erase_insert n, insert_erase m, insert_erase hs]
  · unfold size liftRow
    rw [sum_insert n, ← sum_erase_add _ _ hs, ← sum_erase_add _ _ m]
    omega
  · unfold sign liftRow
    rw [card_insert_of_notMem n, card_erase_add_one m, ← card_erase_add_one hs, pow_succ]
    ring

lemma lower_spec (h : Up s a b) :
    Down (lowerRow s a b) a b ∧ liftRow (lowerRow s a b) a b = s := by
  obtain ⟨ha,hb,bs,B,T⟩ := h
  have no : a ∉ s := fun h => (B _ h).1.false
  refine ⟨⟨ha,hb,by simp [lowerRow],?_,?_⟩,?_⟩
  · intro i hi
    simp only [lowerRow, mem_insert, mem_erase] at hi
    rcases hi with rfl | rfl | ⟨_,hi⟩
    · omega
    · omega
    · have := B _ hi; omega
  · intro i hi h'
    simp only [lowerRow, mem_insert, mem_erase]
    right
    exact or_iff_not_imp_left.mpr fun ne => ⟨by omega,T i (by omega) (by omega)⟩
  · unfold liftRow lowerRow
    rw [erase_insert (by simp [hb.ne,no]), erase_insert (by simp [bs]),
      insert_erase (T _ (by omega) le_rfl)]

lemma exclusive (h : Down s a b) (g : Up s c d) : False := by
  have h1 := (g.2.2.2.1 a h.2.2.1).1
  have h2 := (h.2.2.2.1 _ (g.2.2.2.2 (d+c) (by have := g.1; omega) le_rfl)).2
  have h3 := (g.2.2.2.1 _ (h.2.2.2.2 (b+a-1) (by have := h.1; omega) (by omega))).2
  exact g.2.2.1 (h.2.2.2.2 _ (by omega) (by omega))

lemma down_unique (h : Down s a b) (g : Down s c d) : a = c ∧ b = d := by
  have := (h.2.2.2.1 c g.2.2.1).1
  have := (g.2.2.2.1 a h.2.2.1).1
  have ha := h.1
  have hc := g.1
  have := (h.2.2.2.1 _ (g.2.2.2.2 (d+c-1) (by omega) (by omega))).2
  have := (g.2.2.2.1 _ (h.2.2.2.2 (b+a-1) (by omega) (by omega))).2
  omega

lemma up_unique (h : Up s a b) (g : Up s c d) : a = c ∧ b = d := by
  have ha := h.1
  have hc := g.1
  have := (h.2.2.2.1 _ (g.2.2.2.2 (d+c) (by omega) le_rfl)).2
  have := (g.2.2.2.1 _ (h.2.2.2.2 (b+a) (by omega) le_rfl)).2
  have h₁ : b ≤ d := by
    by_contra! e
    exact h.2.2.1 (g.2.2.2.2 _ e (by omega))
  have h₂ : d ≤ b := by
    by_contra! e
    exact g.2.2.1 (h.2.2.2.2 _ e (by omega))
  omega

def movable (s : Parts) := ∃ a b, Down s a b ∨ Up s a b
def mate (s t : Parts) := ∃ a b, (Down s a b ∧ t = liftRow s a b) ∨
    (Up s a b ∧ t = lowerRow s a b)

lemma unique {t r : Parts} (ht : mate s t) (hr : mate s r) : t = r := by
  obtain ⟨a,b,⟨h,rfl⟩|⟨h,rfl⟩⟩ := ht
  all_goals obtain ⟨c,d,⟨g,rfl⟩|⟨g,rfl⟩⟩ := hr
  · obtain ⟨rfl,rfl⟩ := down_unique h g; rfl
  · exact (exclusive h g).elim
  · exact (exclusive g h).elim
  · obtain ⟨rfl,rfl⟩ := up_unique h g; rfl

lemma member {m j : ℕ} (hm : j ≤ m) (hs : size s = j) (hp : ∀ i ∈ s, 0 < i) :
    s ∈ distinct m j := by
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,hs⟩
  intro i hi
  have e : i ≤ size s := single_le_sum (f := id) (by intros; omega) hi
  exact mem_Icc.mpr ⟨hp i hi,by omega⟩

open scoped Classical in
/-- comb.partitions.pentagonal.proof-by-an-involution, step 2. -/
theorem cancelPairs (m j : ℕ) (hm : j ≤ m) :
    ∑ s ∈ (distinct m j).filter movable, sign s = 0 := by
  let A := (distinct m j).filter movable
  have H (s : Parts) (hs : s ∈ A) :
      ∃ t ∈ A, mate s t ∧ mate t s ∧ sign s + sign t = 0 := by
    obtain ⟨hs,a,b,h|h⟩ := mem_filter.mp hs
    · obtain ⟨g,E,W,F⟩ := lift_spec h
      refine ⟨liftRow s a b, mem_filter.mpr ⟨member hm (W.trans (mem_filter.mp hs).2)
        (fun i hi => lt_trans g.1 (g.2.2.2.1 i hi).1),a,b,Or.inr g⟩,
        ⟨a,b,Or.inl ⟨h,rfl⟩⟩,⟨a,b,Or.inr ⟨g,E.symm⟩⟩,by rw [F]; ring⟩
    · obtain ⟨g,E⟩ := lower_spec h
      obtain ⟨_,_,W,F⟩ := lift_spec g
      rw [E] at W F
      refine ⟨lowerRow s a b, mem_filter.mpr ⟨member hm (W.symm.trans (mem_filter.mp hs).2)
        (fun i hi => lt_of_lt_of_le g.1 (g.2.2.2.1 i hi).1),a,b,Or.inl g⟩,
        ⟨a,b,Or.inr ⟨h,rfl⟩⟩,⟨a,b,Or.inl ⟨g,E.symm⟩⟩,by rw [F]; ring⟩
  choose f hf M N F using H
  refine sum_involution f F ?_ hf (fun s hs => unique (M _ (hf s hs)) (N s hs))
  intro s hs h e
  have := F s hs
  rw [e] at this
  omega

def block (n : ℤ) := Ico (n.natAbs + (if 0 < n then 1 else 0))
    (n.natAbs + (if 0 < n then 1 else 0) + n.natAbs)

lemma exceptions (hs : ∀ i ∈ s, 0 < i) (h : ¬movable s) : ∃ n, block n = s := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · exact ⟨0, by simp [block]⟩
  let a := s.min' ne
  let c := s.max' ne
  have ha : a ∈ s := min'_mem _ _
  have hc : c ∈ s := max'_mem _ _
  have lo : ∀ i ∈ s, a ≤ i := fun i hi => min'_le _ _ hi
  have hi : ∀ i ∈ s, i ≤ c := fun i hi => le_max' _ _ hi
  have pa := hs a ha
  have ac := hi a ha
  let gaps := Icc 0 c \ s
  have hg : a-1 ∈ gaps := mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    fun e => by have := lo _ e; omega⟩
  let b := gaps.max' ⟨_,hg⟩
  have ab : a-1 ≤ b := le_max' _ _ hg
  have hb : b ∈ gaps := max'_mem _ _
  obtain ⟨bc,bs⟩ := mem_sdiff.mp hb
  have bc := (mem_Icc.mp bc).2
  have lt : b < c := by exact lt_of_le_of_ne bc (fun e => bs (e.symm ▸ hc))
  have top (i : ℕ) (l : b < i) (u : i ≤ c) : i ∈ s := by
    by_contra e
    exact l.not_ge (le_max' gaps i (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,e⟩))
  by_cases e : a ≤ c-b
  · have f : c+1-a ≤ a := by
      by_contra! p
      exact h ⟨a,c+1-a,Or.inl ⟨pa,p,ha,fun i hi' => ⟨lo _ hi',by have := hi _ hi'; omega⟩,
        fun i l u => top i (by omega) (by omega)⟩⟩
    refine ⟨-(a:ℤ),?_⟩
    ext i
    simp [block,show ¬(a:ℤ) < 0 by omega]
    exact ⟨fun h => top i (by omega) (by omega),fun h => by
      have := lo i h; have := hi i h; omega⟩
  · have f : b ≤ c-b := by
      by_contra! p
      exact h ⟨c-b,b,Or.inr ⟨by omega,p,bs,fun i hi' => by
        have := lo i hi'; have := hi i hi'; omega,fun i l u => top i l (by omega)⟩⟩
    refine ⟨(b:ℤ),?_⟩
    ext i
    simp [block,show 0 < b by omega]
    exact ⟨fun h => top i (by omega) (by omega),fun h => by
      have := lo i h; have := hi i h; omega⟩

lemma fixed (n : ℤ) : ¬movable (block n) := by
  let k := n.natAbs
  let l := k + (if 0 < n then 1 else 0)
  have L : k ≤ l ∧ l ≤ k+1 := by unfold l; split <;> omega
  change ¬movable (Ico l (l+k))
  rintro ⟨a,b,h|h⟩
  · have := mem_Ico.mp h.2.2.1
    have := mem_Ico.mp (h.2.2.2.2 (b+a-1) (by have := h.1; omega) (by omega))
    have := h.2.1
    omega
  · have := mem_Ico.mp (h.2.2.2.2 (b+a) (by have := h.1; omega) le_rfl)
    have := (h.2.2.2.1 l (mem_Ico.mpr ⟨le_rfl,by omega⟩)).1
    have := h.2.1
    have := (h.2.2.2.1 (l+k-1) (mem_Ico.mpr (by omega))).2
    exact h.2.2.1 (mem_Ico.mpr (by omega))

lemma block_size (n : ℤ) : size (block n) = pent n := by
  let k := n.natAbs
  let l := k + (if 0 < n then 1 else 0)
  have E : 2*size (block n) = 2*k*l + k*(k-1) := by
    change 2*(∑ i ∈ Ico l (l+k), i) = _
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, sum_add_distrib, sum_const,
      card_range, smul_eq_mul, sum_range_id]
    have h : Even (k*(k-1)) := by
      rcases Nat.even_or_odd k with e|e
      · exact e.mul_right _
      · exact (Nat.Odd.sub_odd e (by decide : Odd 1)).mul_left _
    have := Nat.mul_div_cancel' (even_iff_two_dvd.mp h)
    rw [mul_add, ← mul_assoc, this]
  have F : ((2*k*l + k*(k-1) : ℕ):ℤ) = 3*n^2+n := by
    by_cases hn : n = 0
    · simp [l,k,hn]
    have hk : 1 ≤ k := by unfold k; omega
    unfold l
    push_cast [Nat.cast_sub hk]
    split
    · rw [show (k:ℤ) = n by unfold k; omega]; ring
    · rw [show (k:ℤ) = -n by unfold k; omega]; ring
  have := twice n
  omega

lemma pent_unique : Function.Injective pent := by
  intro n m h
  have H (i : ℤ) : (2:ℤ)*pent i = 3*i^2+i := by
    have eq := twice i
    have p := lower 3 1 (by decide) i
    simp only [Nat.cast_ofNat,Nat.cast_one,one_mul] at p
    omega
  have E : (n-m)*(3*(n+m)+1) = 0 := by
    have he := H n
    rw [h] at he
    linear_combination H m - he
  rcases mul_eq_zero.mp E with e|e <;> omega

open scoped Classical in
/-- comb.partitions.pentagonal.proof-by-an-involution, step 3. -/
theorem byFranklin : lhs = rhs := by
  ext j
  simp only [lhs,rhs,coeff_mk,signed]
  let M := cutoff j
  have hm : 2*j ≤ M := by unfold M cutoff; omega
  rw [← sum_filter_add_sum_filter_not _ movable, cancelPairs _ _ (by omega), zero_add]
  have right : coeff j (series M) =
      ∑ k ∈ (range (M+M+1)).filter (fun k : ℕ => pent (k-M:ℤ) = j), (-1:ℤ)^(k-M:ℤ).natAbs := by
    unfold series
    rw [map_sum, sum_filter]
    apply sum_congr rfl
    intro k _
    rw [show (-1:S)^(k-M:ℤ).natAbs = C ((-1:ℤ)^(k-M:ℤ).natAbs) by simp,
      coeff_C_mul, coeff_X_pow]
    simp [eq_comm]
  rw [right]
  symm
  apply sum_bij (fun (k : ℕ) _ => block (k-M:ℤ))
  · intro k hk
    refine mem_filter.mpr ⟨member (by omega) ((block_size _).trans (mem_filter.mp hk).2) ?_,
      fixed _⟩
    intro i hi
    simp only [block,mem_Ico] at hi
    split at hi <;> omega
  · intro k _ l _ e
    have h := congrArg size e
    rw [block_size,block_size] at h
    have := pent_unique h
    omega
  · intro s hs
    obtain ⟨hs,h⟩ := mem_filter.mp hs
    obtain ⟨sub,sz⟩ := mem_filter.mp hs
    obtain ⟨n,rfl⟩ := exceptions (fun i hi => (mem_Icc.mp (mem_powerset.mp sub hi)).1) h
    rw [block_size] at sz
    have := twice n
    have e := lower 3 1 (by decide) n
    simp only [Nat.cast_ofNat,Nat.cast_one,one_mul] at e
    have en : (((n+M).toNat:ℤ)-M) = n := by omega
    exact ⟨(n+M).toNat,mem_filter.mpr ⟨mem_range.mpr (by omega), by rw [en,sz]⟩,by rw [en]⟩
  · intro k _
    simp [sign,block]


/-- Both proofs give the even-minus-odd count through the same coefficient map. -/
theorem parity (proof : lhs = rhs) (j : ℕ) :
    let A := distinct (3*cutoff j) j
    ((A.filter fun s => Even s.card).card : ℤ) - (A.filter fun s => Odd s.card).card =
      coeff j rhs := by
  intro A
  rw [← proof]
  simp only [lhs,coeff_mk,signed]
  change _ = ∑ s ∈ A, sign s
  rw [← sum_boole, ← sum_boole, ← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  rcases Nat.even_or_odd s.card with e|e
  · simp [sign,e.neg_one_pow,e,Nat.not_odd_iff_even.mpr e]
  · simp [sign,e.neg_one_pow,e,Nat.not_even_iff_odd.mpr e]

/-- The signed difference vanishes off the generalized pentagonal numbers. -/
theorem off (j : ℕ) (h : ∀ n, pent n ≠ j) : coeff j rhs = 0 := by
  rw [rhs,coeff_mk,series,map_sum]
  apply sum_eq_zero
  intro k _
  rw [show (-1:S)^(k-cutoff j:ℤ).natAbs = C ((-1:ℤ)^(k-cutoff j:ℤ).natAbs) by simp,
    coeff_C_mul,coeff_X_pow,ite_eq_right (h _).symm,mul_zero]

/-- At the index of n the signed difference is (-1)^|n|, including n=0. -/
theorem atPent (n : ℤ) : coeff (pent n) rhs = (-1:ℤ)^n.natAbs := by
  let M := cutoff (pent n)
  have p := lower 3 1 (by decide) n
  simp only [Nat.cast_ofNat,Nat.cast_one,one_mul] at p
  have t := twice n
  have m : 2*pent n ≤ M := by unfold M cutoff; omega
  have e : (((n+M).toNat:ℤ)-M) = n := by omega
  rw [rhs,coeff_mk,series,map_sum]
  rw [sum_eq_single_of_mem (n+M).toNat (mem_range.mpr (by change _ < M+M+1; omega))]
  · change coeff (pent n) ((-1:S)^(((n+M).toNat:ℤ)-M).natAbs *
      X^pent (((n+M).toNat:ℤ)-M)) = _
    rw [e,show (-1:S)^n.natAbs = C ((-1:ℤ)^n.natAbs) by simp,coeff_C_mul,coeff_X_pow]
    simp
  · intro k _ h
    have ne : pent n ≠ pent (k-M:ℤ) := fun he => by have := pent_unique he; omega
    rw [show (-1:S)^(k-cutoff (pent n):ℤ).natAbs =
        C ((-1:ℤ)^(k-cutoff (pent n):ℤ).natAbs) by simp,coeff_C_mul,coeff_X_pow,
        ite_eq_right ne,mul_zero]

end
end Arche.Lessons.Partitions.Pentagonal
