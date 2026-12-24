import Mathlib
namespace Arche.Lessons.NoncommutativeRings.Weyl

noncomputable section
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {p q : A}

lemma move (h : p*q-q*p = 1) (i : ℕ) :
    p*q^i-q^i*p = i • q^(i-1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    calc
      _ = (p*q^i-q^i*p)*q + q^i*(p*q-q*p) := by rw [pow_succ]; noncomm_ring
      _ = _ := by
        rw [ih, h, smul_mul_assoc, mul_one, add_smul, one_smul, Nat.add_sub_cancel]
        cases i with
        | zero => simp
        | succ i => rw [Nat.add_sub_cancel, ← pow_succ]

lemma other (h : p*q-q*p = 1) (j : ℕ) :
    p^j*q-q*p^j = j • p^(j-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = p*(p^j*q-q*p^j) + (p*q-q*p)*p^j := by rw [pow_succ']; noncomm_ring
      _ = _ := by
        rw [ih, h, mul_smul_comm, one_mul, add_smul, one_smul, Nat.add_sub_cancel]
        cases j with
        | zero => simp
        | succ j => rw [Nat.add_sub_cancel, ← pow_succ']

def mon (q p : A) (a : ℕ × ℕ) := q^a.1*p^a.2

lemma normal (h : p*q-q*p = 1) (gen : Algebra.adjoin K ({p,q} : Set A) = ⊤)
    (x : A) : x ∈ Submodule.span K (Set.range (mon q p)) := by
  let V := Submodule.span K (Set.range (mon q p))
  have mem (i j : ℕ) : q^i*p^j ∈ V := Submodule.subset_span ⟨(i,j),rfl⟩
  have stable (a : A) (ha : a ∈ Algebra.adjoin K ({p,q} : Set A)) :
      ∀ y ∈ V, a*y ∈ V := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      intro y hy
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨⟨i,j⟩,rfl⟩ := hb
        change a*(q^i*p^j) ∈ V
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
        rcases ha with rfl | rfl
        · rw [← mul_assoc, sub_eq_iff_eq_add.mp (move h i), add_mul, smul_mul_assoc,
            mul_assoc, ← pow_succ']
          exact V.add_mem (V.toAddSubmonoid.nsmul_mem (mem _ _) _) (mem _ _)
        · rw [← mul_assoc, ← pow_succ']
          exact mem _ _
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add]; exact V.add_mem hu hv
      | smul c u _ hu => rw [mul_smul_comm]; exact V.smul_mem c hu
    | algebraMap c => intro y hy; rw [← Algebra.smul_def]; exact V.smul_mem c hy
    | add a b _ _ ha hb => intro y hy; rw [add_mul]; exact V.add_mem (ha y hy) (hb y hy)
    | mul a b _ _ ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
  simpa using stable x (by rw [gen]; trivial) 1 (by simpa using mem 0 0)

lemma lower (D : Module.End K A) (v : ℕ → A)
    (h : ∀ i, D (v i) = i • v (i-1)) (i : ℕ) :
    (D^i) (v i) = i.factorial • v 0 ∧ ∀ m > i, (D^m) (v i) = 0 := by
  induction i with
  | zero =>
    refine ⟨by simp, ?_⟩
    rintro (_|m) hm
    · omega
    · rw [pow_succ, mul_apply_eq_comp, h, zero_smul, map_zero]
  | succ i ih =>
    constructor
    · rw [pow_succ, mul_apply_eq_comp, h, Nat.add_sub_cancel, map_nsmul, ih.1,
        Nat.factorial_succ, mul_smul]
    · rintro (_|m) hm
      · omega
      · rw [pow_succ, mul_apply_eq_comp, h, Nat.add_sub_cancel, map_nsmul,
          ih.2 m (by omega), smul_zero]

lemma stays (I : Ideal A) (D : Module.End K A) (h : ∀ a ∈ I, D a ∈ I)
    (n : ℕ) (x : A) (hx : x ∈ I) : (D^n) x ∈ I := by
  induction n with
  | zero => simpa
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact h _ ih

lemma extract [CharZero K] (h : p*q-q*p = 1) (I : Ideal A) [I.IsTwoSided]
    (x : A) (hx : x ∈ I) (c : ℕ × ℕ →₀ K)
    (hc : (c.sum fun i t => t • mon q p i) = x) (ne : c.support.Nonempty) : I = ⊤ := by
  let L : Module.End K A := LinearMap.mul K A p - (LinearMap.mul K A).flip p
  let D : Module.End K A := (LinearMap.mul K A).flip q - LinearMap.mul K A q
  have left (j i : ℕ) : L (q^i*p^j) = i • (q^(i-1)*p^j) := by
    change p*(q^i*p^j)-(q^i*p^j)*p = _
    rw [← smul_mul_assoc, ← move h, sub_mul, mul_assoc, mul_assoc, mul_assoc,
      ← pow_succ, ← pow_succ']
  have right (i j : ℕ) : D (q^i*p^j) = j • (q^i*p^(j-1)) := by
    change q^i*p^j*q-q*(q^i*p^j) = _
    rw [← mul_smul_comm, ← other h, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← pow_succ, ← pow_succ']
  obtain ⟨a,ha,ma⟩ := c.support.exists_max_image Prod.fst ne
  let s := c.support.filter fun b => b.1 = a.1
  obtain ⟨b,hb,mb⟩ := s.exists_max_image Prod.snd ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨bc,ba⟩ := Finset.mem_filter.mp hb
  have first := stays I L (fun y hy => I.sub_mem (I.mul_mem_left p hy)
    (I.mul_mem_right p hy)) a.1 x hx
  have last := stays I D (fun y hy => I.sub_mem (I.mul_mem_right q hy)
    (I.mul_mem_left q hy)) b.2 _ first
  rw [← hc, Finsupp.sum, map_sum, map_sum, Finset.sum_eq_single_of_mem b bc] at last
  · simp only [mon, map_smul, ba, (lower L _ (left b.2) a.1).1, map_nsmul,
      (lower D _ (right 0) b.2).1] at last
    simp only [pow_zero, mul_one] at last
    have unit : IsUnit (c b • (a.1.factorial • (b.2.factorial • (1:A)))) := by
      rw [← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, smul_smul, smul_smul,
        Algebra.smul_def, mul_one]
      exact (isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero
        (Finsupp.mem_support_iff.mp bc) (by exact_mod_cast Nat.factorial_ne_zero _))
          (by exact_mod_cast Nat.factorial_ne_zero _))).map _
    exact I.eq_top_of_isUnit_mem last unit
  · intro d hd db
    simp only [mon, map_smul]
    rcases (ma d hd).lt_or_eq with lt|eq
    · rw [(lower L _ (left d.2) d.1).2 _ lt, map_zero, smul_zero]
    · have lt := lt_of_le_of_ne (mb d (Finset.mem_filter.mpr ⟨hd,eq⟩))
        (fun e => db (Prod.ext (eq.trans ba.symm) e))
      rw [eq, (lower L _ (left d.2) a.1).1, map_nsmul,
        (lower D _ (right 0) d.2).2 _ lt, smul_zero, smul_zero]

/-- ring.noncomm.weyl.proof: extract the lexicographically last coefficient. -/
theorem simple [CharZero K] [Nontrivial A] (h : p*q-q*p = 1)
    (gen : Algebra.adjoin K ({p,q} : Set A) = ⊤) : IsSimpleRing A := by
  refine isSimpleRing_iff_isTwoSided_imp.mpr ⟨inferInstance, fun I ht => ?_⟩
  by_cases hz : I = ⊥
  · exact Or.inl hz
  right
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (normal h gen x)
  have ne : c.support.Nonempty := by
    by_contra hn
    rw [Finsupp.sum, Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hc
    exact nx hc.symm
  exact extract h I x hx c hc ne

/-- ring.noncomm.weyl.proof, concluding remark: a nonzero relation would put a unit in zero. -/
theorem independent (K : Type*) [Field K] [CharZero K] [Algebra K A] [Nontrivial A]
    (h : p*q-q*p = 1) : LinearIndependent K (mon q p) := by
  apply linearIndependent_iff.mpr
  intro c hc
  by_contra hn
  have ne : c.support.Nonempty := by
    by_contra he
    exact hn (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp he))
  rw [Finsupp.linearCombination_apply] at hc
  exact bot_ne_top (extract h (⊥ : Ideal A) 0 (Submodule.zero_mem _) c hc ne)
end
end Arche.Lessons.NoncommutativeRings.Weyl
