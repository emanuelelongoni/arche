import Mathlib
import Arche.Lessons.Approximation.Dirichlet
import Arche.Lessons.Approximation.Logarithm

namespace Arche.Lessons.Approximation.Kronecker

private lemma step (x d : ℝ) (hd : 0 < d) :
    ∃ k : ℤ, k*d ≤ x ∧ x < ((k:ℝ)+1)*d := by
  exact ⟨⌊x/d⌋,(le_div_iff₀ hd).mp (Int.floor_le _),
    (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)⟩

private lemma multiple (G : AddSubgroup ℝ) {c : ℝ} (hc : c ∈ G) (k : ℤ) :
    (k:ℝ)*c ∈ G := by simpa only [zsmul_eq_mul] using G.zsmul_mem hc k

/-- nt.approx.line-subgroups.proof -/
theorem line (G : AddSubgroup ℝ) :
    (∃ c : ℝ, 0 ≤ c ∧ ∀ g : ℝ, g ∈ G ↔ ∃ k : ℤ, g = k*c) ∨
    (∀ x y : ℝ, x < y → ∃ g ∈ G, x < g ∧ g < y) := by
  let S := {g : ℝ | g ∈ G ∧ 0 < g}
  by_cases ne : S.Nonempty
  swap
  · left
    refine ⟨0,le_rfl,fun g => ⟨fun h => ⟨0,?_⟩,?_⟩⟩
    · rw [mul_zero]
      exact le_antisymm (le_of_not_gt fun p => ne ⟨g,h,p⟩)
        (le_of_not_gt fun p => ne ⟨-g,G.neg_mem h,neg_pos.mpr p⟩)
    · rintro ⟨k,rfl⟩
      simp
  let c := sInf S
  have bdd : BddBelow S := ⟨0,fun _ h => h.2.le⟩
  have lower (g) (hg : g ∈ G) (p : 0 < g) : c ≤ g := csInf_le bdd ⟨hg,p⟩
  have near (u) (h : c < u) : ∃ g ∈ S, g < u := exists_lt_of_csInf_lt ne h
  have cp : 0 ≤ c := le_csInf ne (fun _ h => h.2.le)
  rcases cp.eq_or_lt with z|p
  swap
  · left
    have hc : c ∈ G := by
      by_contra no
      obtain ⟨h,⟨hh,hp⟩,hu⟩ := near (2*c) (by linarith)
      have ch := lt_of_le_of_ne (lower h hh hp) (by rintro rfl; contradiction)
      obtain ⟨g,⟨hg,gp⟩,gh⟩ := near h ch
      linarith [lower g hg gp,lower _ (G.sub_mem hh hg) (sub_pos.mpr gh)]
    refine ⟨c,cp,fun g => ⟨fun h => ?_,?_⟩⟩
    · obtain ⟨k,l,r⟩ := step g c p
      refine ⟨k,le_antisymm (le_of_not_gt fun t => ?_) l⟩
      linarith [lower _ (G.sub_mem h (multiple G hc k)) (sub_pos.mpr t)]
    · rintro ⟨k,rfl⟩
      exact multiple G hc k
  right
  intro x y xy
  obtain ⟨g,⟨hg,gp⟩,u⟩ := near (y-x) (by linarith)
  obtain ⟨k,l,r⟩ := step x g gp
  refine ⟨_,multiple G hg (k+1),?_⟩
  push_cast
  constructor <;> linarith

private lemma cross (x d : ℝ) (hx : 0 < x) (hd : 0 < d) :
    ∃ k : ℤ, 1 ≤ k ∧ x < k*d ∧ k*d ≤ x+d := by
  obtain ⟨k,l,r⟩ := step x d hd
  have p : 0 < (k:ℝ)+1 := pos_of_mul_pos_left (hx.trans r) hd.le
  have : (0:ℤ) < k+1 := by exact_mod_cast p
  refine ⟨k+1,by omega,?_⟩
  push_cast
  exact ⟨r,by linarith⟩

/-- nt.approx.kronecker.proof-by-small-steps -/
theorem smallSteps {a x y : ℝ} (ia : Irrational a) (xy : x < y) :
    ∃ n m : ℤ, 1 ≤ n ∧ x < n*a-m ∧ n*a-m < y := by
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (sub_pos.mpr xy)
  obtain ⟨p,q,hq,_,e,_⟩ := Dirichlet.pigeonholes a (N+1) (by omega)
  let d := (q:ℝ)*a-p
  have nz : d ≠ 0 := by
    intro z
    apply ia.ne_rational p q
    rw [eq_div_iff (by exact_mod_cast (show q ≠ 0 by omega)),mul_comm]
    exact sub_eq_zero.mp z
  have short : |d| < y-x := by
    apply e.trans_lt
    apply lt_of_le_of_lt _ hN
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  obtain ⟨lo,hi⟩ := abs_lt.mp short
  have walk : ∃ k s : ℤ, 1 ≤ k ∧ x+s < k*d ∧ k*d < y+s := by
    rcases lt_or_gt_of_ne nz with h|h
    · obtain ⟨s,hs⟩ := exists_int_lt (-y)
      obtain ⟨k,hk,l,r⟩ := cross (-(y+s)) (-d) (by linarith) (by linarith)
      exact ⟨k,s,hk,by linarith,by linarith⟩
    obtain ⟨s,hs⟩ := exists_int_gt (-x)
    obtain ⟨k,hk,l,r⟩ := cross (x+s) d (by linarith) h
    exact ⟨k,s,hk,l,by linarith⟩
  obtain ⟨k,s,hk,l,r⟩ := walk
  refine ⟨k*q,k*p+s,one_le_mul_of_one_le_of_one_le hk hq,?_⟩
  push_cast
  unfold d at l r
  constructor <;> linarith

private def group (a : ℝ) : AddSubgroup ℝ where
  carrier := {t | ∃ n m : ℤ, t = n*a-m}
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
    exact ⟨i+k,j+l,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨i,j,rfl⟩
    exact ⟨-i,-j,by push_cast; ring⟩

-- A finite family of indices would give only finitely many points.
private lemma many {a x y : ℝ} (xy : x < y) (P : ℤ → Prop)
    (dense : ∀ u v : ℝ, u < v → ∃ n m : ℤ, P n ∧ u < n*a-m ∧ n*a-m < v) :
    {n : ℤ | P n ∧ ∃ m : ℤ, x < n*a-m ∧ n*a-m < y}.Infinite := by
  let S := {t : ℝ | x < t ∧ t < y ∧ ∃ n m : ℤ, P n ∧ t = n*a-m}
  have inf : S.Infinite := by
    intro f
    obtain ⟨n,m,p,l,r⟩ := dense x y xy
    obtain ⟨t,⟨xt,ty,_⟩,min⟩ := Set.exists_min_image S id f ⟨_,l,r,n,m,p,rfl⟩
    obtain ⟨i,j,q,h,k⟩ := dense x t xt
    exact k.not_ge (min _ ⟨h,k.trans ty,i,j,q,rfl⟩)
  intro fin
  apply inf
  let F (n : ℤ) := (fun m : ℤ => (n:ℝ)*a-m) ''
    Set.Icc ⌊(n:ℝ)*a-y⌋ ⌈(n:ℝ)*a-x⌉
  have ff (n) : (F n).Finite := (Set.finite_Icc _ _).image _
  apply (fin.biUnion (fun n _ => ff n)).subset
  rintro t ⟨l,r,n,m,p,rfl⟩
  rw [Set.mem_iUnion]
  refine ⟨n,Set.mem_iUnion.mpr ⟨⟨p,m,l,r⟩,?_⟩⟩
  exact ⟨m,⟨Int.floor_le_floor (by linarith) |>.trans (Int.floor_intCast m).le,
    (Int.ceil_intCast m).ge.trans (Int.ceil_le_ceil (by linarith))⟩,rfl⟩

/-- nt.approx.kronecker.proof-by-subgroups -/
theorem subgroups {a x y : ℝ} (ia : Irrational a) (xy : x < y) :
    ∃ n m : ℤ, 1 ≤ n ∧ x < n*a-m ∧ n*a-m < y := by
  have dense := (line (group a)).resolve_left (by
    rintro ⟨c,_,h⟩
    obtain ⟨s,hs⟩ := (h 1).mp ⟨0,-1,by norm_num⟩
    obtain ⟨t,ht⟩ := (h a).mp ⟨1,0,by simp⟩
    have nz : (s:ℝ) ≠ 0 := by intro z; simp [z] at hs
    apply ia.ne_rational t s
    rw [eq_div_iff nz,ht,mul_assoc, mul_comm c,← hs,mul_one])
  let d := (y-x)/3
  have dp : 0 < d := by unfold d; linarith
  obtain ⟨_,⟨n,m,rfl⟩,l,r⟩ := dense (x+d) (y-d) (by unfold d; linarith)
  have inf := many (a:=a) (show -d < d by linarith) (fun _ => True) (by
    intro u v uv
    obtain ⟨_,⟨i,j,rfl⟩,h,k⟩ := dense u v uv
    exact ⟨i,j,trivial,h,k⟩)
  have big : ∃ k j : ℤ, |n| < k ∧ -d < k*a-j ∧ k*a-j < d := by
    by_contra! h
    apply inf
    apply (Set.finite_Icc (-|n|) |n|).subset
    rintro k ⟨_,j,u,v⟩
    exact ⟨le_of_not_gt fun e => (h (-k) (-j) (by omega) (by push_cast; linarith)).not_gt
      (by push_cast; linarith),le_of_not_gt fun e => (h k j e u).not_gt v⟩
  obtain ⟨k,j,h,u,v⟩ := big
  refine ⟨n+k,m+j,by have := neg_le_abs n; omega,?_⟩
  push_cast
  constructor <;> linarith


open Real

private lemma largeIndex {a x y : ℝ} (ia : Irrational a) (xy : x < y)
    (short : y < x+1) (B : ℤ) :
    ∃ n m : ℤ, B < n ∧ x < n*a-m ∧ n*a-m < y := by
  let f (i : ℕ) := x+(y-x)/((i:ℝ)+1)
  have anti : StrictAnti f := by
    intro i j ij
    exact add_lt_add_right (div_lt_div_of_pos_left (sub_pos.mpr xy) (by positivity)
      (by exact_mod_cast Nat.add_lt_add_right ij 1)) _
  have sub (i : ℕ) : x < f i ∧ f i ≤ y := by
    have := sub_pos.mpr xy
    exact ⟨lt_add_of_pos_right _ (by positivity),
      (anti.antitone (Nat.zero_le i)).trans (by simp [f])⟩
  choose n m hn l r using fun i : ℕ => smallSteps ia (anti (Nat.lt_succ_self i))
  have distinct (i j : ℕ) (ij : i < j) : n i ≠ n j := by
    intro eq
    have order := (r j).trans_le (anti.antitone (show i+1 ≤ j from ij))
    have low := (sub (j+1)).1.trans (l j)
    have high := (r i).trans_le (sub i).2
    have mid := l i
    rw [eq] at high mid
    have z : (m i:ℝ) < m j := by linarith
    have w : (m j:ℝ) < (m i:ℝ)+1 := by linarith
    have : m i < m j := by exact_mod_cast z
    have : m j < m i+1 := by exact_mod_cast w
    omega
  have inj : Function.Injective n := by
    intro i j e
    exact le_antisymm (le_of_not_gt fun h => distinct j i h e.symm)
      (le_of_not_gt fun h => distinct i j h e)
  obtain ⟨i,hi⟩ : ∃ i, B < n i := by
    by_contra! h
    apply Set.infinite_range_of_injective inj
    exact (Set.finite_Icc 1 B).subset (by rintro _ ⟨i,rfl⟩; exact ⟨hn i,h i⟩)
  exact ⟨n i,m i,hi,(sub _).1.trans (l i),(r i).trans_le (sub _).2⟩

/-- x.nt.approx.leading-digits.solution. Removing m trailing decimal digits gives M. -/
theorem leadingDigits (M : ℕ) (hm : 1 ≤ M) :
    ∃ n m : ℕ, 1 ≤ n ∧ 0 < m ∧ 2^n / 10^m = M := by
  have mp : (1:ℝ) ≤ M := by exact_mod_cast hm
  have ten : (1:ℝ) < 10 := by norm_num
  have translate (n : ℕ) (m : ℤ)
      (l : logb 10 M < n*logb 10 2-m) (r : n*logb 10 2-m < logb 10 ((M:ℝ)+1)) :
      (M:ℝ)*10^m < 2^n ∧ (2:ℝ)^n < ((M:ℝ)+1)*10^m := by
    have pow : logb 10 ((10:ℝ)^m) = m := by
      unfold logb
      rw [log_zpow,mul_div_cancel_right₀ _ (log_pos ten).ne']
    rw [← logb_lt_logb_iff ten (by positivity) (by positivity),
        ← logb_lt_logb_iff ten (by positivity : 0 < (2:ℝ)^n) (by positivity),
        logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
        pow,logb_pow]
    constructor <;> linarith
  have xy : logb 10 M < logb 10 ((M:ℝ)+1) := logb_lt_logb ten (by positivity) (by linarith)
  have short : logb 10 ((M:ℝ)+1) < logb 10 M + 1 := by
    have h := logb_lt_logb ten (by positivity : 0 < (M:ℝ)+1)
      (by linarith : (M:ℝ)+1 < M*10)
    rwa [logb_mul (by positivity) (by positivity),logb_self_eq_one ten] at h
  obtain ⟨n,m,h,l,r⟩ := largeIndex Logarithm.logarithm.2 xy short M
  lift n to ℕ using (by omega)
  push_cast at l r
  obtain ⟨lo,hi⟩ := translate n m l r
  have big : (M:ℝ)+1 ≤ (2:ℝ)^n := by
    exact_mod_cast (show M+1 ≤ 2^n by have := n.lt_two_pow_self; omega)
  have pos : 0 < m := by
    by_contra! e
    have u := zpow_le_one_of_nonpos₀ ten.le e
    linarith [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (M:ℝ)+1)]
  lift m to ℕ using pos.le
  rw [zpow_natCast] at lo hi
  refine ⟨n,m,by omega,by omega,Nat.div_eq_of_lt_le ?_ ?_⟩
  · exact_mod_cast lo.le
  · exact_mod_cast hi

end Arche.Lessons.Approximation.Kronecker
