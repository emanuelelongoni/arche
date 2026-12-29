import Arche.Lessons.Astra.ProbWalksChanceAndNets1.Meetings

namespace Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Again
noncomputable section
open Arche.Lessons.Astra.ProbWalksChanceAndNets1 Arche.Lessons.Astra.ProbWalksChanceAndNets1.Shared
open Arche.Lessons.Next.N12Walks.GraphWalk
open MeasureTheory ProbabilityTheory Filter Topology
open Finset (sum_mul mul_sum sum_le_sum sum_nonneg sum_div sum_range_succ range)
open scoped Classical ENNReal

abbrev H := W pair diag ∅
abbrev Z := V × V

/-- Look for the first meeting only after taking a step. -/
def q (h : ℕ) := D.P 1 H ((0,h),(0,h))

lemma avg {z : Z} (hz : z.1 ≠ z.2) : H z = D.P 1 H z :=
  W_avg hz (by simp)

lemma on (v : V) : H (v,v) = 1 := W_A (show (v,v) ∈ diag from rfl) (by simp)

lemma change_avg (e : Z ≃ Z) (he : ∀ a b, pair.Adj (e a) (e b) ↔ pair.Adj a b)
    {f : Z → ℝ} (hf : ∀ z, f (e z) = f z) (z : Z) :
    D.P 1 f (e z) = D.P 1 f z := by
  have nb_e : nb pair (e z) = (nb pair z).map e.toEmbedding := by
    ext x
    obtain ⟨y,rfl⟩ := e.surjective x
    simp [mem_nb,he]
  change (∑ y ∈ nb pair (e z), f y) / (deg pair (e z):ℝ) =
    (∑ y ∈ nb pair z, f y) / (deg pair z:ℝ)
  simp only [deg,nb_e,Finset.card_map,Finset.sum_map,Equiv.toEmbedding_apply,hf]

lemma invariant (e : Z ≃ Z) (he : ∀ a b, pair.Adj (e a) (e b) ↔ pair.Adj a b)
    (hd : ∀ z, e z ∈ diag ↔ z ∈ diag) (z : Z) : H (e z) = H z := by
  have finite (n : ℕ) (u : Z) : w pair diag ∅ n (e u) = w pair diag ∅ n u := by
    induction n generalizing u with
    | zero => simp [w,hd]
    | succ n ih =>
      simp only [w, Set.notMem_empty, ite_false,hd]
      split
      · rfl
      exact change_avg e he ih u
  exact iSup_congr fun n => finite n z

lemma swap (u v : V) : H (v,u) = H (u,v) :=
  invariant (Equiv.prodComm _ _) (fun _ _ => and_comm) (fun _ => eq_comm) (u,v)

lemma at_height (v : V) : D.P 1 H (v,v) = q (ht v) := by
  rcases v with ⟨x,y⟩
  let e : V ≃ V :=
    ⟨fun p => (p.1+x, if y < 0 then -p.2 else p.2),
     fun p => (p.1-x, if y < 0 then -p.2 else p.2),
     by rintro ⟨a,b⟩; split <;> simp,
     by rintro ⟨a,b⟩; split <;> simp⟩
  have eq (a b : V) : comb.Adj (e a) (e b) ↔ comb.Adj a b := by
    simp only [e,comb,Equiv.coe_fn_mk]
    split_ifs <;> omega
  let E := Equiv.prodCongr e e
  have adj (a b : Z) : pair.Adj (E a) (E b) ↔ pair.Adj a b :=
    and_congr (eq _ _) (eq _ _)
  have diagonal (a : Z) : E a ∈ diag ↔ a ∈ diag := e.injective.eq_iff
  have origin : e (0, (ht (x,y):ℤ)) = (x,y) := by
    simp only [e,Equiv.coe_fn_mk,ht,Prod.mk.injEq]
    split <;> omega
  unfold q
  exact (show D.P 1 H ((x,y),(x,y)) = D.P 1 H (E ((0,ht (x,y)),(0,ht (x,y)))) from
    by simp [E,origin]).trans (change_avg E adj (invariant E adj diagonal) _)

lemma prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : ℕ → Ω → V} {v : V} (h : IsWalk comb v μ X) (k : IsWalk comb v μ Y)
    (i : IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ) :
    μ.real {ω | ∃ n : ℕ, 0 < n ∧ X n ω = Y n ω} = q (ht v) := by
  rw [← at_height,← Paths.reach (Paths.two h k i) ppos diag]
  congr 1
  ext ω
  constructor
  · rintro ⟨n,hn,e⟩
    exact ⟨n-1, by rw [Nat.add_sub_of_le hn]; exact e,by simp⟩
  · rintro ⟨n,e,_⟩
    exact ⟨1+n, by omega,e⟩

lemma bound (h : ℕ) : q h ≤ 1 := D.bound 1 (fun z => (W_mem z).2) _

lemma tooth (f : Z → ℝ) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) :
    D.P 1 f ((0,a),(0,b)) =
    (f ((0,a+1),(0,b+1)) + f ((0,a+1),(0,b-1)) +
     f ((0,a-1),(0,b+1)) + f ((0,a-1),(0,b-1)))/4 := by
  rw [product]
  simp only [Cstep, ha,hb,ite_false, Rule.zero]
  ring

lemma next_one {z y : Z} (h : D.P 1 H z = 1) (a : pair.Adj z y) : H y = 1 := by
  refine le_antisymm (W_mem _).2 ?_
  by_contra! e
  have b : ∑ u ∈ nb pair z, H u < ∑ _u ∈ nb pair z, (1:ℝ) :=
    Finset.sum_lt_sum (fun u _ => (W_mem u).2) ⟨y,mem_nb.mpr a,e⟩
  have hp : (0:ℝ) < deg pair z := by exact_mod_cast ppos z
  change (∑ u ∈ nb pair z, H u) / (deg pair z:ℝ) = 1 at h
  rw [div_eq_iff hp.ne',one_mul] at h
  rw [h,Finset.sum_const,nsmul_eq_mul,mul_one] at b
  exact lt_irrefl _ b

/-- If returning were certain on the avenue, one could split vertically
and move up together, two places apart. This gives certainty at every
split, hence after every meeting. -/
lemma avenue : q 0 < 1 := by
  by_contra! bad
  have split_pair (n : ℕ) : H ((0,(n:ℤ)+1),(0,(n:ℤ)-1)) = 1 := by
    induction n with
    | zero =>
      apply next_one (le_antisymm (bound 0) bad)
      exact ⟨by simp [comb],by simp [comb]⟩
    | succ n ih =>
      apply next_one ((avg (z := ((0,(n:ℤ)+1),(0,(n:ℤ)-1)))
        (by simp only [ne_eq,Prod.mk.injEq]; omega)).symm.trans ih)
      exact ⟨by simp [comb],.inl ⟨rfl,.inl (by simp only [Nat.cast_succ]; ring)⟩⟩
  have sure (n : ℕ) : q n = 1 := by
    by_cases h : n = 0
    · subst n; exact le_antisymm (bound 0) bad
    have ne : (n:ℤ) ≠ 0 := by omega
    rw [q,tooth H _ _ ne ne,on,on,swap (0,(n:ℤ)+1) (0,(n:ℤ)-1),split_pair]
    norm_num
  have idH : D.P 1 H = H := by
    funext z
    rcases z with ⟨u,v⟩
    by_cases h : u = v
    · subst v; rw [on,at_height,sure]
    exact (avg h).symm
  have constant (n : ℕ) : D.P n H (0,0) = 1 := by
    induction n with
    | zero => exact on _
    | succ n ih => rw [Rule.plus,idH,ih]
  have no : 1/23 * (1:ℝ) ≤ 0 := by
    apply ge_of_tendsto' (tendsto_sum_nat_add fun n => D.P n reward (0,0))
    intro N
    have b := Meetings.tail Upper.finite N
    unfold H at constant
    rwa [constant N] at b
  norm_num at no

/-- For ordered positions a ≥ b of the same parity the gap cannot change
sign in a step. This polynomial has average increment 2 in the open
square, is nonpositive on its outer walls and at most h² on the diagonal. -/
def F (h a b : ℝ) :=
  h^2 - (a-h)^2 - (b-h)^2 - 2 * (a-b) * (2*h-(a-b))

lemma barrier (h : ℕ) (n : ℕ) (a b : ℤ)
    (lo : 0 ≤ b) (hi : a ≤ 2*(h:ℤ)) (order : b ≤ a) (parity : a%2 = b%2) :
    F h a b ≤ (h:ℝ)^2 * H ((0,a),(0,b)) + max 0 ((h:ℝ)^2 - 2*n) := by
  induction n generalizing a b with
  | zero =>
    have u : (0:ℝ) ≤ a - (b:ℝ) := sub_nonneg.mpr (by exact_mod_cast order)
    have v : (0:ℝ) ≤ 2*h - ((a:ℝ)-b) := by
      exact sub_nonneg.mpr (by exact_mod_cast (show a-b ≤ 2*(h:ℤ) by omega))
    have pos := mul_nonneg (sq_nonneg (h:ℝ)) (W_mem (G := pair) (A := diag) (B := ∅)
      ((0,a),(0,b))).1
    rw [Nat.cast_zero,mul_zero,sub_zero,max_eq_right (sq_nonneg _)]
    unfold F H
    nlinarith only [pos,sq_nonneg ((a:ℝ)-h),sq_nonneg ((b:ℝ)-h),mul_nonneg u v]
  | succ n ih =>
    have pos := mul_nonneg (sq_nonneg (h:ℝ)) (W_mem (G := pair) (A := diag) (B := ∅)
      ((0,a),(0,b))).1
    have e := le_max_left (0:ℝ) ((h:ℝ)^2 - 2*(n.succ:ℝ))
    by_cases wall : b = 0 ∨ a = 2*(h:ℤ)
    · apply le_trans _ (add_nonneg pos e)
      have u : (0:ℝ) ≤ a - (b:ℝ) := sub_nonneg.mpr (by exact_mod_cast order)
      have v : (0:ℝ) ≤ 2*h - ((a:ℝ)-b) := by
        exact sub_nonneg.mpr (by exact_mod_cast (show a-b ≤ 2*(h:ℤ) by omega))
      have d := mul_nonneg u v
      unfold F
      rcases wall with rfl | rfl
      · rw [Int.cast_zero] at d ⊢
        nlinarith only [d,sq_nonneg ((a:ℝ)-h)]
      push_cast at d ⊢
      nlinarith only [d,sq_nonneg ((b:ℝ)-h)]
    by_cases eq : a = b
    · subst a
      rw [on]
      unfold F
      nlinarith only [e,sq_nonneg ((b:ℝ)-h)]
    have t1 := ih (a+1) (b+1) (by omega) (by omega) (by omega) (by omega)
    have t2 := ih (a+1) (b-1) (by omega) (by omega) (by omega) (by omega)
    have t3 := ih (a-1) (b+1) (by omega) (by omega) (by omega) (by omega)
    have t4 := ih (a-1) (b-1) (by omega) (by omega) (by omega) (by omega)
    have err : max 0 ((h:ℝ)^2 - 2*n) ≤ max 0 ((h:ℝ)^2 - 2*(n.succ:ℝ)) + 2 := by
      rw [Nat.cast_succ]
      exact max_le (by linarith [le_max_left (0:ℝ) ((h:ℝ)^2 - 2*(n+1))])
        (by linarith [le_max_right (0:ℝ) ((h:ℝ)^2 - 2*(n+1))])
    rw [avg (z := ((0,a),(0,b))) (by simp [eq]),tooth H _ _ (by omega) (by omega)]
    unfold F at *
    simp only [Int.cast_add,Int.cast_sub,Int.cast_one] at t1 t2 t3 t4
    linarith only [t1,t2,t3,t4,err]

lemma close (h : ℕ) (hh : 1 ≤ h) : 1 - 4 / (h:ℝ) ≤ q h := by
  have B := barrier h (h^2) (h+1) (h-1) (by omega) (by omega) (by omega) (by omega)
  rw [Nat.cast_pow, max_eq_left (by nlinarith only [sq_nonneg (h:ℝ)])] at B
  unfold F at B
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_sub, Int.cast_one] at B
  have ne : (h:ℤ) ≠ 0 := by omega
  rw [q,tooth H _ _ ne ne,on,on,swap (0,(h:ℤ)+1) (0,(h:ℤ)-1)]
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [mul_sub,show (h:ℝ)^2 * (4/h) = 4*h by field_simp]
  linarith only [B]

theorem certificate :
    (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      (v : V) (X Y : ℕ → Ω → V), IsWalk comb v μ X → IsWalk comb v μ Y →
      IndepFun (fun ω n => X n ω) (fun ω n => Y n ω) μ →
      μ.real {ω | ∃ n : ℕ, 0 < n ∧ X n ω = Y n ω} = q (ht v)) ∧
    Tendsto q atTop (𝓝 1) ∧ q 0 < 1 := by
  refine ⟨fun _ _ _ => prob, ?_, avenue⟩
  have h := (tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).const_sub 1
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((eventually_ge_atTop 1).mono close) (Eventually.of_forall bound)

end
end Arche.Lessons.Astra.ClaimsDevProbWalksCombLastMeeting1.Again
