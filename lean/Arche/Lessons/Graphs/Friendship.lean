import Mathlib
import Arche.Lessons.Graphs.Basic

open SimpleGraph Finset Matrix
namespace Arche.Lessons.Graphs.Friendship
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def UniqueCommon : Prop := ∀ x y, x ≠ y → ∃! u, G.Adj x u ∧ G.Adj y u
def Universal : Prop := ∃ x, ∀ y, x ≠ y → G.Adj x y

lemma entry (R : Type*) [Semiring R] (x y : V) :
    (G.adjMatrix R * G.adjMatrix R) x y =
      ↑((G.neighborFinset x).filter (G.Adj y)).card := by
  rw [adjMatrix_mul_apply, ← sum_boole]
  apply sum_congr rfl
  intro u _
  simp only [adjMatrix_apply]
  split <;> split <;> grind [SimpleGraph.adj_comm]

lemma single (h : UniqueCommon G) {x y : V} (ne : x ≠ y) :
    ((G.neighborFinset x).filter (G.Adj y)).card = 1 := by
  obtain ⟨u,hu,uniq⟩ := h x y ne
  apply card_eq_one.mpr
  use u
  ext v
  simp only [mem_filter, mem_neighborFinset, mem_singleton]
  exact ⟨uniq v, fun e => e.symm ▸ hu⟩

lemma rows (R : Type*) [Semiring R] {d : ℕ} (reg : G.IsRegularOfDegree d)
    [DecidableEq V] (k : ℕ) (x : V) :
    ∑ y, (G.adjMatrix R ^ k) x y = (d : R)^k := by
  induction k generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp_rw [pow_succ', adjMatrix_mul_apply]
    rw [sum_comm]
    simp [ih, reg x]

/-- comb.graphs.friendship.regular.proof -/
theorem regular [Nonempty V] (h : UniqueCommon G) (no : ¬ Universal G) :
    ∃ d, G.IsRegularOfDegree d ∧ 3 ≤ d ∧ Fintype.card V = d*(d-1)+1 := by
  classical
  have inj (x y : V) (hn : ¬ G.Adj x y) : G.degree x ≤ G.degree y := by
    have ex (u : V) (hu : G.Adj x u) : ∃ z, G.Adj u z ∧ G.Adj y z :=
      (h u y (by rintro rfl; contradiction)).exists
    choose! f hf using ex
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn f
    · exact fun u hu => (G.mem_neighborFinset _ _).mpr (hf u ((G.mem_neighborFinset _ _).mp hu)).2
    intro u hu v hv e
    by_contra ne
    have a := (G.mem_neighborFinset _ _).mp hu
    have b := (G.mem_neighborFinset _ _).mp hv
    have eq := (h u v ne).unique ⟨a.symm,b.symm⟩
      ⟨(hf u a).1, e.symm ▸ (hf v b).1⟩
    exact hn (eq.symm ▸ (hf u a).2.symm)
  have cross (x y : V) (ne : G.degree x ≠ G.degree y) : G.Adj x y := by
    by_contra hn
    exact ne (le_antisymm (inj x y hn) (inj y x (mt Adj.symm hn)))
  unfold Universal at no
  push Not at no
  let x := Classical.arbitrary V
  let d := G.degree x
  have reg : G.IsRegularOfDegree d := by
    intro y
    by_contra ne
    obtain ⟨a,ha,na⟩ := no x
    obtain ⟨b,hb,nb⟩ := no y
    have ea := not_not.mp (mt (cross x a) na)
    have eb := not_not.mp (mt (cross y b) nb)
    apply hb
    exact (h x a ha).unique ⟨cross _ _ (Ne.symm ne),cross _ _ (by grind)⟩
      ⟨cross _ _ (by grind),cross _ _ (by grind)⟩
  have total := rows G ℕ reg 2 x
  rw [sq, ← add_sum_erase _ _ (mem_univ x), adjMatrix_mul_self_apply_self, reg x] at total
  rw [sum_eq_card_nsmul (b := 1) (fun y hy => by
    rw [entry, single G h (mem_erase.mp hy).1.symm]; simp)] at total
  simp at total
  have small : d+1 < Fintype.card V := by
    obtain ⟨y,ne,hn⟩ := no x
    have sub : G.neighborFinset x ⊂ univ.erase x := by
      refine ⟨fun u hu => mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hu).ne.symm,mem_univ _⟩,
        fun back => hn ((G.mem_neighborFinset _ _).mp (back (mem_erase.mpr ⟨ne.symm,mem_univ _⟩)))⟩
    have t := card_lt_card sub
    simp [reg x] at t
    omega
  have lo : 3 ≤ d := by
    by_contra! a
    interval_cases d <;> norm_num at total <;> omega
  refine ⟨d,reg,lo,?_⟩
  rw [Nat.mul_sub, mul_one]
  rw [sq] at total
  omega

open Unitary
noncomputable def ones (V : Type*) : Matrix V V ℝ := Matrix.of fun _ _ => 1

/-- Diagonalise the common-neighbour identity. In the eigenbasis the all-ones
matrix has trace n and only the constant direction can carry a nonzero entry. -/
lemma spectral [Nonempty V] [DecidableEq V] {d : ℕ} (reg : G.IsRegularOfDegree d)
    (t : ℝ) (size : (d:ℝ)*d + t*d - (d-1:ℝ) = Fintype.card V)
    (eq : G.adjMatrix ℝ * G.adjMatrix ℝ + t • G.adjMatrix ℝ -
      ((d:ℝ)-1) • (1 : Matrix V V ℝ) = ones V) :
    ∃ a b : ℕ, a+b+1 = Fintype.card V ∧
      2*(d:ℝ) - (a+b:ℝ)*t + (a-b:ℝ)*Real.sqrt (t^2+4*(d-1:ℝ)) = 0 := by
  let A := G.adjMatrix ℝ
  have herm : A.IsHermitian := by
    ext x y
    simp [A, adjMatrix_apply, SimpleGraph.adj_comm]
  let e := herm.eigenvalues
  let U := herm.eigenvectorUnitary
  let C := conjStarAlgAut ℝ _ (star U)
  have diagA : C A = diagonal e := by
    simpa [C,U,e] using herm.conjStarAlgAut_star_eigenvectorUnitary
  have constDir : A * ones V = (d:ℝ) • ones V := by
    ext x y
    simp [A, adjMatrix_mul_apply, ones, reg x]
  let q := fun i => e i * e i + t * e i - (d-1:ℝ)
  have diagJ : C (ones V) = diagonal q := by
    change A * A + t • A - ((d:ℝ)-1) • (1 : Matrix V V ℝ) = ones V at eq
    rw [← eq, map_sub, map_add, map_mul, map_smul, map_smul, map_one, diagA,
      diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j <;> simp [h, q]
  have tj : ∑ i, q i = (Fintype.card V : ℝ) := by
    rw [← trace_diagonal, ← diagJ]
    unfold C
    rw [conjStarAlgAut_star_apply, trace_mul_cycle]
    simp [ones, Matrix.trace]
  have dich (i : V) : e i = d ∨ q i = 0 := by
    have m := congrArg C constDir
    rw [map_mul,map_smul,diagA,diagJ,diagonal_mul_diagonal] at m
    have mi := congrArg (fun M : Matrix V V ℝ => M i i) m
    simp at mi
    exact mi
  let D := univ.filter fun i => e i = d
  have count : D.card = 1 := by
    have w (i : V) : q i = if e i = d then (Fintype.card V : ℝ) else 0 := by
      split
      · rename_i h; simpa [q,h] using size
      · exact (dich i).resolve_left ‹_›
    simp_rw [w] at tj
    rw [← sum_filter, sum_const, nsmul_eq_mul] at tj
    have hh : (D.card:ℝ) = 1 := mul_right_cancel₀ (by positivity : (Fintype.card V:ℝ) ≠ 0)
      (by rw [one_mul]; exact tj)
    exact_mod_cast hh
  let s := Real.sqrt (t^2+4*(d-1:ℝ))
  let P := Dᶜ.filter fun i => 2*e i+t = s
  let B := Dᶜ.filter fun i => ¬ 2*e i+t = s
  have card : P.card + B.card = Dᶜ.card := card_filter_add_card_filter_not ..
  have tr : ∑ i, 2*e i = 0 := by
    rw [← mul_sum]
    have w := herm.trace_eq_sum_eigenvalues
    simp [A] at w
    simp [e, ← w]
  rw [← sum_add_sum_compl D, ← sum_filter_add_sum_filter_not Dᶜ
    (fun i => 2*e i+t = s)] at tr
  have neg (i : V) (hi : i ∈ B) : 2*e i = -s-t := by
    obtain ⟨hd,hp⟩ := mem_filter.mp hi
    have z := (dich i).resolve_left (by simpa [D] using hd)
    unfold q at z
    have sqr : (2*e i+t)^2 = t^2+4*(d-1:ℝ) := by nlinarith
    have ss : s^2 = (2*e i+t)^2 := by
      unfold s
      rw [← sqr,Real.sq_sqrt (sq_nonneg _)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ss with hh|hh
    · exact (hp hh.symm).elim
    · linarith
  rw [sum_eq_card_nsmul (s := D) (b := 2*(d:ℝ)) (fun i hi => by
        rw [(mem_filter.mp hi).2]),
      sum_eq_card_nsmul (s := P) (b := s-t) (fun i hi => by linarith [(mem_filter.mp hi).2]),
      sum_eq_card_nsmul neg, count] at tr
  simp only [nsmul_eq_mul,Nat.cast_one] at tr
  refine ⟨P.card,B.card,by rw [card, ← count, card_compl_add_card],?_⟩
  change 2*(d:ℝ) - (P.card+B.card:ℝ)*t + (P.card-B.card:ℝ)*s = 0
  linarith


lemma integralRoot {m : ℕ} (a b : ℤ) (ha : (a:ℝ) ≠ 0)
    (eq : (a:ℝ)*Real.sqrt m = b) : ∃ s : ℕ, m = s*s ∧ Real.sqrt m = s := by
  have sq : IsSquare m := by
    by_contra hn
    apply (irrational_sqrt_natCast_iff.mpr hn)
    refine ⟨(b:ℚ)/a,?_⟩
    push_cast
    exact (div_eq_iff ha).mpr (by linarith)
  obtain ⟨s,hs⟩ := sq
  exact ⟨s,hs,by rw [hs,Nat.cast_mul,Real.sqrt_mul_self (by positivity)]⟩

-- The other vertices form disjoint adjacent pairs, including the empty
-- matching when the centre is the only vertex.
def Windmill : Prop := ∃ x, (∀ y, x ≠ y → G.Adj x y) ∧
  ∀ y, x ≠ y → ∃! u, u ≠ x ∧ G.Adj y u

omit [Fintype V] [DecidableRel G.Adj] in
lemma triangles (h : UniqueCommon G) (u : Universal G) : Windmill G := by
  obtain ⟨x,hx⟩ := u
  refine ⟨x,hx,fun y ne => ?_⟩
  obtain ⟨a,ha,uniq⟩ := h x y ne
  exact ⟨a,⟨ha.1.ne.symm,ha.2⟩,fun b hb => uniq b ⟨hx b hb.1.symm,hb.2⟩⟩

/-- comb.graphs.friendship.proof-by-eigenvalues -/
theorem byEigenvalues [Nonempty V] (h : UniqueCommon G) : Windmill G := by
  classical
  apply triangles G h
  by_contra no
  obtain ⟨d,r,lo,n⟩ := regular G h no
  have eq : G.adjMatrix ℝ * G.adjMatrix ℝ + (0:ℝ) • G.adjMatrix ℝ -
      ((d:ℝ)-1) • (1 : Matrix V V ℝ) = ones V := by
    ext x y
    by_cases ne : x = y
    · subst y; simp only [zero_smul,add_zero,Matrix.sub_apply,adjMatrix_mul_self_apply_self,r x,Matrix.smul_apply,one_apply_eq,smul_eq_mul,ones,of_apply]; ring
    · simp only [zero_smul,add_zero,Matrix.sub_apply,entry,single G h ne,Matrix.smul_apply,one_apply_ne ne,smul_zero,sub_zero,Nat.cast_one,ones,of_apply]
  obtain ⟨a,b,_,tr⟩ := spectral G r 0 (by
    rw [n]; push_cast [Nat.cast_sub (show 1 ≤ d by omega)]; ring) eq
  have root : Real.sqrt (0^2+4*(d-1:ℝ)) = 2*Real.sqrt (↑(d-1:ℕ)) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]; norm_num
  rw [root] at tr
  obtain ⟨s,hs,hr⟩ := integralRoot (m := d-1) (b-a) d
    (by push_cast; intro he; rw [show (a:ℝ)-b = 0 by linarith] at tr; nlinarith [(show (3:ℝ) ≤ d by exact_mod_cast lo)])
    (by push_cast; linarith)
  rw [hr] at tr
  have div : s ∣ d := by
    have e : (d:ℤ) = s*((b:ℤ)-a) := by
      exact_mod_cast (show (d:ℝ) = s*((b:ℝ)-a) by linarith)
    exact_mod_cast (show (s:ℤ) ∣ d from ⟨_,e⟩)
  have one : s ∣ 1 := by
    have w := Nat.dvd_sub div (dvd_mul_right s s)
    rwa [show d-s*s = 1 by omega] at w
  have := Nat.eq_one_of_dvd_one one
  subst s
  omega


abbrev Closed (p : ℕ) := Σ x : V, {w : G.Walk x x | w.length = p}

def turn {p : ℕ} : Closed G p → Closed G p
  | ⟨x, ⟨.nil, h⟩⟩ => ⟨x,⟨.nil,h⟩⟩
  | ⟨_, ⟨.cons a w, h⟩⟩ => ⟨_,⟨w.append a.toWalk,by simpa using h⟩⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma turnList {p : ℕ} (w : Closed G p) :
    (turn G w).2.val.darts = w.2.val.darts.rotate 1 := by
  rcases w with ⟨x,⟨w,h⟩⟩
  cases w <;> simp [turn, List.rotate_cons_succ, Adj.toWalk]

lemma rotateCount [DecidableEq V] (p : ℕ) [hp : Fact p.Prime] :
    p ∣ (G.adjMatrix ℕ ^ p).trace := by
  classical
  have pos := hp.out.pos
  have lap (k : ℕ) (w : Closed G p) :
      ((turn G)^[k] w).2.val.darts = w.2.val.darts.rotate k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',turnList,ih,List.rotate_rotate]
  have first (w : Closed G p) : w.2.val.darts.head?.map (fun d => d.fst) = some w.1 := by
    rcases w with ⟨x,⟨w,h⟩⟩
    cases w with
    | nil => simp at h; omega
    | cons => rfl
  have full : (turn G (p := p))^[p^1] = id := by
    rw [pow_one]
    funext w
    have e := lap p w
    rw [show w.2.val.darts.rotate p = w.2.val.darts by
      have len : w.2.val.length = p := w.2.property
      simpa only [Walk.length_darts,len] using List.rotate_length w.2.val.darts] at e
    generalize (turn G)^[p] w = v at *
    have a := first v
    rw [e,first] at a
    rcases w with ⟨x,⟨w,h⟩⟩
    rcases v with ⟨y,⟨v,k⟩⟩
    change some x = some y at a
    cases Option.some.inj a
    cases Walk.darts_injective e
    rfl
  have empty : IsEmpty (Function.fixedPoints (turn G (p := p))) := by
    constructor
    rintro ⟨⟨x,⟨w,h⟩⟩,fix⟩
    cases w with
    | nil => simp at h; omega
    | cons a w => exact a.ne (congrArg Sigma.fst fix).symm
  have rem := Equiv.Perm.card_fixedPoints_modEq full
  rw [@Fintype.card_eq_zero _ _ empty] at rem
  have dvd := Nat.modEq_zero_iff_dvd.mp rem
  simpa [Closed,Fintype.card_sigma,Matrix.trace,adjMatrix_pow_apply_eq_card_walk] using dvd


/-- comb.graphs.friendship.proof-by-closed-walks -/
theorem byWalks [Nonempty V] (h : UniqueCommon G) : Windmill G := by
  classical
  apply triangles G h
  by_contra no
  obtain ⟨d,r,lo,n⟩ := regular G h no
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (show d-1 ≠ 1 by omega)
  let : Fact p.Prime := ⟨hp⟩
  have rot := rotateCount G p
  let A := G.adjMatrix ℕ
  have recu (k : ℕ) : (A^(k+2)).trace =
      Fintype.card V*d^k + (d-1)*(A^k).trace := by
    have choices (x y : V) : (A*A) y x = 1 + if y=x then d-1 else 0 := by
      split
      · subst y; unfold A; rw [adjMatrix_mul_self_apply_self, r x, Nat.cast_id]; omega
      · rename_i ne; unfold A; rw [entry, single G h ne]; simp
    have start (x : V) : (A^(k+2)) x x = d^k+(d-1)*(A^k) x x := by
      rw [pow_add,sq,Matrix.mul_apply]
      simp_rw [choices,mul_add,mul_one,mul_ite,mul_zero]
      rw [sum_add_distrib,rows G ℕ r]
      simp [mul_comm]
    simp only [Matrix.trace,diag_apply,start,sum_add_distrib,sum_const,card_univ,
      smul_eq_mul,← mul_sum]
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hp.two_le
  have rem : d ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' (by omega : 1 ≤ d)).mpr dvd).symm
  have nr : Fintype.card V ≡ 1 [MOD p] := by
    rw [n]
    simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right dvd d)).add_right 1
  have rr := (nr.mul (rem.pow k)).add
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left dvd (A^k).trace))
  change p ∣ (A^p).trace at rot
  have z : p ∣ (A^(k+2)).trace := by rw [show k+2=p by omega]; exact rot
  rw [recu] at z
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (by
    simpa using rr.symm.trans (Nat.modEq_zero_iff_dvd.mpr z)))
end Arche.Lessons.Graphs.Friendship
