import Mathlib
import Arche.Lessons.Graphs.Basic
open SimpleGraph Finset
namespace Arche.Lessons.Graphs.Mantel
open Basic
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
def Free := ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z

lemma separate (h : Free G) {x y} (e : G.Adj x y) :
    Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
  exact disjoint_left.mpr fun z a b => h x y z e (by simpa using b) (by simpa using a)

/-- comb.graphs.mantel.proof-by-squares - sum over both orientations of each edge. -/
theorem squares (h : Free G) : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  classical
  have bound (x y) (hy : y ∈ G.neighborFinset x) :
      G.degree x + G.degree y ≤ Fintype.card V := by
    simpa [card_union_of_disjoint (separate G h (by simpa using hy))] using
      card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)
  have s := sum_le_sum (s := univ) (fun x _ => sum_le_sum (bound x))
  simp only [sum_add_distrib] at s
  rw [swapNeighbors G (fun _ y => G.degree y)] at s
  simp only [sum_const,card_neighborFinset_eq_degree,smul_eq_mul,← sum_mul,
    G.sum_degrees_eq_twice_card_edges] at s
  have sq : ∑ x, G.degree x ^ 2 ≤ Fintype.card V * #G.edgeFinset := by
    simp only [sq]; nlinarith
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun x => G.degree x) (fun _ => 1)
  simp [G.sum_degrees_eq_twice_card_edges] at cs
  by_cases z : #G.edgeFinset = 0
  · simp [z]
  apply le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
  nlinarith [Nat.mul_le_mul_right (Fintype.card V) sq]

/-- comb.graphs.mantel.proof-by-an-independent-set - count the ends outside A. -/
theorem independent (h : Free G) : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  classical
  let I (A : Finset V) := ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y
  let S := univ.filter I
  obtain ⟨A,ha,maxA⟩ := exists_max_image S card ⟨∅,by simp [S,I]⟩
  have ia := (mem_filter.mp ha).2
  have deg (x) : G.degree x ≤ #A := by
    rw [← card_neighborFinset_eq_degree]
    apply maxA
    exact mem_filter.mpr ⟨mem_univ _,fun y hy z hz e =>
      h x y z (by simpa using hy) e (by simpa using hz)⟩
  let f (x : V) : ℕ := if x ∈ A then 0 else 1
  have ends : ∀ x, ∀ y ∈ G.neighborFinset x, 1 ≤ f x + f y := by
    intro x y hy
    by_cases hx : x ∈ A
    · have ny : y ∉ A := fun m => ia x hx y m (by simpa using hy)
      simp [f,ny]
    simp [f,hx]
  have s := sum_le_sum (s := univ) (fun x _ => sum_le_sum (ends x))
  simp only [sum_add_distrib] at s
  rw [swapNeighbors G (fun _ y => f y)] at s
  simp only [sum_const,card_neighborFinset_eq_degree,smul_eq_mul,mul_one,
    G.sum_degrees_eq_twice_card_edges] at s
  have b : ∑ x, G.degree x * f x ≤ ∑ x ∈ Aᶜ, #A := by
    have ec : Aᶜ = univ.filter (fun x => x ∉ A) := by ext; simp
    rw [ec,sum_filter]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ A <;> simp [hx,f,deg]
  rw [sum_const,card_compl,smul_eq_mul] at b
  have ha' := Nat.sub_add_cancel (card_le_univ A)
  have aux (a b : ℕ) : 4 * (a*b) ≤ (a+b)^2 := by
    rcases le_total a b with l|l <;> nlinarith
  exact le_trans (Nat.mul_le_mul_left 4 (by omega : #G.edgeFinset ≤ (Fintype.card V - #A)*#A))
    (by simpa only [ha'] using aux (Fintype.card V - #A) #A)

def d (S : Finset V) (x : V) := ∑ y ∈ S, if G.Adj x y then 1 else 0
def D (S : Finset V) := ∑ x ∈ S, d G S x

omit [Fintype V] in
lemma remove [DecidableEq V] (S : Finset V) (x : V) (hx : x ∈ S) :
    D G S = D G (S.erase x) + 2 * d G S x := by
  have e : ∑ y ∈ S.erase x, (if G.Adj y x then 1 else 0) = d G S x := by
    unfold d
    rw [← sum_erase_add _ _ hx]
    simp only [G.irrefl,ite_false,add_zero]
    apply sum_congr rfl
    intro i _
    split <;> split <;> grind [SimpleGraph.adj_comm]
  unfold D
  rw [← sum_erase_add _ _ hx]
  have r (y) : d G S y = d G (S.erase x) y + if G.Adj y x then 1 else 0 :=
    (sum_erase_add _ _ hx).symm
  have t := sum_congr (s₁ := S.erase x) rfl (fun y _ => r y)
  rw [sum_add_distrib,e] at t
  rw [t]; omega
omit [Fintype V] in
lemma smaller (h : Free G) (S : Finset V) : 2 * D G S ≤ #S ^ 2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases edge : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y
    · obtain ⟨x,hx,y,hy,e⟩ := edge
      have hy' : y ∈ S.erase x := mem_erase.mpr ⟨e.ne.symm,hy⟩
      have deg (v) : d G S v = #(S.filter (G.Adj v)) := by simp [d]
      have dis : Disjoint (S.filter (G.Adj x)) (S.filter (G.Adj y)) :=
        disjoint_left.mpr fun z a b => h x y z e (mem_filter.mp b).2 (mem_filter.mp a).2
      have bound : d G S x + d G S y ≤ #S := by
        rw [deg,deg,← card_union_of_disjoint dis]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      have drop : d G S y = d G (S.erase x) y + 1 := by
        unfold d
        rw [← sum_erase_add _ _ hx]
        simp [e.symm]
      have recu := ih ((S.erase x).erase y)
        (lt_trans (erase_ssubset hy') (erase_ssubset hx))
      rw [remove G S x hx, remove G _ y hy']
      have c1 := card_erase_add_one hx
      have c2 := card_erase_add_one hy'
      rw [← c1,← c2]
      nlinarith
    · push Not at edge
      have zero : D G S = 0 := sum_eq_zero fun x hx =>
        sum_eq_zero fun y hy => by simp [edge x hx y hy]
      simp [zero]

/-- comb.graphs.mantel.proof-by-induction - remove both ends, counting their common edge once. -/
theorem inductionBound (h : Free G) : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  have eq (x) : d G univ x = G.degree x := by
    simp [d,← neighborFinset_eq_filter]
  have z := smaller G h univ
  simp only [D,eq,G.sum_degrees_eq_twice_card_edges,card_univ] at z
  omega

open scoped Classical
noncomputable def mass (p : V → ℝ) (x : V) := ∑ y ∈ G.neighborFinset x, p y
noncomputable def B (p q : V → ℝ) := ∑ x, p x * mass G q x
noncomputable def supp (p : V → ℝ) := univ.filter (fun x => 0 < p x)

lemma flip (p q : V → ℝ) : B G p q = B G q p := by
  unfold B mass
  simp_rw [mul_sum]
  rw [swapNeighbors G (fun x y => p x * q y)]
  simp_rw [mul_comm]

lemma move (p : V → ℝ) (pos : ∀ i, 0 ≤ p i) (tot : ∑ i, p i = 1)
    (x y : V) (ne : x ≠ y) (na : ¬ G.Adj x y) (px : 0 < p x) (py : 0 < p y)
    (better : mass G p y ≤ mass G p x) :
    ∃ q : V → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      #(supp q) < #(supp p) ∧ B G p p ≤ B G q q := by
  let q (i : V) := p i + (if i = x then p y else 0) - (if i = y then p y else 0)
  have since (r : V → ℝ) : B G q r = B G p r + p y * mass G r x - p y * mass G r y := by
    simp [B,q,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,ite_mul]
  have fixed (v) (a : ¬G.Adj v x) (b : ¬G.Adj v y) : mass G q v = mass G p v := by
    simp [mass,q,sum_add_distrib,sum_sub_distrib,a,b]
  refine ⟨q,?_,?_,?_,?_⟩
  · intro i
    unfold q
    split <;> split <;> first | linarith [pos i] | grind
  · simp [q,sum_add_distrib,sum_sub_distrib,tot]
  · apply card_lt_card
    refine ⟨?_,fun sub => ?_⟩
    · intro i hi
      simp [supp,q] at hi ⊢
      by_cases e : i = x
      · subst i
        exact by assumption
      split_ifs at hi <;> linarith
    · have := sub (show y ∈ supp p by simp [supp,py])
      simp [supp,q,ne.symm] at this
  · rw [since, fixed x G.irrefl na, fixed y (mt Adj.symm na) G.irrefl,
      flip G p q,since]
    nlinarith

lemma weighted (h : Free G) (p : V → ℝ) (pos : ∀ x, 0 ≤ p x) (tot : ∑ x, p x = 1) :
    B G p p ≤ 1/2 := by
  by_cases pair : ∃ x y, x ≠ y ∧ ¬G.Adj x y ∧ 0 < p x ∧ 0 < p y
  · obtain ⟨x,y,ne,na,px,py⟩ := pair
    obtain ⟨q,nq,tq,lt,b⟩ := (le_total (mass G p y) (mass G p x)).elim
      (move G p pos tot x y ne na px py)
      (move G p pos tot y x ne.symm (mt Adj.symm na) py px)
    exact b.trans (weighted h q nq tq)
  have existsx : ∃ x, 0 < p x := by
    by_contra! no
    have := sum_nonpos (s := univ) (fun i _ => no i)
    linarith
  obtain ⟨x,px⟩ := existsx
  have adj (y) (ne : y ≠ x) (py : 0 < p y) : G.Adj x y :=
    by by_contra na; exact pair ⟨x,y,ne.symm,na,px,py⟩
  have mx : mass G p x = 1 - p x := by
    rw [← tot,← sum_erase_eq_sub (mem_univ x)]
    apply sum_subset
    · intro y hy
      exact mem_erase.mpr ⟨(show G.Adj x y by simpa using hy).ne.symm,mem_univ _⟩
    intro y hy ny
    exact le_antisymm (le_of_not_gt fun py => ny (by simpa using adj y (mem_erase.mp hy).1 py)) (pos y)
  have term (y) (hy : y ∈ univ.erase x) : p y * mass G p y = p y * p x := by
    rcases (pos y).eq_or_lt with z|py
    · simp [← z]
    have e := adj y (mem_erase.mp hy).1 py
    congr 1
    unfold mass
    apply sum_eq_single_of_mem x (by simpa using e.symm)
    intro z hz ne
    exact le_antisymm (le_of_not_gt fun pz =>
      h x y z e (by simpa using hz) (adj z ne pz)) (pos z)
  unfold B
  rw [← sum_erase_add _ _ (mem_univ x),sum_congr rfl term,← sum_mul,
    sum_erase_eq_sub (mem_univ x),tot,mx]
  nlinarith [sq_nonneg (p x - 1/2)]
termination_by #(supp p)

/-- comb.graphs.mantel.proof-by-moving-weights - B counts each edge twice. -/
theorem weights (h : Free G) : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 := by
  let n : ℝ := Fintype.card V
  have total : ∑ x, (G.degree x : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  by_cases z : n = 0
  · have empty : Fintype.card V = 0 := by unfold n at z; exact_mod_cast z
    let := Fintype.card_eq_zero_iff.mp empty
    simp at total
    simp [total]
  have b := weighted G h (fun _ => 1/n) (by intro; unfold n; positivity) (by rw [sum_const,card_univ,nsmul_eq_mul]; change n * (1/n) = 1; field_simp)
  simp only [B,mass,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,← mul_sum,
    ← sum_mul,total] at b
  have pn : 0 < n := lt_of_le_of_ne (by unfold n; positivity) (Ne.symm z)
  field_simp at b
  have goal : 4 * (#G.edgeFinset : ℝ) ≤ n ^ 2 := by nlinarith
  unfold n at goal
  exact_mod_cast goal

def Sharp : Prop := ∀ k : ℕ, ∃ H : SimpleGraph (Bool × Fin k),
  (∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj x z) ∧ H.edgeSet.ncard = k ^ 2

/-- comb.graphs.mantel.proof-by-squares including sharpness for even orders. -/
theorem squaresSharp (h : Free G) : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 ∧ Sharp :=
  ⟨squares G h,balanced⟩

/-- comb.graphs.mantel.proof-by-an-independent-set including sharpness for even orders. -/
theorem independentSharp (h : Free G) : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 ∧ Sharp :=
  ⟨independent G h,balanced⟩

/-- comb.graphs.mantel.proof-by-induction including sharpness for even orders. -/
theorem inductionBoundSharp (h : Free G) : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 ∧ Sharp :=
  ⟨inductionBound G h,balanced⟩

/-- comb.graphs.mantel.proof-by-moving-weights including sharpness for even orders. -/
theorem weightsSharp (h : Free G) : 4 * #G.edgeFinset ≤ Fintype.card V ^ 2 ∧ Sharp :=
  ⟨weights G h,balanced⟩

end Arche.Lessons.Graphs.Mantel
