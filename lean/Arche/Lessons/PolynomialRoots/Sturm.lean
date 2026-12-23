import Mathlib
open Polynomial
namespace Arche.Lessons.PolynomialRoots.Sturm
noncomputable section
open Filter Topology
abbrev Poly := ℝ[X]

-- The list parameter records the terms following p and q.
inductive Chain : Poly → Poly → List Poly → Prop
  | stop {p q} (div : q ∣ p) : Chain p q []
  | step {p q r L} (d : Poly) (eq : p = d*q-r) (nz : r ≠ 0)
      (lt : r.degree < q.degree) (tail : Chain q r L) : Chain p q (r::L)

lemma construct (p q : Poly) (hq : q ≠ 0) : ∃ L, Chain p q L := by
  by_cases e : p % q = 0
  · exact ⟨[], .stop (show q ∣ p from ⟨p/q, by simpa [e] using (EuclideanDomain.mod_add_div p q).symm⟩)⟩
  have lt : (-(p % q)).degree < q.degree := by rw [degree_neg]; exact degree_mod_lt p hq
  obtain ⟨L,hL⟩ := construct q (-(p % q)) (neg_ne_zero.mpr e)
  exact ⟨_ , .step (p/q) (by rw [sub_neg_eq_add, mul_comm, add_comm, EuclideanDomain.mod_add_div]) (neg_ne_zero.mpr e) lt hL⟩
termination_by q.degree
decreasing_by simpa using lt

lemma adjacent {p q : Poly} (cop : IsCoprime p q) (c : ℝ) :
    eval c p ≠ 0 ∨ eval c q ≠ 0 := by
  obtain ⟨u,v,e⟩ := cop
  by_contra! h
  simpa [eval_add, eval_mul, h.1, h.2] using congrArg (eval c) e

lemma propagate {p q r d : Poly} (cop : IsCoprime p q) (eq : p = d*q-r) :
    IsCoprime q r := by
  obtain ⟨u,v,e⟩ := cop
  refine ⟨u*d+v,-u,?_⟩
  rw [← e,eq]
  ring

lemma terminal {p q : Poly} (cop : IsCoprime p q) (div : q ∣ p) :
    IsUnit q := by
  obtain ⟨u,v,e⟩ := cop
  exact isUnit_iff_dvd_one.mpr (e ▸ dvd_add (div.mul_left u) (dvd_mul_left q v))

lemma lastConstant {p q : Poly} {L} (chain : Chain p q L) (cop : IsCoprime p q) :
    ∃ r : Poly, (q::L).getLast? = some r ∧ r ≠ 0 ∧ r.degree = 0 := by
  induction chain with
  | @stop p q div =>
    have u := terminal cop div
    exact ⟨q,rfl,u.ne_zero,degree_eq_zero_of_isUnit u⟩
  | step d eq _ _ _ ih =>
    simpa using ih (propagate cop eq)

def jump (x y : ℝ) : ℕ := if x*y < 0 then 1 else 0

def run (x : ℝ) : ℝ → List Poly → ℕ
  | _, [] => 0
  | a, p::L => if p.eval x = 0 then run x a L
    else jump a (p.eval x) + run x (p.eval x) L

def V (p : Poly) (L : List Poly) (x : ℝ) := run x (p.eval x) L

lemma bridge (x : ℝ) (a : ℝ) (q r : Poly) (L : List Poly) (opp : a*r.eval x < 0) :
    run x a (q::r::L) = 1 + V r L x := by
  have rn : r.eval x ≠ 0 := right_ne_zero_of_mul opp.ne
  simp only [run, ite_eq_right rn, V]
  split
  · simp [jump,opp]
  rename_i nq
  rw [← add_assoc]
  congr 1
  unfold jump
  rcases mul_neg_iff.mp opp with ⟨u,v⟩ | ⟨u,v⟩ <;> rcases lt_or_gt_of_ne nq with h | h <;>
    simp [mul_neg_iff,u,v,h,u.not_gt,v.not_gt,h.not_gt]

lemma nonzeroNear {p : Poly} {c : ℝ} (h : p.eval c ≠ 0) :
    ∀ᶠ x in 𝓝 c, p.eval x ≠ 0 := p.continuous.continuousAt.eventually_ne h

lemma jumpNear {p q : Poly} {c : ℝ} (h : p.eval c ≠ 0) (k : q.eval c ≠ 0) :
    ∀ᶠ x in 𝓝 c, jump (p.eval x) (q.eval x) = jump (p.eval c) (q.eval c) := by
  have t := (p.continuous.mul q.continuous).continuousAt (x := c)
  rcases (mul_ne_zero h k).lt_or_gt with l | l
  · filter_upwards [t.eventually (gt_mem_nhds l)] with x hx
    simp [jump,l,show p.eval x*q.eval x < 0 from hx]
  filter_upwards [t.eventually (lt_mem_nhds l)] with x hx
  simp [jump,l.not_gt,(show 0 < p.eval x*q.eval x from hx).not_gt]

def Stable (p : Poly) (L : List Poly) :=
  ∀ c, p.eval c ≠ 0 → ∀ᶠ x in 𝓝 c, V p L x = V p L c

lemma stable {p q : Poly} {L} (chain : Chain p q L) (cop : IsCoprime p q) :
    Stable p (q::L) ∧ Stable q L := by
  induction chain with
  | @stop p q div =>
    have unit := terminal cop div
    refine ⟨?_,fun c _ => Eventually.of_forall fun x => rfl⟩
    intro c pc
    have qc := (unit.map (evalRingHom c)).ne_zero
    change eval c q ≠ 0 at qc
    filter_upwards [nonzeroNear qc, jumpNear pc qc] with x nx e
    simp [V,run,nx,qc,e]
  | @step p q r L d eq nz lt tail ih =>
    have qr := propagate cop eq
    obtain ⟨sq,sr⟩ := ih qr
    refine ⟨?_,sq⟩
    intro c pc
    by_cases qc : q.eval c = 0
    · have rc := (adjacent qr c).resolve_left (not_not.mpr qc)
      have opp : p.eval c*r.eval c < 0 := by
        rw [eq,eval_sub,eval_mul,qc,mul_zero,zero_sub,neg_mul]
        exact neg_neg_of_pos (mul_self_pos.mpr rc)
      filter_upwards [sr c rc, (p.continuous.mul r.continuous).continuousAt.eventually
        (gt_mem_nhds opp)] with x e hx
      unfold V
      rw [bridge x _ _ _ _ hx,bridge c _ _ _ _ opp,e]
    filter_upwards [sq c qc, nonzeroNear qc, jumpNear pc qc] with x e nx j
    unfold V at e ⊢
    simp only [run,ite_eq_right nx,ite_eq_right qc,j] at e ⊢
    rw [e]

lemma crossing {f : Poly} {L} (c : ℝ) (root : f.eval c = 0)
    (dc : eval c f.derivative ≠ 0) (tail : Stable f.derivative L) :
    ∀ᶠ x in 𝓝 c, V f (f.derivative::L) x =
      (if x < c then 1 else 0) + V f (f.derivative::L) c := by
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr (show IsRoot f c from root)
  have slope : eval c f.derivative = eval c q := by
    rw [hq,derivative_mul]; simp
  have pos : 0 < q.eval c * eval c f.derivative := by
    rw [← slope]; exact mul_self_pos.mpr dc
  filter_upwards [tail c dc, nonzeroNear dc,
    (q.continuous.mul f.derivative.continuous).continuousAt.eventually (lt_mem_nhds pos)]
    with x e nx hx
  have j : jump (eval x f) (eval x f.derivative) = if x < c then 1 else 0 := by
    have mul : eval x f = (x-c)*q.eval x := by rw [hq]; simp
    rw [jump,mul,mul_assoc]
    simp [mul_neg_iff, (show 0 < q.eval x * eval x f.derivative from hx),
      (show 0 < q.eval x * eval x f.derivative from hx).not_gt, sub_neg]
  unfold V at e ⊢
  simp only [run,ite_eq_right nx,ite_eq_right dc,j,e,root]
  simp [jump]

def past (S : Finset ℝ) (x : ℝ) := (S.filter (· ≤ x)).card

lemma near (S : Finset ℝ) (c : ℝ) :
    ∀ᶠ x in 𝓝 c, past S x + (if c ∈ S ∧ x < c then 1 else 0) = past S c := by
  have fixed : ∀ᶠ x in 𝓝 c, ∀ i ∈ S, i ≠ c → (i ≤ x ↔ i ≤ c) := by
    rw [eventually_all_finset]
    intro i _
    rcases lt_trichotomy i c with l | l | l
    · filter_upwards [lt_mem_nhds l] with x hx using fun _ => iff_of_true hx.le l.le
    · exact Eventually.of_forall fun _ h => (h l).elim
    filter_upwards [gt_mem_nhds l] with x hx using fun _ => iff_of_false hx.not_ge l.not_ge
  filter_upwards [fixed] with x hx
  unfold past
  split
  next h =>
    have eq : S.filter (· ≤ c) = insert c (S.filter (· ≤ x)) := by
      ext i
      by_cases e : i = c
      · simp [e,h.1]
      simp only [Finset.mem_filter,Finset.mem_insert,e,false_or]
      exact and_congr_right fun hi => (hx i hi e).symm
    rw [eq,Finset.card_insert_of_notMem (by simp [h.2.not_ge])]
  next h =>
    rw [add_zero]
    congr 1
    ext i
    simp only [Finset.mem_filter]
    refine and_congr_right fun hi => ?_
    by_cases e : i = c
    · subst i; simp [le_of_not_gt (fun l => h ⟨hi,l⟩)]
    exact hx i hi e

lemma invariant {f : Poly} {L} (fn : f ≠ 0) (cop : IsCoprime f f.derivative)
    (ch : Chain f f.derivative L) :
    IsLocallyConstant (fun x => V f (f.derivative::L) x + past f.roots.toFinset x) := by
  obtain ⟨head,tail⟩ := stable ch cop
  rw [IsLocallyConstant.iff_eventually_eq]
  intro c
  have mem : c ∈ f.roots.toFinset ↔ eval c f = 0 := by
    rw [Multiset.mem_toFinset,mem_roots fn,IsRoot]
  by_cases root : eval c f = 0
  · have dc := (adjacent cop c).resolve_left (not_not.mpr root)
    filter_upwards [near f.roots.toFinset c,crossing c root dc tail] with x eq jumpEq
    simp only [mem,root,true_and] at eq
    omega
  filter_upwards [near f.roots.toFinset c,head c root] with x eq ve
  simp [mem,root] at eq
  simp only [ve,eq]

/-- ring.roots.sturm.proof: existence of the division chain and the count for every such chain. -/
theorem sturm (f : Poly) (degree : 0 < f.natDegree) (simple : (f.aroots ℂ).Nodup)
    (a b : ℝ) (ab : a < b) (_fa : f.eval a ≠ 0) (fb : f.eval b ≠ 0) :
    (∃ L, Chain f f.derivative L) ∧ ∀ L, Chain f f.derivative L →
      (∃ r : Poly, (f.derivative::L).getLast? = some r ∧ r ≠ 0 ∧ r.degree = 0) ∧
      (f.roots.toFinset.filter (fun t => a < t ∧ t < b)).card =
        V f (f.derivative::L) a - V f (f.derivative::L) b := by
  have fn : f ≠ 0 := by intro h; simp [h] at degree
  have cop : IsCoprime f f.derivative :=
    (nodup_aroots_iff_of_splits fn (IsAlgClosed.splits _)).mp simple
  refine ⟨construct _ _ (derivative_ne_zero.mpr degree.ne'),fun L ch => ⟨lastConstant ch cop, ?_⟩⟩
  have eq := (invariant fn cop ch).apply_eq_of_preconnectedSpace a b
  let S := f.roots.toFinset
  have sub : S.filter (· ≤ a) ⊆ S.filter (· ≤ b) :=
    Finset.monotone_filter_right _ (fun _ _ h => le_trans h ab.le)
  have diff : S.filter (fun t => a < t ∧ t < b) =
      S.filter (· ≤ b) \ S.filter (· ≤ a) := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_sdiff]
    have ne : t ∈ S → t ≠ b := by
      intro h e
      subst t
      exact fb (isRoot_of_mem_roots (Multiset.mem_toFinset.mp h))
    grind
  change (S.filter _).card = _
  rw [diff,Finset.card_sdiff_of_subset sub]
  unfold past at eq
  dsimp [S] at *
  omega

