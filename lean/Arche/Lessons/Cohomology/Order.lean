import Mathlib
import Arche.Lessons.Cohomology.Complex

namespace Arche.Lessons.Cohomology.Order
open Arche.Lessons.Cohomology.Complex Fin
noncomputable section
variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A] {n : ℕ}

variable [Fintype G]
def total (F : C G A (n+1)) : C G A n := fun v => ∑ h : G, F (snoc v h)

omit [DistribMulAction G A] in
lemma translated (F : C G A (n+1)) (v : T G n) (x : G) :
    (∑ h : G, F (snoc v (x*h))) = total F v :=
  Equiv.sum_comp (Equiv.mulLeft x) (fun h => F (snoc v h))

lemma closed {F : C G A (n+1)} (hF : F ∈ E G A (n+1)) :
    total F ∈ E G A n := by
  intro g v
  rw [← translated F _ g, total, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [← hF]
  simp [Fin.comp_snoc]

omit [Group G] [DistribMulAction G A] in
lemma lastTerm (F : C G A (n+1)) (v : T G (n+1)) :
    total (d F) v = d (total F) v + (-1 : ℤ)^(n+1) • (Fintype.card G • F v) := by
  obtain ⟨⟨x,w⟩, rfl⟩ := (consEquiv (fun _ : Fin (n+1) => G)).surjective v
  change total (d F) (cons x w) = d (total F) (cons x w) + _ • (_ • F (cons x w))
  induction n generalizing x with
  | zero =>
    have t (g : G) : snoc w g = (cons g w : T G 1) := by
      ext i; fin_cases i; simp; exact Fin.snoc_last ..
    simp [total, ← cons_snoc_eq_snoc_cons, t, pre, Finset.sum_add_distrib, sub_eq_add_neg]
  | succ n ih =>
    have e : pre x (total F) = total (pre x F) := by
      funext u; simp [total, pre, cons_snoc_eq_snoc_cons]
    have r := ih (pre x F) (w 0) (tail w)
    rw [cons_self_tail] at r
    rw [ds, e, pow_succ (-1 : ℤ) (n+1), mul_neg_one, neg_smul]
    unfold total at r ⊢
    simp only [← cons_snoc_eq_snoc_cons, ds, Finset.sum_sub_distrib, r, pre]
    abel

-- Vanishing of a class means that its representative is an equivariant boundary.
def killed (G A : Type*) [Group G] [Fintype G] [AddCommGroup A] [DistribMulAction G A]
    (n : ℕ) := ∀ F : C G A (n+2), F ∈ E G A (n+2) → d F = 0 →
    (∃ J ∈ E G A (n+1), d J = Fintype.card G • F) ∧
    (Function.Bijective (fun a : A => Fintype.card G • a) →
      ∃ J ∈ E G A (n+1), d J = F)

lemma divide (F : C G A (n+2)) (J : C G A (n+1)) (h : J ∈ E G A (n+1))
    (e : d J = Fintype.card G • F)
    (b : Function.Bijective (fun a : A => Fintype.card G • a)) :
    ∃ L ∈ E G A (n+1), d L = F := by
  choose L hl using fun v => b.surjective (J v)
  let p := nsmulAddMonoidHom (α := A) (Fintype.card G)
  refine ⟨L, ?_, ?_⟩
  · intro g v
    apply b.injective
    simp only [h g v, ← smul_comm g (Fintype.card G), hl]
  · funext v
    apply b.injective
    have r := natural id p L v
    have t : (fun w => p (L (id ∘ w))) = J := funext hl
    rw [t, e] at r
    exact r.symm

/-- grp.cohomology.order.proof -/
theorem order : killed G A n := by
  intro F h z
  let k := (-1 : ℤ)^(n+1)
  -- At a cumulative tuple, summing over the endpoint equals summing
  -- over the last increment by translation by the preceding endpoint.
  have e : d (total F) = k • (Fintype.card G • F) := by
    funext v
    have r := lastTerm F v
    rw [z, pow_succ (-1 : ℤ) (n+1), mul_neg_one, neg_smul, ← sub_eq_add_neg] at r
    have t : total (0 : C G A (n+3)) v = 0 := by simp [total]
    rw [t] at r
    exact sub_eq_zero.mp r.symm
  have j := (E G A (n+1)).zsmul_mem (closed h) k
  have q : d (k • total F) = Fintype.card G • F := by
    funext v
    have r := natural id (zsmulAddGroupHom (α := A) k) (total F) v
    rw [e] at r
    change d (k • total F) v = k • k • (Fintype.card G • F v) at r
    rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at r
    exact r
  exact ⟨⟨_, j, q⟩, divide F _ j q⟩

omit [Fintype G] [DistribMulAction G A] in
lemma endpoint (x : G) (v : T G n) (h : G) :
    path x (snoc v h) = snoc (path x v) (path x v (last n) * h) := by
  have pc {m : ℕ} (a b : G) (w : T G m) :
      path a (cons b w) = cons a (path (a*b) w) := by rw [path]; simp
  induction n generalizing x with
  | zero =>
    have t (h : G) : snoc v h = (cons h v : T G 1) := by
      ext i; fin_cases i; simp; exact Fin.snoc_last ..
    rw [t, pc, path, path, ← cons_snoc_eq_snoc_cons, t]; rfl
  | succ n ih =>
    rw [← cons_self_tail v, ← cons_snoc_eq_snoc_cons, pc, pc, ih, ← cons_snoc_eq_snoc_cons,
      show last (n+1) = (last n).succ from rfl, cons_succ]

/-- grp.cohomology.order.proof, the last-increment primitive in ordinary coordinates. -/
theorem sumFormula (f : C G A (n+1)) (z : D f = 0) :
    Fintype.card G • f = (-1 : ℤ)^(n+1) • D (fun v => ∑ h : G, f (snoc v h)) := by
  obtain ⟨F,rfl⟩ := iso.surjective f
  rw [← intertwine, map_eq_zero_iff _ iso.injective] at z
  have t : d F.val = 0 := congrArg Subtype.val z
  let J : E G A (n+1) := ⟨total F.val, closed F.property⟩
  have e : (fun v : T G n => ∑ h : G, iso F (snoc v h)) = iso J := by
    funext v
    change (∑ h : G, F.val (path 1 (snoc v h))) = total F.val (path 1 v)
    simp only [endpoint]; exact translated _ _ _
  rw [e, ← intertwine]
  funext v
  have r := lastTerm F.val (path 1 v)
  rw [t, pow_succ (-1 : ℤ) (n+1), mul_neg_one, neg_smul, ← sub_eq_add_neg] at r
  have u : total (0 : C G A (n+3)) (path 1 v) = 0 := by simp [total]
  rw [u] at r
  change Fintype.card G • F.val (path 1 v) = (-1 : ℤ)^(n+1) • d (total F.val) (path 1 v)
  rw [sub_eq_zero.mp r.symm, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- grp.cohomology.order.proof, collected representative statements. -/
theorem certificate :
    (∀ (f : C G A (n+1)) (_z : D f = 0),
      Fintype.card G • f = (-1 : ℤ)^(n+1) • D (fun v => ∑ h : G, f (snoc v h))) ∧
    (killed G A n) :=
  ⟨sumFormula, order⟩

