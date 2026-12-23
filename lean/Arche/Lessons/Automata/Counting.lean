import Mathlib

namespace Arche.Lessons.Automata.Counting

noncomputable section
open scoped Classical
open PowerSeries
variable {α Q : Type} [Fintype α]

def count (L : Language α) (n : ℕ) : ℤ :=
  ∑ w : Fin n → α, if List.ofFn w ∈ L then 1 else 0

variable (M : DFA α Q) [Fintype Q] [DecidableEq Q]

def arrows : Matrix Q Q ℤ :=
  Matrix.of fun p q => ∑ a, if M.step p a = q then 1 else 0

lemma paths (n : ℕ) (p q : Q) : (arrows M ^ n) p q =
    ∑ w : Fin n → α, if M.evalFrom p (List.ofFn w) = q then (1:ℤ) else 0 := by
  induction n generalizing p with
  | zero => simp [Matrix.one_apply,DFA.evalFrom_nil]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp,
      Fintype.sum_prod_type]
    simp only [arrows,Matrix.of_apply,Finset.sum_mul,ite_mul,one_mul,zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    change (arrows M ^ n) (M.step p a) q = _
    rw [ih]
    simp [List.ofFn_succ,DFA.evalFrom_cons,Fin.consEquiv]

lemma total (n : ℕ) : count M.accepts n =
    ∑ q ∈ Finset.univ.filter (· ∈ M.accept), (arrows M ^ n) M.start q := by
  simp only [count,paths]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp [DFA.mem_accepts,DFA.eval]

abbrev P := Polynomial ℤ
abbrev S := PowerSeries ℤ
abbrev embed : P →+* S := Polynomial.coeToPowerSeries.ringHom

def B (A : Matrix Q Q ℤ) : Matrix Q Q P :=
  1 - Matrix.of fun i j => Polynomial.X * Polynomial.C (A i j)

def series (A : Matrix Q Q ℤ) : Matrix Q Q S :=
  Matrix.of fun i j => mk fun n => (A^n) i j

lemma unitTerm (A : Matrix Q Q ℤ) : (B A).det.eval 0 = 1 := by
  change Polynomial.evalRingHom (0:ℤ) (B A).det = 1
  rw [RingHom.map_det]
  have e : (B A).map (Polynomial.evalRingHom (0:ℤ)) = 1 := by
    ext i j
    simp [B,Matrix.one_apply,apply_ite]
  rw [RingHom.mapMatrix_apply,e,Matrix.det_one]

lemma geom (A : Matrix Q Q ℤ) : embed.mapMatrix (B A) * series A = 1 := by
  unfold B
  rw [map_sub,map_one,sub_mul,one_mul,sub_eq_iff_eq_add]
  ext i j n
  simp only [series,Matrix.of_apply,Matrix.add_apply,map_add,Matrix.mul_apply,
    map_sum,RingHom.mapMatrix_apply,Matrix.map_apply,map_mul]
  have ex : embed Polynomial.X = X := Polynomial.coe_X
  have ec (z : ℤ) : embed (Polynomial.C z) = C z := Polynomial.coe_C _
  simp only [ex,ec,mul_assoc,coeff_mk]
  cases n with
  | zero => simp [Matrix.one_apply,apply_ite,coeff_zero_eq_constantCoeff]
  | succ n =>
    have shift (f : S) : coeff (n+1) (X*f) = coeff n f := by
      simp
    simp [shift,pow_succ',Matrix.mul_apply,Matrix.one_apply,apply_ite]

lemma adj (A : Matrix Q Q ℤ) (i j : Q) :
    embed (B A).det * series A i j = embed ((B A).adjugate i j) := by
  have h := congrArg (fun D : Matrix Q Q P => embed.mapMatrix D * series A)
    (Matrix.adjugate_mul (B A))
  rw [map_mul,Matrix.mul_assoc,geom,Matrix.mul_one] at h
  have sm (p : P) : embed.mapMatrix (p • (1 : Matrix Q Q P)) =
      embed p • (1 : Matrix Q Q S) := by
    ext x y
    by_cases e : x = y <;> simp [RingHom.mapMatrix_apply,e]
  rw [sm,Matrix.smul_mul,Matrix.one_mul] at h
  exact congrArg (fun D => D i j) h.symm

def Recurrent (a : ℕ → ℤ) :=
  ∃ d N : ℕ, ∃ c : ℕ → ℤ, ∀ n ≥ N, a n = ∑ i ∈ Finset.range d, c i * a (n-(i+1))

lemma recurrence (a : ℕ → ℤ) (p q : P) (hq : q.eval 0 = 1)
    (eq : embed q * mk a = embed p) : Recurrent a := by
  refine ⟨q.natDegree,p.natDegree + q.natDegree + 1,fun i => -q.coeff (i+1),?_⟩
  intro n hn
  have h := congrArg (coeff n) eq
  change coeff n ((q : S) * mk a) = coeff n (p : S) at h
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (q : S) * coeff j (mk a)),Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),Finset.sum_range_succ'] at h
  simp only [Polynomial.coeff_coe,coeff_mk,Nat.sub_zero,
    Polynomial.coeff_zero_eq_eval_zero,hq,one_mul] at h
  have cut : ∑ i ∈ Finset.range q.natDegree, q.coeff (i+1) * a (n-(i+1)) =
      ∑ i ∈ Finset.range n, q.coeff (i+1) * a (n-(i+1)) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ hi
    simp only [Finset.mem_range] at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),zero_mul]
  simp only [neg_mul,Finset.sum_neg_distrib,cut]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)

/-- logic.automata.counting.proof -/
theorem counting {L : Language α} (hl : L.IsRegular) :
    (∃ p q : P, q.eval 0 = 1 ∧ embed q * mk (count L) = embed p) ∧ Recurrent (count L) := by
  obtain ⟨Q,hQ,M,rfl⟩ := hl
  let A := arrows M
  let F := Finset.univ.filter (· ∈ M.accept)
  let p := ∑ j ∈ F, (B A).adjugate M.start j
  have sum : mk (count M.accepts) = ∑ j ∈ F, series A M.start j := by
    ext n
    simp only [map_sum,series,Matrix.of_apply,coeff_mk]
    exact total M n
  have eq : embed (B A).det * mk (count M.accepts) = embed p := by
    rw [sum,Finset.mul_sum]
    simp only [p,map_sum,adj]
  exact ⟨⟨p,_,unitTerm A,eq⟩,recurrence _ _ _ (unitTerm A) eq⟩

def blocks (n : ℕ) := List.replicate n false ++ List.replicate n true
def unary (n : ℕ) := List.replicate (2*n) false
def family (f : ℕ → List Bool) : Language Bool := {w | ∃ n, w = f n}

lemma counts (f : ℕ → List Bool) (len : ∀ n, (f n).length = 2*n) (n : ℕ) :
    count (family f) n = if Even n then 1 else 0 := by
  have size (w : Fin n → Bool) (k) (e : List.ofFn w = f k) : n = 2*k := by
    simpa [len] using congrArg List.length e
  unfold count
  split
  next h =>
    obtain ⟨k,hk⟩ := h
    let x : List.Vector Bool n := ⟨f k,by rw [len]; omega⟩
    have ex : List.ofFn x.get = f k := by
      rw [← List.Vector.toList_ofFn,List.Vector.ofFn_get]; rfl
    rw [Finset.sum_eq_single x.get]
    · exact ite_eq_left (show List.ofFn x.get ∈ family f from ⟨k,ex⟩)
    · intro w _ ne
      apply ite_eq_right
      rintro ⟨j,hj⟩
      have := size w j hj
      obtain rfl : j = k := by omega
      exact ne (List.ofFn_injective (hj.trans ex.symm))
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro w _
    apply ite_eq_right
    rintro ⟨j,hj⟩
    exact h ⟨j,by have := size w j hj; omega⟩

lemma notRegular : ¬ (family blocks).IsRegular := by
  intro h
  let f := fun n => (family blocks).leftQuotient (List.replicate n false)
  have inj : Function.Injective f := by
    intro i j e
    have mem : List.replicate i true ∈ f i := ⟨i,rfl⟩
    rw [e] at mem
    obtain ⟨k,hk⟩ := mem
    have a := congrArg (List.count false) hk
    have b := congrArg (List.count true) hk
    simp [blocks,List.count_replicate] at a b
    omega
  exact (Set.infinite_range_of_injective inj)
    (h.finite_range_leftQuotient.subset (by rintro _ ⟨i,rfl⟩; exact ⟨List.replicate i false,rfl⟩))

def parity : DFA Bool (Option Bool) where
  start := some false
  step q b := if b then none else q.map (!·)
  accept := {some false}

lemma regularUnary : (family unary).IsRegular := by
  have inv (w : List Bool) : parity.eval w =
      if true ∈ w then none else some (decide (¬Even w.length)) := by
    induction w using List.reverseRecOn with
    | nil => simp [parity,DFA.eval,DFA.evalFrom_nil]
    | append_singleton w b ih =>
      rw [DFA.eval_append_singleton,ih]
      cases b <;> by_cases hw : true ∈ w <;> simp [parity,hw,Nat.even_add_one]
      simp only [← Nat.not_even_iff_odd,decide_not]
  refine ⟨Option Bool,inferInstance,parity,?_⟩
  ext w
  change parity.eval w = some false ↔ ∃ k, w = unary k
  rw [inv]
  constructor
  · intro h
    split at h
    · contradiction
    next ht =>
      simp at h
      obtain ⟨k,hk⟩ := h
      refine ⟨k,?_⟩
      apply List.eq_replicate_iff.mpr
      refine ⟨by omega,?_⟩
      rintro (_|_) ha
      · rfl
      · exact (ht ha).elim
  · rintro ⟨k,rfl⟩
    simp [unary]

/-- logic.automata.false-counting.witness -/
theorem witness :
    (∀ n, count (family blocks) n = if Even n then 1 else 0) ∧
    (1 - X^2 : S) * mk (count (family blocks)) = 1 ∧
    ¬ (family blocks).IsRegular ∧
    count (family blocks) = count (family unary) ∧ (family unary).IsRegular := by
  have c := counts blocks (by simp [blocks,two_mul])
  have d := counts unary (by simp [unary])
  refine ⟨c,?_,notRegular,funext fun n => (c n).trans (d n).symm,regularUnary⟩
  rw [sub_mul,one_mul]
  ext n
  rw [map_sub,coeff_mk,c]
  match n with
  | 0 => simp [coeff_zero_eq_constantCoeff]
  | 1 => simp [coeff_X_pow_mul']
  | n+2 => rw [coeff_X_pow_mul,coeff_mk,c]; simp [Nat.even_add_one]

end
end Arche.Lessons.Automata.Counting
