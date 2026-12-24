import Mathlib
import Arche.Lessons.GaussianVectors.Shared
import Arche.Lessons.GaussianVectors.Vector
import Arche.Lessons.GaussianVectors.Wick
import Arche.Lessons.Graphs.Genus

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open Finset hiding val
open Arche.Lessons.Graphs.Genus (z TransitivePair)
namespace Arche.Lessons.GaussianVectors.IsserlisGraph
open Shared Wick
noncomputable section

/-- The index set of the real variables: `ξ_ab` for `a ≤ b` and `η_ab` for `a < b`. -/
abbrev Idx (N : ℕ) := {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}

/-- The complex number `1/√2`. -/
def half : ℂ := ((√2 : ℝ) : ℂ)⁻¹

lemma half_mul : half*half = 1/2 := by
  rw [half,← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]; norm_num

variable {Ω : Type*}

/-- The random matrix of the atom: `H_aa = ξ_aa`, `H_ab = (ξ_ab + i η_ab)/√2` for `a < b`, and
`H_ba` is the complex conjugate. -/
def H {N : ℕ} (ξ η : Fin N → Fin N → Ω → ℝ) (ω : Ω) : Matrix (Fin N) (Fin N) ℂ := .of fun a b =>
  if a = b then (ξ a a ω : ℂ) else
  if a < b then ((ξ a b ω : ℂ)+Complex.I*η a b ω)/((√2 : ℝ) : ℂ) else
    star (((ξ b a ω : ℂ)+Complex.I*η b a ω)/((√2 : ℝ) : ℂ))

/-- All real variables in one family. -/
def fam {N : ℕ} (ξ η : Fin N → Fin N → Ω → ℝ) : Idx N → Ω → ℝ :=
  Sum.elim (fun p => ξ p.1.1 p.1.2) (fun p => η p.1.1 p.1.2)

/-- An entry of `H` as a complex linear combination of the real variables. -/
def coef {N : ℕ} (a b : Fin N) : Idx N → ℂ :=
  if h : a = b then Pi.single (.inl ⟨(a,b),h.le⟩) 1 else
  if h : a < b then Pi.single (.inl ⟨(a,b),h.le⟩) half+Pi.single (.inr ⟨(a,b),h⟩) (Complex.I*half)
  else Pi.single (.inl ⟨(b,a),not_lt.mp h⟩) half+
    Pi.single (.inr ⟨(b,a),lt_of_le_of_ne (not_lt.mp h) (Ne.symm ‹_›)⟩) (-Complex.I*half)

lemma val_single {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) (c : ℂ) :
    val x (form (Pi.single i c)) = c*x i := by
  simp [val,form,Pi.single_apply]

lemma form_add {ι : Type*} [Fintype ι] (a b : ι → ℂ) : form (a+b) = form a+form b := by
  simp [form,add_mul,sum_add_distrib]

lemma entry {N : ℕ} (ξ η : Fin N → Fin N → Ω → ℝ) (ω : Ω) (a b : Fin N) :
    H ξ η ω a b = val (fun i => fam ξ η i ω) (form (coef a b)) := by
  have add (x : Idx N → ℝ) (u v : Idx N → ℂ) :
      val x (form (u+v)) = val x (form u)+val x (form v) := by rw [form_add]; simp [val]
  simp only [H,coef,of_apply]
  split_ifs with h1 h2
  · subst h1; simp [val_single,fam]
  · simp only [add,val_single,fam,Sum.elim_inl,Sum.elim_inr,half]; ring
  · simp only [add,val_single,fam,Sum.elim_inl,Sum.elim_inr,half]
    simp only [star_div₀,star_add,star_mul',Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
    ring

lemma cov_one {ι : Type*} [Fintype ι] [DecidableEq ι] (u w : ι → ℂ) :
    cov (1 : Matrix ι ι ℝ) u w = u ⬝ᵥ w := by
  simp [cov,Matrix.one_apply,dotProduct,apply_ite Complex.ofReal]

/-- Step 1: the covariances of the entries. -/
lemma covariances {N : ℕ} (a b c d : Fin N) :
    cov (1 : Matrix (Idx N) (Idx N) ℝ) (coef a b) (coef c d) = if a = d ∧ b = c then 1 else 0 := by
  rw [cov_one]
  have hh := half_mul
  have hI := Complex.I_mul_I
  have r1 : Complex.I*half*(Complex.I*half) = -(1/2) := by linear_combination hI*(half*half)-hh
  have r2 : Complex.I*half*(-Complex.I*half) = 1/2 := by linear_combination -hI*(half*half)+hh
  have r3 : -Complex.I*half*(Complex.I*half) = 1/2 := by linear_combination -hI*(half*half)+hh
  have r4 : -Complex.I*half*(-Complex.I*half) = -(1/2) := by linear_combination hI*(half*half)-hh
  unfold coef
  split_ifs <;> simp only [add_dotProduct,single_dotProduct,Pi.add_apply,Pi.single_apply,
    Sum.inl.injEq,Sum.inr.injEq,Subtype.mk.injEq,Prod.mk.injEq,reduceCtorEq,ite_false,add_zero,
    zero_add,mul_ite,mul_zero,mul_one,hh,r1,r2,r3,r4] <;> split_ifs <;>
    first | (norm_num; done) | (exfalso; grind)

/-- Step 2: a power of a matrix as a sum over walks. -/
lemma walk {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) (a b : Fin N) :
    (M^(m+1)) a b = ∑ p : Fin m → Fin N, ∏ q : Fin (m+1),
      M ((Fin.cons a p : Fin (m+1) → Fin N) q) ((Fin.snoc p b : Fin (m+1) → Fin N) q) := by
  induction m generalizing a with
  | zero => simp [Fin.snoc]
  | succ m ih =>
    rw [pow_succ',Matrix.mul_apply,← (Fin.consEquiv fun _ : Fin (m+1) => Fin N).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv,← Fin.cons_snoc_eq_snoc_cons]

/-- Step 2: the trace as a sum over closed walks. -/
lemma trace_walk {N m : ℕ} (hm : 1 ≤ m) (M : Matrix (Fin N) (Fin N) ℂ) :
    (M^m).trace = ∑ i : Fin m → Fin N, ∏ q, M (i q) (i (finRotate m q)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [← (Fin.consEquiv fun _ : Fin (m+1) => Fin N).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [diag_apply,walk]
  refine sum_congr rfl fun p _ => prod_congr rfl fun q _ => ?_
  rw [Fin.snoc_eq_cons_rotate]; rfl

lemma constant {D E : Type*} [Finite D] {i : D → E} {p : Equiv.Perm D} (h : ∀ x, i (p x) = i x)
    {x y : D} (e : p.SameCycle x y) : i x = i y := by
  obtain ⟨n,rfl⟩ := e.exists_nat_pow_eq
  clear e
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,h]; exact ih

/-- Step 2: the index choices that fit are those constant on the cycles. -/
lemma choices {D : Type*} [Fintype D] [DecidableEq D] (N : ℕ) (p : Equiv.Perm D) :
    (univ.filter fun i : D → Fin N => ∀ q, i (p q) = i q).card = N^z p := by
  classical
  let R := univ.image (Arche.Lessons.Graphs.Genus.rep p)
  have rr (x : D) : Arche.Lessons.Graphs.Genus.rep p x ∈ R := mem_image_of_mem _ (mem_univ x)
  have idem (x : D) : p.SameCycle (Arche.Lessons.Graphs.Genus.rep p x) x :=
    @Quotient.exact _ (Equiv.Perm.SameCycle.setoid p) _ _ (Quotient.out_eq _)
  have card : N^z p = Fintype.card (R → Fin N) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]; rfl
  rw [card,← Fintype.card_coe]
  refine Fintype.card_congr ⟨fun i r => i.1 r,fun g => ⟨fun x => g ⟨_,rr x⟩,?_⟩,fun i => ?_,fun g => ?_⟩
  · simp only [mem_filter,mem_univ,true_and]
    intro q
    have : Arche.Lessons.Graphs.Genus.rep p (p q) = Arche.Lessons.Graphs.Genus.rep p q :=
      (Arche.Lessons.Graphs.Genus.same p _ _).mpr
        (Equiv.Perm.SameCycle.refl p q).apply_left
    simp only [this]
  · apply Subtype.ext
    funext x
    exact constant (mem_filter.mp i.2).2 (idem x)
  · funext ⟨r,hr⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    have : Arche.Lessons.Graphs.Genus.rep p (Arche.Lessons.Graphs.Genus.rep p x) =
      Arche.Lessons.Graphs.Genus.rep p x := (Arche.Lessons.Graphs.Genus.same p _ _).mpr (idem x)
    simp only [this]

/-- The permutations `α` with `α² = 1` and without fixed points. -/
def Invol (n : ℕ) : Finset (Equiv.Perm (Fin n)) := univ.filter fun α => α*α = 1 ∧ ∀ q, α q ≠ q

lemma invol_pairings (n : ℕ) : pairings (univ : Finset (Fin n)) = Invol n := by
  ext α; simp [pairings,Invol]

/-- Step 2: the product over the pairs is 1 if `i` is constant on the cycles of `σα`, and else 0. -/
lemma onePairing {N n : ℕ} (σ : Equiv.Perm (Fin n)) {α : Equiv.Perm (Fin n)} (h : α ∈ Invol n)
    (i : Fin n → Fin N) :
    weight (fun q r => if i q = i (σ r) ∧ i (σ q) = i r then (1:ℂ) else 0) α =
      if ∀ q, i ((σ*α) q) = i q then 1 else 0 := by
  obtain ⟨sq,free⟩ := (mem_filter.mp h).2
  have aa (q : Fin n) : α (α q) = q := by rw [← Equiv.Perm.mul_apply,sq]; rfl
  rw [weight,prod_ite_zero,prod_const_one]
  congr 1
  apply propext
  simp only [mem_filter,mem_univ,true_and,Equiv.Perm.mul_apply]
  constructor
  · intro k q
    rcases lt_or_gt_of_ne (free q) with l|l
    · have := (k (α q) (by rwa [aa])).2
      rw [aa] at this
      exact this
    · exact (k q l).1.symm
  · intro k q _
    exact ⟨(k q).symm,by have := k (α q); rwa [aa] at this⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The hypotheses on the real variables: independent, normal with mean 0 and variance 1. -/
structure Entries {N : ℕ} (P : Measure Ω) (ξ η : Fin N → Fin N → Ω → ℝ) : Prop where
  measurable : ∀ i, Measurable (fam ξ η i)
  independent : iIndepFun (fam ξ η) P
  normal : ∀ i, P.map (fam ξ η i) = gaussianReal 0 1

omit [IsProbabilityMeasure P] in
lemma Entries.law {N : ℕ} {ξ η : Fin N → Fin N → Ω → ℝ} [IsProbabilityMeasure P]
    (h : Entries P ξ η) : IsGauss 0 1 (P.map fun ω i => fam ξ η i ω) := by
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun i => (h.measurable i).aemeasurable).mp h.independent]
  simp_rw [h.normal]
  have := Vector.of_std (0 : Idx N → ℝ) (1 : Matrix (Idx N) (Idx N) ℝ)
  simpa [one_mulVec] using this

/-- The mean of a product of entries, as an integral for the Gaussian vector of the real variables. -/
lemma pull {N : ℕ} {ξ η : Fin N → Fin N → Ω → ℝ} (h : Entries P ξ η) {τ : Type*} (S : Finset τ)
    (a b : τ → Fin N) :
    Integrable (fun ω => ∏ q ∈ S, H ξ η ω (a q) (b q)) P ∧
    ∫ ω, ∏ q ∈ S, H ξ η ω (a q) (b q) ∂P =
      ∫ x, val x (∏ q ∈ S, form (coef (a q) (b q))) ∂P.map fun ω i => fam ξ η i ω := by
  have m : Measurable fun ω i => fam ξ η i ω := measurable_pi_iff.mpr h.measurable
  have e (ω : Ω) : ∏ q ∈ S, H ξ η ω (a q) (b q) =
      val (fun i => fam ξ η i ω) (∏ q ∈ S, form (coef (a q) (b q))) := by
    simp_rw [entry]; simp [val]
  have int := gauss_integrable h.law (∏ q ∈ S, form (coef (a q) (b q)))
  simp_rw [e]
  exact ⟨int.comp_measurable m,(integral_map m.aemeasurable int.aestronglyMeasurable).symm⟩

/-- Step 1 for the matrix: `E(H_ab H_cd)` is 1 if `a = d` and `b = c`, and 0 otherwise. -/
lemma entries {N : ℕ} {ξ η : Fin N → Fin N → Ω → ℝ} (h : Entries P ξ η) (a b c d : Fin N) :
    ∫ ω, H ξ η ω a b*H ξ η ω c d ∂P = if a = d ∧ b = c then 1 else 0 := by
  have p := (pull h (univ : Finset (Fin 2)) ![a,c] ![b,d]).2
  have := h.law.prob
  simp only [Fin.prod_univ_two] at p
  have r := recursion h.law (fun q : Fin 2 => coef (![a,c] q) (![b,d] q)) 0 {1}
  simp only [prod_singleton,sum_singleton,Finset.erase_singleton,prod_empty] at r
  rw [show (∫ ω, H ξ η ω a b*H ξ η ω c d ∂P) = _ from p,r]
  simp [val,covariances]

/-- Step 2 for odd powers. -/
lemma oddTrace {N : ℕ} {ξ η : Fin N → Fin N → Ω → ℝ} (h : Entries P ξ η) {m : ℕ} (hm : Odd m) :
    ∫ ω, (H ξ η ω^m).trace ∂P = 0 := by
  simp_rw [trace_walk hm.pos]
  rw [integral_finsetSum _ fun i _ => (pull h _ _ _).1]
  refine sum_eq_zero fun i _ => ?_
  rw [(pull h _ _ _).2]
  exact odd h.law (fun q => coef (i q) (i (finRotate m q))) univ (by simpa using hm)

/-- Step 2 for even powers. -/
lemma evenTrace {N : ℕ} {ξ η : Fin N → Fin N → Ω → ℝ} (h : Entries P ξ η) {m : ℕ} (hm : Even m)
    (pos : 1 ≤ m) : ∫ ω, (H ξ η ω^m).trace ∂P = ∑ α ∈ Invol m, (N:ℂ)^z (finRotate m*α) := by
  simp_rw [trace_walk pos]
  rw [integral_finsetSum _ fun i _ => (pull h _ _ _).1]
  have each (i : Fin m → Fin N) : ∫ ω, ∏ q, H ξ η ω (i q) (i (finRotate m q)) ∂P =
      ∑ α ∈ Invol m, if ∀ q, i ((finRotate m*α) q) = i q then 1 else 0 := by
    rw [(pull h _ _ _).2,
      even h.law (fun q => coef (i q) (i (finRotate m q))) univ (by simpa using hm),invol_pairings]
    refine sum_congr rfl fun α hα => ?_
    simp_rw [covariances]
    exact onePairing _ hα i
  simp_rw [each]
  rw [sum_comm]
  refine sum_congr rfl fun α _ => ?_
  have c := choices N (finRotate m*α)
  rw [sum_boole,← Nat.cast_pow,← c]
  congr!

/-- The permutation `σ` has one cycle. -/
lemma sigma_cycle {k : ℕ} (hk : 1 ≤ k) (x y : Fin (2*k)) : (finRotate (2*k)).SameCycle x y := by
  have two : 2 ≤ 2*k := by omega
  have c := isCycle_finRotate_of_le two
  have mv (x : Fin (2*k)) : finRotate (2*k) x ≠ x := by
    have : x ∈ Equiv.Perm.supportFinset (finRotate (2*k)) := by
      rw [supportFinset_finRotate_of_le two]; exact mem_univ x
    simpa using this
  exact c.sameCycle (mv x) (mv y)

/-- Step 3: `σ` alone moves every element to every other one, so `(σ,α)` is a map. -/
lemma isMap {k : ℕ} (hk : 1 ≤ k) (α : Equiv.Perm (Fin (2*k))) :
    TransitivePair (finRotate (2*k)) α := by
  intro x y
  obtain ⟨n,rfl⟩ := (sigma_cycle hk x y).exists_nat_pow_eq
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (.inl (by rw [pow_succ',Equiv.Perm.mul_apply]))

lemma one_cycle {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {p : Equiv.Perm D}
    (h : ∀ x y, p.SameCycle x y) : z p = 1 := by
  apply card_eq_one.mpr
  let x := Classical.arbitrary D
  refine ⟨Arche.Lessons.Graphs.Genus.rep p x,?_⟩
  ext y
  simp only [mem_image,mem_univ,true_and,mem_singleton]
  exact ⟨fun ⟨i,e⟩ => e.symm.trans ((Arche.Lessons.Graphs.Genus.same p _ _).mpr (h i x)),
    fun e => ⟨x,e.symm⟩⟩

/-- The number `ε_g(k)` of the `α` for which the map `(σ,α)` has the genus `g`, that is,
vertices minus edges plus faces is `2 - 2g`; the numbers of vertices, edges and faces are the
numbers of cycles of `σ`, `α` and `σα`. -/
def eps (g k : ℕ) : ℕ := ((Invol (2*k)).filter fun α =>
  (z (finRotate (2*k)) : ℤ)-z α+z (finRotate (2*k)*α) = 2-2*(g:ℤ)).card

/-- Step 3: the genus of `(σ,α)` exists, and `f(α) = k+1-2g`. -/
lemma faces {k : ℕ} (hk : 1 ≤ k) {α : Equiv.Perm (Fin (2*k))} (h : α ∈ Invol (2*k)) :
    ∃ g : ℕ, z (finRotate (2*k)*α)+2*g = k+1 ∧ ∀ g' : ℕ,
      ((z (finRotate (2*k)) : ℤ)-z α+z (finRotate (2*k)*α) = 2-2*(g':ℤ) ↔ g' = g) := by
  have : Nonempty (Fin (2*k)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨sq,free⟩ := (mem_filter.mp h).2
  have sq' : α^2 = 1 := by rw [pow_two,sq]
  obtain ⟨g,hg⟩ := (Arche.Lessons.Graphs.Genus.genus _ α (isMap hk α)).2 sq' free
  have v := one_cycle (sigma_cycle hk)
  have e := Arche.Lessons.Graphs.Genus.pairs α sq' free
  rw [Fintype.card_fin] at e
  exact ⟨g,by omega,fun g' => by omega⟩

lemma eps_zero {g k : ℕ} (hk : 1 ≤ k) (hg : k < 2*g) : eps g k = 0 := by
  have : Nonempty (Fin (2*k)) := ⟨⟨0,by omega⟩⟩
  rw [eps,card_eq_zero,filter_eq_empty_iff]
  intro α h e
  obtain ⟨g',e1,e2⟩ := faces hk h
  have := (e2 g).mp e
  have pos : 0 < z (finRotate (2*k)*α) := by
    unfold z Arche.Lessons.Graphs.Genus.num
    exact card_pos.mpr (univ_nonempty.image (Arche.Lessons.Graphs.Genus.rep _))
  omega

/-- Step 3: the sum sorted by the genus. -/
lemma sorted {k : ℕ} (hk : 1 ≤ k) (N : ℕ) : ∑ α ∈ Invol (2*k), (N:ℂ)^z (finRotate (2*k)*α) =
    ∑ g ∈ range (k+1), (eps g k : ℂ)*(N:ℂ)^(k+1-2*g) := by
  simp_rw [eps,card_filter,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun α h => ?_
  obtain ⟨g,e1,e2⟩ := faces hk h
  simp_rw [e2]
  rw [sum_eq_single g (fun b _ hb => by simp [hb]) (fun hg => by
    exact absurd (mem_range.mpr (by omega)) hg)]
  simp only [ite_true,Nat.cast_one,one_mul]
  congr 1; omega

/-- Step 4: the three permutations for `k = 2`. -/
lemma example_eps : eps 0 2 = 2 ∧ eps 1 2 = 1 := by
  have inv : Invol 4 = {Equiv.swap 0 1*Equiv.swap 2 3,Equiv.swap 0 3*Equiv.swap 1 2,
      Equiv.swap 0 2*Equiv.swap 1 3} := by decide
  have sw {a b : Fin 4} (h : a ≠ b) : z (Equiv.swap a b) = 3 := by
    have := Arche.Lessons.Graphs.Genus.merge (1 : Equiv.Perm (Fin 4)) (a := a) (b := b)
      (by rwa [Equiv.Perm.sameCycle_one])
    rw [one_mul,Arche.Lessons.Graphs.Genus.oneCount,Fintype.card_fin] at this
    omega
  have f1 : z (finRotate 4*(Equiv.swap 0 1*Equiv.swap 2 3)) = 3 := by
    rw [show finRotate 4*(Equiv.swap 0 1*Equiv.swap 2 3) = Equiv.swap 0 2 by decide]
    exact sw (by decide)
  have f2 : z (finRotate 4*(Equiv.swap 0 3*Equiv.swap 1 2)) = 3 := by
    rw [show finRotate 4*(Equiv.swap 0 3*Equiv.swap 1 2) = Equiv.swap 1 3 by decide]
    exact sw (by decide)
  have f3 : z (finRotate 4*(Equiv.swap 0 2*Equiv.swap 1 3)) = 1 := by
    rw [show finRotate 4*(Equiv.swap 0 2*Equiv.swap 1 3) = (finRotate 4)⁻¹ by decide]
    exact one_cycle fun x y => Equiv.Perm.sameCycle_inv.mpr (sigma_cycle (k := 2) (by norm_num) x y)
  have cond (g : ℕ) {α : Equiv.Perm (Fin 4)} (h : α ∈ Invol 4) :
      ((z (finRotate 4) : ℤ)-z α+z (finRotate 4*α) = 2-2*(g:ℤ)) ↔ z (finRotate 4*α)+2*g = 3 := by
    obtain ⟨g',e1,e2⟩ := faces (k := 2) (by norm_num) h
    rw [show ((z (finRotate 4) : ℤ)-z α+z (finRotate 4*α) = 2-2*(g:ℤ)) ↔ g = g' from e2 g]
    change z (finRotate 4*α)+2*g' = 2+1 at e1
    omega
  have count (g : ℕ) : eps g 2 = ((Invol 4).filter fun α => z (finRotate 4*α)+2*g = 3).card := by
    exact congrArg card (filter_congr fun α h => cond g h)
  rw [count,count,inv]
  constructor
  · rw [filter_insert,filter_insert,filter_singleton,f1,f2,f3]
    simp only [mul_zero,add_zero,ite_true]
    decide
  · rw [filter_insert,filter_insert,filter_singleton,f1,f2,f3]
    decide

/-- prob.gaussian.isserlis-graph.proof. `σ = finRotate (2k)` is `q ↦ q+1` with `2k ↦ 1`;
`(σ*α) q = σ (α q)`; `z` is the number of cycles, fixed points counted. -/
theorem isserlisGraph :
    (∀ (N : ℕ), 1 ≤ N → ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ η : Fin N → Fin N → Ω → ℝ), Entries P ξ η →
      -- (a)
      (∀ k, 1 ≤ k → (∀ α ∈ Invol (2*k), TransitivePair (finRotate (2*k)) α ∧ z α = k) ∧
        ∫ ω, (H ξ η ω^(2*k)).trace ∂P = ∑ α ∈ Invol (2*k), (N:ℂ)^z (finRotate (2*k)*α) ∧
        HasSum (fun g : ℕ => (eps g k : ℂ)*(N:ℂ)^((k:ℤ)+1-2*g))
          (∫ ω, (H ξ η ω^(2*k)).trace ∂P)) ∧
      (∀ m, Odd m → ∫ ω, (H ξ η ω^m).trace ∂P = 0) ∧
      -- the example
      ∫ ω, (H ξ η ω^4).trace ∂P = 2*(N:ℂ)^3+N) ∧
    ((Invol 4).card = 3 ∧ eps 0 2 = 2 ∧ eps 1 2 = 1) ∧
    -- (b)
    ∀ (Ω : ℕ → Type*) [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N))
      [∀ N, IsProbabilityMeasure (P N)] (ξ η : ∀ N, Fin N → Fin N → Ω N → ℝ),
      (∀ N, Entries (P N) (ξ N) (η N)) → ∀ k, 1 ≤ k →
      Tendsto (fun N : ℕ => ((N:ℂ)^(k+1))⁻¹*∫ ω, (H (ξ N) (η N) ω^(2*k)).trace ∂P N) atTop
        (𝓝 (eps 0 k : ℂ)) := by
  refine ⟨fun N hN Ω _ P _ ξ η h => ⟨fun k hk => ⟨fun α hα => ⟨isMap hk α,?_⟩,?_,?_⟩,
    fun m hm => oddTrace h hm,?_⟩,⟨by decide,example_eps⟩,fun Ω _ P _ ξ η h k hk => ?_⟩
  · obtain ⟨sq,free⟩ := (mem_filter.mp hα).2
    have := Arche.Lessons.Graphs.Genus.pairs α (by rw [pow_two,sq]) free
    rw [Fintype.card_fin] at this; omega
  · exact evenTrace h (even_two_mul k) (by omega)
  · have N0 : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    rw [evenTrace h (even_two_mul k) (by omega),sorted hk]
    have : ∑ g ∈ range (k+1), (eps g k : ℂ)*(N:ℂ)^(k+1-2*g) =
        ∑ g ∈ range (k+1), (eps g k : ℂ)*(N:ℂ)^((k:ℤ)+1-2*g) := by
      refine sum_congr rfl fun g _ => ?_
      by_cases hg : k < 2*g
      · simp [eps_zero hk hg]
      · congr 1
        rw [← zpow_natCast]; congr 1; omega
    rw [this]
    apply hasSum_sum_of_ne_finset_zero
    intro g hg
    rw [mem_range] at hg
    simp [eps_zero hk (show k < 2*g by omega)]
  · have := evenTrace h (m := 4) (by decide) (by norm_num)
    rw [this]
    have s := sorted (k := 2) (by norm_num) N
    change ∑ α ∈ Invol 4, (N:ℂ)^z (finRotate 4*α) = _ at s
    rw [s,sum_range_succ,sum_range_succ,sum_range_one,example_eps.1,example_eps.2,
      eps_zero (g := 2) (by norm_num) (by norm_num)]
    push_cast; ring
  · have e (N : ℕ) (hN : 1 ≤ N) : ((N:ℂ)^(k+1))⁻¹*∫ ω, (H (ξ N) (η N) ω^(2*k)).trace ∂P N =
        ∑ g ∈ range (k+1), (eps g k : ℂ)*((N:ℂ)⁻¹)^(2*g) := by
      have N0 : (N:ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
      rw [evenTrace (h N) (even_two_mul k) (by omega),sorted hk,mul_sum]
      refine sum_congr rfl fun g _ => ?_
      by_cases hg : k < 2*g
      · simp [eps_zero hk hg]
      · rw [inv_pow]
        have : (N:ℂ)^(k+1) = (N:ℂ)^(k+1-2*g)*(N:ℂ)^(2*g) := by
          rw [← pow_add]; congr 1; omega
        rw [this]; field_simp
    have lim : Tendsto (fun N : ℕ => ∑ g ∈ range (k+1), (eps g k : ℂ)*((N:ℂ)⁻¹)^(2*g)) atTop
        (𝓝 (∑ g ∈ range (k+1), (eps g k : ℂ)*0^(2*g))) := by
      refine tendsto_finsetSum _ fun g _ => ?_
      exact ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow _).const_mul _
    have value : ∑ g ∈ range (k+1), (eps g k : ℂ)*0^(2*g) = eps 0 k := by
      rw [sum_eq_single 0 (fun g _ hg => by simp [hg]) (by simp)]; simp
    rw [value] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (e N hN).symm

end
end Arche.Lessons.GaussianVectors.IsserlisGraph
