import Mathlib

open Finset
noncomputable section
namespace Arche.Lessons.MarkovChains.Kac

variable {S : Type} [Fintype S] [DecidableEq S]

structure Chain (S : Type) [Fintype S] where
  p : Matrix S S ℝ
  pos : ∀ x y, 0 ≤ p x y
  row : ∀ x, ∑ y, p x y = 1

variable (C : Chain S)
def Reach := Relation.ReflTransGen (fun x y => 0 < C.p x y)

omit [DecidableEq S] in
lemma avg (x : S) (c : ℝ) : ∑ y, C.p x y * c = c := by
  rw [← sum_mul, C.row, one_mul]

omit [DecidableEq S] in
lemma upper (x : S) {f : S → ℝ} {c : ℝ} (h : ∀ y, f y ≤ c) :
    ∑ y, C.p x y * f y ≤ c :=
  (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (C.pos x y)).trans_eq (avg C x c)

omit [DecidableEq S] in
lemma strict (x z : S) {f : S → ℝ} {c : ℝ} (h : ∀ y, f y ≤ c)
    (hz : 0 < C.p x z) (lt : f z < c) : ∑ y, C.p x y * f y < c :=
  (sum_lt_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left (h y) (C.pos x y))
    ⟨z, mem_univ _, mul_lt_mul_of_pos_left lt hz⟩).trans_eq (avg C x c)

def Stationary (π : S → ℝ) :=
  (∀ x, 0 ≤ π x) ∧ (∑ x, π x) = 1 ∧ ∀ z, ∑ y, π y * C.p y z = π z

omit [DecidableEq S] in
lemma normalize (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (total : 0 < ∑ x, w x)
    (inv : ∀ z, ∑ y, w y * C.p y z = w z) :
    Stationary C (fun y => w y / ∑ x, w x) := by
  refine ⟨fun y => div_nonneg (hw y) total.le, ?_, fun z => ?_⟩
  · rw [← sum_div, div_self total.ne']
  simp_rw [div_mul_eq_mul_div, ← sum_div, inv]

variable (A : Finset S)

/-- Sum over paths avoiding A at times 0 through t. -/
def q : ℕ → S → ℝ
  | 0, x => if x ∈ A then 0 else 1
  | t+1, x => if x ∈ A then 0 else ∑ y, C.p x y * q t y

lemma bounds (t : ℕ) (x : S) : 0 ≤ q C A t x ∧ q C A t x ≤ 1 := by
  induction t generalizing x with
  | zero => simp [q]; split <;> simp
  | succ t ih =>
    rw [q]
    split
    · simp
    exact ⟨sum_nonneg fun y _ => mul_nonneg (C.pos x y) (ih y).1,
      upper C x fun y => (ih y).2⟩

lemma decreasing (x : S) : Antitone fun t => q C A t x := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing x with
  | zero =>
    by_cases h : x ∈ A
    · simp [q,h]
    exact (bounds C A 1 x).2.trans_eq (by simp [q,h])
  | succ t ih =>
    conv_rhs => rw [q]
    rw [q]
    split
    · exact le_rfl
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (C.pos x y)

lemma chance (x a : S) (ha : a ∈ A) (path : Reach C x a) :
    ∃ t, q C A t x < 1 := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by simp [q,ha]⟩
  | @head x y edge _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+1, ?_⟩
    rw [q]
    split
    · exact zero_lt_one
    exact strict C x y (fun z => (bounds C A t z).2) edge ht

variable [Nonempty S]

lemma block (reach : ∀ x, ∃ a ∈ A, Reach C x a) :
    ∃ n : ℕ, 0 < n ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x, q C A n x ≤ r := by
  have someTime (x : S) : ∃ t, q C A t x < 1 := by
    obtain ⟨a,ha,h⟩ := reach x
    exact chance C A x a ha h
  choose t ht using someTime
  obtain ⟨u,_,hu⟩ := exists_max_image univ t univ_nonempty
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun x => q C A (t x) x) univ_nonempty
  exact ⟨max 1 (t u), by omega, _, (bounds C A (t v) v).1, ht v, fun x =>
    (decreasing C A x ((hu x (mem_univ _)).trans (le_max_right _ _))).trans (hv x (mem_univ _))⟩

omit [Nonempty S] in
lemma cut (n : ℕ) (r : ℝ) (h : ∀ x, q C A n x ≤ r)
    (m : ℕ) (x : S) : q C A (m+n) x ≤ q C A m x * r := by
  induction m generalizing x with
  | zero =>
    by_cases hx : x ∈ A
    · cases n <;> simp [q,hx]
    simpa [q,hx] using h x
  | succ m ih =>
    conv_rhs => rw [q]
    rw [Nat.succ_add, q]
    split
    · simp
    rw [sum_mul]
    exact sum_le_sum fun y _ => by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih y) (C.pos x y)


def later : ℕ → S → ℝ
  | 0, _ => 1
  | t+1, x => ∑ y, C.p x y * q C A t y

def Decay (u : ℕ → S → ℝ) :=
  ∃ c θ : ℝ, 0 < c ∧ 0 ≤ θ ∧ θ < 1 ∧
    (∀ t x, u t x ≤ c * θ^t) ∧ ∀ x, Summable fun t => u t x

/-- prob.chains.hitting-finite.proof. Both conventions for the initial time. -/
theorem geometric (reach : ∀ x, ∃ a ∈ A, Reach C x a) :
    Decay (q C A) ∧ Decay (later C A) := by
  obtain ⟨n,hn,r,hr,hr1,h⟩ := block C A reach
  have blocks (j : ℕ) (x : S) : q C A (j*n) x ≤ r^j := by
    induction j with
    | zero => simpa using (bounds C A 0 x).2
    | succ j ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (cut C A n r h _ x).trans (mul_le_mul_of_nonneg_right ih hr)
  have root : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ r ≤ θ^n := by
    rcases hr.eq_or_lt with e|e
    · exact ⟨1/2, by norm_num, by norm_num, e.ge.trans (by positivity)⟩
    obtain ⟨θ,hθ,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
      (continuous_id.pow n).continuousOn (show r ∈ Set.Icc ((0:ℝ)^n) (1^n) by
        simpa [zero_pow hn.ne'] using And.intro hr hr1.le)
    change θ^n = r at he
    refine ⟨θ, lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_, he.ge⟩
    · intro heq
      rw [← heq, zero_pow hn.ne'] at he
      exact e.ne he
    · intro heq
      rw [heq, one_pow] at he
      exact hr1.ne he.symm
  obtain ⟨θ,hθ,h1,hle⟩ := root
  let c := (θ^n)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have bound (t : ℕ) (x : S) : q C A t x ≤ c * θ^t := by
    let j := t/n
    have low : j*n ≤ t := Nat.div_mul_le_self t n
    have high : t ≤ j*n+n := by
      have := Nat.mod_add_div t n
      have := Nat.mod_lt t hn
      unfold j
      rw [Nat.mul_comm]
      omega
    refine (decreasing C A x low).trans ((blocks j x).trans ?_)
    refine (pow_le_pow_left₀ hr hle j).trans ?_
    rw [← pow_mul, Nat.mul_comm, show c = (θ^n)⁻¹ from rfl, inv_mul_eq_div]
    apply (le_div_iff₀ (by positivity : 0 < θ^n)).mpr
    rw [← pow_add]
    exact pow_le_pow_of_le_one hθ.le h1.le high
  have finish (u : ℕ → S → ℝ) (d : ℝ) (hd : 0 < d)
      (hu : ∀ t x, 0 ≤ u t x) (hb : ∀ t x, u t x ≤ d * θ^t) : Decay u :=
    ⟨d,θ,hd,hθ.le,h1,hb,fun x => Summable.of_nonneg_of_le (fun t => hu t x)
      (fun t => hb t x) ((summable_geometric_of_lt_one hθ.le h1).mul_left d)⟩
  refine ⟨finish _ c hc (fun t x => (bounds C A t x).1) bound,
    finish _ (c/θ) (by positivity) ?_ ?_⟩
  · rintro (_|t) x
    · exact zero_le_one
    exact sum_nonneg fun y _ => mul_nonneg (C.pos x y) (bounds C A t y).1
  · rintro (_|t) x
    · rw [later,pow_zero,mul_one, le_div_iff₀ hθ, one_mul]
      exact h1.le.trans (one_le_inv₀ (by positivity : 0 < θ^n) |>.mpr
        (pow_le_one₀ hθ.le h1.le))
    rw [later, pow_succ, show c / θ * (θ ^ t * θ) = c * θ^t by field_simp]
    exact upper C x (bound t)


def Harm (f : S → ℝ) := ∀ x, x ∉ A → f x = ∑ y, C.p x y * f y

lemma maximum (reach : ∀ x, ∃ a ∈ A, Reach C x a) (f : S → ℝ) (hf : Harm C A f) :
    ∃ a ∈ A, ∀ y, f y ≤ f a := by
  obtain ⟨x,hmem,hx⟩ := exists_max_image univ f univ_nonempty
  obtain ⟨a,ha,path⟩ := reach x
  have top : ∀ y, f y ≤ f x := fun y => hx y (mem_univ _)
  clear hx hmem
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,ha,top⟩
  | @head u v edge _ ih =>
    by_cases h : u ∈ A
    · exact ⟨u,h,top⟩
    have eq : f v = f u := (top v).eq_or_lt.resolve_right fun lt =>
      (strict C u v top edge lt).ne (hf u h).symm
    exact ih fun y => (top y).trans_eq eq.symm

lemma extrema (reach : ∀ x, ∃ a ∈ A, Reach C x a) (f : S → ℝ) (hf : Harm C A f) :
    (∃ a ∈ A, ∀ y, f y ≤ f a) ∧ (∃ a ∈ A, ∀ y, f a ≤ f y) := by
  refine ⟨maximum C A reach f hf, ?_⟩
  have neg : Harm C A (fun x => -f x) := by
    intro x h
    simp only [mul_neg, sum_neg_distrib, ← hf x h]
  simpa using maximum C A reach _ neg

variable (a : S)

/-- Probability of endpoint z after t steps from x without visiting a at times 1,…,t. -/
def w : ℕ → S → S → ℝ
  | 0, x, z => if z = x then 1 else 0
  | t+1, x, z => ∑ y, C.p x y * (if y = a then 0 else w t y z)

def visits (z : S) := ∑' t, w C a t a z

omit [Nonempty S] in
lemma positive (t : ℕ) (x z : S) : 0 ≤ w C a t x z := by
  induction t generalizing x with
  | zero => simp [w]; split <;> simp
  | succ t ih =>
    rw [w]
    refine sum_nonneg fun y _ => mul_nonneg (C.pos _ _) ?_
    split
    · exact le_rfl
    exact ih _

omit [Nonempty S] in
lemma total (t : ℕ) (x : S) : ∑ z, w C a t x z = later C {a} t x := by
  induction t generalizing x with
  | zero => simp [w,later]
  | succ t ih =>
    simp only [w,later]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [← mul_sum]
    by_cases h : y = a
    · cases t <;> simp [q,h]
    simp only [h,ite_false,ih]
    cases t <;> simp [later,q,h]

omit [Nonempty S] in
lemma lastEdge (t : ℕ) (x z : S) :
    w C a (t+1) x z = if z = a then 0 else ∑ y, w C a t x y * C.p y z := by
  induction t generalizing x with
  | zero =>
    by_cases h : z = a
    · subst z
      simp [w]
      apply sum_eq_zero
      intro y _
      split_ifs <;> grind
    · simp [w,h]
      rw [sum_eq_single z]
      · simp [h]
      · intro y _ hy; simp [Ne.symm hy]
      · simp
  | succ t ih =>
    conv_lhs => rw [w]
    by_cases h : z = a
    · subst z; simp [ih]
    rw [ite_eq_right h]
    simp only [ih,h,ite_false]
    conv_rhs =>
      arg 2
      ext y
      rw [w,sum_mul]
    rw [sum_comm (f := fun y u => C.p x u * _ * C.p y z)]
    apply sum_congr rfl
    intro u _
    by_cases hu : u = a
    · simp [hu]
    simp [hu,mul_sum,mul_assoc]

lemma excursion (irr : ∀ u v, Reach C u v) :
    (∀ y, 0 ≤ visits C a y) ∧ visits C a a = 1 ∧
    (∑ y, visits C a y) = ∑' t, later C {a} t a ∧
    (∀ z, ∑ y, visits C a y * C.p y z = visits C a z) := by
  obtain ⟨_,_,_,_,_,_,hs⟩ := (geometric C {a} fun x => ⟨a,by simp,irr x a⟩).2
  have sm (z) : Summable fun t => w C a t a z :=
    Summable.of_nonneg_of_le (fun t => positive C a t a z)
      (fun t => (single_le_sum (f := w C a t a) (fun y _ => positive C a t a y)
        (mem_univ z)).trans_eq (total C a t a)) (hs a)
  have nonneg (y) : 0 ≤ visits C a y := tsum_nonneg fun t => positive C a t a y
  have start : visits C a a = 1 := by
    rw [visits,(sm a).tsum_eq_zero_add]
    simp only [lastEdge,ite_true,tsum_zero,add_zero]
    simp [w]
  have duration : (∑ y, visits C a y) = ∑' t, later C {a} t a := by
    unfold visits
    rw [← Summable.tsum_finsetSum (fun y _ => sm y)]
    simp_rw [total]
  let flux (z) := ∑ y, visits C a y * C.p y z
  have shift (z) : flux z = ∑' t, ∑ y, w C a t a y * C.p y z := by
    rw [Summable.tsum_finsetSum (fun y _ => (sm y).mul_right (C.p y z))]
    simp only [flux,visits,tsum_mul_right]
  have away (z) (hz : z ≠ a) : flux z = visits C a z := by
    rw [shift,visits,(sm z).tsum_eq_zero_add]
    simp only [lastEdge,hz,ite_false,zero_add,show w C a 0 a z = 0 by simp [w,hz]]
  refine ⟨nonneg,start,duration,fun z => ?_⟩
  by_cases hz : z = a
  · subst z
    have mass : ∑ z, flux z = ∑ y, visits C a y := by
      unfold flux
      rw [sum_comm]
      simp_rw [← mul_sum,C.row,mul_one]
    have rest : ∑ z ∈ univ.erase a, flux z = ∑ z ∈ univ.erase a, visits C a z :=
      sum_congr rfl fun z hz => away z (mem_erase.mp hz).1
    rw [← sum_erase_add _ _ (mem_univ a), rest,
      ← sum_erase_add _ (visits C a) (mem_univ a)] at mass
    have returns : (∑' t, ∑ y, w C a t a y * C.p y a) = 1 :=
      (shift a).symm.trans ((add_left_cancel mass).trans start)
    exact (shift a).trans (returns.trans start.symm)
  exact away z hz

lemma normalized (irr : ∀ u v, Reach C u v) :
    Stationary C (fun y => visits C a y / ∑ x, visits C a x) := by
  obtain ⟨hn,h1,_,hi⟩ := excursion C a irr
  exact normalize C _ hn (sum_pos' (fun y _ => hn y) ⟨a,mem_univ _,by rw [h1]; norm_num⟩) hi


open Matrix Module

lemma onlyOne (irr : ∀ u v, Reach C u v) (π μ : S → ℝ)
    (hp : Stationary C π) (hm : Stationary C μ) : μ = π := by
  let M := C.p - 1
  let a := Classical.choice (inferInstance : Nonempty S)
  have col (f : S → ℝ) : f ∈ M.mulVecLin.ker ↔ C.p.mulVec f = f := by
    simp [M,LinearMap.mem_ker,sub_eq_zero]
  have constant (f : M.mulVecLin.ker) (x : S) : f.val x = f.val a := by
    have harm : Harm C {a} f.val := fun y _ =>
      congrFun ((col _).mp f.property).symm y
    obtain ⟨⟨b,hb,up⟩,⟨d,hd,lo⟩⟩ := extrema C {a} (fun y => ⟨a,by simp,irr y a⟩) _ harm
    simp only [mem_singleton] at hb hd
    subst b d
    exact le_antisymm (up x) (lo x)
  let e : M.mulVecLin.ker := ⟨fun _ => 1,(col _).mpr (funext fun x => avg C x 1)⟩
  have he : e ≠ 0 := by
    intro h
    exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun v : M.mulVecLin.ker => v.val a) h)
  have dim : finrank ℝ M.mulVecLin.ker = 1 := by
    apply (finrank_eq_one_iff_of_ne_zero' e he).mpr
    intro f
    refine ⟨f.val a,Subtype.ext (funext fun x => ?_)⟩
    change f.val a * 1 = f.val x
    rw [mul_one,constant f x]
  have dual : finrank ℝ M.transpose.mulVecLin.ker = 1 := by
    have h := M.mulVecLin.finrank_range_add_finrank_ker
    have k := M.transpose.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,dim] at h
    rw [finrank_range_mulVecLin,rank_transpose] at k
    exact Nat.add_left_cancel (k.trans h.symm)
  have row (v) (hv : Stationary C v) : v ∈ M.transpose.mulVecLin.ker := by
    rw [LinearMap.mem_ker,mulVecLin_apply,mulVec_transpose]
    simp only [M,vecMul_sub,vecMul_one,sub_eq_zero]
    exact funext hv.2.2
  let p : M.transpose.mulVecLin.ker := ⟨π,row _ hp⟩
  have nz : p ≠ 0 := by
    intro h
    have heq : π = 0 := congrArg Subtype.val h
    have := hp.2.1
    simp [heq] at this
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' p nz).mp dual ⟨μ,row _ hm⟩
  have eq : c • π = μ := congrArg Subtype.val hc
  have sum := hm.2.1
  rw [← eq] at sum
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,hp.2.1,mul_one] at sum
  simpa [sum] using eq.symm

/-- prob.chains.kac.proof. Unique stationary row and reciprocal mean return. -/
theorem kac (irr : ∀ u v, Reach C u v) :
    ∃ π, Stationary C π ∧ (∀ μ, Stationary C μ → μ = π) ∧
      ∀ x, π x = 1 / (∑' t, later C {x} t x) ∧ 0 < π x := by
  let b := Classical.choice (inferInstance : Nonempty S)
  refine ⟨_,normalized C b irr,fun μ => onlyOne C irr _ μ (normalized C b irr),fun x => ?_⟩
  obtain ⟨hn,h1,ht,_⟩ := excursion C x irr
  have eq := onlyOne C irr _ _ (normalized C x irr) (normalized C b irr)
  have pos := sum_pos' (s := univ) (f := visits C x) (fun y _ => hn y)
    ⟨x,mem_univ _,by rw [h1]; norm_num⟩
  rw [congrFun eq x,h1,← ht]
  exact ⟨rfl,div_pos zero_lt_one pos⟩

end Arche.Lessons.MarkovChains.Kac
