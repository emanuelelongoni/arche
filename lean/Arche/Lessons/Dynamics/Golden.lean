import Mathlib
namespace Arche.Lessons.Dynamics.Golden
open Set Function Filter Topology Real
noncomputable section
abbrev B := Fin 2
abbrev SeqB := ℕ → B
def ok (a b : B) := a = 0 ∨ b = 0
def X := {x : SeqB | ∀ i, ok (x i) (x (i+1))}
def S (x : SeqB) := fun i => x (i+1)
def A : Matrix B B ℕ := !![1,1;1,0]
def path (n : ℕ) (a b : B) := {x : SeqB | x 0 = a ∧ (∀ i, n ≤ i → x i = b) ∧
  ∀ i < n, ok (x i) (x (i+1))}
lemma finitePath (n : ℕ) (a b : B) : (path n a b).Finite := by
  let g : SeqB → Fin n → B := fun x i => x i.val
  apply Set.Finite.of_finite_image (f := g) (Set.toFinite _)
  intro x hx y hy e
  funext i
  by_cases h : i < n
  · exact congrFun e ⟨i,h⟩
  · rw [hx.2.1 i (by omega),hy.2.1 i (by omega)]

def put (a : B) (x : SeqB) : SeqB := fun i => Nat.casesOn i a x
lemma put_inj (a : B) : Injective (put a) := fun _ _ h => congrArg S h
lemma step (n : ℕ) (a b : B) :
    path (n+1) a b = put a '' {x | x ∈ path n 0 b ∧ ok a 0} ∪
      put a '' {x | x ∈ path n 1 b ∧ ok a 1} := by
  have move (d : B) (x : SeqB) (hx : x 1 = d) :
      x ∈ path (n+1) a b ↔ x ∈ put a '' {y | y ∈ path n d b ∧ ok a d} := by
    constructor
    · rintro ⟨h,t,u⟩
      refine ⟨S x,⟨⟨hx,fun i l => t (i+1) (by omega),fun i l => u (i+1) (by omega)⟩,
        by rw [← h,← hx]; exact u 0 (by omega)⟩,?_⟩
      funext i
      cases i with
      | zero => exact h.symm
      | succ => rfl
    · rintro ⟨y,⟨⟨e,t,u⟩,r⟩,rfl⟩
      refine ⟨rfl,?_,?_⟩
      · rintro (_|i) l
        · omega
        · exact t i (by omega)
      · rintro (_|i) l
        · rw [← e] at r; exact r
        · exact u i (by omega)
  ext x
  constructor
  · intro h
    rcases (show x 1 = 0 ∨ x 1 = 1 by generalize x 1 = i; fin_cases i <;> decide) with l|l
    · exact Or.inl ((move _ _ l).mp h)
    · exact Or.inr ((move _ _ l).mp h)
  · rintro (h|h)
    · exact (move 0 x (by obtain ⟨y,t,rfl⟩ := h; exact t.1.1)).mpr h
    · exact (move 1 x (by obtain ⟨y,t,rfl⟩ := h; exact t.1.1)).mpr h

lemma matrixCount (n : ℕ) (a b : B) : (path n a b).ncard = (A^n) a b := by
  induction n generalizing a with
  | zero =>
    by_cases h : a = b
    · subst b
      have e : path 0 a a = {fun _ => a} := by
        ext x
        exact ⟨fun hx => funext (fun i => hx.2.1 i (by omega)),by
          rintro rfl; exact ⟨rfl,fun _ _ => rfl,by simp⟩⟩
      simp [e]
    · have e : path 0 a b = ∅ := eq_empty_of_forall_notMem
        (fun x hx => h (hx.1.symm.trans (hx.2.1 0 le_rfl)))
      simp [e,h]
  | succ n ih =>
    rw [step,pow_succ',Matrix.mul_apply,Fin.sum_univ_two]
    have dis : Disjoint (put a '' path n 0 b) (put a '' path n 1 b) := by
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      have := put_inj a e
      subst y
      exact zero_ne_one (hx.1.symm.trans hy.1)
    fin_cases a
    · simp [ok,A]
      change (put 0 '' path n 0 b ∪ put 0 '' path n 1 b).ncard = (A^n) 0 b + (A^n) 1 b
      change Disjoint (put 0 '' path n 0 b) (put 0 '' path n 1 b) at dis
      rw [ncard_union_eq dis ((finitePath _ _ _).image _) ((finitePath _ _ _).image _),
        ncard_image_of_injective _ (put_inj _),ncard_image_of_injective _ (put_inj _),ih,ih]
    · simp [ok,ncard_image_of_injective _ (put_inj _),ih,A]

lemma entries (n : ℕ) : A^(n+1) =
    !![Nat.fib (n+2),Nat.fib (n+1);Nat.fib (n+1),Nat.fib n] := by
  induction n with
  | zero => norm_num [A,Nat.fib]
  | succ n ih =>
    rw [pow_succ,ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,Matrix.mul_apply,Fin.sum_univ_two,Nat.fib_add_two] <;> omega

-- A zero before the word and a zero tail encode an extendible block.
def blocks (n : ℕ) := {x : SeqB | x ∈ X ∧ ∀ i ≥ n, x i = 0}
lemma blocks_eq (n : ℕ) : path (n+1) 0 0 = put 0 '' blocks n := by
  ext x
  constructor
  · rintro ⟨e,h,t⟩
    refine ⟨S x,⟨?_,fun i hi => h (i+1) (by omega)⟩,?_⟩
    · intro i
      by_cases l : i < n
      · exact t (i+1) (by omega)
      · exact Or.inl (h (i+1) (by omega))
    · funext i; cases i with
      | zero => exact e.symm
      | succ => rfl
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    refine ⟨rfl,?_,?_⟩
    · rintro (_|i) l
      · omega
      · exact h i (by omega)
    · rintro (_|i) _
      · exact Or.inl rfl
      · exact hy i

/-- top.dynamics.golden.proof, step 1. Words represented by their zero extensions. -/
theorem wordCount (n : ℕ) : (blocks n).ncard = Nat.fib (n+2) := by
  have rep (m : ℕ) : (blocks m).ncard = (A^(m+1)) 0 0 := by
    have h := matrixCount (m+1) 0 0
    rw [blocks_eq,ncard_image_of_injective _ (put_inj _)] at h
    exact h
  -- Multiplying on the right splits by the final symbol. The 1 column
  -- comes only from 0, so that branch loses the whole suffix 01.
  have recu (m : ℕ) : (blocks (m+2)).ncard = (blocks (m+1)).ncard + (blocks m).ncard := by
    rw [rep,rep,rep,pow_succ A (m+2),Matrix.mul_apply,Fin.sum_univ_two]
    have last : (A^(m+2)) 0 1 = (A^(m+1)) 0 0 := by
      rw [pow_succ,Matrix.mul_apply,Fin.sum_univ_two]
      simp [A]
    rw [last]
    simp [A]
  induction n using Nat.twoStepInduction with
  | zero => rw [rep,entries]; rfl
  | one => rw [rep,entries]; rfl
  | more n h k =>
    rw [recu,k,h,add_comm]
    exact Nat.fib_add_two.symm

/-- top.dynamics.golden.proof, entropy in the word-growth formulation. -/
theorem growth : Tendsto (fun n : ℕ => Real.log (blocks n).ncard / n) atTop
    (𝓝 (Real.log goldenRatio)) := by
  have a := goldenRatio_pos
  have small : |goldenConj / goldenRatio| < 1 := by
    rw [abs_div,abs_of_pos a,div_lt_one a,abs_of_neg goldenConj_neg]
    linarith [one_lt_goldenRatio,neg_one_lt_goldenConj]
  have z := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one small).comp (tendsto_add_atTop_nat 2)
  have h := ((z.const_sub 1).div_const (√5)).log (by norm_num)
  have u := h.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  have v := ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).const_add 1).mul_const (Real.log goldenRatio)
  have t := v.add u
  rw [add_zero,add_zero,one_mul] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p := pow_pos a (n+2)
  have f : (Nat.fib (n+2):ℝ) = goldenRatio^(n+2) *
      ((1-(goldenConj/goldenRatio)^(n+2))/√5) := by
    rw [coe_fib_eq,div_pow goldenConj goldenRatio,← mul_div_assoc,mul_sub,mul_one,mul_div_cancel₀ _ p.ne']
  have q : (1-(goldenConj/goldenRatio)^(n+2))/√5 ≠ 0 := by
    intro e
    rw [e,mul_zero] at f
    exact (show (0:ℝ) < Nat.fib (n+2) by exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < n+2)).ne' f
  simp only [wordCount,f,Real.log_mul p.ne' q,Real.log_pow,comp_apply,Nat.cast_add,Nat.cast_ofNat]
  field_simp

def P (n : ℕ) := {x : SeqB | x ∈ X ∧ IsPeriodicPt S n x}
def Q (n : ℕ) := {x : SeqB | x ∈ X ∧ minimalPeriod S x = n}
lemma posAt (x : SeqB) (n i : ℕ) : S^[n] x i = x (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply',S,ih,show i+1+n = i+(n+1) by omega]

lemma loops (n : ℕ) (hn : 0 < n) :
    (P n).ncard = (path n 0 0 ∪ path n 1 1).ncard := by
  let g : SeqB → SeqB := fun x i => x (min i n)
  apply ncard_congr (fun x _ => g x)
  · rintro x ⟨hx,h⟩
    have e : x n = x 0 := by simpa [posAt] using congrFun h.eq 0
    have t : g x ∈ path n (x 0) (x 0) := by
      refine ⟨by simp [g],fun i hi => by simpa [g,min_eq_right hi] using e,fun i hi => ?_⟩
      simpa only [g,min_eq_left hi.le,min_eq_left (show i+1 ≤ n from hi)] using hx i
    rcases (show x 0 = 0 ∨ x 0 = 1 by generalize x 0 = i; fin_cases i <;> decide) with a|a
    · exact Or.inl (by rwa [a] at t)
    · exact Or.inr (by rwa [a] at t)
  · intro x y hx hy e
    funext i
    have h := congrFun e (i%n)
    simp only [g,min_eq_left (Nat.mod_lt i hn).le] at h
    have a := congrFun (hx.2.iterate_mod_apply i) 0
    have b := congrFun (hy.2.iterate_mod_apply i) 0
    simp only [posAt,zero_add] at a b
    exact a.symm.trans (h.trans b)
  · intro y hy
    obtain ⟨b,hb⟩ : ∃ b, y ∈ path n b b := by
      rcases hy with h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    let x := fun i => y (i%n)
    have same (i : ℕ) (hi : i ≤ n) : x i = y i := by
      rcases hi.eq_or_lt with rfl|l
      · simp [x,hb.1,hb.2.1 _ le_rfl]
      · simp [x,Nat.mod_eq_of_lt l]
    refine ⟨x,⟨?_,?_⟩,?_⟩
    · intro i
      have l := Nat.mod_lt i hn
      have e : x (i+1) = x (i%n+1) := by simp [x,Nat.mod_add_mod]
      rw [e,same _ l]
      exact hb.2.2 _ l
    · change S^[n] x = x
      funext i
      simp [posAt,x]
    · funext i
      unfold g
      rw [same _ (min_le_right _ _)]
      rcases le_total i n with h|h
      · rw [min_eq_left h]
      · rw [min_eq_right h,hb.2.1 _ le_rfl,hb.2.1 _ h]

/-- top.dynamics.golden.proof, step 2. -/
theorem periodic (n : ℕ) (hn : 0 < n) :
    (P n).ncard = Matrix.trace (A^n) ∧ (P n).ncard = Nat.fib (n+1)+Nat.fib (n-1) ∧
    ((P n).ncard : ℝ) = goldenRatio^n + (-1/goldenRatio)^n := by
  have dis : Disjoint (path n 0 0) (path n 1 1) :=
    disjoint_left.mpr fun _ a b => zero_ne_one (a.1.symm.trans b.1)
  rw [loops n hn,ncard_union_eq dis (finitePath _ _ _) (finitePath _ _ _),matrixCount,matrixCount]
  refine ⟨by simp [Matrix.trace,Fin.sum_univ_two],?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [entries]
  refine ⟨rfl,?_⟩
  change ((Nat.fib (m+2) + Nat.fib m : ℕ):ℝ) = _
  rw [show -1/goldenRatio = goldenConj from (div_eq_iff goldenRatio_pos.ne').mpr
    goldenConj_mul_goldenRatio.symm,Nat.cast_add,← goldenRatio_mul_fib_succ_add_fib,
    ← goldenConj_mul_fib_succ_add_fib,Nat.fib_add_two,Nat.cast_add]
  linear_combination -(Nat.fib (m+1):ℝ) * goldenRatio_add_goldenConj

lemma finP (n : ℕ) (hn : 0 < n) : (P n).Finite := by
  by_contra h
  have e := (periodic n hn).2.1
  rw [(show (P n).Infinite from h).ncard] at e
  have := Nat.fib_pos.mpr (by omega : 0 < n+1)
  omega

lemma sumFibers {α β : Type} (f : α → β) (s : Set α) (hs : s.Finite)
    (t : Finset β) (h : MapsTo f s t) :
    s.ncard = ∑ b ∈ t, {x ∈ s | f x = b}.ncard := by
  classical
  rw [ncard_eq_toFinset_card _ hs,Finset.card_eq_sum_card_fiberwise
    (show MapsTo f ↑hs.toFinset t by simpa using h)]
  apply Finset.sum_congr rfl
  intro b _
  rw [ncard_eq_toFinset_card _ (hs.sep _)]
  congr 1
  ext
  simp

lemma divisorSum (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (Q d).ncard = (P n).ncard := by
  rw [sumFibers (minimalPeriod S) _ (finP n hn) n.divisors
    (fun _ hx => Nat.mem_divisors.mpr ⟨hx.2.minimalPeriod_dvd,hn.ne'⟩)]
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  ext x
  exact ⟨fun h => ⟨⟨h.1,isPeriodicPt_iff_minimalPeriod_dvd.mpr
    (h.2.symm ▸ (Nat.mem_divisors.mp hd).1)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

def orbits (n : ℕ) := periodicOrbit S '' Q n
lemma orbitSize (n : ℕ) (hn : 0 < n) : (Q n).ncard = (orbits n).ncard * n := by
  classical
  have fin : (Q n).Finite := (finP n hn).subset fun x hx =>
    ⟨hx.1,isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_of_eq hx.2)⟩
  have fo : (orbits n).Finite := fin.image _
  rw [sumFibers (periodicOrbit S) _ fin fo.toFinset (by
    rw [fo.coe_toFinset]; exact mapsTo_image _ _),ncard_eq_toFinset_card _ fo,
    ← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨x,hx,rfl⟩ := fo.mem_toFinset.mp hb
  have px : x ∈ periodicPts S := minimalPeriod_pos_iff_mem_periodicPts.mp (hx.2.symm ▸ hn)
  have e : {y ∈ Q n | periodicOrbit S y = periodicOrbit S x} =
      (fun i => S^[i] x) '' Iio (minimalPeriod S x) := by
    ext y
    constructor
    · rintro ⟨hy,h⟩
      have py : y ∈ periodicPts S := minimalPeriod_pos_iff_mem_periodicPts.mp (hy.2.symm ▸ hn)
      obtain ⟨i,rfl⟩ := (mem_periodicOrbit_iff px).mp (h ▸ self_mem_periodicOrbit py)
      exact ⟨i % minimalPeriod S x,Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts px),
        iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨i,_,rfl⟩
      refine ⟨⟨?_,(minimalPeriod_apply_iterate px i).trans hx.2⟩,periodicOrbit_apply_iterate_eq px i⟩
      intro j
      change ok (S^[i] x j) (S^[i] x (j+1))
      rw [posAt,posAt,show j+1+i = j+i+1 by omega]
      exact hx.1 _
  rw [e,iterate_injOn_Iio_minimalPeriod.ncard_image,ncard_Iio_nat,hx.2]

/-- top.dynamics.golden.proof, step 3. Möbius inversion and division by orbit size. -/
theorem orbitCount (n : ℕ) (hn : 0 < n) :
    ((orbits n).ncard : ℚ) = (∑ d ∈ n.divisors,
      (ArithmeticFunction.moebius (n/d):ℚ) * (P d).ncard) / n := by
  have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun d => ((Q d).ncard:ℚ)) (g := fun d => ((P d).ncard:ℚ)) |>.mp
    (fun m hm => by exact_mod_cast divisorSum m hm) n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (ArithmeticFunction.moebius a:ℚ) *
    (P b).ncard),orbitSize n hn,Nat.cast_mul] at h
  exact (eq_div_iff (by positivity)).mpr h.symm

lemma continuation (x : SeqB) (hx : x ∈ X) (n : ℕ) :
    ∃! y ∈ blocks n, ∀ i < n, y i = x i := by
  let y := fun i => if i < n then x i else 0
  refine ⟨y,⟨⟨?_,fun i h => ite_eq_right (not_lt.mpr h)⟩,fun i h => ite_eq_left h⟩,?_⟩
  · intro i
    by_cases h : i+1 < n
    · simpa only [y,ite_eq_left h,ite_eq_left (show i < n by omega)] using hx i
    · exact Or.inr (ite_eq_right h)
  · rintro z ⟨hz,e⟩
    funext i
    unfold y
    split
    · exact e i ‹_›
    · exact hz.2 i (by omega)

/-- top.dynamics.golden.proof. Entropy is expressed by the subshift word-growth limit. -/
theorem golden :
    (∀ n, (blocks n).ncard = Nat.fib (n+2)) ∧
    Tendsto (fun n : ℕ => Real.log (blocks n).ncard / n) atTop (𝓝 (Real.log goldenRatio)) ∧
    ∀ n : ℕ, 0 < n →
      ((P n).ncard = Nat.fib (n+1)+Nat.fib (n-1) ∧
       ((P n).ncard : ℝ) = goldenRatio^n + (-1/goldenRatio)^n) ∧
      ((orbits n).ncard : ℚ) = (∑ d ∈ n.divisors,
        (ArithmeticFunction.moebius (n/d):ℚ) * (P d).ncard) / n :=
  ⟨wordCount,growth,fun n h => ⟨(periodic n h).2,orbitCount n h⟩⟩
